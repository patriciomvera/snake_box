import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s30731 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 6863008545114027376684) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 909834881834975240) (lf 14564270277) (lf 14564270277)) (node (lf 893029) (lf 855785095410728998) (lf 893029) (lf 893029))) (node (node (lf 80999653353768227677749252) (lf 1116987274916986924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 918836583665762362) (lf 11879702699) (lf 11879702699)) (node (lf 123158994157712) (lf 8191102043237306908684) (lf 123158994157712) (lf 123158994157712)) (node (lf 1693419988264583256) (lf 972881985465417790) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 9150593979034708475980) (lf 135802505322647) (lf 135802505322647)) (node (lf 14966939803) (lf 1044957169273520148) (lf 14966939803) (lf 14966939803)) (lf 3227925)) (node (node (lf 4228112411) (lf 16643981398) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 855766396733407240) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426180) (lf 6125057710773940551712) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375437))) (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1035922479140831276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458688581) (lf 130857453862920) (lf 51132458688581) (lf 51132458688581)) (node (lf 909359) (lf 8191327237512327004198) (lf 909359) (lf 909359))) (node (node (lf 385041) (lf 112155286831115) (lf 385041) (lf 385041)) (node (lf 401453) (lf 8412724206189379584058) (lf 401453) (lf 401453)) (node (lf 121510599237843) (lf 882806691430170636) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153058410315055288) (lf 1071975470918910040) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256632915856606773254) (lf 12214517814) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11584825526706189451290) (lf 1117009263874359380) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1810637) (lf 1044926383081701398) (lf 1810637) (lf 1810637)) (lf 3522845)) (node (node (lf 53328528793629) (lf 8264916049926136627228) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111478853827) (lf 999887084514967560) (lf 117111478853827) (lf 117111478853827)) (node (lf 1062975421309026468) (lf 882806692772347936) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 15301927012) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480269) (lf 8781316788803793485836) (lf 15906480269) (lf 15906480269)) (node (lf 974947) (lf 7969885246033140170794) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 112155958018059) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 1117009263874179136) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 7969903243938975268876) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640521278) (lf 7969885260326791331908) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10537361555) (lf 13690830912) (lf 10537361555) (lf 10537361555)) (node (lf 4362592315) (lf 15570214920) (lf 4362592315) (lf 4362592315)) (node (lf 123160269275294) (lf 1044939577221431318) (lf 123160269275294) (lf 123160269275294)) (lf 3375405)) (node (node (lf 1335331) (lf 918820090991345692) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 127554489204744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526567) (lf 7305658340891777351716) (lf 131407143526567) (lf 131407143526567)) (lf 3359083))) (node (node (node (lf 1368199) (lf 1008892084880637963) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 100061330014262) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 7453178237092054122508) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 7305793455477668479024) (lf 958549) (lf 958549))) (node (node (lf 1187981) (lf 123152416636939) (lf 1187981) (lf 1187981)) (node (lf 30239992635415) (lf 9150539933640156676168) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 7305658332095684329492) (lf 66526963769417) (lf 66526963769417)) (lf 3260681)) (node (node (lf 86322065875085) (lf 116561923440716) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 101164465094664) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101272225) (lf 7010528444612839030810) (lf 15101272225) (lf 15101272225)) (lf 3440961)) (node (node (lf 1351717) (lf 918820093004709916) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1071953475719790600) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129425608) (lf 1044939578160955428) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 837764092986343468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874296258756) (lf 1071964470836232200) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315693613) (lf 972878685722574886) (lf 7315693613) (lf 7315693613))) (node (node (lf 112710479126669) (lf 100064886784054) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 1026922976333267002) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 7231889365801174908940) (lf 14295916739) (lf 14295916739)) (node (lf 141303956300009) (lf 891820490707484740) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1243008891726479364) (lf 112161729380396) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651925142) (lf 1035940071595622476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060556288154) (lf 7231844335302459260950) (lf 122060556288154) (lf 122060556288154)) (lf 3227927)) (node (node (lf 6375858207) (lf 136354475212896) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 999881586956746760) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132963) (lf 6494001599448057430048) (lf 130307766132963) (lf 130307766132963)) (lf 3391829))) (node (node (node (lf 1597579) (lf 12482723851) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 7822338316140471222316) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124504285601103884) (lf 6051198665889813790732) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040902830) (lf 7010555475006696325162) (lf 16040902830) (lf 16040902830))) (node (node (lf 647179) (lf 5771886603) (lf 647179) (lf 647179)) (node (lf 97318457409680) (lf 954873077803057216) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510599237829) (lf 7305766414088694906892) (lf 121510599237829) (lf 121510599237829)) (node (lf 892989) (lf 7305793463174249873470) (lf 892989) (lf 892989))) (node (node (lf 819742003734659206) (lf 136351656640566) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155454618) (lf 1117018059967332438) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101304989) (lf 7969786155846221561878) (lf 15101304989) (lf 15101304989)) (lf 3277089)) (node (node (lf 53330676293649) (lf 819740898383806492) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182403) (lf 855774093314916360) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 1071957877122252832) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 1106026) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 1116987273641803820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214727) (lf 7231799293808627335180) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 855785096081817648) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 116557292945492) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 1117015860944044096) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 8781650055176219508748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 1044946177378304068) (lf 3195139) (lf 3195139))) (node (node (lf 6862900449933387776138) (lf 15301640256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341815) (lf 101166210785318) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457348696) (lf 8191246163922941165590) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359031)) (node (node (lf 3422871587) (lf 1026906483658850332) (lf 3422871587) (lf 3422871587)) (node (lf 47834058006599) (lf 891806189405683720) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 7969759141945038684196) (lf 131407143297191) (lf 131407143297191)) (lf 3506539))) (node (node (node (lf 1138699) (lf 837764098019508268) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 100062672191542) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893214409) (lf 7305631306099873546252) (lf 13893214409) (lf 13893214409)) (node (lf 8121147479) (lf 7969885249331675054128) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 94568469331996) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1117002666804592712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622493385) (lf 7453250299084138692628) (lf 123709622493385) (lf 123709622493385)) (lf 3244301)) (node (node (lf 121506572181645) (lf 13691076684) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779502624) (lf 999876089398525960) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6913040483) (lf 7969759136447480545306) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 15369281699) (lf 8486457122796149047324) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964805) (lf 111063023042568) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093896) (lf 7969885242734605287460) (lf 136355080093896) (lf 136355080093896)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 1105931) (lf 548883) (lf 548883)) (node (lf 3288653861) (lf 8412553061706957799468) (lf 3288653861) (lf 3288653861)) (node (lf 99740291179273090748661770) (lf 127556636950536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 8191210143922015158310) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 1008906378532012043) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 8265060181606887161914) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8191120057635816423436) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 1071964475802632260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312403) (lf 125355869110316) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 1117009263874195540) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 6493992586751244533782) (lf 6510321749) (lf 6510321749)) (lf 3162395)) (node (node (lf 14966595743) (lf 15435907174) (lf 14966595743) (lf 14966595743)) (node (lf 42336097181763) (lf 999883785980035080) (lf 42336097181763) (lf 42336097181763)) (node (lf 125909316706469) (lf 1044926383752790048) (lf 125909316706469) (lf 125909316706469)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 13422878792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199746654346) (lf 8265096202707324796972) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13758980237) (lf 828743704692031500) (lf 13758980237) (lf 13758980237)) (node (lf 131407076245678) (lf 127555698245674) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 7114063883) (lf 1187979) (lf 1187979)) (node (lf 11879694480) (lf 1026932871938015296) (lf 11879694480) (lf 11879694480)) (node (lf 990910679573217476) (lf 8781505939988143390732) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105565) (lf 7969885257028256448574) (lf 2105565) (lf 2105565))) (node (node (lf 819742003734659206) (lf 116560715481146) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575931) (lf 1035951066711900256) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 855785094336987158) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 123705863954589) (lf 837755296893321244) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853765) (lf 127554354970632) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643239) (lf 7305793446681575456800) (lf 128108608643239) (lf 128108608643239)) (lf 3391845))) (node (node (node (lf 13221798021) (lf 16643981323) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 7822257256844736544822) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 6051225687487578062860) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 999900284157935664) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 125353386082390) (lf 1140957193) (lf 1140957193)) (node (lf 12416491669) (lf 126450951569472) (lf 12416491669) (lf 12416491669)) (node (lf 48934106603593) (lf 6272586620770541846548) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 1071984267817238596) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 112163608428616) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309471) (lf 127556100464702) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321437) (lf 7305631313796454940698) (lf 15101321437) (lf 15101321437)) (lf 3391803)) (node (node (lf 12013838499) (lf 7822320292945868685340) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 127554757672968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 7231916400593078714404) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408241))) (node (node (node (lf 614411) (lf 954857684640038923) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 954863182332723254) (lf 4228259887) (lf 4228259887)) (node (lf 13758963857) (lf 7453223273088327909388) (lf 13758963857) (lf 13758963857)) (node (lf 974903) (lf 1044946176036126768) (lf 974903) (lf 974903))) (node (node (lf 3422740499) (lf 109961632350236) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091735) (lf 954875278302806092) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554312) (lf 1044939577087213588) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162383)) (node (node (lf 990878240020267148) (lf 125358553464916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 855765297221763080) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 127555698114586) (lf 15504023779) (lf 15504023779)) (lf 3211591)) (node (node (lf 15369281669) (lf 85769021210652) (lf 15369281669) (lf 15369281669)) (node (lf 1477229061188665412) (lf 130854232637448) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 13355938164705535475754) (lf 1071984265669754916) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 1204357) (lf 1204357)) (node (lf 162730942447652) (lf 918828887084367916) (lf 162730942447652) (lf 162730942447652)) (node (lf 13758980291) (lf 999917870841004040) (lf 13758980291) (lf 13758980291)) (node (lf 909419) (lf 8191237165519779430438) (lf 909419) (lf 909419))) (node (node (lf 7527046280383705464964) (lf 102260353220619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719405) (lf 8265096210403906191418) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 7305703363693911605260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956054201) (lf 127556637884486) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525670533) (lf 102266795671606) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 9150593983432754987092) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 7231871356900223533078) (lf 6241820701) (lf 6241820701)) (lf 3293467)) (node (node (lf 12819095703) (lf 774704902110019612) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 101165807435784) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 7231916398394055458848) (lf 130307497435301) (lf 130307497435301)) (lf 3277145))) (node (node (node (lf 2483101701) (lf 704519) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 9150539918246993887276) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 7453151215494289850380) (lf 14832738501) (lf 14832738501)) (node (lf 24696963120) (lf 1044939578563608618) (lf 24696963120) (lf 24696963120))) (node (node (lf 1695889) (lf 954873077803057163) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 1008922871206674496) (lf 1499315) (lf 1499315)) (node (lf 990910679573102740) (lf 7969885229540465754124) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986733119) (lf 8191327250706466537534) (lf 7986733119) (lf 7986733119))) (node (node (lf 10404224882845061103626) (lf 126456320278586) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4362575901) (lf 1117019159479009382) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 127555698081814) (lf 6376054815) (lf 6376054815)) (lf 3195179)) (node (node (lf 123156108132508) (lf 8264979100320919928860) (lf 123156108132508) (lf 123156108132508)) (node (lf 125907840311429) (lf 882796790993436680) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805324288199) (lf 1044943975939096608) (lf 135805324288199) (lf 135805324288199)) (lf 3539301))) (node (node (node (lf 188423) (lf 85766202163211) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 8486340043499488362550) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827023) (lf 828747003226963980) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 7453340386469849055280) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 136348502523990) (lf 3288473609) (lf 3288473609)) (node (lf 11946721428) (lf 9150503904843137646664) (lf 11946721428) (lf 11946721428)) (node (lf 66526426882121) (lf 7010483405318030360596) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 1071984267951456326) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 125357748158536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015844126878) (lf 1071978764957499486) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321377) (lf 828753601236353050) (lf 15101321377) (lf 15101321377)) (lf 3309887)) (node (node (lf 15235080355) (lf 7822338307344378200092) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 891809487940616200) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835916005) (lf 855785095276511268) (lf 136904835916005) (lf 136904835916005)) (lf 3539313))) (node (node (node (lf 1663115) (lf 1026915282100977708) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1008906378532274230) (lf 7449468971) (lf 7449468971)) (node (lf 1008919579920498832) (lf 7010510422517748121612) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16712130791) (lf 1071984266475061296) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 125354795368476) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 1117004865827684428) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007624) (lf 7969885233938512265236) (lf 136354476007624) (lf 136354476007624)) (lf 3293455)) (node (node (lf 2214846487) (lf 15033172054) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 999880487445102600) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 8191246166121964421146) (lf 15504007331) (lf 15504007331)) (lf 3457353)) (node (node (lf 3691372583) (lf 9150593952646429409308) (lf 3691372583) (lf 3691372583)) (node (lf 128106595147973) (lf 999903577189629960) (lf 128106595147973) (lf 128106595147973)) (node (lf 893035) (lf 7305703377987562766374) (lf 893035) (lf 893035)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 819749694476828716) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 972885277557686280) (lf 15638012101) (lf 15638012101)) (node (lf 893005) (lf 882806693175001126) (lf 893005) (lf 893005))) (node (node (lf 81000833945388945089052676) (lf 837769590141796363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 954865381221597242) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1044926382410612748) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 999903583229689918) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 8486529206778466173004) (lf 135801968320663) (lf 135801968320663)) (node (lf 14161633435) (lf 5903651740395191353366) (lf 14161633435) (lf 14161633435)) (lf 3326229)) (node (node (lf 6375596059) (lf 125359358771296) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 882787994900283400) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 6493992592248802672672) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391821))) (node (node (node (lf 1597575) (lf 12214255627) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 94565114052652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 5534689831825006821388) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 1044953871946547238) (lf 7449960551) (lf 7449960551))) (node (node (lf 647185) (lf 116557292929088) (lf 647185) (lf 647185)) (node (lf 4362477613) (lf 1008908578226700346) (lf 4362477613) (lf 4362477613)) (node (lf 119311307530437) (lf 891813890684928012) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531562716496056) (lf 127558248497246) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256777031044682629126) (lf 125356540198966) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11584834533905444192282) (lf 1026943867054456918) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810589) (lf 828759098526138390) (lf 1810589) (lf 1810589)) (lf 3178785)) (node (node (lf 53330676293663) (lf 8412490002516081475612) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907571876035) (lf 127554086502408) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062977070777794724) (lf 891813892027105312) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 15301959780) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 1026915280154820652) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 5682272791614206427148) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 1044943976610185258) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 1008918473160097803) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 125351037157440) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 8781559983183671934988) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014103650366) (lf 8191246189211708604484) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12550643867) (lf 14227767360) (lf 12550643867) (lf 12550643867)) (node (lf 4362592311) (lf 999876090942701580) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 7305793441184017317910) (lf 1843297) (lf 1843297)) (lf 3391789)) (node (node (lf 2617548835) (lf 954848888547180572) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1071947978161569800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008828350631) (lf 7969741127546529169444) (lf 127008828350631) (lf 127008828350631)) (lf 3391851))) (node (node (node (lf 1630343) (lf 85769020735499) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 1008906378532094006) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 7969687071156861091852) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 7969876242132420296752) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 1117015861950873696) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 109958277021768) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565960) (lf 7969741118750436147220) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326217)) (node (node (lf 121506572230805) (lf 13690912844) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221944865) (lf 891789696731021320) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248821409) (lf 7231889373497756303386) (lf 17248821409) (lf 17248821409)) (lf 3473729)) (node (node (lf 6778363941) (lf 9150503880653881835548) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177416278150) (lf 104465953177608) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355080093924) (lf 8781505953182282924068) (lf 136355080093924) (lf 136355080093924)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 3473791) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 7527109346167288709164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 909835981346619400) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 999900283486847014) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 900819990092513334) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 1035930175722225722) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 7305676342096147333132) (lf 14295916691) (lf 14295916691)) (node (lf 141303956299993) (lf 972885284000301124) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10182981046450943836164) (lf 116559775957036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 1117004865827848268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960373571738) (lf 7305631311597431685142) (lf 120960373571738) (lf 120960373571738)) (lf 3277079)) (node (node (lf 10805829787) (lf 126459138850916) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 127553415331848) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 828753601639006240) (lf 128108474425541) (lf 128108474425541)) (lf 3424597))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 8412634126500250615852) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758980293) (lf 6124985642184786214924) (lf 13758980293) (lf 13758980293)) (node (lf 131407076245678) (lf 7969786166841337839658) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385031) (lf 123154362794048) (lf 385031) (lf 385031)) (node (lf 11879694508) (lf 109956934729792) (lf 11879694508) (lf 11879694508)) (node (lf 121510599237781) (lf 7453340366678639755276) (lf 121510599237781) (lf 121510599237781)) (node (lf 761917) (lf 7969876249829001691198) (lf 761917) (lf 761917))) (node (node (lf 86871553228934) (lf 12482773050) (lf 86871553228934) (lf 86871553228934)) (node (lf 104466155389082) (lf 126450951569494) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832804045) (lf 8191147084731138834454) (lf 14832804045) (lf 14832804045)) (lf 3211559)) (node (node (lf 10625612834976808796176) (lf 7822239228152575868956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747322053) (lf 882795691481792520) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 7305766425083811184672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 868363) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307602444) (lf 837769590544482358) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989323) (lf 7305586270103599759372) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 882806693846089776) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 116554004594699) (lf 1695919) (lf 1695919)) (node (lf 12416606373) (lf 1035953265466703936) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038389123694614) (lf 5682272796012252938260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227907) (lf 8191327254005001420868) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 15435874368) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 855780694075883568) (lf 4228341791) (lf 4228341791)) (node (lf 12986944728738600517664) (lf 6125039693076896153626) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424567)) (node (node (lf 6644097059) (lf 1035913683047809052) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 909820588183601160) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 1044928583044513828) (lf 135805189808295) (lf 135805189808295)) (lf 3539307))) (node (node (node (lf 106507) (lf 94562295316491) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 7822320307239519846454) (lf 1433647) (lf 1433647)) (node (lf 15101190349) (lf 7453205258689818394636) (lf 15101190349) (lf 15101190349)) (node (lf 8121147447) (lf 8191246178216592326704) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 8265096220299510841420) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930389) (lf 7305703368091958116372) (lf 136904298930389) (lf 136904298930389)) (lf 3260685)) (node (node (lf 720662262378037388) (lf 136353133035596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 127552744161288) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181475939) (lf 8781415875692177211418) (lf 7181475939) (lf 7181475939)) (lf 3195205)) (node (node (lf 11611185285) (lf 954848890023739420) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 118759604551688) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080077512) (lf 8191246171619522560036) (lf 136355080077512) (lf 136355080077512)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 8486340038001930223660) (lf 2617548809) (lf 2617548809)) (node (lf 12175328513094792527882) (lf 972888576092618760) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130307430383788) (lf 1044939578295173158) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112711552966797) (lf 100062672109579) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 8412634134196832010298) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369477) (lf 1044928581433901068) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775325369) (lf 909835988728627270) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670547) (lf 126455380754476) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 8412724220483030745172) (lf 16644513974) (lf 16644513974)) (node (lf 6510321741) (lf 7231862349700968775702) (lf 6510321741) (lf 6510321741)) (lf 3195163)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 738678302235164680) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132933) (lf 7305676353091263610912) (lf 130307766132933) (lf 130307766132933)) (lf 3490135))) (node (node (node (lf 1089541) (lf 13422362635) (lf 1089541) (lf 1089541)) (node (lf 837764100167843978) (lf 8412670155297269645356) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871749) (lf 7010429357724455305228) (lf 130305886871749) (lf 130305886871749)) (node (lf 24696963180) (lf 7453340383171314171946) (lf 24696963180) (lf 24696963180))) (node (node (lf 1187975) (lf 9329000512) (lf 1187975) (lf 1187975)) (node (lf 11879678096) (lf 1035940071326974016) (lf 11879678096) (lf 11879678096)) (node (lf 990910679573217428) (lf 7305793435686459179020) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1941725) (lf 8191246185913173721150) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 12482953274) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 1117015860944126048) (lf 4094124077) (lf 4094124077)) (node (lf 6510338135) (lf 882806692101259286) (lf 6510338135) (lf 6510338135)) (lf 3424553)) (node (node (lf 123705863938193) (lf 7379535384781250838556) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571875973) (lf 765703198936973320) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726957799) (lf 7969876233336327274528) (lf 135805726957799) (lf 135805726957799)) (lf 3424613))) (node (node (node (lf 882795696851353733) (lf 16644137080) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 95119232770189) (lf 837769592020877366) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 6125012663782550487052) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 127555698294832) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 125351037157387) (lf 2214731789) (lf 2214731789)) (node (lf 12349489316) (lf 136347495776320) (lf 12349489316) (lf 12349489316)) (node (lf 66526426882133) (lf 7010456383720266088468) (lf 66526426882133) (lf 66526426882133)) (node (lf 3482023) (lf 1044946177512521798) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 116561655005256) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 999906877268279364) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321433) (lf 6272631660065350516762) (lf 15101321433) (lf 15101321433)) (lf 3473723)) (node (node (lf 15235063971) (lf 8265042150715703230492) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 101166881308680) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 7305703376888051138596) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441009))) (node (node (node (lf 1155211) (lf 94567060389932) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8265096208204882935862) (lf 7449485359) (lf 7449485359)) (node (lf 15101173905) (lf 7969732107153134878732) (lf 15101173905) (lf 15101173905)) (node (lf 7986798679) (lf 8191327243009885143088) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 9150539935839179931724) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866671304) (lf 7305793440084505690132) (lf 123159866671304) (lf 123159866671304)) (lf 3211535)) (node (node (lf 990879889489035404) (lf 126458065109076) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033730115) (lf 882786895388639240) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 7305766421785276301338) (lf 15369789635) (lf 15369789635)) (lf 3227975)) (node (node (lf 1026915284114751620) (lf 8412724189696705167388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061188665352) (lf 882809985133166600) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 13355938164705535279146) (lf 828755801064947750) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 11543830572) (lf 1335429) (lf 1335429)) (node (lf 162730942431240) (lf 954857684640202796) (lf 162730942431240) (lf 162730942431240)) (node (lf 13893198019) (lf 127557845057544) (lf 13893198019) (lf 13893198019)) (node (lf 909415) (lf 7969885243834116915238) (lf 909415) (lf 909415))) (node (node (lf 7527046286980775231620) (lf 102261695397899) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477615) (lf 8412670162993851039802) (lf 4362477615) (lf 4362477615)) (node (lf 102762974708232082422267924) (lf 7453277316283856453644) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136904835801273) (lf 1071965575314260038) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295474325) (lf 12214337590) (lf 14295474325) (lf 14295474325)) (node (lf 11584834534455804051498) (lf 1026937270387376212) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241755165) (lf 7305658333195195957270) (lf 6241755165) (lf 6241755165)) (lf 3375389)) (node (node (lf 14966579351) (lf 7527046286976412385308) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 855771894291628040) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070778040516) (lf 7305703374689027883040) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342681))) (node (node (node (lf 4630585349) (lf 1106006) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 1026915279752052780) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906480325) (lf 7969660049559096819724) (lf 15906480325) (lf 15906480325)) (node (lf 24696946736) (lf 8781505956480817807402) (lf 24696946736) (lf 24696946736))) (node (node (lf 1302667) (lf 1008916276754251848) (lf 1302667) (lf 1302667)) (node (lf 1532083) (lf 1026937269984591936) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 8191246158425383026700) (lf 52232775721031) (lf 52232775721031)) (node (lf 7449862207) (lf 1044953873557159998) (lf 7449862207) (lf 7449862207))) (node (node (lf 102815008792731) (lf 12483117114) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 96764875374600) (lf 4094009373) (lf 4094009373)) (node (lf 12913153249393488019486) (lf 7305766419586253045782) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244331)) (node (node (lf 1008894837821505680) (lf 8412553052910864777244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377182341) (lf 891803990382395400) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288167) (lf 6272640672762163413028) (lf 135805324288167) (lf 135805324288167)) (lf 3359079))) (node (node (node (lf 319495) (lf 918820090991050763) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 900819985864589366) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958095) (lf 7010456379322219577356) (lf 1958095) (lf 1958095)) (node (lf 135255098540210) (lf 7969849220534656024624) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288604689) (lf 1026943869403299936) (lf 3288604689) (lf 3288604689)) (node (lf 12349374612) (lf 8265096218100487585864) (lf 12349374612) (lf 12349374612)) (node (lf 53332287332425) (lf 7969732111551181389844) (lf 53332287332425) (lf 53332287332425)) (lf 3178761)) (node (node (lf 85837127663780156267462668) (lf 126457259802696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015575691422) (lf 666609712007053320) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305049) (lf 7010510430214329516058) (lf 15101305049) (lf 15101305049)) (lf 3350935)) (node (node (lf 12013887651) (lf 8265060165114212745244) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 972874282441244680) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608659657) (lf 127555698196516) (lf 128108608659657) (lf 128108608659657)) (lf 3359091))) (node (node (node (lf 1155085) (lf 1026915279751708683) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8412724203990356328502) (lf 4228243495) (lf 4228243495)) (node (lf 113263389507728) (lf 7231871351402665394188) (lf 113263389507728) (lf 113263389507728)) (node (lf 16712130743) (lf 882809992917844030) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 8412724216084984234060) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454554312) (lf 8191246162823429537812) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326223)) (node (node (lf 4228128799) (lf 15301640278) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 127553281097736) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 7969903251635556663322) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162443)) (node (node (lf 6912663591) (lf 8486529180390187106332) (lf 6912663591) (lf 6912663591)) (node (lf 14564270279) (lf 127556100014088) (lf 14564270279) (lf 14564270279)) (node (lf 7315742821) (lf 7969786164642314584102) (lf 7315742821) (lf 7315742821)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 7822239236948668891180) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 999906875724562440) (lf 128107668906181) (lf 128107668906181)) (node (lf 892973) (lf 891813892429758502) (lf 892973) (lf 892973))) (node (node (lf 81000834017446539126980612) (lf 837769595577647158) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 102260353269818) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 828755799320117260) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583256) (lf 127556101013566) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7748434236364146507923) (lf 11543248940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1026932872340865100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060556353738) (lf 6272586621870053474326) (lf 122060556353738) (lf 122060556353738)) (lf 3162391)) (node (node (lf 4228112407) (lf 126458870415456) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 891795194289242120) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 7305649331493499338784) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457357))) (node (node (node (lf 1204363) (lf 12214951990) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 1116987273641459756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 5682263784414951669772) (lf 51132458639373) (lf 51132458639373)) (node (lf 61030076833839) (lf 1071984265803972646) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253963) (lf 116553870213131) (lf 253963) (lf 253963)) (node (lf 532529) (lf 9150593969139103825978) (lf 532529) (lf 532529)) (node (lf 119311307530389) (lf 909828289194442764) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058409375531192) (lf 1071978769453793374) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10256777044239291965446) (lf 126456051843126) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911211163) (lf 123152416637014) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 7010555464011580047382) (lf 15101305045) (lf 15101305045)) (lf 3211553)) (node (node (lf 53328528777233) (lf 8486276978811053899804) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 765702099425329160) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 972878685319921696) (lf 1892455) (lf 1892455)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 15436144742) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 6124994649384040972300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 8781559999676346351658) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 112157300195339) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 1026943867054456896) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 1044953870201716748) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018081) (lf 1044943978355015748) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550660251) (lf 704576) (lf 12550660251) (lf 12550660251)) (node (lf 4362592303) (lf 855771897982861344) (lf 4362592303) (lf 4362592303)) (node (lf 53332690051105) (lf 7969876227838769135638) (lf 53332690051105) (lf 53332690051105)) (lf 3457325)) (node (node (lf 2885984291) (lf 85767678853148) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 101166478606344) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 1044926384021225508) (lf 135805726941383) (lf 135805726941383)) (lf 3441003))) (node (node (node (lf 4899086345) (lf 819749693805658123) (lf 4899086345) (lf 4899086345)) (node (lf 1062946280693907596) (lf 1026920777310011446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 6272613637970259607564) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 8191237171017337569328) (lf 991351) (lf 991351))) (node (node (lf 1319057) (lf 125351439925259) (lf 1319057) (lf 1319057)) (node (lf 65424633159703) (lf 9150611991234194735176) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900403601495457864) (lf 8191102047635353419796) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3178765)) (node (node (lf 88521223348365) (lf 125358016593996) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047702576) (lf 909804095508938760) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9445746397716005191840) (lf 7305676349792728727578) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3506497)) (node (node (lf 11611185315) (lf 8265096193911231774748) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 107764488110088) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108541542600) (lf 7305793448880598712356) (lf 128108541542600) (lf 128108541542600)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 3506559) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 7822257251347178405932) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829174317131) (lf 972886377069330440) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906676941) (lf 127555698212902) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 954863182198259723) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 102261695447098) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 7453250294686092181516) (lf 1728707) (lf 1728707)) (node (lf 141303956299961) (lf 999906881764573252) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1243039678052057092) (lf 11543429164) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651826838) (lf 1026937269984608340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122059885199514) (lf 7969714098252183502870) (lf 122059885199514) (lf 122059885199514)) (lf 3293463)) (node (node (lf 10805829783) (lf 15301689444) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 101165404733448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474425509) (lf 7231871362397781671968) (lf 128108474425509) (lf 128108474425509)) (lf 3490133))) (node (node (node (lf 1597587) (lf 1105984) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 918828889097732140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832738507) (lf 6272559594774731063308) (lf 14832738507) (lf 14832738507)) (node (lf 16040706222) (lf 1044931881982099498) (lf 16040706222) (lf 16040706222))) (node (node (lf 647199) (lf 123151745286155) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 954875276826345536) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307415701) (lf 7969849200743446724620) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711431637323710524) (lf 8191237178713918963774) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 100065692762246) (lf 109963645616186) (lf 100065692762246) (lf 100065692762246)) (node (lf 102816283967642) (lf 136347495776342) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832803997) (lf 1044931880639922198) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 10625756950164884652048) (lf 8264961085922410414108) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840344261) (lf 891802890870751240) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777123) (lf 7969849211738563002400) (lf 131407277777123) (lf 131407277777123)) (lf 3539297))) (node (node (node (lf 11074183301) (lf 1138794) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 7379535399074901999670) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7969669056758351577100) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 891813893100847152) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7600842271574581133446) (lf 1026937269984591883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606357) (lf 125351439925312) (lf 12416606357) (lf 12416606357)) (node (lf 1777753) (lf 7231799298206673846292) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 1044953873959813188) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236565) (lf 868416) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 999895882152001584) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457348640) (lf 6272613645666841002010) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522871)) (node (node (lf 11208532131) (lf 85769021030428) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 972870983906312200) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 828759099465662500) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3285391))) (node (node (node (lf 221195) (lf 900814488306286603) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 7822338321638029361206) (lf 3288719403) (lf 3288719403)) (node (lf 15101190345) (lf 8781370831999322030092) (lf 15101190345) (lf 15101190345)) (node (lf 974951) (lf 1044943977012838448) (lf 974951) (lf 974951))) (node (node (lf 1812111379) (lf 102265050841116) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 8412670172889455689804) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026697) (lf 7969786154746709934100) (lf 136903762026697) (lf 136903762026697)) (lf 3293453)) (node (node (lf 990879889489084564) (lf 14227783764) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1441187618913386528) (lf 675621309442588680) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6778806307) (lf 828759098794573850) (lf 6778806307) (lf 6778806307)) (lf 3342661)) (node (node (lf 15369347237) (lf 9150539909450900865052) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 122058139484168) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 1044943976207532068) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 1106053) (lf 1106053)) (node (lf 3288653833) (lf 837764095804915756) (lf 3288653833) (lf 3288653833)) (node (lf 113813212455107) (lf 999910174259494920) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 7305793449980110340134) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 102258876825611) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 8486421110491804434490) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 7010555458514021908492) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185305) (lf 972886383511928902) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14295408787) (lf 11543593004) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 8486511196778003169364) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 6494001593950499291158) (lf 6510321693) (lf 6510321693)) (lf 3244315)) (node (node (lf 12819095707) (lf 16643981418) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 747685501624123400) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 7453250305681208459296) (lf 130307766132901) (lf 130307766132901)) (lf 3178841))) (node (node (node (lf 872488965) (lf 13691314252) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 8486457131592242069548) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522370608) (lf 7969849217236121141290) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1302673) (lf 136348770959424) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 112157300195392) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 7453367388276404027404) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17181802716) (lf 1044943977952362558) (lf 17181802716) (lf 17181802716))) (node (node (lf 85231410240267290920763402) (lf 123157785346106) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124061) (lf 1035953265735155812) (lf 4094124061) (lf 4094124061)) (node (lf 6510338127) (lf 891813891356016662) (lf 6510338127) (lf 6510338127)) (lf 3457321)) (node (node (lf 88521290514576) (lf 7527109337371195686940) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377247941) (lf 101166210138120) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 8191237162221244547104) (lf 131407277777095) (lf 131407277777095)) (lf 3457381))) (node (node (node (lf 1105927) (lf 819740897712504843) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 8264979114614571089974) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695947) (lf 6272586616372495335436) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 1071957878195994672) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 7114244107) (lf 3288473613) (lf 3288473613)) (node (lf 12349489300) (lf 7822338331533634011208) (lf 12349489300) (lf 12349489300)) (node (lf 53332287348809) (lf 7453178241490100633620) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 8191327255104513048646) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477261) (lf 13422477384) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015844192430) (lf 999907976779907142) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025179297) (lf 6493992588950267789338) (lf 123710025179297) (lf 123710025179297)) (lf 3522875)) (node (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 855780690384781320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 7969786163542802956324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457393))) (node (node (node (lf 1269899) (lf 94563771711499) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 8412670160794827784246) (lf 3154468903) (lf 3154468903)) (node (lf 15101141137) (lf 1044925282898968588) (lf 15101141137) (lf 15101141137)) (node (lf 7986798647) (lf 1044953872617635888) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1026932871938097228) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 7969876226739257507860) (lf 136354476007636) (lf 136354476007636)) (lf 3244303)) (node (node (lf 1302559) (lf 14227947604) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 891794094777597960) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 8781505947684724785178) (lf 15369789603) (lf 15369789603)) (lf 3260743)) (node (node (lf 1368103) (lf 8486511165991677591580) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 891817184522125320) (lf 13490512069) (lf 13490512069)) (node (lf 13355929156955920744490) (lf 7010528451209908797478) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1008900880973955116) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1071975465952673800) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927727) (lf 8191246172719034187814) (lf 7449927727) (lf 7449927727))) (node (node (lf 139275) (lf 1116994971498381370) (lf 139275) (lf 139275)) (node (lf 4362477615) (lf 954865382698156090) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726246480931749908) (lf 7969786150348663422988) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410315186392) (lf 127556906319946) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14295408773) (lf 109963377180726) (lf 14295408773) (lf 14295408773)) (node (lf 11584834534455804051482) (lf 9150611997831264501844) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1843421) (lf 7969741119849947774998) (lf 1843421) (lf 1843421)) (lf 3473693)) (node (node (lf 14966841503) (lf 7822194192156302082076) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 891800691847462920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070778040484) (lf 1044931881311010848) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211615))) (node (node (node (lf 1409392645) (lf 704523) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 8412724198492798189612) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 8191020978444014092300) (lf 13758931085) (lf 13758931085)) (node (lf 974965) (lf 7969876238833885413418) (lf 974965) (lf 974965))) (node (node (lf 1433739) (lf 109960491778120) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 1035944469373550656) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1044943974596919308) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652382) (lf 8781623061066245931070) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671595675) (lf 136351925076026) (lf 10671595675) (lf 10671595675)) (node (lf 1564735) (lf 118755108257800) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 7969849206241004863510) (lf 15101321423) (lf 15101321423)) (lf 3260715)) (node (node (lf 123156108132496) (lf 837755299711893532) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172896167502018) (lf 972868784883023880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608413863) (lf 828753601907441700) (lf 128108608413863) (lf 128108608413863)) (lf 3408231))) (node (node (node (lf 581639) (lf 85770967367708) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 918834384642506806) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 7231817308207136849932) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 1044939578966261808) (lf 991349) (lf 991349))) (node (node (lf 10805715085) (lf 1035951068658057312) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 8412670170690432434248) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 8191093040436098662420) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 88521223397525) (lf 13422641224) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356260913) (lf 693631310173929480) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101304993) (lf 8191102050933888303130) (lf 15101304993) (lf 15101304993)) (lf 3375425)) (node (node (lf 15235113123) (lf 8412634117704157593628) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 999895880608120840) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835915977) (lf 7969849213937586257956) (lf 136904835915977) (lf 136904835915977)) (lf 3391859))) (node (node (node (lf 42333143932933) (lf 94565113888779) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468967) (lf 1008906379203444790) (lf 7449468967) (lf 7449468967)) (node (lf 123159128408208) (lf 7453232280287582666764) (lf 123159128408208) (lf 123159128408208)) (node (lf 16577781943) (lf 891817192172601406) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 10469851164) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 8486511192379956658252) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005387) (lf 8191327227616722354196) (lf 14967005387) (lf 14967005387)) (lf 3178773)) (node (node (lf 6375612447) (lf 15435874390) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 792716001010696200) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1044953871141240858) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 88859811120685952352403462) (lf 1026906484061798428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012103) (lf 1071961172301299720) (lf 15638012103) (lf 15638012103)) (node (lf 7315742797) (lf 1044931881713664038) (lf 7315742797) (lf 7315742797)) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 8264961094718503436332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638143177) (lf 127556502716424) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 909828290939273254) (lf 7315693645) (lf 7315693645))) (node (node (lf 95118293082253) (lf 100059853537291) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 1008908577555349562) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 7010528436916257636364) (lf 1745107) (lf 1745107)) (node (lf 206716307144792) (lf 1071961177267748926) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1220629) (lf 109962706092076) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9150611993433217990732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060556353690) (lf 828750302432985110) (lf 122060556353690) (lf 122060556353690)) (lf 3211543)) (node (node (lf 6375596055) (lf 15033253984) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 972859988789870600) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382180388) (lf 1044925284241145888) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3490125))) (node (node (node (lf 1335435) (lf 12483354682) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 7822320301741961707564) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285601153036) (lf 5903624713299868942348) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040902862) (lf 828759099868315690) (lf 16040902862) (lf 16040902862))) (node (node (lf 385035) (lf 9060401216) (lf 385035) (lf 385035)) (node (lf 4362477585) (lf 918844280247222336) (lf 4362477585) (lf 4362477585)) (node (lf 117112149942421) (lf 127555697999884) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 130857454469230) (lf 893021) (lf 893021))) (node (node (lf 84023517546408279781031942) (lf 12214681654) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 125351439925334) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101305037) (lf 7305703369191469744150) (lf 15101305037) (lf 15101305037)) (lf 3244321)) (node (node (lf 53330676293661) (lf 774704904928591900) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 101166075904008) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 127555698163744) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 1035922479409578028) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 6272568601973985820684) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1044953872214982698) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 112159515033676) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 123152416636992) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 8781623033578455236620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249009888) (lf 7969903274725300846660) (lf 17249009888) (lf 17249009888))) (node (node (lf 12550627475) (lf 15033172032) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 999887086058979360) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 8191237156723686408214) (lf 53332690018337) (lf 53332690018337)) (lf 3522861)) (node (node (lf 2886000675) (lf 1008892084880932892) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 882798990016725000) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 7010528450110397169700) (lf 135805726941351) (lf 135805726941351)) (lf 3457387))) (node (node (node (lf 9740205138888510980100) (lf 837764092583575563) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 1035927976698970166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 7010483400919983849484) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 1044942877501194288) (lf 8121147495) (lf 8121147495))) (node (node (lf 1450129) (lf 136348770959466) (lf 1450129) (lf 1450129)) (node (lf 11437512784544503578662) (lf 1035937872572366920) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987481672) (lf 1044926382947483668) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3195149)) (node (node (lf 121506840682637) (lf 126457528238156) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047702560) (lf 972854491231649800) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1859683) (lf 7453250302382673575962) (lf 1859683) (lf 1859683)) (lf 3522881)) (node (node (lf 125905692565667) (lf 8412670146501176623132) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 108863999754248) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1044942876695887908) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 8264979109117012951084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 999907975236206600) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906676909) (lf 1071957877524906022) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 100061329932299) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 7822338323837052616762) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 7969759128750899150860) (lf 1728659) (lf 1728659)) (node (lf 136905775456473) (lf 127556503666756) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1243039678521843716) (lf 123156845821996) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 9076653868811560468630) (lf 116555346788436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 6272631657866327261206) (lf 1810525) (lf 1810525)) (lf 3326231)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 909811792090447880) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 7305658338692754096160) (lf 130307497681061) (lf 130307497681061)) (lf 3408215))) (node (node (node (lf 1597603) (lf 524299) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 954857684774584364) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480331) (lf 6493920523659648335884) (lf 15906480331) (lf 15906480331)) (node (lf 131407076245678) (lf 891813892698193962) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 125351036977163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 1008918473160097856) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330671253) (lf 1044939576550342668) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105581) (lf 1044942878440718398) (lf 2105581) (lf 2105581))) (node (node (lf 100066162565254) (lf 112162668904506) (lf 100066162565254) (lf 100066162565254)) (node (lf 855786745484361882) (lf 9150612004428334268512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832738461) (lf 8781442895090918227990) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 10625756967207516225552) (lf 8486322014807327686684) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377215173) (lf 972867685371379720) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608643271) (lf 1044939577892519968) (lf 128108608643271) (lf 128108608643271)) (lf 3375461))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 7527109351664846848054) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 8781325796003048243212) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 972878686393663536) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 123154362794070) (lf 1187857) (lf 1187857)) (node (lf 12013838485) (lf 1117018059967332416) (lf 12013838485) (lf 12013838485)) (node (lf 53332287348821) (lf 6125012668180596998164) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 1044957172494745668) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236557) (lf 16643981376) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 104465953628222) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401323098144) (lf 7010483408616565243930) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3359035)) (node (node (lf 11476967587) (lf 7527172387765978988572) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 999892582073188360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 7010555471708161441828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375473))) (node (node (node (lf 352267) (lf 954857688062918700) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8265060179407863906358) (lf 3288719399) (lf 3288719399)) (node (lf 15101173961) (lf 7010501415318493364236) (lf 15101173961) (lf 15101173961)) (node (lf 974935) (lf 8781541988576371720240) (lf 974935) (lf 974935))) (node (node (lf 1812127763) (lf 10469507100) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 8486457149184428113996) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930377) (lf 1044931880505704468) (lf 136904298930377) (lf 136904298930377)) (lf 3326221)) (node (node (lf 990879889489084556) (lf 123159530176596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 792714901499052040) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 909828290133966874) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 125905692565637) (lf 1026906483659030556) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 15570763784) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164705535475786) (lf 1044953871812329508) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 10469212171) (lf 1138821) (lf 1138821)) (node (lf 3288637449) (lf 900814488306450476) (lf 3288637449) (lf 3288637449)) (node (lf 13893214411) (lf 127556905418760) (lf 13893214411) (lf 13893214411)) (node (lf 7449960551) (lf 7969876236634862157862) (lf 7449960551) (lf 7449960551))) (node (node (lf 7526974222789667537028) (lf 918836583665713163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 918836585679126586) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 7231916387398939181068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956185273) (lf 999907981276201030) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312389) (lf 136350985551916) (lf 10537312389) (lf 10537312389)) (node (lf 34638576115739) (lf 1008922871877861460) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820749) (lf 828753600967917590) (lf 6241820749) (lf 6241820749)) (lf 3277083)) (node (node (lf 14966579355) (lf 6862963500321660567580) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 792721498568917000) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 7010555469509138186272) (lf 128108474179749) (lf 128108474179749)) (lf 3227993))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 954857686116761644) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 7305577262904345001996) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317522370608) (lf 8191210146121038413866) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1433745) (lf 918844280247222283) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 116554004594752) (lf 3959873587) (lf 3959873587)) (node (lf 990909030104334484) (lf 7969876222341210996748) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986864191) (lf 7969903271426765963326) (lf 7986864191) (lf 7986864191))) (node (node (lf 10404098780955983101962) (lf 125356808634426) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362575917) (lf 1117018059967381604) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 972878684648833046) (lf 6376054863) (lf 6376054863)) (lf 3162411)) (node (node (lf 1008894837821505680) (lf 7822257242551085383708) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289221) (lf 855775192826560520) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 7969885240535582031904) (lf 131407277777063) (lf 131407277777063)) (lf 3506533))) (node (node (node (lf 73735) (lf 837755296490422283) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 8412553067204515938358) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695943) (lf 6493947545257412608012) (lf 1695943) (lf 1695943)) (node (lf 1859763) (lf 7305766433879904206896) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 9329000534) (lf 2214731785) (lf 2214731785)) (node (lf 101167016476820) (lf 918844282260521032) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526963769431) (lf 6272613642368306118676) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 1044953874094030918) (lf 3547567) (lf 3547567))) (node (node (lf 51129505521677) (lf 123158724870216) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015844192414) (lf 999910175803162698) (lf 105015844192414) (lf 105015844192414)) (node (lf 17248821471) (lf 6272640667264605274138) (lf 17248821471) (lf 17248821471)) (lf 3162431)) (node (node (lf 12013854883) (lf 900805694495195164) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 882802288551657480) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 1044931881579446308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3482023))) (node (node (node (lf 1400971) (lf 1008900880973791243) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 954863183674900534) (lf 4228243499) (lf 4228243499)) (node (lf 123159128408264) (lf 828753600296828940) (lf 123159128408264) (lf 123159128408264)) (node (lf 7986667575) (lf 8781623053369664536624) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 10469687324) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 112157300277324) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006204616) (lf 8191237155624174780436) (lf 136354006204616) (lf 136354006204616)) (lf 3260687)) (node (node (lf 2214846491) (lf 136353669906516) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 972858889278226440) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 7453367395972985421850) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 3691307043) (lf 1008892085552283676) (lf 3691307043) (lf 3691307043)) (node (lf 119310502125765) (lf 972881979022753800) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 828759099599880230) (lf 1941613) (lf 1941613)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 11543863340) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 1026915279751872556) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 127558247759880) (lf 1679437) (lf 1679437)) (node (lf 909391) (lf 1044943976341749798) (lf 909391) (lf 909391))) (node (node (lf 253969) (lf 109955995140107) (lf 253969) (lf 253969)) (node (lf 4362477613) (lf 9150539925943575281722) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400518164) (lf 1044931879968833548) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315186360) (lf 127557845844056) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584834534455803985946) (lf 1035944469642133588) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1810645) (lf 8191102048734865047574) (lf 1810645) (lf 1810645)) (lf 3490077)) (node (node (lf 1318945) (lf 774704903586414620) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 972865486348091400) (lf 112713432342723) (lf 112713432342723)) (node (lf 1044961022799544484) (lf 855785095008075808) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3277151))) (node (node (node (lf 2483134469) (lf 15033491552) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 1008900881645305900) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832738445) (lf 1044916486805815308) (lf 14832738445) (lf 14832738445)) (node (lf 958563) (lf 1044942877098541098) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 112159246434380) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 116555346772032) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 8781541968785162420236) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652350) (lf 1071984267414585406) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 102814874558611) (lf 13422362688) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 122053643190280) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 8191210135125922136086) (lf 15101321375) (lf 15101321375)) (lf 3309867)) (node (node (lf 123156108116112) (lf 900805692213428252) (lf 123156108116112) (lf 123156108116112)) (node (lf 7822338331541218279556) (lf 999890383049900040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526599) (lf 7010510435711887654948) (lf 131407143526599) (lf 131407143526599)) (lf 3424615))) (node (node (node (lf 1237127) (lf 85767678558219) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 954863182198341686) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 7305604284502109274124) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 8781505959779352690736) (lf 958565) (lf 958565))) (node (node (lf 11879456909) (lf 123154362876000) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 954873079279550536) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 828753600833699860) (lf 66526426865737) (lf 66526426865737)) (lf 3227913)) (node (node (lf 88521223397517) (lf 136352864600136) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356260897) (lf 792710503452475400) (lf 35738356260897) (lf 35738356260897)) (node (lf 17248821465) (lf 828755800259641370) (lf 17248821465) (lf 17248821465)) (lf 3408193)) (node (node (lf 8338730055520019054755) (lf 8486421093999130017820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 127555160375304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 8191210142822503530532) (lf 136904835899593) (lf 136904835899593)) (lf 3424627))) (node (node (node (lf 42334217805837) (lf 94567328989228) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 900822184887844922) (lf 7449600047) (lf 7449600047)) (node (lf 123159128375440) (lf 7969741114352389636108) (lf 123159128375440) (lf 123159128375440)) (node (lf 2039929) (lf 909831590682116158) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1008918473831350348) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005339) (lf 1044953870738587668) (lf 14967005339) (lf 14967005339)) (lf 3195157)) (node (node (lf 2080595991) (lf 868438) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 101165136265224) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 8781650062872800903194) (lf 59930162274341) (lf 59930162274341)) (lf 3342667)) (node (node (lf 100617059360931) (lf 1035913683316555804) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107668906183) (lf 891820483057057800) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742765) (lf 8781442903887011250214) (lf 7315742765) (lf 7315742765)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p30731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x252095c05f0255052603a814887c3018c1f043e380c60f8a78fc3831e3d418630686b4a0bf0634397c05f0e5d4176079812d80be04b282dc43d08f5416636386b48e8b1f5c3a250578882158a82ac0dd036904a602f818d0251414e3088262a0a3165c1e0504f8aaa06e21f2c06307c91e86072847a8eb31e843ac477f8eb61dfa388c7f10e21413603580d5048a00fc040504b81d60482824c075032e411277bc1cd03e51bde03b8ef68c630a3431840af8dee02ba823c0e708ae0332822c0e7208711640664fb39f660212820c287056140fe1b081aaa07b01bc7dd503b817240e606582b0a06f1dbc36d503588b63ff2819c7130ee140c603083fd0b7a0f8a817c2911f9540b620f847aa057039c0664fe99fd206ba814c37520290d5e32e83569f431dc43bec7f30ef91dce03b828101991bd605c81bc8de302bc7d08122800f02bc37886f50fe21f8436d877300ce001c1e7502781be409254aca970c462a52812c06105060332811c0b901960ab23e1c7c30ff2408640386bca03f02e4158501d806a021280dc28d0c5940662b0847e8df71bec0575017816a031c15450158bda104a809c3a70b41404637880ae9fcb046c25b47dd8ff21f7432647319fca1cc2529c34314a5403e06480c70c593dde06380c11eed403606480c7201716dc3185009816a031c158500786922252802c7090e29400e07982d48e7f1e8439f4f9780ee3e5a800c0cb08fd3ffe02f819b02551dde3ad87769ffb0a1c3164fb39f6602ba379c6f3015d3fee7f0836c9f3b07347ce4ff98dbe1ba2110c31904413f5e0308fd69fef01bc1104ff5832a0c3a7f9c0e31fc53f5632e8fd49fe30cdc14f836c9fdf0cc41a083649fdb201c3a8c7f90ea13fae02b80d702f206ac0908fe98e121c9a7f3c73f1fcb1e843764fe385060ac27f0c7e70ec13f7e0f082d89fbb0a0c1034fdb8d063f6635687e50ff21fda39ac7d70e691b5636a878c9faf0a0c7bb4fd58cca1a0a7e9c3fd08f53d7615283648fcf1fa43f346f98df202ba3c9c7930f5620323c4c7f90f111d3e1b28f5d0e9d3f4633785330d813f3e15b834906393dee06e8f7a9f9b07cc16c4fcb88b618b237fc6ff0fe61b727e4c45b01993f1e0ca83589f8b0a4c31647378fe21cda7e1c0c901960d627e0c1c70b4e07f2396c7e10e593efe0cc82f1025d3ef639386df8fc21b7a097c05f025d3eee02c80af1f42049a7dcc8050e9d3ede072856103791b9e3f986e69df31b04401c6ad1df2200a7dacee50f5d3e263268f890f5d1ce63f987389f671bc43f886e49f631bd40574faf815e0f4437a8fad8fc21dca7d5c37509860f527d4c0ef1f3d3e9e03c8fa588aa03327d1cfa1015d3e7e7cf80ae8e131f843844fa18e121f8437a4f9f8dee3c9c0904f7b80e605947bd47058fe21c127bec0af1efa1b6a7cec28f00c20bbc10347178f9a1c5a7cdc76f0e453e660bf81208e271fcc3894ee9816a3ba27cbc1cf04691dbe3f8876e9f2b0a141ac4f938e4606b27c8c0db035602bc7be87228e5f03cc094470b8e161f343974f8f8e0a1fc436d4f8d835604243928f8b8fe61bfa7c4c8050fb53dfe03b8f7e8da31b443984f87900e3e163fc87c29f07037c1564f818e6202bc36886f89eff0a2c11846cd8dd21b3438081089efb1fc43784f7b808e02527bcc061051e3dde0e682069eeb018414781cd04113dce40587d58c6a1b4e36987d49dd302dc1ac4ee78cca1afc773868086af1994774435586ae031c1aa4f7187561d3629584b08daf1b5c3a64f6f83ae076432d4f6d89da3dae2ee869c8dab1b543f646d98fc61b644018f698cca1b027a5cf4b0e9d3d9e15c82d49ecb06747aa83589ea71ab42a68f530fed3d8e33d83110d411d963b283669ec31aac1b34f5f83a200c27aec6d90eb93d6e0e7804903e53d6633886c09eaf0d9c174875d0e9320143a44f55819615027a9c7f90f493d46065835a9e9f148435a47df8fbe19323c5c7e90f150406080865a9e9b01340f94f4b900a1f8a7a4c0e305513d1e194832b058e08ba7a2c02b005a15ea044c52f011206cc0b74f4383ba0a341174f41851208ba79fc4eb0d8a1a7279ec6bd0c663cee40188050f9d3ce634087a78a9212063f387e90f4d11de23b80b909013cde2cd86b309613cd6338834305cd3cce00c802d077d3cc6194832d1e5f01dc0e7828b045d3cb636285ea8eaf1fc43ab4f2b817203240db43dd80c60f72794c7751e4f1f3438545af8b5e16e432d4f2585760b4a791c0bf018a00c2790c6ad0f661fa43fd41d183a2074c32d4f1f80c611741ee4f1d80c61a7433c83e49e37119c0664f198cf21a8a78bc0f3023d06fe05980c1037506e60df80b503713c5627786a49e27184435a4f118ab23c3e22c847e9e1b031c0dd4f0b8bd6179433c865a9e13038c1584f07850e18ba2b1c5630aba1ad2782c5570aa21ad2781c4571e03018c1fa837b07bd3bfe35683650fee1fe43af4efd83e207a40184efb8a5e1ad277cc8050fe93bde14682309deb07541164ef38cba1a0c2c18ef18fca1ec63fc87b09ddf1ab43a287d70ff93bb63088eeb8a4e1ad2236c46d08ea0332774c6830d7e3b9e3f18ee5900a200a771c6550ca2174c2e68291040d1a1632e866b0d093b86244848b00613b7e30282a30c753b7615b833f06620c6a76dc2a30c0a091a340c65d0d01) (ReplayFast.packedGroup 6 0xc9a159c0df01310aae15980b70555461e297809302e5461630d8634a3073b9435e5181936e0ce4541517f8ad2160a8bec485099e12628bdc5ab22f31e6c3d75175890a45d28bbc7a9101945d62678fd109321e2c40451738a4a12c28b8c0f5029145be30c86bea2db12c432a859aa2d7121c7b8516985160d6a8b3c53d0839459624384b086d30a941b4516389d645328a1c33122854586070847ca2bf0e0c1ef43c58f661f121dec3bd003a0f128aec7db22b71b4c31d515981c202628abc69d0c9e16728aac6570b41454e3c687faa2a311543d0514f8d8a1ad28a6c51f2297121c25951058bf644128a4c14320d9451e3c487b10b02191c24b512f8bf244ba8a2c487096d450e1a0831ea28307b416c513f85760b6289ec14302e144ee30a86bca2731f6c3e085f4a26f0ae416b51358f761d02899c3b50b4144c63f38682a25f18642f9512d8a46449a895c7bb0f0144a63d28548a24f050c2834f37875e3cda892c5750061448e1458358a2431f94340511f8fce12643218680a23b0a9431d44278c06109a88dc5750ae600c20acc51502b144663dd87f4a22f121c28251159fc20d9a889c1b303620332888c1e1221f046c16c510d854609227eccfd90d01442e15d8326a213073c117510780e201ac213510580e201bc88051038fce1f120acc06d00d60ce40d38158a20315ac2fa4323856e0d2419150ff8f0a1c7287ec5210a1543ee1bd83f707b943e602580969e53016426187e91e52049a87bc15301010d361388361069943d613883610df21d641a650f381aa108c0208084a1e3035421180410ff143be2948172a1db00ec1f583d121d740dc0334e619cc639a41f78e609cc70fac1f68e62a1d3064c07d8148a1cf184422250e5817202dc316508d810242340d650e3830a0b8c09050e181ea062c0ae8148a1bf07cc15e82d4a1bb0dec8424fc184ea071c7e050db8292040c28250d9819611ea86bc55f0d6943560c781bca1a703cc868c1990255433e0ce8540a19b039c15645c588b215022dfc5bf0b8a196a865c0f3025543262bd865aa18f01cc0b850c581e63ffa157c285055d430e1c383850cb53dee7bd816504ba42fa860c56108ed42fe2b181b8a17b0a1485950bb9db60efa85cc56305620acc065809308f942de1fd83e2a0cf097483350b585720b4a859c0e7056142c623183e4a15f0fe41ef50ad829e06aa855c05f03320332854c5590379429e03390a59ff2020a851c2870559428606381b4a13f031c784509d8a561ad284dc319030204d284cc2c10659425e14282b0a12b0a140ce90449e37067478d5093823e03dc169509186e20f3a847c1ad010642363738724a1173b6c1e1430188ce41ba17ec30105fa196a78dc2931e35422623183e2a10f1c04374508588c60f727d9c6df0e021c247d98066a103036c0a9803d2101420e29584b2a10308f47e0507f88ae0f7283ec2cb0cb5004e0918f27002541ee22b84788ffb03743fe443f84be1ad20b4c0e102d210fc04b50799f721fd283bc02f078141d60e881f2a0e7130c0934f938ef63e4a838c495021541be149862ea00b048c8028136a0db0aec196506b8ac606f2834c45707c9419e2208098a0cb066439750578ece1ab282ac6010f55412e2cb83c2a08f06640975029862a0d4a80ec0e1087a026280ac37b0785404639f82229f8302047f382229f67042c26881229f571ab43b383669db70e041bf865a900b1fec3d485489003039423c47ff8d3617a23fec47f20ae11ea186c16520a90c16182865306191fe60358fb2844301bc11047f780e240523f9c07120511fc602e8fc08fd3112c7d547e182f2412a3efc063208d1f5e035901c80cf015c03345858cbe161209ac06d026902160358084844701bc111413780da04da09cc06d02710f4602e83d0810301ac040441180e210421e7c05d079d0f5602e83d487a701741e941fd80b607f2093c059024d048e02c8122824b0164092412180b20482207c071081d020e03580828937198424d449f8cc2127a24ec661093912663308498844b01bc112441380e2104a341c65d0d051a1e32e8686892f198424b47cd866e3b6a2c3c65f0b0d160632f85808b07197c2c147c78fd21f7a3dfc7e90f7d1e463f487908e971fa43a547338fd21cca3d9c7e90f651eae3fc87f68f071fe43c147438ff21d0a365c7e10d951e5e3f087968e031f84380477b8fe240423b4c7f10ef51d9e3b487668eab1da43aa47478ed21d1a390c7690e411ea63d587a88f1b1eac3c647878f561e1a38fc7ab0e3d1f063eb87c68f0b1f5c3c247798fae1de23dac7d70f691936402864c8f7720143e0479b900a1eea3adc75b0f351db63ad876c8f3f1f343cf47998f9a1e62394c7cd0e511b263f986c88ed71fcc3b546ad90021ab23fdc7ff0d591fde3fb86ac8feb1fd435647db8ffa1ab2367c7fb0d5919363ed864c80271b3c00946cb8d96004a364c6c90025418e18c818104ee0d327ccc0ef00b23e62818c45720613f760308fdc9edb19e47b64f4380ee3d0a7a0c0771e813c460728f10813701cc04d409980e60262103c061040d107603c841c841f0184107420b80c2082a104c06104110836030820c846b01dc11a422d80ee08b2117c077045d08c603b82309deb01dc77a423380ee08ca1efc06307bd04c602f8130812f01cc04b409580e6)) (q (ReplayFast.packedGroup 6 0x33e441d84d909a2213c8b1883685cb0f9c06280b305ca0fb41bb8cff1a02336e2a9847e86ef4a1c41f83e705ca0fac1f683770aa633d48a680612096336a1bbc06119fa339467b855b16f210ac28284a306ed2de606280b308f50dde825821319b90b965bc83e705ca347c92984f916ed0b9602f8b6d2516154c5bb41cb82f21be436881fd05ba0c4a0e4c1cb03921932170c5a704fa3ec47d683d500220de41bb8fbb05ca0b84340864d0fc54a2e25f883aa5131dd47d68f271f62002409152878a8649d2942c56b0bf6160a941c5710b394a06295927f803e005477d811ea4fb17ac2f485710b4149ee06180b30bd6183c15652798efa1caa2eac5690b0117462ea864f0ba149de74f83ed1d3149d61f39230a097008c00a904aa47b373491e410b82a6042a6a8d2751aa20544634527582a6053462f52738cca1af2938c35b17ed13c625184f0a10f0dd4207410b8106421c085526f818602cc03085dd105a0ac492482a51bed49b6288854aa4d700ec033839d0ed61b728fac60923e949a630786b499b7338c1098cdaa4cf121424b52398cf60c4491c50ed86e243b2932c2a5114d37066e082171bf14966108821317b5347e92c8d1ea4a720fc41884d51075347e9298d1f10764974931c0611c42030c10a9261a16639ca68fd2531076498492e805f00c2347c0618215216634aa924d2491041498641d84bf24a6497403080631c3a030c10a925fa16639aa92ec06300be30645c484bf181d496e0fe870b024d496606280c10a81495e05981bc9d4b3a5c2d38ea4a4ab18b42ea5253a4a6495441080c501860304416835b06861504741525581860304030805f060a19ec18582c106b1494e41f84cd24a60c444105253905a0d0c7ac880d0f52152415286ab105a49461a18f59249f0d94926c767101d492e291814302d948de91b83c2a49307ec422524788721ad2922c0c301660ac2921c24d0551490629186b4a47f211441883cb107548f60308bb51bee085c6de4dcd842a084c6e6523b8c1e07b48aa82d2a473018402f82b9061548de0318061246b15c42e9523380c62f9c10a8e4ca4630314059847e869b05ec1a64f5782fe06047ab522f8caa19640ef522d85820ca2915c193025548a62918172a44f0dc41f483ce87bf3c8c1ef522588ca0f7a7f3c5bd23a136766ce82151b211bd606486f48e3309cc06a8fb084433dbc1034005863208f400281350006003c7f340058e321c5c39f86eb044200140404fe784da3f9a911c38b0cb5488605980b106fa013c018521f84ea07f290ec17f01de0534802521b82560c3a90cc0610412009c06652178fca1ec42c05069a0d2102290ac4890781484e1cb92118ad61602907c18f233948363e185eea2eb14448ba520b8d6605bc0b68047013147e62b891f8a4130afc08a82d8a40f185c2b785eea40b18440498264a4070e8c1d98030a35f182419b81e3053e092a74dc343235d3a467488bf107d63a6a900cbb51c060fac70251ff9be6381c2f68e0ea3fb1ecc3e94d239a4637dc1718e48a3f738c4653823d1ca547e62ed859aa3ef167432b82d2a3eb078c2c351f380f201d42918508a3e302fc058847ea3df009c10351ed8cb20b528f5cee50d7d44663c68496999719946684c6780e601dc307911898cb319463383191995447e27484b09fb701cc03a852d023605c2665c07300ea332c6334dbf848208e464a4dbb817e02ec03c80750a821422637cc6f047a373a66bc66b19a319747ed4c6580ee3344632814f02a2335a632ccd100e601dc616814d18c92ea60f18ba89a1f14446874d558d9e354e3f386869a1f197426e87fb0d9e1e3488f4ba980ee354c68783191b7e2ea410a8dce9a1f371c68782e31b75340e03c80750a3e340a6a9c07300ee01d46288d53047a3552681c4870a15333e359816e9997333c1718ccb1a06054c62151e98ad6160a6a5c5ad0cb5333e03980751a96333c0a98c52a3cf1f6c3698632a3cb1f043a951e38faa1f6a6a6c7db0f6a1602668c07300ee01d462a8d4d02a633428f0c26523b302f405882b0a23307b41334d4fa23217c266cc65705b1334e2fc860510fd319e039807518ce334a36bc66b0dad319e8ec8cd902a2319a669ccd31a9d477e12d82ac8daf0ba434086d70fdd3fe601a80671ff21f5a8eec6d50931476e36987daa2a7454c24b4fd98cba3f62669ccd302a6316a8ecc14d029e30ca8ebc28903aa08228eac04b0131076e0ed81dd0cb5474e32d81dd065947460e68208a39f150405a847ca39b3e8420951cb8aaa15028e4c0e708f942be1bd90aea38f01c4225877aa38b06548e1c3250291470633686bea37f038c0c780cca37b038c0c880cca37711941f151b988ae11ea116c281049a073c11651b7805a4644770811ea36b18048bf51b38ad63bca8d8cef10d0546be19b8366a35b014484551ab866e0a8c77f51a98c6a469e36987ea8f171e2c3e250eba1d60f3a8d2c2151855468e10a8ce29fcf08f47f351a18b4e312a8cfc23d21e13f9e0408fe71fed41c60219070a33b01dc14580cca3370a3c1035199892a138a37fc3ef092a1bfc033519781d603bc61246ff8dfe042a8cac44122b11bc602c86f0a327014401851918aee463e33e865a838b09b40e28239044546360c980fb0261457e22e915e9f4705e47d18124a31717c48c4c33d043a) (ReplayFast.packedGroup 6 0x22fe00f80150d361b142758b7b180e232408f8397072614a44689061117d33361f3805f199a2e2a670c3f1054e0f9c0308bb5178233362ad855f0d3633e21f8c2a707ce018c0308ccd07e238146708e1f0d3648c427d855f19f3339435a43f1854e0fc493a8b538abe156c35a44fb803e0054255811f0a5213ea1f8ccf907e200ec66682a7008a0f9c06280c30166018c02f8055004234d45a98b3d030e11ec7498da3083e1844220844b01ae08bc6518e2f04ea1fe411e82ad1c9933e66668cf9018602cc0318215042639b48ef8dec99f30a9c1f38cf58d36339606280b319c933ce122808499d715c42cd43f18952333403182a71d12133476283f10d361de63bc884f0fd61a1a666c4a907d60114671806100be34cc6668d1905a2084c6894ce3898620ea65bc6d30ece18d4354836497bb30ac10a8c2e96eb087c76e4b6f8c3616a236ac6d50d0d12a61f384a9054e0314059847f0396435a59ec561246112a61f38023002a0a9c2548439077d21ce4398be707de3a22439c3ed07d22f92153c2a707ce008c00f801510e6149c2948525077e2dbc08f8b3c96e719a43404b6f803e005408f806316de2dd41f78cf296df0fb41f48b7290e70a9c1f380c5016611e421c887324a62cf60318b7719f20fac67a4873854e1acc1f380c5016611e43589280902712ec41d42a7a48a01141f3805f054e204c59e83eb07da2dbc43982151a5121ce1f38045248a0a9c4098b3d07d60fb45b78873042a39d2439c045167a0f9c92282a710260fac1f68b6f10e60854676487389860f9c06280b308f621cc5d5c2151cc52dbe06280b300c2017c6718d1d1c2e388c2618b6e967b011492282a710260f9c06280b300c6018402f8b3d1c36338468d83ef097a38545b78e1e967b4914153806300be2cf410a8d26967b011492282a710260f9c06280b300c62cf46758e611cd212f47368b6f90e611ea5b6c23d1c812cf610a82a690270a9c922806110263824453c2151c9d204e031806107da48cc70242a780c6017c5d59275248a01141f380c50166018c02f8b6d17b630345c3844f030e130c5ee847b16de204c59e8061177a017c5c38063181a015435a85630d2e229c5cf88d9054e0d841708ee697bb306c5b6c04516da49145ee8bdf180a12ec9324c0580c630425eec06300be2f745ec8b85097a49925eec0b307ce031423d84bb07d221cc9328bd696df18445e7487383960b4421e826910e61ad434b88d9114e3b7c8d38fd496db4914022806300be2dbc5ba8b6d098649925d6c3e724a52da625e883a919f3b141f78ed685cb0fac1f68ecc8393130c467404587ce0b9493a81c9008a2da41f583ed175a2f741f383eb07da2eb46028c15818a030c0598d0108f52eb65d685511d952f760228b6924ea072460283ed07d60f9c06280c30166018402f805500421ad40e58ecb1a8a385c731855916a603641378db308f63b1c0bc841f0c221104224822f196e33ec71e4b69808a07240318b6905ca018470d8e9504262f720e5c0c50166072a5b4c04507de49d417281c916d2154460283e7018a030c059806308f6305467e8e611a033c4c1564cfd80c6018410a8e1499f700d467d4c1581660f9c062847b24ea0b940e4804516d215446028bbf88761ad2451c2a311452da660283e7018a02cc0318ed507de3b0c5df8b68980b030c0318c05182a155c92f4c1581860fb42ab9260980b018460283ed042a155c7104c0580c6018410a85571c392f761688de897671b647ea4bad804600542578527077d01160e4806300be01145d5cbe716fe4a2c5f5404587ce0314059804508f52e9660883e9180d2e861f48bd8808b49d417281c917422f74168841f0ab2155c2a883e7018602cc031805f00aa00845d58c0d170e2e7c5d78c0302f2011435a8b530c22110460982ad045e2d9c2248bdb1766034c5d287f897570b442ab855117563c140318bad00c22eec06180b30c220ab45dcc21117b12eae06180b300c20fa45dc8bab0d6a1844156821117ad2ece030826f04da2eca5eec2e5087649d40e48f0517412e9611e824517492f3e45382a310e52e861f380c5018602cc0318c1917da303c92e83e9180a0b445df8ba10d5e42cc453847b17ba10f4151826910e52efe0118015087212bc1df4ba180c6303c60c83e9180a0f9c06280b316d31ad40e5c43b08f5072693a82e507ce07242a985610ab6157c5f68ba1183e1a6c0e58bdd24f61ad20e5c05f171205e406d80c5016611ec0e58c050d6a107c0308bbf04de018c60780c300aa00845a98611088230541178b6908922f3c0208cfb847a1fe20e5c4ad24fe12b40e54cdd828648b2260c69b07ce13da0e4d27505ca0f9c0e484c10a4a12942a9855f0a0a1ad45a9c0c5016610bc23d44c187ce0314059855b0abe20dc35a839708f6183442041c9a4ea0b942a981c88397008c00a83c30c1a0efa0e4c3e7004600540e4855f098212b41e181cb077d13062b08db48397183493f41c980c601840e48e971c3a0b441098dea8393035c26683e700c2017c02a855b0abe337427584ad107620444278d4716a63a3470c83cb079219a426086810fc607240e5827b04de33de75690bd1cc9337606280b319ba3b3c746869b0d6a339623d860d0bd533760118015078641841df43778d02460c3f142e580c60b9467d92750aa6))) (q (q (ReplayFast.packedGroup 6 0x35143eb8c4d020e072c686815321de20520e5c3e709f60fb402f83eb1a8a072c2b144fb80be0f9c5c383e91706072c5d68f0510262e22262c52f02e50fc61f892748983054c27d43f1855a042c02283e709820fac01b855b0aa6157c2b0854300be031405986b50ff2072c6848d471892035c0be902d07e113061568ccd0d9112a62cb837785720b62156c2ad07ce2cf41f380c501660ddc23f43c98a5612da1bbc0450982042c1f58377055a03ac1f380c300c2150c2af85530ab6131406b883f1c32085425483c8907f338c08544c580c2363492282151b311306156810b07ce130441f84f889830ab4364810b0982213c34d883b0aa6130c60f44c186ee0ab4266810b008a041c1f3806300c219fc41d923f09ee130c2628525096e1a0432886550fc6175c772913a86ef0ab4364837709820f9c34d85eb07ce0ed45bc44c1855a1b242608377855a0f9c1bb854309f20ddc2a1810b107f338c68f4377855a1b2408583e70046005441f83770d2613ac91b923e86ef213c15684cd02160f9c031806110760ddc91f4b638c0218ca1bbc4c3098a174430a8376968300f41f848d997822f7c1088bb0917f154c2a043c982f203ac1e487090e4e06b40a990b3192d12a62a1817901ae030c05980150fae0f243848727035a084c0a58095056210fc6e843c98722438c67b42ada4ea0ab40858ce3079215442ab83eb07da0f9c03084a9021649d41568ce307920f9c0e58f048953385c60a8baa8793042c1f69262855b0ab4945810a855b042c15683c910750ab602288bf173e01845de810b11b220440bc8061177a03ac1f380c3016601543f0870716823e7c06980db16ce2f6c3eb8c0306e2010c2548bcd049e0ab25a0c061177a09bc9228bda91b3030c06082dd05c649c245fc10b07ce0314059847f0ab2338c60c48a38c1a3bea43cc6510cb20c3a437c2dd06b51b261f380c5016611fc02f86c916fe042c945883b17d6130c2a98bec8faf0314059905a8d93019408583eb018601843648e03042a42cc72546c987ce03140598023002a072c3649245247a165c1e084390d6a3cb423f46c987ce031405986c91d3a1cee215847a8d93042c02280611c1a085472982131bb6017c69c80eb00c649dc01b83e700aa01c422483750d921c1c59e8da70fc205e445f81f91f611b260308e0d018602cc02a84a9248638c21c8c1870986048a085c10b0d920e42376c2151c3d1b261f381cb0d9113ee122808082170e44085804509f6018c08383e7018a030c0598021167a398493a855d09721bb446c847b0c1a18441178bcf0e7621e4437839709a23b0239dc063114613445b68cb88ddb0f9c364c0c50166158c23f44fb81863c221c8c10b008a018c03084fb1b1e1b246cd83910e7609641098d848723018c01b8c6901a20e4437686e9010208dc39dc0c301660aa2376c06300be342c07580611b1e1c2487190bd1b550e460318c6900be342c07580611b1e00dc06180c10166007c0a58d5102920c541098d85055208dc1268d9300c2018c6c781c704ea034403583e700aa008c00a8ff70e761cfc36586ed04261f5c6c2841f072236e48288db08d93042c27d806300c208546c744fb89f605e402f806302fa3524022810707ce49d478285510d9223640b9881489f70f9c06280b309f611fa45fc70901d61f840fb86ca8ef3084c6e944fb821601143bc8727117e13ec06b803700c60f9c030805f1682346c0758fb30ff2386a5a0c4fb020e0f9c06280b3042a1fe440a847b018602cc0319187087a0ab473047f98ab61fe245fc045020e43bc36488148ef3150c08580d7035a1b260318045021613ec28e815319460f9c36481cb19660fbc65c8cf519791b2602f806318963c1435a8cbb0abe2da465c44fb8296018c1f380b300be005404b8527087a110427d8d431e0a1fe47618b691d8113ee0598015012e1104218843d0a4e025408383e71e0a1fe428284b90cb220dc16c839703da2102085c10b10750fce0a983f2895301bc0e386c887e7034c04143f182a6423a085cc05008a018c02f8b8524ea0fc45ce80eb020e0f9c06280b308f6107c29383f3181a134441b84b9087a2d8c01e80d302150fce0318be7099a1a6c3bc83f287e3018c02f8b850ab2158460784bd18190b8632a84b6808b0f9c06280b3008a11fa153c0c5018618ba022c3f1054e0114170856117461a6c2af855b07ce33e2170c04507e20a9c2b08b98808b33841f884a9054e01141f3806302fa0b845f38be5089e0dc42ad84fb117e1fe45b048bf8dde03140598055003e01ac06980410df609ec13a847b17c62f1420f80830296053c8e28b8c89f7018c5f3805f16fe130c22780c501861ddc1ea85a50b4e18bc5f842e199c20fc425482a7008a0f9c2ad82e100c62ffc3fc8b630082034c0be855f09f51fe62af88d90d6913ee35a80c5018602cc0318055004211ec20f8611085e08bc6058bc9089609d43fc823d055a2f62170c3e7054e0fc42ad804509f623640be805f117e2e2c5b580d305c1236606280b3088211ea45fc2a7117e13ac2ad84fb07ce339245fc2a707e201141f3805f117e130c27b869b171522fe1f382a709520fc445f84f689f7435c15342e180d60a9c25483f1008a130c45f844f19c213341f3805516822dec27d855f0d6a17dc46c82e111a31a1c464d1a70c65) (ReplayFast.packedGroup 6 0x38244538beaa4af14b47f283b507520eec15d811b218e0b640f48f3125724af409d9256a58b15bc30b85f09fcb14b42438fe4a5871abc2cd52c1831e05b27c1c2811f050cae194832b00ee4ada95fc07500ee0caa270c4d709c2255295ed2b7006204fc94352bb92ae13644bc52b9a18e05cc0b691d5027e02cc01852b7858e0b2401850c780ea431a95ac1bd02dd4ace0b6817101ba06f2958ca3f158e4abe1518364a55b0a041174f43864e3d0c32d48058a262012955c37d083949ce30c9272a5230b1c2ba865aa38317e49484fa980b23ea28c5c56f0c46462c8e052958bf24a52954c6af0d391a8e2ec86a2a54f1944251869ca49f493c35f52a5a3523f52951c61b0c654a862e985cf08ca0f7294fc0c7033a3d1a784c60d1e114a7633d82c124370c9c1948779027604fc90d529b8c3217bc32086bea5331ebc19e91eaa52f1eac3af836ca52b181452452938a2a144c4f052918c0618145164a438c0a1804521528f808e0252946c3431fa14a2e33e85790cb54a0632a865125014a1e1968329051608ba940c2030bad49fe1c784b69de33bc4340527b809e0f0293bc51313e9355632e8d54a4eb08a413347658e3e1d92938c2c1069e0c9a4f1d27113c6144c4fc52718a3614545805265a4ca144c28a89dca4db49b4557851b138d49b628985151381499657d851b13e5498e28f848724c3014402684b6a4bb0d0c77f4e9d9d3a08ba3d3c7a70d0d46c62fd91b124213e1e9038f8724b9446630487aa9a530e5c69487b7a2321eda74ec5751d39454e1cc9152a4bf01441e1525d8c4619b435e52538732451a91fc1e31de548f661b84c318791e363c687b6a46f14cc35e52338a2e1f6a4d6c51113591e6e3cd87e2a46315a43338ef29d830ca4340833d1d821f8a892c5a30b3a0ee4892522da49e3d02915c5331df1488e160921f8cfa0c2a90bc7671fe139a62998e68a2a719848a95213851a0c9a8c4d1890d7d32f62918cbca3bf0e249114b2389a613745914aeb8bf62baa8e7d1cf0c12181c51651cf9486182c5824aeb8bfe17f451549e5890612624edc045111527664ed8aeb13b2144c4f24aeb8a2a146c57549db8a2e144428c89daa397012404b51bf955a146c4e15183834e3eaa8c0c34306cd45f614b8264a2f7038404b513b9de21a1a3c6c78d093d44e624781470a0d449e22a841ca23f181c085511585824642883c38308ba1072592c4d3164944062b585fb21ef3c842c150eb8a5610ac8b250e389b2256286bc45508fd423e33c85d6a11b069c4c15081a2ee1522833c0c906b541860d388fca0b71f143d99210a0a30a0411a4fc785163f1a825c5f922713fee099816e9fef11c40664fb39ff61a027d1c5fb22013d0633883430d7d3ca624e8f158f1a1eda784c3ad23f13bd6072847e8f171e2c24c4ed78bb215c47634d4d8ad218046a64ceb8bb233aa76acf851d9f1f443194ecd8cda186c35e4ecba36a18d410885aa9d8f19e42e64ec58c362b42761c61b163d3b067728fd09d5b031c0de44818a9e120434346d98db21a0274ec1cf0b413a3629984cf0682069c734cfd122ee49b2732c5d70b9e17741ee4e638bba173a720c3ad0b4138f630c8ee69c3b44bc30c8e198f82202c35f4e15a22a1a126f6c3b903de16826ccc671068636626f5c61b238137a60c580cc9ba301647d14dc1928a0f2c4a54dbf8c021ab21e2c3c50b0536e614082b09b6b440c8974d8f8cbe363a6d8c1d5051208d26d5c4db099e25526cdc66d1b3307ec27d4d9389ae25b20ddc18b0375363e2fd856b227136363008b36800b09c40024d8581a64232086c0430219130606d84c09683034c5a04b6f8cda2dba637cdbf18dd1c6603587189aa3035c0d64d4588b2473a679c1871e51233e1369080807f00fc67942e585ca233a6a1c183027134a62fd92129a4f039c8dc4d1d850a46fa68dc1912395346601e90f69a27180c88347f7889a1fda3f9c4490fe51fc613c87f08fd301743f44d0d8a4a447a666c5231999312628f8c48978b075c5e243f3807a0fca685c18d0255342607d922a9a0317e49034cfd86863d6267dc51122f933e607090668fc301643f04cf78d8a3c520b4c04702d133d61448ef499cb10dc12b8ce19966338404c4ce3883a00bc1c491270465338600d801d045e032c20e4ccd8286142265ec1430a0e19641964cb3816e02e4117802f083931a6233828d0199313623190fa989721f430788e49893050c41f4c1f839a081a60ac2c1060d303e27586a09817121c8b94c058e8609225ffc7d10c692f3e0f1860922fd2f26141820c821b12540864007800e000400690ea978b0bb41054bc1839a082a5d8c63b234e1a1a5d6c2bb065118c623086309757071c90f4b9da3020cc419a89c297173a7475385ed1c612e162fc86030c022c125c1c52509652c2630091b50b0615ac5844ae78c3618645734b798cfa15c42e64b6d865a09347984b69a3fa18d259ec1cf03e520fe2438506902715e401847f986f641fa3ebc5b524491de60ea8f408d93165c02881f30bd6095434a8b530d6a10e423b46499b8208543bc462983320d6a313c627019618a227dc61b0d7e20243a587bf05ce19242d543f18ad246d430d917a855b0a0c10441cb8c0e1602085c6670ad2485c3414045818a02cc1f3847f07e20ab4085804507ce017c27d83ed07d6)) (q (ReplayFast.packedGroup 6 0xcb410e8d0f17624b343328b370d02145c3f28ab50e8628b4767c1e30f992ec69668bb1157d343e0a18f3105a60ca4196828b0cfe343c1a883128f170aec3c54ad987322b62760c529264139ce3d88ece9c430cdc338834325a1338e95c8329250e0cb417781dd258d30667398e21042a3062670c61926492c4630c8af983c64c923c5cec115d64ac4588878b14922cb458584850a2e33823c5c143065a338c8b48b11065a0874194833d1e620b4c17991d3090618643c58e190a2e19bc57c4ce38f2614a4064853f19c63332588cb21162219bc0a18329065a0cf498d52b18f2614a4309914e9d833b0495844c98cde132435e52d18c320a8c92752b182863cc4194832d0516343c1a8929d86260b4a8eec67923b948ae2378792a3bb1b142778f6aa2a70d0c4018dea9e8f1e4c2949319229d3b063c98529229e4c6494e834f06a2343e95c879302864a1c0448021019a105c29e8ccc95b30e5c56c4ce196422b4c585833722a528ee29684b28f271e4c51d9328996717fc9684a3b8f26338451d898c9647186431a4b0d89ae25ea51dc2bb196628ec7a385110f2633845918b0d028619947604a3b9e8e33843c98cb3164628ec2ff922a96472c8c26b8b0c947732cc3c98ce102863cc419482d9067a041c6878a3b23ba135c915cb371465343e32e8d0f245547763c98ce114760cdc26b8b37157528ee5618337147532ce3c98cb319c2263a3c9c2bb0f253a6e32a84892541204e2bb8812965317ec74d4793a3ba1e4a592d28b00611e4e5949333162e1e4c5928a3f158e0cdc33286810fde1d9c0a18329067a4ac299ac14306514cce3c98665165248fc48752cd8cca050c2918329065a0cf410e92cca5cf0e9425b4a45805e07ca3c9d1dd148913263c984c8a47f15ac2fd923e8db3199436c513ba276160a6a9cfd11aa62022966c6810fca1f8c7c28ee51f463da420585310a113d1e24392cc965347745228f4716514b8619b92e6a3bb046c16c81431e6146ce02890749e8f144426e8b378cca050c1948f31067a0b6408386810fca1f8c3c48ee5093247747b44b2992ea4ccc522890b0cca078c8d94acf86b60a4c14785d0948b0aec6708cb31e8e2cbc5678b1d0cc22cdc52285ff0a220cdc3d5880702860ca419e8fd116513d1e6598f4714822b2419b82bb266a050c5d6832d067a08740f1829f23d34b841b2423b8c3208ea7a3d1e905764ae465981430a462eb47a3833d020e45d44c053358c1217ec52451e9996625da8eec531090644b2880c7690dc91e2e15d8f31065a0b6410e81070f1508fe8ee86868477182432f823b0f561fd488087d10f7618d411c9068847708ec3e887b11f0a47a411f9068a0b7416c83453338c1217ec51b533189a625e2997c31305a94cb61898f24a3d747ac3e743c586220f12995c34306c948b61a1861924594ca667089828f3f02bc3cf853aa64f0c442ee8f18a64b17ec1528b6923d14c6e10e931aa0af0b249434e9b9f6a47a21e2c11b05a9090e19b90571d3508ee2b586350476090c1e290688f171e2c8344a438bf2290a991c61912993d1e0b692b3018e063c7a3532188821ad298dc6191c333864834c56b0be132ce8348cb2a3a7474c943506982864c6c32c8f3120d23c94188931fa2d24c7605a80c908fd41a68348cb3a59a196465952cd8a46050c896850b259a4b2a659c143065a3cc46598f25259a0c448b4522b961a19bc915529f9e424842834c14320d20b0479883111e4941a698e852302860aec5d692b9250e0cb47989169005e1de414581dd1e4a032494f818f0c5a1a3434c86970a1205bc732843520d14c7629193190d694c6e0a190fd225a105c9668540a633148c0a182bb175a4ae48b4929f031e142421b816ea62f0a8c76f9303a62e0d92980c56f0cea185c971c1fb0b554b863af8743048d3fde2348ff6a39f127478a921095d72bac8e752d7a1860f92967c65f22014af61488220a4af4c044a94ce182860aec7988f2519c2228c9438021257a1a5c363520ba606255a670d2570576050c196852324161b1c35a8cb3259a4b8c97081bc9967148c2848ce319c232cc06492b4a4172eb415d832d05163cc4792831125ae0d6c2ef80b5031e482c96753178da61d8a98ac29f261f1ab477f8747067a4c3c1234bb1854a2ec2989c0c908f94c4619e930f843a442a50bc2a5142d4c363af8ff0a60b18d43e893050f9d485e90b86aca6170a8431a530985422ec2983c61925494b4630c92d0a57b0aec30692cf027e4bfc95c92bd0b3616741d38efca60b3e14772918aa3c70a8c8f152f186223d9a96bc2bb175a3cc496b8f2506224bc2981c4d112f14c0626a896ca5ff045c0f882d8a5fb107c23b52fb8a663b3297cc04b02e14bde30c8f40a5eb1de4979c2ef064d4bc68b480b5031e482a8b4c32d22d20ca2977c2a50c694bb61d9859ea5d70a7c31a52e9854a2872973c29f24a14b960e685d2a5c74b3490592e181721502810c7ab20414b7e22f841ca5af0cb4194828b25ad4b762b8859ea5b705b40b880dd01314b6630c8632a5af3a7411792d5803600bc1df52cfa59e3cc42ce52d38ae2463a95ec5750ae64af2968c2a1254913ee33884fa8dab1b5424d52cf8cae15d494352cd81764a7a965c45f0a8120c60228830a5934adc19352c78042077c11580cca57301d40139286914f) (ReplayFast.packedGroup 6 0x245a29dc53b026e1c4c3ce53e98c3239cc94253e7872a18cc8fe81ca878b0ae41e253e59dc212c29f1c33d03ea0c1a7dacdeb1f6a46d2951c3350f55237e7ea87eb0da64a8a3dac56b0f6a1f0446f85829dab3b542f75161886245829f0c6c509de1a729efc2270f253e960c5807501ca3e929eec61105554f6e7b7820aa15f16f485753a7806e03b40a680d7026e4e9c03353d9978a0f9496b802f05ee082a913c44f244d4f5e2248375079d4f561fa90dca7a703b40bb8136a14f0fbc21190a6a7a3151c0be8d508dff00dc37f5073830e41ca41fc51f107d4f3e70482e31d01347e9e18d1ea79b050c32c8328a79749349b553c99a62130c73e53c79d0e169c73e53c58a2615229e1c53310753c8679081caa34f469c34153c180c6018470284c31c154d065da85a717cd3b2e06c80d706d5238e15b833f05cd237e83481e1043a098a46ec65b094a0b6246dc78924cd07260e480c5018618b245dc57100c601849a048ab8ad21804403880910161ec43df86d31d9518e615086052549072645582a50392018403185d1008a22ec2ed88db0c02177447192a50c32237a0e4c8ab054a02cc06182b111ba072447186670d061fac369861b0c710726152806300be347c30d8e6f039234ba9dfc2a506620d921f8c66d07e1130601e84c0a70f148c9c3533d81264cf2760c5fb1d81459e2919166a0d317ec8344ded8c2237b2908c5fb242144ce3069132807f035401f4d2787fa349a68cc0d31a31344e2898d12a643148c990539f8c1e4e7a8b2c51f22c94ef60798d0aa36f00bc8db46c988061b22163c2c7064d3e7e02c8f9e9eaf05dc7ab50f582f643d285cc0e121714a2602c9288a2ef05e49bb51198cbe4462360c54922ee1b029ddc65f0f554ee60278f33023d4ede1528efea76b013c1df53b383c2161a9d8c1a70a2a152a585c5f90c062c2a95ac07500e64ad29d7c07300f211129d6c2e518354eae179865aa75315cc1d4859a800b035400253a78e261b722e3c5c70cb54e961a08918a74719f42e9535987764d629d0d123031e06540b7539f8aea079c2ce4ead816e3ab29cece0104262f8a9cdc031027e0caa711cdef1836084c7114dcd83e237329ccc15d272f2eb40c79168a72b0ae48c84ab785f2196a555c21f048d137e55b84d309be2aaa9c9c3a9091212da9c8c07500ee0cb2580cb011632144c5794b018a22145c58052b5816202ec95a537980f24de2656cddd1cb609146564e2b833a0ca26e4c13f022205c2639cc731c5632741208dd498e731cc11c8245191d31ce639823d1b9128061a1834114014e3e50d851114394e362e28508a71714442898aac855302c405e82a8a713038c0de5387822205040b853858ca24a82990c14126414e0e1408230a7030bcc194537f853e086a157cee9055d4df60e78232a6f70aec16a537986fa00c29bbc0eb02454dd61458234a6e717b411150d18616434418353718c2a0d5a957c337255d4dbe1478208a6db4b2c285536b86620d041b3536986623f3a9a4c523091e05049a49367a5be142a9a4c5232676141c20e81411e45373677e935f1b994aee33e93530cb5373608882d4949b0d045264ba7a6922e9c6e68dbc89c3138495d5365861603fc32d53638b3a195c2b9857505b24d860888030a6bf0af415f8030a6b30ea49ac535385864d7a999c06101864cca80ec04b20394d269a99348a6bf0b140184df99bf2130c68a535d9cba2fec10a8e12a6b70a44104535982364d525f6ce0b17da0854728535786820cc43608fed063d4d5690482d9057a00c29a9c21704222ed29a8c11b05b548ae915894ea69f2fbc729934d842a3832089c52d1dc200c408984b2a6970b6c16c82b90625393e0f6826894a70d045294da59d02393c1b08da4a4af36ac92b53499bee37345e9400780ba001a9a3ca830692297a9a2c74b10114d0e294914e81ef03dc07c865aa683176433c85d2a67f06442a0533d8a5e439a99dc5230a094ce61529250a66f0d046f5533380be03041ac8304a653021c0b75321891e141a98dc60322b94c661a18ee6a58f250c49f84d1128948ae4a184d3128902660248098999b44b4666848d0839486e33291b094d702245354f4792ea134c4bf4ce3a43625d2044c2c10f26050c5d680891e6211ac1a88ce305a529ae7a3867f258e29ac7a3878b24564b4648584df120d29ae7a3878b0f2611bc56f8a6b25a225b626f896ca5a32554535c4d309b229aa571c90b09a6243256fcadf09be134c5714adf95be13645874ab79552136455b52b9885e1ad2958cee51e81486e4bf84d112b93d1e3c592b124563d1c8e9d1d312ed29ae5548e2114d5474e4af84d113013ede10e8fb6a2cf050c2854c498f26121c0a19287005e14a462491670a153ede20585f49e5b02dc05a835a9d8315ac2f7478b85761e2c08d82d91e6204ec95c87930a523edc1558ec1170612e4328805124363bdc0f991d3069e00842368f2d259b388c73a82151835474e35a91d30c253ede958878a9d831e4c2af87930a521e2c35a86130236474c7db8ec102e53ede3c582bb02360b64798813b1f6d4ac63c992b10d8a4b1e15d811b265d4ac608d87930a521ad430991d30576046c16a879309d60c4a8e9c43b09711e2e15d878a9d9f19f42e74d0f83c24a725d8c21d1d9d2cde30c91a90d0d1e2e521878b0286)))) (q (q (q (ReplayFast.packedGroup 6 0x2ade16280ff156d53ae14994e9801a0d6aa73c2871f913fce1b8845107d216941e887770dc600eca708c271fe630aca6d94e5a96630ba7f9c03b06e211441f485a507a21ddc3718ff3185e03640334ff387d200eca708ff3184d538606b8066a9b72d6c073800d185641ae1098c290556096c835537384f24dca7f1cfe318551b463688baaa513113c9448c36801b00345ad528988a6112c62094db18710036063800d2511536e1c187d6801b00348d254b796a611fa3a7c3310e9d40360ed823487a703645ad4125a96a30ca032c451188100360638b5b001a4744a6d400d987e16dc62094e1187e16dc62085bd186e11445ad8125001a30f40ce819100c904965ad80b5018e081c0e68c29042e538a032d00d184d003661b84c3188216940ba82dd024a1c3c3bb83d307aa019400680111f3e09fc13c94b71865538e1588c2ea9c3308c0cc8c33033652b2a6fc525096d0f4e26183d2a9bb101c80c500d96b6031c80682dd183e536e6148217251342cc617500d987e2d6c06b8c33019230c48068c41251230dc2de93d8a51305d413f84512512130c61e8197184a465c0368f9ea5134a246e8806f001a30b41ea85a523ad536616e8206a9af039c10b8c2ea96f52dc61654d584e209fc6178c4101ce116c81254d3840e00ac09654d186e61042a67c289185a01bc1418c2f0522310402c826b0ef61c8c92dc0cb018e1aec61e85410a8615646138361035d1cb60c2805905c6002c7d88fbb0e5a003c0fe400b8012002c92d54cd86c21dec39186f90eb20b7417a834d20c6308c18a8c251f3e528407494c0a99705e40bd8c2305fe30caa64c5b7187d531e1fe8c3ea98b0fb42a98c3aa9870c54a60c14b029152fe0bd82710ef552f603782771f6122fe22d88bea3273b6c8c954bb9a123092a5cc2f5186152de0ea94b585de30c2a59c21516b552c621592aaa95f085c61454ad8d7630f26a5c259203916ce2d98d4aa9570fe43eb54a9810e05caa53c2d31ece5296026811e9bdf085c6f74a5995760d0454d4a5794ae29941a48a8894af0d0c1a08a569007200c1a1834114b128065008a0306922822a51ca6306922a1aa50c0d703554fae9f58916a93f03ac7cf547f80de51fa7fcc0d11ff152763789289293700441e74ddb9bb638341098bee99070cb40ca832696d7327c6418b6aa74b4e9448d4d9d9b3a2e8a677c34106862952673ccef16f608546734a4d868629324d9c339066226caa4cc157235d525e28c851b15dd52561a09456a9271d9c7f754918e8a0922a47c48509a612627a5c60d291d3b763428f4b1db9523e29583b5275d52362748b82a9171ac495a547f84ee3e7a442d47f1109522628e86b4a90f184477d547fa8fe0d2444454858ca6195c2e6547f868251fa0b5c07300ea05ac05d80b1037a14a48635481817a02eca4054838c1a47c41d693aea13301dc03a9098a90341b41ac547f86862212a3ec14f035951ee25683c2a0db01dc03a906ca0671fa48198d42a24b183489254798ca60b4aa3bc60d0b350b8629583b505c244caa3ac5fd0a361eaa4dcd475137214444db54758a2a146454c5473805a123487e940ba81614127a8c6c70a8219ec7a85471811618440738268a8df2ae428a89c293f33bc490849ed93da14444fc546d8a2a14444f352c9865608a4964546b890e0e942af9172865700c40a3832aa8d3099c06f8096a8cf17e47ec546587324842a31c1f50b5551863b78794a06f40dc9eb545f8862038422a847a9f133e242c0545d8a8611f2a2dc43d21f14a7e2fd929ea5c719f41874b29965245ba33ac67525c551667068d3905c63a12a2bc3311dfd1ed614b87b4a8ab0a3c7bc81d7840e075c169545383c64a129b2c307061606649b2812aa28f07847924aab86662aaa7b7d14722410bee32d85d71ede0beaa28c229065941de00d907685f70a3c17d82068137011c04d544f866e0d92a26c2bd05a5512e15594498c1e07b494154478c1e1672715c52b076a12c26e2c1971c55236646c8dc5042a084c6eb4dc59b8a085c6fe544580ae036413680aea887054c01e80d30102182c1f953e58a5a4f92a20c04922b150fe12882aaa87b119c7e2543b8c1a168aa1cc0f501f2141aa1bc52d096d50d620c838c90072a2c1a48a668d7f0a3411a45ef8bf21afc3e085ef253618fc40146bf90161f6c31e86bea867115c1f1474f9dba0cfc3a754318a5612e2a17c0e50ac950b633085190f55469e8d3863aa3df47bc0664c83842a320aa15c03900cd50a6106820905ee3dbaa13c0290781509601a8080a84703bc091542181de04daa0fc3ed19fd50762d8865aa837039c23d5419897e138aa0bc3f50ff150561ba844907a1504e01a8066a82302d4064847aa81f03fc098540d897e2552955c4552555501600c9404863b0adc18e540b832e0522a04c19b025d501e037806d18a9501601683c09fd305e47f48120a80738141718e7ca803183c2cd53ff8ae217642ce41d583aa0a241034deba56606340b6445d88ba0e0c1f24cb78c3637ac152880b196e203a9fec53327f725140d388f6a03f0a1c80f8f068fff10143ff53f9a7de142c283859f27ef0df496f53f588a615229f9c2910419354e26b8d52847f1214269823ea7e3046c7b353ef8caa141c285838b25bd460619c9180a7db046c8a653eb921e1374485479d95c6) (ReplayFast.packedGroup 6 0x309400f832f0b9500e609a81c3185616cc61b80fd184600e409382ad1882169c396872b1865049e0658135038630ac0928c3d0b6630dc07e8c2301d2027c1e98c2f0b7e0a1c1408127188230b438685a70da10ab609a81c3185603f4611803901d20a4c1468c33185a0614171903c826b070c6158125187a16cc61b82c507a604d461780cb0b7e0a1c1408c41185a169c5d5927905590b162d98c3701fa308c25f8c3b038630ac0928c3d003e00941628179184e15545ad86cb042a30bc37a91bc8d97032c68d42c5838630ac3658c33058a1cae14294e4858b0b1416e86cb29d230ca365c0fd1846070c61582e3058b0b140e18c2b024a30f407f8c25003e52cc2e5d049185d0b161628c2f065f070c10742c5838630ac2d98c3701fa308c02c8039050e0a046208c2d0b4e01bc7c08baa8387049461e81c3051230b41488c4100de00e41418c2f07a603f46118059051e30cc0c286fb0efe0ab607f8c250b6630dc28087f31871070e07f8c25020600b400c801f004a00ac1038209257616c461f4135803e009400680cf2085049601582ad1856049414794d9055a30ac092828f01fa308c0c385b3186e130c07f8c25007203a409a8fbb00de30b41928db0826b00ac09a4125855a30ac0158c33024a070c1e98c2f050604d609a85a50411070e61985b3186e03a407e8c23024a41cc38482ad1856061c261805900723eeca5e8c2d0512070a092c2ad1856049461783d305ba03f461181870056533c10342ad81fa308c15682e3065e30ca156d4b3185e16cc61b82ad1882169c16280fd1846061c261803901d204d40058fba865f52cc61785b3186e0ab462085a7058a003443742c58b6630dc07e8c2301d20a041428c2d18660b8c1979072855b52cc6178287055a070e07f8c25005601bc0e18c2c855b52cc61782870d9603f461181870b6630dc261803901d23eec16e82e329d630ca0e1c147046903fe0e180ff185d070e0e18c41003e009400682872056070c22d8c4081ff03fc107d4b31855070e07f8c2b29ca070c2d98c3701fe30ac07e8c2302fe03a41408285185a30cc18c82e30fe2172c39541c38b6630dc07f8c2b0b4e03f461180e9003e009400681c3041e033c09a80cd05c6116422a8c33187a30e48149032841f03f461180ff1856083c1718c33038653a2107c5b3186e114407e8c2302fe00e403680e91f3d070e2d98c3708a203fc61585a701fa308c0bf806d007203a416e8f9f026b16cc61b80fd184603a400f8025001a033c066845908aa30f46798c3881ff00ac09a80ff07a60ab461740ff826604d4107802b03860a241478283185a30cc61780ff1a85070e09a81c2841f16cc61b80fd005611446208291041e0b142478104826b00ac09a828f296a081a09ac13507a630bc385c283216504d66198c3f0b6e1c2c2d98c371882114407e8c2302fe01b402c803901d2007c012800d0ef63eec39184c3187a2f7409a9045185d04d66198c3f0b6e310438585b3186e11446a18c2d026a0c546d841358b6630dc07e8c2300da05fc07480391f7612fc61d84c3187a0164379871321ea04d4613814b209d350e2d98c3701fa308c036817f01d200e47dd84bf1876130c61e80590de61c4c84d8319029643d48278c2697bb05fc141925b185d1c2e2d98c371882114407e8c2302fe01b402c803901d20b740928c2f07a607543798c2d0e260c6409c45bf81fa308c00f8025001a42540738c33204a0b8c61545b388ae00b4a6383dc865f1c2c5d54125850600aca6c40ff85ba082a07ec12501fa31041488c2b050e539207ec5b3024a03ec612806d01fe03f401c85bf185e0a0c5ee832f16b630fc6a185af186d350e615805b08a21bcc06b94db184d0cbe09285bf185e0a0c61580fb184a0a146198281185a0c6407e832f1a8630dc2d389389a870494065802d07c92f7607d8c25024a16fc617828518660a0461683190b6603a42e5c713027116fea598c2b005603f407f8c3f18620bd410585bb283916ce09280cb01f6309400f802502ee06046138c331a3a0a3c112cbdd16b50496012801f001a04940668225186630c41788f2c824b02e40928c2b2966538a112c0fb184a03f4074802b067a08942df87170b66119c61e8d430632172a2d9c22501fe03f47e485b3187d3f26317822496db107429085068b7f00b407e80ff044a03ec612818100da00e40928c2b00b61b2c0578025003e00342df8c3d208a53922dfc44f186e16fca6392248d97007c012800d019e3f22112c01f004a00346208225019e033422c94ac8b97171c6164225988203ec6128181067a0494615805b00da03f401c80e90056171c61681c706321b2c11285ed18722db42e580ae96db00b400f8025001a111c228841d186e3fdc83f46cb81d21cf42e5c7170271171e1948234824b52e409245c38b86172c32d41c380560822092c02b040d00e601c826b0056081c01c81c3188209fc09241c3807209ac01594c9041102ae2e085c6807309ac615827d188218b4615827b186609ac006835904fa31042308c3908ca30dc1ba8467187a007c13a8c2d04de30bc13d8c330156029c074802d0032009418a92b7064a30946a1871516da30a40e186cb00722d6aa78c3fd20fd4a061619281251553be228844d186e30e403c87dea97730cc0c28c23030252eaa76c00d0255)) (q (ReplayFast.packedGroup 6 0x30fe07686fe987b112c2074c3b809a01240b84c39843e1ce261bc399239d30d62f891e506352c9615c9395164930ce88d81ed0e5930c60f69354985f011c8bd40dd81ba30b602380969857430c1f0475783da1acc3ab915505b130a683e869e984f123c2468efc94c3294c5304b979de2161a5cac02f04652e4e5c98b95172e084c6c44b95842e08445ca4b939b062e4c10a8d80984b00ac00c81f296d3181430d8b69179d308e0f8913e97bb38946f88213184108e608b82389757045c89f4b5ba6be0b6258cccd90b3d27e61cc81ca93db0edc1e4486f8ae2176c97647f383d6045c16c43199d0a38c418c8d708fe34c0c31a423983d644fa019c033193e31d411c8c928fd31fa44c48977099e26023f4c7e9266225ba3f4c4dd1b251f7e328865906111dce06382088ee3342418447598c2211ea156c061055912de2438665229a12dc266838f13f11d5e1d483bb095e4d5239cc5f925890d36160834c8e5b183c2d0472b846e1e4a386c4cd27d91b4689887608d9703bc80245cb871e102c99e45bf8816186476045bb8ca6194408d94370aab0b64278c38f2765125e3638efa87a714b42598401286d0f4624283990a2e125a1a6d12d22ce3714965432f875613e2144c01902224b6a13ac11d24c644fa137c1e524e908960f5811d05b1083e4f685190a2a2c62090c0311dc20e94a1b40ff81c20252032c6570c9e0c1a01cd3a506860d244954033806638b41208dd68067091411e8dca801b10c48ac801d224d000e0018b5b001a30ac1378275042630bc61682011851003600180330162003410794d51865000e0328039000630dc01980b9016e0034a778c41187e16d47834065807208940198b5b00ca0482001c0ff184600cc228844f01ca31040018c3c80cb073401980b7041230fc7f385b700ca30da01cc039051230ac107d4b500662d6c7bc8120807300cc107803916b6085c10a832f18520734615432f806602dc5ad8215040e30aa01cc03918650486a6b8c28807300cc107832f00da309400482dd01fe308c0c2803316b600e400680e5184e0d840908feb0e1a052c3ac834c865f0b7407f8c23030a00cc0678b5b00ae1dec7d887230e1203fc61181850066033c5ad80570072003407280e7184e30bc7cc836121ea3094a6194a0855b07348c9428980662d6c10a820f81ce30ba100c24d0555049e22a86ca8067049c10782ad052231040938b5b0066085c6148c3f18620ff42038403186e30ec61a8ff3065d00ce61f8033206230da019cb5b0402049c0198bc1295d00ce5ad8201055a0a446208289185a0a3c61981270066309c10b8c2918620cbc34d856109f10806156829118820a24616806f051e30cc13580cb017a018409385bb04020f4c61c86cb186a0dc41e843d3988230b4037837507a3169422883d316b6015c01c800d042e30a461882c5186a0fac1e88fad02563ec40c28c22858b0b2c8c942ad80c2049c1e98b5b00ae00347d38c3900e20b1461b844906ea085c61f82ad185230c462091d11f3a307c17a82ed05ee09cc2d285b11866308c32d81851f623eb41e887e907ce0fb41f58c3d187630d4a62869b09e10b16030800d08ae03340148c3f0b7a0ff41f04127985e003461f82c508ae155461583fd08fe049c69393dd05562d6c1098c29229e07b42f54555850616f490c42c59fc630fc81c8c3716b616fc61c86cb186a0fac61b8c3f207216fc61c86cb186a0dc41568c4108a215545ad805707a23eb485e85cb056230cc613828101ae0b12365c4030e75172e5ad800d20d516fe61b82ad1882114481c855516b60dd42df80d7184e172c1e887710e720ac41558281046e30b40e393728b972d6c1f383ed08fe158461d45bf80e20ab4620827d186e11445ad8057217a0ac41558281046e52ec61686f90bda071c80845b3a48a1dca2aac70b1856169461f90411882169c61b94c722be349c78184570556049c87343df8502490a1a6c34d029103fe01c94ec806730c40198c2f050609dc03794cb01ae0b74030800d05ea308c07f8dd128fe465c03a90490fbe48f207fc0e70506003422394ef204a03fc620403384ee01bca6580d705ba018402b8039001a085c6188c3f185253340e6844707be00cc0338555186a01442d94033888e018401c8033007630d42d9d379215e30e42248c3687bf0d8436d83df0eae0d3618a834c8aab0f9c1f59289186e30f42de908887bf00e400686db0dc21d5c394906329425304612432f88a209cc1e9832f185a01bc1078c3b07da3e745e08c3305ea308c25f818529390cbe8eb820e858b30b40bd94bc855b0ab45ad9035185e30fc22d91a5016e402a156d035185e30fc22d800d041e0a442db92188387039422d94dc826b0deca55412788f6149c23f412582fa471a07ec0e729cd000e5ad800301fa4914617400381fe00340018287208903fe01c8027002e00a403c8c39187e112461b85b507fa0f7a07ec0612349000e6138b5b185e03f405180ad088e085461580ff18660d8409282dd024e150c2a98fe9035e18bc00187270b9216dc36f8c37283e5382093c447001a1502092cb5b01fa307ca5740ff96b608546158447001a03f42a08b5b001a154c2368c3b060217242db8c37283e503207ec291234900e62d98c3701fe309401c844f089230f42808c388073049461e803901fe) (ReplayFast.packedGroup 6 0x1a14171836b0fdd001e69b84dd105a06a40d188210d0a1f943f187891dca1d24003810726f6209c198831c800f2084288883107ce20b406180c100c61264325835b19fa3d0429a83431e6a2f8c13e80071cf934de26e85110a86124402280c30182017c5b984850fca1e2424c8107104213d49bd8d3706a634ea937d3c11a2d48e6031805f16fe130c5f349db905a030c06082dd06860d6c4ed51eda79e34da73bc2bb26690dae3b3821506d539be08d91ed286d374625684f69a77276c031806128060b8c25f8e0893b7017c4ed8d31097e3a02022d2390089276e031806100be34ea022cdd113b649bc0224dd1905a030c060835b01660ac41a18dd09a5f34bc73784bf1ced37461528e48808b011467b8d1f9a3e0722022c0c301820d6c0224d3ba80634ea445c1a71ba10116022888b00c2017ca2c545b8bf218ca60cc06118315116030805f06260ae4971542f842e2ef269eceb31a794be602792f89a9b197c6a64fd98a2a3f6295ec6570ca619642e992bd2909509e02890dea84b0eb4a3b516d8bbe0ebc276869d0d5e1ac48b654238d3a193c2cf541f8a5a12e2319c6170c653cde327865109da3cdaa09c575039a16726f4c0751bd12aae32c82d88e8f1d1c555540f87860efc30692829b0b054c6c24c6180d601c46304fa980da3ea22f7c6190bdd43c60bc90f0873b1c1c3b5839ca81701bc03580711919501e27492b98a4a12e272bce5b097e395a75cc3711f5d39ae25f84bd1cd53ace75984c3097a3ac2759ceb3097e3ae27d7c05d08a23eba216c42d257134d625d8d34a7d7196c247c48f091a00c21c4c38927294d263348cd0a51719549455039a166032c9a44ed1817240e2764ccf51efe0c1a71fc5db16f131a603b8c689a4312f483e405b9da238fc2f68ec880b3016402d8d20a7a7146c28b89d08bc3178474f53ab8a3625829d3c91f1252134c49053a5890e123c08f538586aa4adc8b4536ba6a64eaa9aac06f04da3ec29a4c0e708fd4cc6270895e991701bc0358c8a9f43421c7d093d68f1b145c1cc878d13f14c5e25d84bd1a754c0e32986570b9d4bb668d85d6a5d7197c30092a2a53f197c94f52cb8c023faa90ec017284d38561a092ca8daf15c4396431d867e0adc3428e150dae1f943a8921d06394b9e0398260a5970d9c7f0cfe11fa94b169628726800b054400252c58e1241f294dd42f036a15928c1c51523054a2e0828812a513034c04252798562098293ac1a726d526e692d83411371496ea3785190a22271a92bc26123ae2362929d3ef0b41493630085f9131909ee13d82771be53dbe7b7898685d70bac1aa524386821b6291ed40b0a1548de1a48fd0a44f0d247ac508982ee4222912c60525d5402e303900aa41705dc9d34c418076310245fc19d117d47ae3379236a3a71064a394aab8bfe2aaa8e7c06f288942a60c890a8a26300ac89850f58caa43d2535c57d14d51e2e2be878a800b060400250878892421a814c5252051471e3088f4ea37b093c7c14f5b84a63d6a851c0e7214546de29592e6a04f01cc81351a981a2504a8b0c45522c11186230901aa34b12ec91351a3829a4f4a88bc51f222d03760b280dca32f01aca03518181c2516a8bdc029236d1b260e786c89c3317ec70c515f866e4c5a8aac5f92535399633c8e64a26300649a450f5891a4e12873c605261142be4b691d2a143144c213505b8bf6416a84dc2c3251541ee1fa907a9ebf01347af508981a651f283ec17f284541ce11e94248df301640c286f88e77115439d506b832a4672146c28d22114186147820c9fbf3f7c2c34f6fa0c22532240c513073213747b7436386c61202831c5130a9d3c5614b863a87a315a41e88f1513f11b0629986c0a09f521c3c94fe98a663fa2824c53306923be2822c1cf0d7d410e30d8f80a08319e476b923525060a4460f4f398cd213742888f38a07b13b48b55039816a15027f4c1a71fd140d68eb8326a067180c31950318406077a815ccfd054a456c405502989d612ca812c7b10ace1602397d40f0e5e12ca808d1a90d05402e28b92528ceb15a433a8632a00b0e3c8fc4ff386724eda7f5c3390d9d387e0fd8e1e9fd333f492691809fcf121c93190749fc750bc23d4b378bf22cda59cc6190c362ce27e4c61b13213eee290860d08320e9c2224f9d88b611fa777c33b00fe146c777824a96d30a845b44add8cbe198456e4f9983da4d2a739c6010c3239cc9084f81a3d618ca4b6cf8109b225b27c0c95309a625527b9d257241625ba400c56110013c1e027947a9e07050c9434e3183aa442c196828f032a0d6a6ebc311216928ce2c985e4945f0b4c32986a0944f186c36144db9c62375c26d8a270bbe17745198a350cda186c4559237145d3bc628a899c9cd30adc3ee4e31899e243233ac7d30f7e19d26ebc54327d5136e26d890a9ba3133c7344dcb80ca173a6c9c4d716e51f0e30c87c287a3133c1e84d8986823f42361cf730d85360e28b8ef89b03101c23b4d4382f206b2693c3ad287526c64d889990662265a4d8c337066626c2676cced23462dda68dd0c307b933ce00d802b023d336605b90a0993f00ac01792d5224a0f0a649c1170222204a3cbc04f2115138e30c90688147138c3ca87970ede1c9c1e780ad014606b263ac44f0a8e12ec1e7946109c5043e24a810e98830fbc9e88fbd29c1))) (q (q (ReplayFast.packedGroup 6 0x45ea8c9c517162545ee243851f22cf48f407a850aa28b121c32d48db909234da1a8c8db100d0d3e1a78351019944b619b8a0e93b700744ed51259a122eb2890c2b905e2400e801812aa23f19542bb911b896641ae08e906aa227065c285477185821dc419450d9867226c284ac4571a353ce62998f389ddf182c777506b822a00c2834c29f1fdd3fde28e85650a7e11b26e5c67d050a0a1c6e54fb385820ca4684830e9f4f080c9d14fa58a2614445764f97891e2c927c7c0f306153da69d183d90c5927cea36851913e53d8619c942c95b71f8c77287e51f0a138c988916e95ab03d408f49d190920e92321c64315b62742418c83127a62b527afcad70a36275a79fc61920653c860a182bb1cee14e40ce91689e3707ac0184adb8c86145456d4efd812614bc0b74ee3829a3f3a6ffcdff09653b86152932a9d9f0a8ca494a7f8c321ed252dc601199529365268a5b149a0d2453f4ecb83b608ca759c05110911ebe3d787bb20d126ce05b90d8906b26cc41a8a7e97472f7c1b08ba29d43501469f45ad8b6e16b49b24e71817203240da41218a5a024c0b8813f218e08e489f81e502412e0e296811b0166507c5c18051242939ae08d937a9bd746346f54dff823637fa71fc6550cb24bb2716c195258137fe32c932e98d333cc16c4007800e31a26f4c0071bd137e600393ea891f001c2474dcd800e4a2a6dcc0071ebd3646003936a9b0f001c9c24d53800e41aa618c00718611d5e003875696b7001c5ad4c27800e309a619c0071865327e0038c9e9027001c4094c93800e324a592c007164935360038fa69a7f001c8c942c5800e0b1207ec00701f9048600381209a77001c9644d37800e4aea195c007065534be003911a9a57001c9f24d1f800e47ba68ec0071f493456003939a9a0f001c9b14cbd800e4de2622c0071b99044e00381129833001c9af4be1800e4d625c6c00726a52dce0038ff696d7001c95b4ae5800e4492570c00724052b66003920e93b7001c8bd49d3800e46724e7c0071a3926fe00391129177001c78d485d800e4252427c0071df9033600380cc88db001c2364031800e00c2424c0071dc121160038ee290833e143de483b8732254241bcf1314d520d61988335137d20c628c8517139d1ede0f092848c87146428889d28397436c28440558a2e0e6402a86410c861edc0e5482da01644823a3c74725091ee6308809304cd1ed636986010f6a18d23a3c7470f71209e7cb826490430cc46a6481b81c211ea40ad3cd22cd20460238049227d1f360f08107227d192e5708ad915c914e611c8007197a44b4114848e8a6f062c0ae81b4874b0e943a64535800e045c9b040e381c636e2240c2031d9d0dae8d08c44868f0dc41cd42a783da183c8fb41f99d2a38242d38ea0839317ac46c40c58f624eca061c11b221e1964a1b40b38236443c32c84b280c70adc0fc834705cd018616c86591705017e28f9144808b084c68a40239e7e13ac3288b828043361c5d182131b2100566ce815316d5001e41680c5018602cc0308023002a00840228841000e0ac402f88d903c207cc12a86111092107415293251ce217b4716405f905a20c40e482a50bba030c05982b1008a210403082a7109218649928dff04262f82003c1c91a3e001c41881c9107620b4031806100be47741b59245054a37e4188924886d720c40e484ef107620b4031805f248a0a947828c191cd634aa0e4c1c9000e213c02288411faa1f8c77287e51f0a0c4c15c882d067a0d04a228827108a21242fd918a8393213c1ab86191091011602281c9000e20b4030805f1a3e213c18982b910764f0c6c984d71aa6490c3f6833d104e1ea418793b10ca20d3440a4045905a030c059836b05620a940228481000e20c4031884f06263e6440d86390c2a186c71f8844808b22ec0224481905a001c418836b054a030c05982b100c20b4446c85db008b2114022883a86d720c426684ef09d220ec42788370cd21a043f2878906d6041ca47851708de20d21b5c83109de213c266882d107619a434087ef0ece1f943a18f9910360a7c957833d1fde209c89f910b03c20c7610e87cc837f046ca0f41bd9d6634fa0d4c0930c2209a20d1c60f268505b604f806681833e3c83e40558c0e1202022c0c50186018c02f861b0c5e34ba00fc6070ad23c82003c831000e20dc00f84e922ca01144278831000e20dc1c783af0756210441a911f108a20c40038837003e20ec274806100be276c41092232665007e06080b3037a07240038837008a213c416883b1b261f940d487511042007c296811b02da4dec0999369104d007e022884f039220ec6c987ed0f52135c334882d102a069c0d193b0800f0114427882d00c2017c003801f067a0c141a18820803f12440608061003e005441d84d316e606fc3f287ef0f121d9c02a811f102a4dec19c851902920d94a47814d171a08546ac40559076134c5b987ef0ece1f8c77281bf1022018402f805502960c747b48ee7247214e429b8ecb1f2609f4937431d8a621b620dfc4d316e61fbc3b381bf06ce041c198937b104d06fe2698b730fca1fbc3c487671ec2523a003c0070353017c0308305067a354c41d41a380c606fc6d1805f1a0e130c4168061037e21746c58b99067208547d94007800e13742a1882d018202cc030805f037a20846838d8b1732) (ReplayFast.packedGroup 6 0x15ac3f3867f0626197447781e31e4a2414a5e8e6928ea17ac4a08dcb1d3d023e152808e91f3120c68646858cd61a043f287b10fce19fc189865d105a49347ec8685250a23e457a8fea8d0b078479294bd19ae1a14476851512693f6647789491fb24a148a394bc9e2b099c8288268905b4c6433f866b0d021fac36987e50f620c4c4a4924d250a48fc0f0890526a23c544a1882d1281533e1d48c189b0f04fc7168d86a99b3de40ea910aa99708547245427a6a2046ca138e6e8d0b1a143f787670fc61d24335833f11c608441b253a983c6266278acf1503513ede7db8a5c962f2bc42898b168be317c408f4abd94362af461c8a82a45f0cc419b8a0aa26728641998a809fb33f644a350a787d62fba683cc670c1e167432b8d0693eb14644fa499d86720cdc4ce4d07a5fe341a734ca7d11de1ec494285fb242207841c78f25297a24ac3678e690a2a120c686894699a72124114922e85c344cc7a582e0960b334c8e0913305c32c14170508da41230cc3968657044930c6633860f27524e7c2d183bb186141ce47c908d1291372e3088b5293db034485345398cb227b2141c2831b95048608d812089bb47cc29c405589ba015241bc52f106d327e0689072814f009c64f400b814e002a46fc5f911bd2b969768ae497c32f849b1cfdb26c529f67ed8a7ca6c33f6c9b044818af2120289ec523227902ce29680b29e6f177c79b51d38a42474a854c0e5215144c60169130a5db15cc9764c6180da31828dbc489236d52fe32f86ce86c71aac1b14c378c0e30daa53c2b9294d3b562fc8ed4a14f0104853453b830614ea820c5d92081043e021810e993f006c64f400b814a002a95fc0db297d3d460ce8f5086574afc19553e78c0e4f9aa64d20313254fa630093e88eaf319c3ab4c3398ce30ca69dd2bf1a75311662293c29f6f1ee47db933ca98f013c84954c5866e0cc448154c3a986286c1998a82a9870cdc1988a0ca97b52f419c833111d95306a5d88ef06762412525ca4b066a26a2a5ec8ef066a24aa5f0cfdb17c12a36a5e8a2306662a32a5ec33706622852a5dc337067223a2a5cca1b0676270a4cdc99b13820cec50c499b866e0ce44cd54b5a96a288c19d89cca96b0cdc19c89a6a96724c42698932a95752ac4168b9ca95752ac5408335138152be3288e3ea95b13644bf54ab86720cc44da54a58c2202441348297234d3abe75a8bfb07d63abaa3ec9690a3623f28cec659059a51f28bdd17b083a03248b8919ca943199433f93a71e8e4cbc91546bf8d7e1742a4ec397072a2582a4bc45b08f5524e32d8edb094e4ed2a47d47b1a19523626c8944811f00e41b24053811e014aa42cfdb018629cc88749eb962e14544f5527f83c20b4493f8586a8ff2b6c7ea547da36e27b253dca750a2229ea4f6c2bd20d627b460c536b868238f2949d29326d6146c57f547b87620e848358849291951ce25884b9091241aaa37d2451f952a2633f8ae314cf0cdc91549af94ce0ce44d749c9939226ec19c8a8893cb279432d4b0d9586523c55d49c986620cd44e44983961a260aa36c61923d52bd64c1851511f127be4f7851b15e950d64c692f712910e7e2bb83d7073e1234a1a53198c324c62a22d1870f254d8e08d80c3286e07c49b1541f828645a2159c2590565500e081884f266700bc1c28844962b204c8a2486f83e221ba4fac51711e527a64f485110a3227d24f4cb150a2a27a24efd333292e277a9f5d3eb13d6145c4f053eb8a32146c57849e793ce523c4f753e591f2146c4b253df92460d0c4a451938cb2194c11093029f4b442c641835a95db2eb4885813b27be0332545c1450a15284e54583370662284a562cac50a222aea4eec9dd15d92bee7d2919315f54f4e88394b108112bb657689e6a667525c4f4520fa41e4ccc4e449cba7a6269419b89caa7a70ce419d8a20a0af051c82b53cf86662a1a53ec11b1cde0b54539c3b107423062537c51714b929b65368a6f0a2e29ca53bca7d0a2229da536c5130a2229b29e6c33312094f0e16982db022e30629e0c53505b14ec629a8c1905a93ce679c8a84a37f46fc28c851713814e6e48f851911d526b64d4851914bd26ae4d68a730a2a26aa4eec5190a2e27724e2cf3913894e1615d8f2522120c9a9bcc2d305aa3094a524c69857a31a2972d2e510894dae94989f696272ac428d89c893e751b44f98b12960727ec28d8b02a4ef146c93b536383d221229b0c52d02364e4c05984b30916213a56bc51b15ad4d7e8bd914ca6b3184484e535387520af483553338676287a997c34322dd4c4628e923c935b14644d64f458b223d12976c3a728ed037e133826301be30b2937d1d724dd4b2607b811ea58301240268172a57715c491a837b2541490e1d49242a3df123c2824afda3de2bf428b8b14a56f0cf49574e4f8c1e393a582c57316094a2e15588d8a4df08241418262a4930a0c8665245816e032c23e52438ae20eec46d5239840a18b2911c45708b62de27ced0e51f3930c68358c30a42b23ec0d389849e8b128c32d4b058aea41aa515c12b061117c67a280f68adf2bac5818a2b160a188c2b7918b0be2087c549520f866e0ce44d1520392e6134c4be49df8a2e277a8f7c5110a262bba545ca2106662a2a86cc3a1022526c64d890d9066a0cec50451a1805e00740f94aed8a362bb28cec83f08be)) (q (ReplayFast.packedGroup 6 0xb41e152e5841a236292cd07722753ace8a383bd243a41dc08d80b31d6612ca8f0d0af175d474e2cf8b190aea15cc29a519188ae11fa8a3c52d0a5e0ef289dc20b11b13bbe0f18eeea25b3784709821317f544966848304a06725644ad8b69120d3d2e14290cc89c31384998474d8e9a3d2c4244fbf8bd63bdc9a74e8b98323a2a6fdc5eb269d138627090329bab2b541964beb8ca20e32439c87317d5370e7df9124975f370c92c8baf042a37526e1cdfb285e370a871c04f2591424e02783c2978f094c19642419b7a31dc1208df2974313347308ba1178d385e70b8bbc965b393472583eb17a52ba656f8b2d164213445744a45948a0f0a828d43327593c36016801d023d279608382cd13c93b666048e1b9cc2085470bce1707d6386a721c0b71e19305e23b91f10cd52e9683682bb1bf1016e5d2805b07d6390a609d0c31e46346a604cbcd183a17b46094c0181ae06ba5e3cbc7181217b46004bd1809e014416d4ba5982e2f442f68c2085cb0b945d24de5899a0fbc1f68e61042e3792769c4590ac937be32a865125c9306e60d8def1ce9390e76c8ed30bda390a7c0c6191f0140ce4c484d51301404e16c86590969402e21d909c9fb30e3460c4fb78cae15dc2bc8e8ba0d60b525f5cbeb1d151d1e0f187469f23039423e4f5785a60b540268f169d2b186c7534beb97d60fac74a4ef38d6a16542f24a93a47607b4a6382da8f371e6c341497b89b225ea4ddca930a3626ea047c487011e0df42854ee1a322204c69b4edd83521ee4140900c865f4534197805e9cdf2abc1cc8ab8968305ec5a04dff8c320a9495249f7940a144450349eb93d6144428c89f6962f2c5c28b851115fd361e03b807323c1348e3d887890b02191c24e4d0f8c0640cc83193c50c764fd4139817d1f21335e03b807304cd2b960f6861105b22b9432b901295cb07b463382d916b6195c6f641f783ee0cc489649ad9a2a361c01849a9a56e442a4c1c0b70b8d238e2898a8e876707b4633923b05a60e8c1d98c18905b07945ad4757876a017a3a4c75718ce07b4846914127260eec60c466ba5da213c57245fba80e51ec0f2806085d3183493e943a83ef4f3c50e408f890e4d9c41f4063811e249c335808f129a1a0c3f38063099a3d1ca56895d03ee23f419c916b05d21d244c642e992d2181ca3e94be83ef023c03181f71e8d023e031808f05d219fc9d342e985d2023c03184cd124213643a4891c85d3023c03184cd124619944d4408f811e018c33586830fc63b94a50408f811e018c17485fb105a19ac34187e52976133432e88e30fba51d4734884c91c713343a4482d85d2018c266948d127e1d261d791648bf720b4174c66b00c626b4031808f05d2530433586830fc63b943f287b1099a17ec2ff8cd70e92238c0f092852869238e03184cd1ee2196433f929c8e9326a49f245fb8cd61a0c3f2865d11d251d48b5890885d3018c0fbc4cd0cfe07da047c8e30e92023c2fd866b0cfe23bc4a182e90a3252f42fc8cd08bf717ec471c66b0d061f8c772932e8bf71d24047866b128625242fd88ef0a321a0c6688adb2979023e03184cd0cfe260c471866b00c6023c4d6c9ad1497438c4bd49ad899a26a2047c66b0d061f8c77294350ad617ec4c1866b0cfe023a4c1c67f130607b4633908d07520eec60c929c930719ac03184cd130626a68d888f9871e4592471c1ed18ce018484693532539023e0478ef3056a343a444c1ed075e4232426c96309b225423eec8f709b223c23a4c66b0d061f8c772867f00c613340fb94a100c51cf633f932c85d307b499641f78a5a046c6ff408f8d061f9432e856b23621f741c788f880c7023c031892681df0a947f74063811e19fc189866b0d021fbc3b3894d00c6245414f92af067a0cfc49d8f25299a4e148858bad050246346914063811e253433f831300c623f419c866b0d021fbc3b38ee080c708dc33586810fc61d243f287510296213449d8331056e0cfc9b488e31dba018c1748f5703ee088c077873d0e2e04da426c84d0cd61a043f28e6b12ea3c9411c81ed03ca4ec44c6900b12d2148c0a1848d0832142a3c6c33f1eb914e63429426811f29bc29c808f1966280a29cca6f0f1a023c33f83130cba22244d486870bf21f943d88e6f1e4a0b4c5258d5528ea29748e98539135939be0f081ed250a29923c6c78d14df0a9459b478d811e19fc18988890d0e1e343f28a650f121a147cc923b188a297c083838f074e29bc24f478d8ad617ec33f83130d0e44ec3f281e10f623e149a593512422041c52f838f0f1a3eda047c08f263239ba71ecc1905a5023e71e808f0cfe0c4c828867f1fb141460f68f99298e48ea7eccc6703da3e6491d935305a538f698c8e3d1cdf32cc4824e69876a459271ec08f0cd61a043f586d30cfe0c4c63381ed2476311479283a71c7a18641a4903315012bd68c380e38352038c3dc482d8cfe0c4c342ce6f1fb60ea4622408f811e4c644a4408f8d0a19ac34087e50f624a140f085fb105a1fbc3b3867f06262bd47928e69011d2bd6342866b0d021f943d8928503c217ec416867f0626078c7349467237e2bd49d4851914352bd633f8af49cd33c9433f89b129562bd69a594a521251a1633586810fca1ec494281e1105a1a143f787670cfe0c4c57a8f25297a023a57ac66b0d021f943d8928503c2) (q (ReplayFast.packedGroup 6 0x1e4c8368be11d7a3b9c236c33d175a04ec23646d58e7a18ce1dd8be10cfe18cc2b88063057242d433e82d90daa4b742d085db0c1a42bc34387e50f1228d44f285170d0e1fbc3b387ff152a282a3ffccb3156a41a454b46d587762f8436a8a810daa1ffc269838f00c60ae416c81070c664b4c2418fd50fca1e2424e8adf8a2e258a540c3ad14272b7c65992d08fff0eec5f086d51faa1fbc3b38ae314261ffa36ac38f0776018c15c82d9020e18cc5f08a350daa120c9694a358d0e1fbc3b387ff1426286c9b58a36942741a46598abe8fff28346598a9c8c6719fc3ff83bb17c2284c5818632942714bc3068bbb275e2af2319ca350c66145c34387eb0da6284c5408a9594324dac5164a818cca1fbc3b3901120d232cc7624a139502282c54a92248c67470434387eb0da63554546863314252af632b85730aea4f023ffc3bb17c22c0c1c783bb00c60ae416c8107216a1a1c3f2878917c228d424d8483160a4bfc08882ab1836196c17b87fe946b1a1c3f18ee50fd61b4c3f28f85146a2af260dc58b26b634ba3ffcc1b15c202ec90c87ff175d306e93c840511b12c161dd8be118350eee582857100c619f41dd82b9273a018c155867f07760ae46808f251bff13dc85792f5175d34061dd896d00c60eec5828d010cfa17c4a464d01936247046aa91bf1bfe4faa582c3bb0cfe49b4680860d16093406a608d00a523475c9795279975e4e0c0ef526d8776306e33f82ab0bd2306a680c9df2382332a60dc4f7215e306a582c52108de41621ddc06305720eec33e857122890eee1dd89e39396237ca5a43bb85c20eec6808b0513c613348b249e3999619fc2438d0d13c60a949364d0180c60ae41dd82d9023a045433f947524f2523a1ddc0630cfe0ebc1d483bb1a0241b4792913f27ea129c2ba92911a6e0bdca47c2ab285317a446c4d0180c650a433e8d00a853018c1d782e1075219fc15585e911b2121c8bd9137136650a2a46c67f269551d62f4859ea73b21bc96482d89beb4e746ec49df93be237c9f54dc79c52371c1088df4a8d30a7c7145313816a4c4aa33d10f07663f9a9adc0bb243302c405e80bf24322362864cedb219149e60ec8d2f017a0822131cd2f1bf1037e3078cf304c6037c4c1d3750502171a131ccf31c9e098c6169375130517c6306857121c61682131c26304c2183c02385f09c8301dc03980b1017a49e25ddc60d1c8216725dcd245216502ae055935a8c9319245dc8bbaa3070ce48c14a25854a28928f4c33723d1390672085e8a023181480847af8f5e4a12864c1d121914b6e61d92da8513148c0a08288a89b20b4018437986f23eba159c04905650ece5f0868526c24d8c1658f44854f0ecc2f482a6944b0a84512488983da22242f48c30a877176ca244dcd8cae3732a1ac8a705962eba613c655184e1682680cd030ae247cc8a248419a0221049804a9386262a4a8f1c20b17825132745c33f1fe5007e1cc801e9c3f089416981e51d150f2e1e58e1ea0230a8480850a790262372747c60523c536362fc8d8c98cb477c222464b9d32429c74743938726192a40cc82510323194415542fa8660b92a13cc671a5d501e1669492993b32745b3821518fd4fd61d4906a9fc73f8c064929aa7c7011c08f49d1823a27448355125a24a0ca279dcfb527c60fc2581c67f296648ac3ce94c9266e186c79d456f960615bc8c5851b13f943de32090f6a2cf15a42d54abd957a2afa51acebd244a283499b8a34942318043028a109543121c28f811b22cd2a1e2888aa095072a1c2888a829533145c54c4cef99de528a9e7c8ff0a2a26229e1c0c7045e320a9d6d42d0ebd3cee79d92249e530e6479489f8a75346348b481990651478e19b91e28d7f36c435f53a7a2123e92555c6b3155612ca9c9c3a120d54e162568eb0a68f40742b190ee9a9341fc1724d479a8e2e241f58d48a6632d4c2a9842f0a0948be30c89949c6b38d447f4e9b8966194474d483b92a620ec4ac4eb19e1a424a397c18d0e5d3aa608e8eb694bb3aa452e8eb08bab48442ea89909d533aa45f983ed1d5547ce1dd94ce9c8f391c2b24a5d87de0fa45fa4a4f949e0d241a18a80949f293c1a08a5ca3db3cac77a50d7a1ae1112791d0c31e464b5a6d0d1f3091e141a5cccb9923da3682909c1791f2545e60658fc5242544ce4a783311279419e06590668b5315a42d491790b053b0e75e85110c324cc275ec6191d852fae2bb8beb0b992a165268ae71d792986917913294a729841a48a5315092c1e30c8ec309a2186c59545858ad21612579d46904c50e4e579839316390e5e9a38341068629421c9c393072e2c1a579c395072e2bca9b6c881043e22729b3c6b10d4126764ce94b892e3197c3308970968b06e45a253539216243c8ba890c968b197c8398b449d6f2124a474e359312069c4a745ed9d6e38d42f68ebca3db0fac6d150f78cbe43da6d2cda523da246a832d18d20ca0ca29a8d21512953ac65fb83eb1d614cc630d8b30a08719b4821532f82ca111259bd36d0a0d105620a838c93c74a4c59b89e2a01b40341305303a78607940f593b09ffb165c2f34e678aca039c723c45908f5379e7fe93029afb2b9c67fc62717b9339e8a081ed0cae511a662c4ad27710b9617293ac800b39d46be8e471d7633fc0028cc4802b00546734c07980e379c10b8e66a633) (ReplayFast.packedGroup 6 0x28ae1018a2a85af0ae416b8f670ee6079485a45cb9ce6172c76a4a95850206a23d7c6190f5d28c67e58bea93bb2774518851913410b5e15c8aa1152a0b5c6128ac1a1a23dd48e88309018e04aa550c2b9216a3d9c08b81111dee43422a7c90516d2252a2a4c54f27fa152254accf30ee71dcc9b78a899f1e43423b9c309060e1dcc86548db8056006401688db09e528ae33d86550cb24d924ffc9550232255a00fc65f0a2e007a08cc65f0c0219ca089c3a502260edc08c84b893fb420c1e084b493f72b042888ac88ff312142688d2886a30d448f546738ce6186c4fd40ff809203fa222cf1f0ff211124fdc5332041279e28f8487166d27864748519121527762888ef093ab2afc2888ac6939308a416349c18572009405d948114550bee33e82b9294e3d5c07c921f061216dc2de85b105f50196a4085b100c926ee28b8ab8936f3cec57e47bd8f7a201c54449b580ee4b9a4a6d0d91a5523f624383c88b0b403c07e438da3be0e322b7c38f0b0903be11580ef12ca12de25b822b01de180c35589c9241e0aec836913f0cca041c03186830fca1f8c3c48f851dca23f419c89fd13ce462c90482250ade27ea47ec6650d061f8c77287e51f0a1e24031913f020e41b415d8acd161a462c9048225159615be9d28b24896f08ac077860311fa018c15c84b713ba340c28d848713fa3f543f287eb0fc61fbc7c286d31dca1d9c2b7822524122c94a2d89fa8adf27742438d030572268c9579069067a26ec5d68275028e2c942b748fd845603bc3018b1326922b0a25bc603199503be07784b711fa2b7c4a648fda97a03ba25bc339297a2b7c47e42a7854e3c5224ec399093903be07784b70b7f19947ea8adb12d103be30080ef00c60ae47ea8ccb0fca3e1416c8aa10b7e51f2077c4b7138226d407786651faa332c56d93ea936b27844db86651faa2b6c4da49c184562e12077cfd519961fbc8df85190ece03bc54749b79faa1fbc3b380ef138112de4db80630572181c4ea8a951a0619947ea84870fca3e1494984b72362045408e84211dc2481c93b49d580c626dc15c8a95160641b489f9209023a3f543f28f850a36181c24389ff1dc20e3c1ca84211a1a3d7c90389d496070ae428d8607090227fc274839511e126de4db8a9527d62b7e332947e936f2a5428d8517237e26dc7ea8adf0fdd27fe085921b13fe3f5433e87e5204a4512571c51b0e792b7e3b380ee952b181c6654a9385423bba4fac9f5275623d2544cecd09762dba41dd49d10752a060838d2294df148c6d0474d876a1d32047c51f011d20b600d882c93bf06644ef42c38af20b0a51ac1ed1a0d28b60f68c30874b12241d24a299e6e45b2402c603100916b633e85ac9433197c7c44a138cde41224f2d06d1e4112de28f84b693bf448482349838af2447a4b1d3611705235e0bf8fa88d8319bc36048bd8a2e30da444cdc50a811ffe016811116b51cf687b8cd08db30e642c346d580ea01e428446399a06121c69b46338172439471f45f1997a47ba2b9c8d709b222f2153c047054d134e28f8147011d127e3118f6e893717e49834481a6be45348b2837d22f50b0e161903088db19f43bc82310dee3b2c0658e3e880b25842698962845708ac03182b901be4bfc6338abd0e5a341c5f083bb080a176c33e90ba880b19fc06f822b18ce2af43968d07080617a21ddc1a90f720a0614090b2854f2bcc61680b70469037e11582a70c1e19fc2d1927d01be11bc194c67f0d8e471a06fc22b054e48ec33f908d0e5a15c42ba85730cae0b6454980df0c1e49bc327865506522b5407a804704ce47141dd432986520cf45d98531224e14321ddcdc3061d037e11582a70e5a15d432b867f0ae2193c846860f24de0b64549840501be0eec18780f3023e011c727898304cd10168748ff522e10a9e33f838f04564d2c083804f054e0aec792873d08da047c56a8405065215c419e8481075a42bc34387e50f121b641ab85311d7a127c2879138890315c44ef848106ae18647a344818d0e1f943c4849f1d7a0d5a236cc6711124fd4253909a880b013c56a938121c50a9e33f822b2696013c30782a70cae193c2b894270aea222407980f500c649bc06f830f07773ba49ba909720a50a9e33f822b2696511c15385db07760b841d4917a87774d2c54993b90cfa17c2153c22b288e19fc9a5804f0c1e2eec2f48889054e2bcc2028c6915aa0b348eb86650d061f8c77283bb13062eba1ddc67f2966480c99b922a84570eec5f0867f0c6641b415d8f25227e2af4115859f0b4217dc30684810bb64a7450986870fca1e2424d846d0a2e4c2450c8a6f1459126e34387eb0da64c245148f3f146d12062408cb31f9218e2240c91311be2452236c9e505e63372115c3bb0c6641b455e913f05762f84115846d0e7a19f476d85351426176c240446d8c660eec115906d157a44fc08882bb08da176c570873d0903120410191791ed111b633f83bb0c6608ac836913f05762f8494e82ab0cfa3b6c29a820309ee2eba115c67f077618cc8368abd227e044479282bb17c2126c5dd873d25221e4c8e0948f15c2077c115846d09a63f543f28adf0cba2a243d5446da0da3af4236835689370e3c1dd8633227e04440838f2520da2af45d582bb0daa4a4434387e50f122c141d18ae103be08ac3ff849b0906364466e47ff8776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291484586110d1a491a1e5c4af0596072c028809505a21794189802311ce079442483cb210611da473c31305a201440f981d3229a162634c8693094630a2257c0950396179418984af0b120ef4053820b11b20aac2e38f7309e6388a2e3c6c51dd9162e00c93188b131794189802311cd12be1898eb1270a12bc8c0858b0b8e16245c18477216610ec13445898bca1b149ac85888b8f179475884af0556171c5c192e48b8f0aac2f2914f087649622c5c1b91ce2158c21d87a087971a4c86441cb812a0c4c2c586990d26171c0e582d1059630ac54284f30bca2d4c2ad8561178230cc633843f04b60f2a633cbc10bca0aac633910b1eb60f2a633c2ab20ce3cb423d844107952a16189869915ba13cc8198eed15092b9619382851f490f861aa935c839702542c585c7039644fc27983130d261a642f28ae507c228b45e28c2b18650f8689f85e51dda0b6432c8c3307c60f8406580b9003a0ac404b900c98670d54583c0391d5d2b962cf820b005e20b481941cb89e60c4c34c85e5059a3c34679820b0aa6156c5a98a2d1dda504489381cb157b2364a1f90b3050a0c9a516c5e52515171e2e3891585a2017a2e3c3130b1613ac2e388e785b2467423b45c78626162c27586930d3202542f284a509564f6c35a847727ba23622c5c0950bca0c4c2e384b5285e162c362864311ce23c419c893e8b170c4c2f28915285e12d45168abd238e0c4c2f284b50c862b742c54abd9dda2b74542c8310b1723c448e895b127e2e142c54a3392b224fc992895c945b17948d083e105ca40ca25ac4b509721944358869c922b1794189913f20260b64329869d0d8a3dcc1aa80391d75171e04a82d122ca179478683e105ca33cc105859e8b470d545268eba8b3f17946be458b8672454a2c4ce6724ad041686d8104879700541e588ea8137241c48e92e1127d025604a83130136162434d86990d2628d445183b305564b54799820b058a23622c4c58901360c4c2c581a315ca11da2c5c5890136025418982ab0b16163c2cc9343203a11dc262859d8dea3bd22c7cabd05b2167432992a88b174d841898a330b2e4d0c16c8f73178a50d22c4c09b26c2025418982d10b1628d42c4458b809e0b343488697114642ea04dc0950626026c34d86990b16339c04a809b06261a64349869b0556163c279858903e20b2c11790ba8b130aac2c4458fa3e6128c7a28c668b1712b4662822f09e509167b98bae8137025404d8245228207b4307874918d20aec8c08f14848b026c04a83130556162c1228bc10b2e16649668f730d8a52222c4c0a72275091604a809b0626162c15594b12302189c1228baf227e0d540ea8c73140217b448a4245a27e0aac2c48b070c4e0d5401c82448b1747cc1da82d90b2e008c23b409b812a0c4c16682d1009e026c307858f19e62b5408f80f90b16455c362868d1706460498e90b3201a0d6c2e38fa48b17013c2c5458f945a12bc34b92688137025416883130556026c3628697182e00ac89d409b81364ee4306924681370aac1da84af08ee1ad47f18a3308b2026c23d458b8d22162c964409b816e4b9204ac313012a4d8c04d869b0d2613cc8e9934303e207a4165858e813702549b1809b11ee0c4c313859f2866168c36286970f263dcc17283551509168e47b88a308ee51049a1852902e6165485487a10d3a1154328933a812b026c18980950d361a643498b190596168a2c7c58f1bf1168e02f84f3163207a40f88df90b1e522204ac59f03e207a41658313012a50cc2d182e4812b189c04d88f70556167c0f882cb17822b9c619809506aa32865268ebe812b4e9c05b8cd911e2025400a4c33859607a40f883130b471a442c68df88b3f026c47b913f06aa0aaca198c310b13189c1aa8ae7149a091672f8de3042e2ff204dc313059a0b442c4809b114604448e981170d221a6c6198c2b28224564122941f186d0916a0882ab0c4e2b9c483941f06aa293472f8de3048a32c204dc2d10626026c34d86930b46167c30786550556319e9ed88d881370c4c1688589013611dc3068f4e8b131abc34b85a281370b4416683130d8a508c348822f013630bc3078e4f0502099a04dc6c5284608bca08916518560aac04d851d29123f8c2c484590cb611ec27f8f2d22d230c261bc355186300e452e409b8d8a08bc3138ae70136241a117c60d1dd5026e679809b28221474a448fe30b12116432d847b09fe02dc7969169045e29346378e3a9837457c4834b3b9bca0a9459d915c91ef45040f686570e5919263248dd289a3242c268890c879723ec1e588f6981f25248b3894a96c3328c5b083eb19412fae02b805d17cd27fe22984511d2d239e4ac89ff12b522d622d862e913b38142278e0a91030aa403b88b5113a2204473834128d1239e9b688e68bcf179c0194bbba2463e541324bab83da42d23b9c67b05723d9c3b981e921692e3615c867b05ae3d9c08a8ac121692e0e05b90008b43183c78a4415a3ae4dbc19343db87b610522bac60f0aea079c2d044d789ae1e9a513c18b27111b0e51386c316df18644c84b378cf61b1434f4acb8cf62b2a589c41916252cce30291db26150e9e1d383b917192c862f18a2505562c32589c48d0a4217142824b0d8c4e2ce473c4b058a364572581cb210a222cca565c6c5181d270633d89c09593324c561c1e51bf1) (ReplayFast.packedGroup 6 0x26c0e385d90cf212bc0288edb20160f02257d43108ed071e04d83130d2e025403082cb0d263dcc2ec81e10cf2168c8d0925f037242542bf907327d23dba04dc3130d2e02542ec8061010e026c81492b90912149402886b5030b10ec1e0409b86261a5c04a85d900c20b2c0f080870cf213fc6e194cd030a0aac8d0925f095e0cf48338f2d1a3611ec29386b5274e290c7978fc5088210bc66c809b0aba13442bf8e171c36071c5ed8b7716ce302446744d1a58e338c268829f174115762ae8e1b1799157696384d10aa30a7c8f444afa342497c15594cd0a860784885821d1eb6154420f93a70196336468d94c10e9a2974257857f193a2d0467644afa58e12bc1a1939a8aa3184ca4441858bb219e42e3818520ce3cb423d4185911607ac84594cd0a860784885821d049a095435a850f0e9a157484a855114ba16240c281891a8d1d364ae87af12b113fe18980950bb20184165867909fe468492f874d048913fe18980950bb20184165867903d6171c84584ff0e9b0d54321c039212a2972030c0870626025433c913f00c21a7435882d90cb20afc95e8f1f2479018603082a706261a5c043913f05d6190c7b985a300720aac3a646439556427423b45a3a38e11da030c313054e021c89f82bf0cb21a5c04a85d905d60184a448613085e4c42030c061057e0af432c85d9227e171c1de84ff0b461acc91e80391e3e29722d1cf1501c200e423d845714b913fe56e893f10622e141a9c91d11e23a2c49642a7810e0b62122ca4d0137306c49f40878626025416682d10136021c34d8679048a0a9c84a902f1d8d0a9e32a8c93017a0882122c1cb054e324a0e5c65b26664a82043c09b02360b441668313012a19e4043869d0d5e1ac43629283256a3dcc3cb8c930cb64ccc9508e311a92168a043c313012a026c16882cd0bb21a5c0e58087048a16f433c811b0f2e38c461b4245810e046c2ec8245023619e43cb909509fe11aca4383531e0630da043c5d90236190c0ea80871ee638c452683550e9b396c6ee821717ed021e08d9343010e521c483844118e64b1c6718b1112b1021e309852904c205940438e468c87046c122934309fe521c23584410c860d4e017857906a6077a321c9071e0608cc52683550c6731bc6e344ff8cf242549a186130cf23904649865b0bae18cca4b4353a03639920e5c09b06261a5c155903b290e506a04dd05d05a20254189809b20da072a153d1d911b1072e01380bd040e02ec1a980b11c820ac446c85d9104a20ac4218ba9103d026e16882cd0626025433c809b0d36072c904811d214d072e6348f0d09e641fc2a9855b108a4cc433c8c691e1a41fc42282c70a0902fe15590b301ce28b204dc2cd0626025433c809b0d3a1ac405f8983228902fe1688095062619e434e86af25061b141668f0d0f2e3524349409b8626025416882cd0cf2026c904811d1629026e1898697012a0b441668c69017e026c7b99039175e07548cd910a81370c4c04a82cd05a21a5c05f809b017e176433c87971e1a31a40e585270b8e0aac52193c3250e4a6c83f853109fe196c2d88baf05564b1ca608b3b13c24b849cd41cb8f2e3c3483f941122d214747f190a908b213fc733847b0cb63cb42d88a5d175e4b1c6718343124620ec739409b85a231a41898697012a0b3433c81cb0a4e171c9e1929b0a62026a0e5d41122d21474a448fe30bee14c485484ff1cce196c2d88baf258e40ac48e40bf8bb219e43cb8f0d017e0a9c7b981b9149a20d456e864306aa36b46ee893f1d562fdc8398217039502fe2ec86790f2e3c3405f82a7a0fe30da05fca4d127e02fc2938f13183502fe41a893f15ba29346348831017e1ad42fb93b6817f20c456e86b3170a0a9c77f829f120d025604a874d02d60b448ec935b012a0c4c3a680bf01621a5c2f288a308f51d3604a80bb20da02f41a98025025a009c10580b1036a2064189809505a21d3434d88fda3b24d6a3a6c2d1012a41b4013820b002e23f405e80bf01620ac49ad85e50e9a11ea47ec0b1017606d405e8353004a04b400b811f1031222e7ad91cb016e3e92349c95711e2254c48e893f12aa0d0c445458994ba08dc2c492c7095e0d0c19c88ea8b1333b464e803d1b0a15fe6d98db707d62e7a257d2c719c60d0c9678922858f477c893425d9bbe2fe41098e10839715fc77f4095812a0c4c2f281cb058e097402882d10226468452281f303a616248a388fd0ca227f2089c2cb00a2079408986990d26521c7504113a28e3acc08994870d1a422a12ec1cb012a0b1c8a385e5062612bc16c8bc514662bd41de8eb300461a6435a88d904ba05cc51381709467179425782d9178a4a2a47ec69d203a1b142ce8172895f451c166811b0f2e0ef43468bbe858f072c04a85e506260b1c16884af285e23f4473d3430ac2239c12f90ee91fb13cc47e847691cf4d0c2b090ef08825102257c1cb012a12bc163459fa13e4e22257c1e115ce28ca163c5e5095e0b1c89f943318650b1e18985e5018612bc2cf9343059a0b1ca1786931856239c10680b7145b032c3ac48e78bca2af4619459f9ee613cc82842c7895e179418982cd285e1a4c6158a2d03aa418410582c7160d12be25782d9178a167a257c2cd0bca189c5738bdd03aa41841938ca0879707545e482608397025418981cb095e014416583cb077a)) (q (ReplayFast.packedGroup 6 0x329a262d2ed188912d633c86a2895f18149854425a8d634ea1e2c3c500a639aa1edc4eb12c50f46351903485cf19c417393451eb10f369e58d88879707b411542138426459a1e4c3551c010ece1888052873b0b04311916f23160cf43e28c150f7e518a1afc7671eb90d4e7c287d125dd0d46304930a83e30ae433e8571062242d40f481f11bf10bae796909685bf0a941508a1e859b07bc0f38030858f39b43768c10857f017403884491f61007e188801e856b1abc15590090b66099a153ca3d034e287a14ac7930461097e3308d8284bb47f4a29425b83c24d2a122c4850cda144429984cf23d60d442648807101220343c487910f5233ec263854b00861f841e6839c8443198491941cb875e4d8a0c2c65f0c161ec43a187ab23ea1094125416ba882097c78241138b6a46ea04dc0d526a9021e382876f0986113ca4d839080c30a841528904808b0a941508a1a803f018482e82d1059a1a6c34b869100a6177c2ee8e31003e021c088811702d6413c9228fa5175e1e4c08982291e4601140e582a527be251c4a1894107a2252a043ce31010e25c40dc8cf31e1a044c5d78b9320e6026c2bd92c9008e471c13089d9043a061204dc09b0a9e2da490a4185a0e61804337857b1ede196c271856b0c32120c3e28f851a9e38643df87c70f7a26bc1af82df181d021e15591c71771007e03082cd0d361a5c00f8529273215946e2941e803f0b340308e3127224174168869b0d2e014c2ef85dd08de0ff46178475010e061411094c1003e2ebc08982a10089044e49089450686044a110c261044e3fda0c2c2ab217a0ac4113910a810f14dc9cb40458c9212fc688804516f90186043905d05a20b3434d86970d22014c1aa85dd007201840b58185044105ae15594871771018601c83550bba4d0c294818500c21594298816b0443044c11081cb854a06f648d8d9b129505ae2fb829700721b0a030c03906aa01840b54185a18653c20b5c16500720d540c281cb037a32b4298931702d624844be81f509f506f601c8355037a0a84110ce571a49072e4898cb7120906f6490890d25c225120c2c16507962ebc854816a80c34d0c2fb8bc9203e40ec9ee943f25ae42a416380610bda05ae12e9317022724846cd897c81674c5c0de401f92262444485801f1211026e26d890e812b4fec4bc4087a0ba0b4434d869700a6177c2ee808706aa33cc105803907fa06e46798107012a1ad404d8f1327ba1104119863326a5026e6a28bb904ba2ebc5c993170a8e25e204ac1070d66143c0b48521297a2d145dc8b8504d24d4c150915c810f147435a85f7007211bc4b889f5297a018430c91e680c3410c4c840538626025433c808700c205ac02983b30ae2176404d82cb054e072c32d86b10d8a3ddca0192b28137176404d858e80a7021c1898061012a014c0c280b3030a05ac33c82cb0442014408981f31dee074c0e54221a86e12d432a8699054d02ce88780c301664af46268f1f222d061629686970d361ad40598a3b037e1224028818480a7021c189806102d6025433c8053059646b41108245052a13cc34e86b104b50a5633c852904b753340e585790aee19544d6823927864e9c0658d1b159e3d0c2e842458626025433c8053059646b4110825b09e612bc122425b8626025433c8053059646b4110808700c21b14473869c84430c4c34d8697012a014c165808700c205ac110825b209e11da12dd4cd0cf24d0c29481c704b6425414a90671e5a38b4066847b13a61d641498837085e134476c898c852b42548858a5d04aa184c53593de84b714a412d8e2d283d096e0f0910b043a1d32110c6790441091656e8957125a24744aa895312b224fc28883310c02284a110c3550c860784526891d12aa25644ae86771651071e12d82aa80a70254043913f05b2014c15e82eb038e00e405341c7a0763f746f340a79bc2397410b8bfa80a7018418986970d36014c8a38bbf1d65014e1898697010e0184053805308ae11dc77a8efb08821312029c08700c244fc16c809506261a5c9a180a70b6a16f432b865902d619e417581c700a6521c9ee8c191d960f6c14a89bf088243ba0e3c5290c26115c3d094a908f5029e1898697010e018416c86570cb205ac053847700a63bec2178fd8814f0c4c34d808700c20b6489f93430bee029c1758c30814f0ad41228af5123a25544a9895912a2257433b8485073215ac50c40618626025433c80610d361a6405382a70caa15c42bb8221038e01441e0935920e9071e0438313012a018434d8699014e0a9c32a8571038e0882153c2cb0cf230a40e58def183e032c68d4221814e0b2c18980950cf246b405382cb0626025433c9095012a0c4c33c80610d361a6405382cb1bde13cc11094cd0ba2403c567910b1e8609545a9422189e630cc49f851d291217dc9988add10620d4a053c0a70626018434d8087012a19e416c86590cae4af4153837b21f64a840658220854f19640e3c023079211da053c087227e0a9c15f806109e6196404a83130d364af478f9310813719e458c92bb014e081c14880cb21f63b5a030c0870626025433c80610596026c34e86b1038e3a6c25a84b3039a01446f7848b1825071e18980950cf2026c34e86c50d5e018416581c70d2646b4257d09505c9071e1658679212a410204dc06105960c4c04a80870d2e) (ReplayFast.packedGroup 6 0x14401a934d0b2e0a248d08237010a346420f8cdf095a15ea19fc0e51b1605f418dce0b0aa63b42144c3c11e0e107c1f98cde84973de49ca8f74841f15ac2e541e7841e079c11b879304960a245418e210b410a2612582b7041e079c11b879305ba018c28786ab06aa0a24151833f0e9e0d9410f875f0ec22c0c3a8874b0ce2494492793691e6a0aac29886151d8604cc0fa8e490a0e19e402986551cc50a2612582b7041e079c11b879313aa191418d424b8496083c0f382370f2615d4144834106aa0aac1518a77043e186471486f71cbd0a261dd824b8512083c0f382370f260aac1258a830b420a7c24d861906a22be41ce85d90c4e0c4472a424b841e079c11b879305560a8412589d5043e126c26289fa84970a240f38237041e0d5c1a0824b196e19ec2f883110bb22a82144c1e7046e0aac14485a103ce083c0f782370f262a0c14f850f1b76126c30c835115f20e741d386271cf10a260f3823705560a241ab81e7053e092c27dc3111ca50d5e0f3829f041e07bc11b87930556087c26286c71146079c285849b06ad131633d82b906223b2471342898a1e36ec0f781e7041e0a844ea849b0a1627ec56283110989092e0f385a11606092c7ea85110fde3b3c55f424b83ce16845818649158d082e2ec83a683df07bc1058b0103ce0a7c107824b14da3f543f78767289e3fbc19e84fa8497082c580866503de079c14f86ab0da24caa105c1e703de0a7c355824b03c2375c536820b06ca1d7c3a886568497079c0f7829f046e083c28786a70d560a2495a825f14da082c1b285510ebe08743a18751049601ec8a4869326d204cc0b882ab06aa373c1688e4884bf19ec18882b9216a3d9c026825e8caf07bc0f38237041e1e4c58b8b750d2513ee66e86928637087c30c86a70d560c6c61a87550c8213ea2f8cb310a222c7a2d0c20f03ce08dc3c98a9d0a222a8a2baca510a222952285c2a10e8d13ee407916e877f106429a439d950e2a6a131c6271d4d079e10781e704c60e7458083bf09f6337419e8bb30a62137227dc1e7073a13ec3f18ee503de2c043498b170cca0d048b744fb9faa2c021dfc39d03ce018c580439d83ce098c3088497041d0d5e58e8511165d0d4654f85111549098e0f38263041e1e4c1a8938f06820d5c30c839c84c728e42888a4083cf079c9c7826313ee1aac107879306a20cfc7ae875d1dca4bdc1ce4263841e143c33d92b51bae4bc415c8311022e044412fcac106220ae47708a2b1f2d079e12f820f03ce143c6dd826313ca1a9c35583bf054a142c67784fa8a170a9435386ab0a220e5c27dcf5d22b61d8a1dfc6a70c8a19c47c089d484bf083c0f3850f1b76098c1668a7b04be0eee52f851114c5097e10781e70a1e36ec13182a504be29da131c093270e19ec6eb82b90622079469f930308324cf212fc20f03ce1a9c2b5825f0f621f44591425f8b0607841dd420b841e0cf419f8e770d2507be9c589bb155d079e107865715f6183c0f38a6d03de33ac57e81fb09f60cf43228815162e102c42041ef83ce29b432b8afb0aea143c10792691b76097c1318ae103de00741bf8edb06fa17c434486790d1a3d44285918d04165162131d131041d097e0f38a6d0ce2083c355826326420b24298864504bd098e32b8afb0aea143c6dd8ae108ed07be1df93b5011a44f40f741e78cae2bec287820f1b760ae40f341ef811a07bc2d041e78cf619dc2ba86c30282079c35182628aeb15d49cf85df25a9079e0f381ef04c51b0e33d86c303ce30ec9f78df88d8719ec33b860f0d86494c85d85df273e123c9fc46c380361a8e04685a08cef050c160832d22624fbc114826303de4be439646578cae19ec2878dbb041e375c15c83110cee07844db46938d262a6454846938a22238a33bc67b1bae4bc415c804d1591097e99c938b0d4e1aac557825f1571195e536820f13ca191433886a70cee201c40587b10da6195c58b8619242218d41528e6e8cef45bc58b46578d4e1444289911d155919161a483431505174e2e785d308ca406a2c2c19b0b890f462b586a70d5638643228c34877316140d4904524090e7651f8511146d0d465068511141d097612e835081bf213c06f420fa4b6083c4d583430ce21aac152924f0c3227aa107d25b073a083c35382a5260e27aa1cec3d124b60a941dc89f306220e74729828321650f4618883b913e60e7417d92f0873b19ec4f483d113ba496c1ce89b9196d0f465b489e8873b2764308866d0ad21a9c4f58a7f10160e721dcc50f13b2520c1e883a70622195a1d3c60d0cf633ac784857107720e9c32d8df9282643d232bd25b054a27a430d8ea7203e394a1e8c50f13b2183435a925b0cf6176434a869713d232dc19e89b905820f4460a42d78cf60c4416b46499fc241a2321c67909ed18ce33c869c8c4717e46a742cd8c66188c8c38efd01ea01d404982cd152918ce31191871dfa03d403a80930f720b367dd82cc8c4707b407145ed8c0a4c3a09fc239057604fc6e48bc70ffd16f632f8a928b6f0d042a845a388561cec23b9077077a501491091628b1f035c7c945899d0639f425d8e808af7165c1de455d85763e922a7c2bb15c90a462db829123a102ce0598d3c8a6f00d401e8b7a89af14cc26b44ff8a6642048f544db86e6108c61e91010105134625183c2899334bca3b44c7829e))) (q (q (ReplayFast.packedGroup 6 0x90606e829c807f0f9c63b91a90dba1b9c0428dbd08fa107c7fc803f046e09046fb82cfa02e16ca14ec29d023d03060608e09051a1442060ce0d176a048c7018e0706e614441f383fd1c0a11240608c772352108c0cdc6db0ed2103a060ce070a220ff470284490246380c04280c1176a00ec02b807107ce01cc167814b02ca05846c58d5901ae538462081770db6382c3bd8459033609ac06642cf808e037478b80c19c0e14441f380851a2e383420383fd1c1238145da84bf01820b3c63b8c2d083e3e8214ec04d1bb503060918e03007614441f3814b13da31dc0b281611b16356406094e0824714441f3840107ea38245da8e050246345c25f83471c0e0b3c9eb8c770eea4604793816105390d1e5da8e051c12345c25f84c508a5048e042812308560e72091c0dd01e6013c08f8511277a362c1fa8e051c0e2ed42008e0907ce052c1a384bb09824f42008c76f0e0a0f3c00881228a23144406e8f731c11144606e84f289cb3c5c68b44c5887a10ac63b833f1c0d13067cd93d689572b9c3138e0e851312ec25f8e0b218a345a06ec0dd22ca0a2425284ab07fe445a144c28908a702141ce44519ffe382a06ec289010a03741cec45508f903761ce8bb507ce0a24042907b1c0a12b470484911c0e0374705845908f90ffe88985c481bb0dd425d8c75067e362c06e8c7687775184272439d851211da1a8d4f11c190d1e2c28e0a867f0fb4167429da0fa3562144c29d0512402c8b2430187da12fc167d03723510a7620f8491095a2ed4701803b053a0b3c7029201068e1db437191a900ce31dc06c8f7b1bed0b3e1fd84571de90a767018bb5010a0a746c54289883e124404282891b160b3c7049165075610ac5da8e07060246447024301810a0fb41ba8c751e1e382a167c491010a12b45da8e03053b035c14e82cf23224802167c0d7053a00ec03386dd0ed60d1c1cd8e0506de41fa14ec03b07ce0fec0338e050dba1dac1a34289851245ac146c4071c190a26295828908563c44253850485131abc77a8455265e3caa05ac0b51c1d09b61ff8e0c831b4ef46c54157831a3d9c097411387fe0e0c1ee40e5a77a345a067c057176902d635d8e00813703ac3664085819e039c07080e51bee31dc6c58bb500d600d402b82cf1c1e021410b80671b7a0f9c0ab8135269a229c04d8e0524020a242cb86c90dce17ac6f985a304da381c22486f281370b3c70780e71bee2ed40708c77010a4d3401a80cf00ce0f9c0894085859e383c5da80e51b16038463b80e71bee033c05c80b70db61b7436f86e7016a055c09a8e0908a6337c14680851c1a16d4315408587ce2ed402b803500d6480444e84ad009e4afc04d8e0d1c0237cc0428dbd007e413420f814b029e3ccc8e28d58810b15ec2cb841f167a08dc042428d976a04d470480350aa60a34900804f1c1a360420f803f010a36f411b823d0b2e2cf46f9428d87ce044c706413587de0fb47018e0d026a38120abc17d0776382c70483ef07da055c70140b581ca362c1a880b482af4f5470240b5816a382436e86e70db61dbc1678e0f176a038463b803501ca362c0738df7019e0c0414e8e05051a107c0ab93d30806380c8d28e0b067e02048268450867f053c18d415781ce37dc0708c77176a0b3c70786dd0dce0a34370872901ca362c5a4841f08ee180c2a18d5102aa055c8f3431b8a023562146cff9007e08dc11e828d1b790a761678e0f01ce0e0c14e80e707fa4d3a180ce0706020c6c7024301816a382436d876f059e383c5da805701c231dc03580e51b16039c6fb844927ae505495f84bb0b4a38041808e0a8637381c36e86e7059e383c5da80e118ee039c6fb934d026a0cfc70140b5873a381c05a831a873b039c6fb80e118ee03946c58bb5059e383c1dd845319be0e741fd8383053b1f5c9a740b581ca362c1678e0f0776033c0738df701c231dc5da845319be1b8439486db00ae02d4092827104da38046f9829d0356052c0a78d5901ea470a14ec0e7053a37da229c6dd0dce054c2608d1908a3327c6de8237051b0a346f943bb82fa05ec70588bf1c010e7670286e10e520b3c7078bb500ae03946c580e118ee039c6fb80cf016a0e74224889d1c0e22fc2808e011ab20d84856439d8db601ac95f8e01117e382c04390cb1a2d0b3e1ce8e09059e0c6a19fc2a121e50b3e0738df704e62ed402b80e118ee01ac0728d8b019e114c0be86f30ef61b9c39182cf19be054c68c829f03550b3e0728d8b02fa038463b8bb508a6039c6fb839d1c120cfc02b87190dbe383420383a724022e9ca789433070a0b3c2d743a7a3522ed21cec33f1c06039c6fb8273176a015c0708c77006a01ac0728d8b019e0fbca7086db073a382c229817d0ef50e7606780e701c231dc0728d8b067e380c5da803507de53845d386dd0dce37dc05b839d1ab2053c64f80811be608dc884439d8dba1b9c36d833f1c06039c6fb8273176a015c0708c77006a01ac0728d8b019e0e7495f877b1c0205e468b80fb074e0d5e2118356874f0214041823d029647146f9439d889a0d5e2808e06867f039c6fb8273176a015c0708c77006a01ac0728d8b019e505c7028451067e38241f694e10db61dec1a8c17702f235646848d16867f505c702845101ce37dc1398bb500ae038463b806b01ca362c0678401067e1bcc3738ba70513) (ReplayFast.packedGroup 6 0xd1681b8066867f10e423c852507790b7603c91a90a02060e0c18d588533021421a90f900f20df498191d4851710ac0c488011b150a261f38f1e830700fc66f815101da1b6c36e87110dce060c09b4287807e337c6ac8151176a03440428e03187e382422a81ad8ac211f20c1c03f19be054404281830302382c700845f15b2273c1a34189976a115401f8cdf010a035c0c486e10e5206b40a5815318ee08f604b801d083906b622a808508fa150c2a981ad02fa382a0c4c0d7007e337c01b8455010a019c1f3847a822700fc66f814d1c12044c5da40d5807e337c076817701a9052614382931bee02d47004113807e337c06b93d1187e382c70193d51c0a0fb490540d58e2a04da05ac0db207d027e22a854300f200fc66f8085007a044c6c58561031637a413580b5013e06240c38e011a2e0a2c4e780fb1be637dc11e80d50102052c0a4834f0251035670486e91f5a4694a588e02816b3824035845500f20a2406a8df701fa273c05a42898976113c02e879e822701ac227805d007e337c042817d01a6054c7c981ad04d61c9c6a687090326345c261937681cb00fc66f854301da060c0a880411c1215846c5908901bb1c943898136808300fc66f80ed089e12ec29d403f8226381422b828907ba044c70280e501ba010401f838522e63c32144c1131c0a09b61fe8e0c84a70b74031418d823e0134792416b80765382089c0e51c060374704803f0a860fa4089849102d6345c25f94190f2a1dbc382808727ae41f4705831b1c0d05ae01f81130a4a039406e84b101f2124470183711c120fa49de8d8b18ea1142089c04102d631dc02384e5022600fc06e8e0901ca380c1f484bf08de25520b5c11301ba38240728e0307d200fc237816b281a345a0b5c113007e11bc07280dd1c12380c1f4816b176a381c068844921da1694255411381ba38240728e0307d201040428c2d18ee044c7038423176a46a436d8769210d044e0428041185a31dc1e380dd1c1200fc2a1816b1a2e12fc089889d0ab2362c18d92c5211105ae06e8e0901ca380c1f48bb523521b6c3b791a51c1614040c64113810a01046168c7701ba38240728e0307d212fc84887770dc60e9a072c0dd1c120104a0b8e05230231dca588e07176a0a2419f40dd807e0374072816b0226380c02784ad06f640549da85270c1a1112089c085007e2ed40728c77006a0344035805701ba15842a984571b16382c0be81131c0e112c1b9842304a6356403a82990efe1bbc13686fa8533103c703426da51209ac14c80cd201237da129c14f09b5090683f9433070e0e142dc93950cb60aec120411381ba115c0898e0c848300e41e4416b84da0372072c085007e01049478dcb1859037606e8e03008212b4027803f0aa6156ca1c811e81bb00fc2b08d8b0aa6382c0be8bb501ae22741468e0500ba150c1f5803b00ce1b6c37086df010e1ca468b8c0121a620cc70083451f61010606e8e03008231dc0b28d8b02c235640bb803f0296150c0428bb50076035c0d687270dbe019c1f383ef2402382422b847b08822d4a06ec04118ee05946c581611ab205dc023814b007e021421e829d176a38142a180d7035a1c9c39486df01ba36f4a15821707da37dc7048cf916a5037680e843d1a96094c0b58df71be622748e7404181ca356406e8d8b176a0104701803f04823824256840116a610ec1de85930b32376a120c07501a2052c2a1808504820a7470283ed23521b7437086e70e5206b49e8817b1c16380422c8d5310ba0d1e6f98c9f1bed0a761fa91b8848300d4068841f0876020c78286eb1c161ca49e840e581ba01ec01f85291ff503760a5803f02ba3564072817f0ab215847058e091a421c1c389942080830104060c0d11769010601f80c11c12090468b8041071e052c2a18085176a15846c580dd1a8509060608e0900820e3c01f814b0a8602140798fff1c162ed42b08d8b02fa06b406ec7270e4a1b7c37391a901064804706841f08ae3f4a060c0c11a2e03745da818d9ab200fc2a183ef23521b843949089031903760a5815d1b16037470283e90482108c7038bb51882048e2808e0a81bb05746c580750082052c01f8543010a037404186e50dd61da439481ad015a05f40bd8e0b1c02118c2808d531176381c8ff94d081bb108c06e8e06818301040a5803f0a86030425e8e0b024605746c58d430e4a1b9c1ab8082824700fc03d85590aae333c92040c18082052c06086eb0106108c70380dd1ab205fc36540dd829614040ae8e0b1b1631045da40c1829600fc2a18f270e5241f46a18d5902ba362a01fc51107ce048c70180c1007e052c06e841f086231dc120c041176a06de8d480d12149037622980c0807f0304042803f086230b201fcbb518ee030422a81231c0614441f38085007e0ff47028371036e11f402681e10a220f9c8d486dd0dce03440918e03008203740f38b49083e3fe4041926b046e0cec2be8609167a37cc11e82190e661b3a0dbc0d1010a36f423e841f1ff2078c935403f8a2231dc0608455048200fc07a8d59003200ac28883e723521b7437380d10246380c02080c108aa021423e81b7083e10bc6fb8ff9010608f411b814f1be607cc6c58e431d3906de07a8d590a220f9c8d486dd0dce03440918e030082030422a808508fa107c7fc8083046e053c80b81b71b15)) (q (ReplayFast.packedGroup 6 0x3640088e0900871004860401187da12fc03380110db500f68c0804b19f242e2003c00702fa0104703803f19be00f47018043010e028c04b83e707f62ed470280d700ce1b7c15f4097810e00f470180070082381c01f8cdf012e31dc069842307e61b940678124812f00f40578e052402025a057c0af0145025e043803f19be00f47018043000e05f40208e07012e0afc36f8067176902be042907f003a115ca5b84410eb24562051c0870082381c01e8e03000e112c0be807102263822050c4572059021e5da8087000e02841368e0509760a3470440a1807a030401f8e03000e02140508e0508ae41fc1f18385015e537c3218241014502be23c91b709e5028e2af94df0d3e13da050c0a104d60104703844b21da169445a80a2810f028401f8cdf007a380c02180411c0e021c68b8bb5015e0354702920106890356135808508ae41fc1f180292156383470085b504fe383a060cbb51c06001c01f8cdf1c12151c24a83ef12ae4ae44a940af807e337c01e8e0300860104703800708960f9c03386db0dc21dbc3cc90911c0a0fec70485472331021e01f8cdf22ee2ed479386e10e121c9c050826b007e337c01e8e030086001c0be808500ce48041f3845708fe150c06081ae807b001c0be803f19be00f40438d17015e45dc384872701ba09ac05080d481bb001c0438d17015e00fc66f80eb0082381c225817d00e2025c37840af89860392043d4171c0a02bc6ac819f01ba01047038087176a035c02b83e7007a001c225817d00e2163c37985430efa4bf484340dd81f6064c03a803f010a09ac066845b1c1e09cc13f82791bee38046f991c5237a48a2057cbb501ae00fc66f8057007a01047038007089605f403891a30e2e1c44057872304d603560d580c1853642cc6fb40878182356403a808703262ed40208e07000e112c01f8cdf010a015c01b80d700ce1b6c3b78769024a09ac066845b08ae383c7028375282a18942094087800e00fc66f8d17176a00dc06b80670db6021c07240c1807e035466f40b5806e02b6a708fbd1aa100f601f8cdf0296054c8c08c76800f01047038e0b007a1124702800727aa380a003ce0b01820104703803d089a383c05a8e09007e337c5da803729c21b8439486dd0ed61b6c39b80ad088e021424a83730736107c211840d18ee482c0398d59032e001c06680fd1be605246fb814b038a472c6de40b581ba382201ec0c11c1200f470780b501bb04d45da40b5807a383c06e8e0102f603047048e0b0082381c038803f19be02145da803701ae538409386dd0dc209c413d86e70e5237dc00380b5032e31dc6ac824f029a30fc80e8e02816b05ec01f8cdf02a6346405a8237214637da01ec0dd1c0205ec0208e0700e200fc66f827f025231dc01e80d302462ed4093c057024d048e0918e030182382470583e7176a0fb486e8e048253048c70180c11c1204a45da808507da381421e829c82530374700827f02f601047038071007e337c5da8057006e035c093cf7d29c1048e06e8e0104fe05ec0608e090082381c0388113976a03b602b83ef01ae3df40b540dd8182382470580411c0e00fc66f8085033a11644e98df301ba380c021849506e62ed41f7816b0db61b743b4876b0736108c63b807311761fdc70740dd976a030470480dd07da0396a0b8e0481bb035c01f8cdf006e382c0ce808508b2274c6f994e10dba1b9c06e8c7702a6020464f82371e9637da06ec6dd1f161b6c39b803f19be00dc0ce808508b2274c6f980411c0e01cc80e9181117608dc0a58e0f26e6003c08440c180f2382a04bc0d7176901e60428459051a336a020c04101ca030463b80971b1600fc66f815300f2380c02180410312107c5da9201036d030621880c081ab482c5da40c1812e362c0c48040812f0104042809718ee115421881ac81471874707409780f2025c1f38f1f2401025e01f807919be025c6ac8151176a380c02181b7083e0a1a04bc06b007e337c04b8d1701d6140470581871a3a09ac1a38e05113a130c06086f0813f0e44261870f0eee424204bc0fb1a1501e6020845508020a2a020c0971c16028c6ac807918ee38242058085176a027c06c8df708aa10c409382b31c0a0fb406a814b28ba010206ac4bb007e337c8c080ef1c0612541dd91a4812f01e463b8431012e007496f409781ba380c27e803f19be028c6ac80ed00f231dc7048085012e052c83886fd0e2203546c5816722624fbc09b817f0302345c70082fd0251035601f8cdf1c12028c6ac80ed20e21c0406a40dd80f20a6463b40a380f231dc04284550862028c0a5823c8147021403c8c770862115411e807918ee1404705843108aa38240af8d8b083a151c01f8cdf06de0df41c18e031c0a12541f484bb014501e61a88e0b063601e46c5803f19be054c076817701ba044a03cce0900f22ed41448e0507da46a40c1840b0376048a144c40b0376382c5da828905b90d4620581bb976a034404f412784da517a072c3fb1e3d027e7038e09176a021422a809f08fa00fc66f8037010a107c218842b18ee380c1f781b70296054c0a88d8b0376356204fce09007e337c5da809f08de10aca188e0307de12544a9409f976a02141a881270e764d3c6ed83f50566381463b809f01ca35621a8ce09007e337c01b8e0307de019c36d876f234a38141a3c38306a1) (q (ReplayFast.packedGroup 6 0x7c449c427b84d614649a188ec84f3145c98d416b92560a9413a826b0d8a13ac0b581ef11da38ac4978603160909d613586c50cbe198449b8931145213ac7b1803906aa2d445a78691039509c6057894c84db1494a3d947284d709b449b826b0fd61b4c49d861916c509b649e826d127609ac3f586d30c3212ba136c3cb120509ae7ea893c84c7181c3d8851707322a047ef4193854a064a127c0af09f1092e2438f7109010906670893a843f257412089070c32087c48e804b127d087e30c8241120e0a8410f84af0fa21ec4a2989590496256c2ec82ab09f5092e1208907095e1f643b387d11f0a30e439c892d043a26a449f42418bf2087c49f82a50496256430c82408497092c49f82a50bf2087c2ec895b0c2e18d43e987bf26022474126c1ed1bad092e49f82a50bf2087c125895b0c2e098c31a87d30f7e4c04188891c849724fc15285f9043e092c30a944912b20906992863503c21f3c7728dd70481092e30c82a50bf2087c75386350f9e3b941888241a5ee2472089c5ff0225087e10f895e847b17e47ea86191191087e49f820f854a126a0e5c6c509d6072a0f7c65103970ecc35041c989d64fb20dfd48514fa06fc08d82cb0aa907163d88d230f9a161a0e1c3111719070615c8327175a4dec79281cf23ae051c0268f96837713a42fd41b78d8a33ba025c671009504fe012813e835f0dfc26841ad8a2e12720c3c337030d06ae2bc8fa68353009c416419b8bf24b620c9c6030c7506261769290830f181488641838a2e3ca20c0c5f91f0105fe8b281ee82f741b457641778d3e0c448ee805282d70ecc3424139834e0f32091c67b06222a82074c31115962cdc9bd80e585f60b5a06cc6650d060d7c3f740d5874647e2045c5610b39011e01a913f0bd641b415d82d5062617a496985970b2a309a01ac177057600d408d9335008e3c9494e82ef0115011e01a814305764cd408b811b20da0b4479881e513ca4c0c247817b0496060201ac177006a006413a804f009a011c06a81931c9e03bc1c985eb180d035601a801904ea0634189804d02ee0aec6ff408b89ee478201ac0350116018c48b894f132a3884494408ba74a00d4072808b05a205dc15d906d164a17a406a802f082a4d3a06ac03501ca41b49d2808b05a205dc4278fbe81170aec83680d51dc24cb201ad3a5006a3c9418980d5222a022a06acf2503120c4a045c0351e4a0c4c9d28177057634ec177818725a60722040c0d50116105c1a74035846e4e940bb82bb20da0c5416881ed03ca17ac5f78e5301b2066c7ad8255044e329c01a818320d600c456a8f5701d235c469c817f02721c5c375808102d6048a0c1c5eb02ee41b401681831f2e08249a7419b85a20aec836910b065a03d4018824b269d065e9578337180a1d7a0c9c61103524f8c134418982ee0aec2f4929111b1061e0bb942883070aec71881771bf5060615d921f0bd205f685784f71d3d05ee0bd82bb13be44920bdc2ff06061dc20bbc2ab02f63c9412681770a9d05ee1898177a076402407390b30b6649c20b6d03b283505ae2b186c71dea11dc77d8f2a82cf0c4433d82b917a2422a0abc63525621f3a0aac61b2549054630c84fe815f13a427680af131213340a6815102aa25ac30193c50f4a1ec40e594851fca13c44c74155829a0eac7f24151815e13b44c084e90a6626220a6c0af09da13a44c48981029a1e8c772946d1329053605784ed09d213349e785491311052620f84b6815f13a40a48987099a02ba0a4c4cd029202bc4bf4149899a199434087e31dca052427484ed28da4bec681848712d22644031832f073e426c8354149899a144c30186650d0235543d387e50fd61fb429885330f061b4c3d49117107a20e431d906308160d8c21381551a1d04de1529494826b1ec43de41298bb218ca092cca31d262fac6d18e971c5e3934744844b02fa467a091cd71098e369a089c21f0b6d03f65fd83ed1d6903eea658be281cb00ac82b40dd8cd60f0a06ad0fd0cb2514424740cf8c32083a060c4e90bf60474754802f03ca38f2057c5f90c322342051c3411eb9028681182ce813f520444040978cce1e6c2d5408787be153a042cbf1042a395203cd34117e1019e8f1800680bb0d0430c866f249d012e19b829f0686493a021c5f90c0a28fa020ce791842085c6f8403f84562ce467f401383da0aaa003c00704da004a003c0071b1600fc020804a807f010c01f8e03176a001c6c5808507de4064704404180862ed40038d8b008246a43fe8c7680830104703844b00ba00fc70183730335017600980850141010e22b8012807f505c009c0071b16004c01f8156807b169431340139a2e38140208e07007e337c5da803700ce004c02193d68027019c01f8cdf176a00dc01e8d1701d601047038e0506ea112402e80071b1601c41f383ed1c1238340e18e0f00f2382c0c3839100261c1c38781c10efa1ddc20883d523fe189437880d901a237dc63b824f255901e60038f111b15019e68b8e05098612fc70580791c1100f601f8cdf1a2e03ac0208e071c0a11240038d8b007a380c900809f009742a470540438eea1ddc79386e302da4dda01ecd17083e381401e8c77176a0104703804306023822021c0070086362a01ecd17083e01047038e050892001c6c5803f19be46040af8d5902fe00f46fb8bb5006e) (ReplayFast.packedGroup 6 0x1fbc3b3866503a641a491f89bc829b09e40e982370afa19fc395805511e60cbc01a814d22d509e60e9823704f20cdc199827b0e5624d479c94c284f7271c4e289c284f3079c120c6091995074e0f1833b0c121cf428a8fd50fca1fbc3d88767250a2b1c0a4c2411fe101560a481e103a6181c13c805506762b8a02ac279029207840e98055138e0cdc14f8fd5030a1f9202ac14903c2181c91880630a26015439e899d139619f47f34279829207840e980630c0e48c413c89a1134a199428980550cfa33447f3899c84f3181c0a481e10a361cf419c890483a7107c907926503a6268c50f82a705be107c32e836d0ebe2bac3d541d38c16107c93281d284eb00c45b5945081b7035c06d8bde849701cc03b8075063247ec434424593921e4a11ecd8d16160b3494a41a5834a4212111cbdd179201020d6c20d01964f620d2c4632162177478e41a193f2191c0d641818692366a085c5972359023e04781a1030210142fe810b19963f543f18ee50cca19fc24d916f06ba48aa047c1a103021334681914d22ca0e3c04780f5034a087c33291b112f608ac1d4884e834b13348a6818122ca023c07a804f1a06042c1d083af0062069438680ef03ca290c0e9d20f199506962669165071e486c0d0c181099a3d1ca569165043e0ebc4c68fd50fca1ec49f69165229a013c68183a1011e03d401883af071e03bc0f28a43276506062668181034a19fc0d087e8834b1334243916522d638ac1c7821f243625ea0c0cf47295a45ac10f410b830213349f6810a834311bc857410b899a19fc08581a115d245940d281d309b22c9c4f883b50a362bda0e9c95913ae0ed456b41a580c6133433f810b03422ba48b2838f229a013c24385730d4e3f543f287b10b02161c2b381e101de0e9469b85d48343042c26681a10cca46c41c7916512d9068608581a1041e137a0d0c4cd22ca1f7428d884d076a292a085c4cd021619a40c0916522d60e3c1d7947d23624f920c0cf471faa1fac36986a725b1042e266810b047a27c428c8b0e8217340c8a6848722ca45ac125804f071e0e841d780ef09a600c46dc81d30cc627bc3538063236218e40858b2a82b70a944a4410f892a043c27381518eb61c0a0a7c31127c2014a09cc2a1054a288a099c2a1142d049e07a90e102ba063208cc1ed05a503c615c8f6713b6387a070c5d9289501fe3b981c280fb0a8402bc8e9120a069c487400f866a1454299866f0a86046430181510c36187c3108057100a3be495187f50ff6284c7a984d506961e3c3c381a51a2603840078133062e053c46b80f12142120c205850c801f14cc28a81190c06150c337833502a2187c3108057100a3be45098f5306961fec3c381a51a26186c26a871f01c24a8c3c7814b062a003c850842902b6102c0768eb9293e132c5c4848321d21432007c5330a2a046430185430cde0cd420f813902a2187c3108057100a3be45098f5306961fd47dc87fb0f0e069468984d501c2052c18a807d00fe049c0078b8921d22e42078c4cb06f21932007c6f91f3e1cfc00780f104460c82070c41f1a89015e08c841f0a86351419a8119083e180c0a886210c3e186c2a1866f0a66145409c847707ce015c5a38f9108ae11545aa8b5706ea4734a0a40578a8611dc1f381a50342015c22b845516aa2d5c1ba80711f5d015e23b83e708fa47240708b4d167e2d0c02b91a90dbe1c620a8c5330cde3cf209cc61920423514a378b5882330cd428a85330cde046432f86011df240841a09322823304e419a83150232054458d8e8d1599054628a85330cde17e430c946d2042203c3308767157629640d38368823304e413a898f0272046428a903d12b213540a886c106822b3209cc119066a14542be813907ce3c240c085df1452189ca12865504f2186c97d8807101a1d443c487a9048a25d430d85210a66150c2fc8f8704f619ca13cc5210bbe50942b386551e12189c19a85150a6619bc2a1827923d6201c4c885f9241a1eac13dc40b07fe2d6213ccf091452186475e8e8d1d89060608c81391e120f9c2be82751326186c97d8807101a1d443c487a9048a09d44bb80af1cd104e608c813906820d2413a8515043e13540a884ff15a622cc762820b14d104e628a86c11fa2203c3b384cd099e135493a8e69155104660c08139023106060c08d891281060619a8515100e203c0c0876724ea2ac208cc51502322a9c26a81511569046613d8119145209e45778e8d156509e613d82791452258213dc27512d509e619a85150a66133c8948789285a499c2fb900484eb145426b4119a5f620243f38d9312d60f9c30d8515066a046497d88070ea21e2440687a9048a25845148964848b0cd428a8533099e121412284991dc6152a120c3370c121d0ca4c93ba800b01d403b807329020aa400241f18cf23daa0c0c65f20a905ae49d892b02d624d415286190bf218d43e78ee523d624ca0b5c26b0d8a24ec0b58f63123200e4338818082d724ac0b5826b297a531449d86ab09d613bc498821f12661fe40d1893682d709ac0b591dd127213bc362892b1ec600e465b416b843e09ac0b5893703e224bc1ca893b253e145c28d893107b623b20f8c16b126e24ac13586c51dda240c0f1824082d724ac13a826b0d8a20ac152816b126209e449785270c1a09ec93489030c0a3a3c8d5861b0072))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c087d12f1161038e038806f0bfe02b62fa863f0d590036001808d015a003405480b582c24bc2006c0ad001a02a2056c343200d02a6443834111050036035806f06223212001c08d001201ac67a86f71f8e0a5406381410a063b2c33d867902621174423800d000602a435d8c790b4e32a2054ccb1197e313c2618a52801b00240b0800c814b186c423408d8012029437b8009014a33d403682950466032c01781dd1cca211c22e80a9016a3dfc0368d75011a14cc05640b59efe33d403680b50b4e1aec6ad40b59efe01b435d8d72815335fc6ae85a71af102968b09196814301b4035806f115a24d443b809da2861d4c3a28186811b01b4038806f115a24d443b88e1228617fc8f285f280230c4462c4009811a148c004814302de1bd4034814318c201b4037806b18aa08a40088ccd0a464cfc0b74011877e44f2004c009011a004429180691dfa05c463080e308320292008c06907724e1c3089487027a2eec008850308324c0c3468edd03a23c6a008c07100d632ac66186bb0d6e1864036806f11364d5c4584009813a148c046806d00d601bc05080b5001231549d08c5b002202a2004c09d0142002405ac1e700da01bc461893512de180c19891430cc241e2050c0a1115902b64548341113102961689302813b023404e852302de20fc0c889e6813b002404e408d811a024c29180a481530d0444b40a5a2c24c4c9c640a180d201b403788a1112a344c3c08fb901420c8c44340a1a5e2044412f408d80da01c40378143011a22b44708935225e47948a1408d8286024c04640098012050c008409d80da01c403788ad11c244bc3e587552286050c49a408d80120046036807100d601bc85087811f7209fc44d914311610026036807100de2284462912f0f961d540a19143112d00060a580a500da01c403785430d8a14a400094872686002421f82570022359c0b0815f19d2365404680a107ce02d45e5408d89de0ecc16d40118d8a521c883934304ae068c036806f2262004427e850127ee14fc0958d051aca01bc0368d6328be47742778d0d0c4e35a46b584bf1d7a234c46088d5092a124c45e40118d8a14a421f808d00d200440d8830d02be29bc0178b5a802314a4362856509de517a004c6c5290e068c038806b00de00248cb940b220e322c0a185011922342462384c31152234c44c88d506620d042f7861907a10026035807100124d0c12a8c7104a2326c0358071042e2d92004d34304aa0944294806d00d6002462b816f18a200446d8821118a500460d981b1044e3532004c1430d8a521c29481a31b6204f4281850108c2448c684801121c21594275845500110046362948708c236c40d190290012032c20d81a904690026883806b083a0e2c847884700060024008836b189d004603584c3197e1aec65440099152234c44c88c111960e6428b88208007320466485a71975000636280010022000c4518299106e0022006d37d04660af416c4009a5e20d54035806f07660b6c86f937d009200e4643400380024d0c29486c500060ecc16d82d50ca61a7c2ca90df0ac24b02001d3430002184c4b1809d0a521b140948003001202848a88172801300340b840038296000c05080088007189c038806b000632d46608cc3092a3af2050c5290d8a057c769881a813b02a41de401180024774237801125564074294807100d601bc0b981b3191a2d948eb80a118fa085464d4011a3ba11bc0e4884709de0f9c00092f12686150c0a5806b00de0044001809d015a323c3bc8631220e31fc66385a7197102b62fb806b00de02b4644877918f607ec41140ad80d601bc24a8871114a223414f8343032d0276038806b196a043c6604011a3ba211c97891591022208c0c0816a80130274004806d00e235ec5c78cd50dfe35da000c0010022046c08b93430d8a01c4035806f01520ef41e1843308860a646468837172902a636285930b320ecca3c869e8023046c9a185f7000200440548161015a0574155813282bb20bc14f881c826701c40358c9719362d7c1f59107193102b6035806f113e21b445c88b7066e0a7ca488220815314a4036806b00de02a40b78c5516ba06cc3bc80a118a6085462b40a980024d0c1d9806d00de02a46728d5e815301b40388d6e802300049a186c500da01c49ee8011076602a405684371add02b6294856102dd02a60b0842d00e201ac0308c9a80234f742a1814b00e201ac220801102ba10bc66080ad196a0fbc5b2401180da01ac6318c5d16ba315c1f78132800311bc36284ef1ec614a41f381170a86052c8ac800102ba159428080ac8003027400080a9014a01b4035816f18c2318c5ae905f1886441c0088c5e815b0004052807100d631ac0568b64853301c4035806f10f622bc4728187226a44ba146c8650ce24d5a145c89525c2220a144d1e5225d0a1e28a851310b509fe038806b00de4284895912e804b00940168e1f184909ee13d8993038609ec4c98dd725e219ec18882b903d21054544427b929609fc13d820f148d09ee4a58fd50fde1d9c95b894b04f608ac0f08fd50fca1d0c15c831d064d09fe1e5827b929609ec56f899084f7083c59a427986621e320e9c2bb1c6105360e98fd50fca1ec413c814d0c1208dc15c85bb28cd074e0a68279046e19fc1898538829b19940a681d304f648fc4e6427b9faa) (ReplayFast.packedGroup 6 0x197c067861111fe1ed400c87db0672253a00cc9950096263c917825d122e033c47f860105761aac28780191e26253c28c82a50fe225dc19e8225084900669e7801903cd012e15d922f129e01ac18989290232012c48b406b857601ac4ca922f129e0a94982899300da25ac969867d00de245c19b848712ee198428b8b3280df15c415d8119228207b4a1d94070dad01b64a7806d122e26547108929011248bc4a7806d122e23fc03789771cd21d5c057803480df198428c8e8e80db01ac15281ed059a48bc17088ff12ee3d845ff406b8bf22652034c399038a1f440c94019932a00644c7801112d6033c53589170a1605aa00cc11b17c21a149b193610e920b2c18985970946289415592d31619004620f922f132a214c4c7856b27ce257c00c89770016004200cd22f132a145c00c839920b608748a4400ba90a29f4165800a803308f491789950cc201ac4b5801900d2263c1cc9133253d01a60f6806880d705ac035898f059a245c1998b3280d708ec067891680d305ac5f089770cc2145c09b894e803305ac48b82a106661f541104011931e245c4b580110b7a23fa008c917132a078c29c8313129e0ae40898c4902d5002e112910f03ca09c2004d2cd058e087c07e83ed17463702000c00b00020024425400b8002002c4728fd50fca1d0c09483cb10f9003633e80f7071200c2005c00100e201bc6da8fd480133f54881910480030004038806f00121d043dd810e80130004005800910d60cec035806f0c0a0a8412440018002002440e40018002208c14f806b00de0d0c30281968003002c19c800910a20004034806d00d601bc33d82a3030e0aac3a2876306ca0cf418882b91ada0c2418381c121d1002e000881680130024000807100de002c006886305120042006c06d00e201bc28a800d02b21c7438d87c11f7244bc8a1889a801b2144038806f112a22c419a85ef1b1e0d24054824d115d002e004807100de002c89787cb0f921d543c3800d00320046000806d00de215c8a18858801b003442888a10b8e22b2006c07100de44bc3e5875510a201b48a189350b8e225a005c00910a20004036806f10c6226c45888e122861d4c3c280190b8e2312004c23710a20004005800d0022020443188c511c20ce428d86030d8a14748a79269189603a432f800911250206038806f0bf244bc30c8352803301c4035851b084d004614380190bf209fc008885a8033218c462815921fe344a008c07100de0ce40ac871d0e421f04056400d801622c4450800110b2146c038806b00de44bc3e48787084d002e428807100de1484308914f001622b4458912f0f82202ca3688a88017214429080010c22453c0058655091a121c0f3800d11c22354299866f011900360f3807100de44bc30c87c11016003419c886123d6217a006c07100de44bc3dd85f90bde363c3fa833d0cc234ec6f688cc801721442908611229e038c0068011001619c433688470122198c320863d10a21484308914f00d201c4037809d03ce412c050401190a201a4036806b0056006401682c9028e0cac6e2916901020042005c00d0a6221442908f130c22453c034807100de02d40f380e3001609d469d8501064a50f47a88e45013a0292071c52108322a2c58940b580020236038806f011a1f0c897408d90c623840d380e2801b214429080010c22453c2828507028a023405a800d10c623840d3851501c7056439087ad0a9902d629088510c22453c89c8505083201a4037863d0c82198c3368671108e024404e81e70142186431140a190a20004034886311c2224c0ac820b0e4236fc472408d8a4200044288611229e44e4282841900d201c404686630cda19c435c8847012202740f385ef10c623840d3876502b102760058b6b16290246428800100d20ce442a92f11bae0134592408d8a42141c0a2850510a218448a7800d11c214cc46a400d88321484308806900e201bc2fc912f1c3a18647c2833d0fa234ec048800d16e6089c8be8636801b21440008611229e024403591ed1f3a18dc1b08c6c801702443088521207a498c1db947121ad0026152925c8007452411c8229091e0d32000c851000200243c9800b0622002c001806d00e201ac65280b51add002e001800900e201ac0378355001600344338883068638cc65582a31f063962006c009001601b403791430eaa203c00688911b12223a006c06d00de450c3aa880f0ea61d140068877251a21d2006c06b00de061a005c06d10d62254456888706663f3c3aa880f246e22a2001c00900da000c298800b001a21ac44a888706663f3c7f69226801b002c0018531001201b4035806f001a0274145400d80da01bc14688668017002c00185010cf601a4036806b25e2044418882b91bae31648ef884f1eb5002e001850100da01bc005800d0622357a006c89500da01bc1aa888706923582005c0030a0205ac298806d00de4d5c1a0866d0ce219bc6b08355033a0d641478d5f1aae0bc40058d04800720a4037800d000602340358c9102c202849788355110e0d2471b40a1801220741a08130801b002440e800d00e201ac03780a1112a061c3a08ee50f76455444d40a180120284006806d00de0ccc18f87510ebe1d4c3e087450eaa045c0718128826301b40378333063e1d443af9068825301ac03781871161045e038806f0a8a)) (q (ReplayFast.packedGroup 6 0x24c5c18046807f01340b484770053157c5a9843f23290096014803f0012007443990b51ece00a45a980bf165a009403d819f0a5205bc03a85530a86044408d814b01a601345f582b90032342427b867b166e048c0e190d1046e0794649800d05223a4413989ff024a012c5f28b7f21e22fa2025c00107d6484c69940299ece009408d8009003a13cc43940258052002400e8025008e2eac866807d1659011e0128f670012007432590b3165a01f42f291f101e20bea012c03f003a00247b380250cf62cdc0e580e4807f002400e8873216a2d4c2ca864a8053002400e8873016e032c0148b8316a61d6423d8009003a21cc2af82b9045e4de456580248053032c05b847f019602dc004801d10e62d4c3ac847b00120074439855f1146048c012c5eb0c950026004801d057200fc33e80250ae200a418882f5246a165c9698edb0456011c0259493094e438c166809f0a6a11b4161404b804a00fc00e867d001200a417a84a9246900a62b8867d05724b4c7b382b91db62eac25390e3216a31142cb906d29020aa41254025807e19f4004801d057200a4012804b226e013c0798797094e196c0328ee08097012c0144025804a012e18885ea804b014433e82b91db6042c2d680252502033c0184029807e027400e81ab0cfa002415c8edb01420bd49d185d121ca029422d8fcb067e02f40488983009646b401440a5807e007400482b90356027433e8edb01420bd49d18f07009600a402880dd0781012e32a82b90095028674c8bef07da3a7c78382d4813b19f415c831102ce3c644e084a31f6e196a01fc03f03860ae404e82d9057200fc00480a105f246b406780df1fcd02867b3809d807e1794004801d0572027418182f51db63a645f78f070159027601f85e5003a027474c8bef07da37442f0409d801200fc2f282b905f20b4476d879724f6046c21d909d23021b1c2358473056a236201fc009013a028405282f501520b4401f40a9813a002405080a505ea3e6415580a90b222362054c0a505720b640048ab705f207a416280bb0255029615c82d5003a027400480a11d322fbc1f68dd11d3d02861888b37182e03cc978409d8bd2165c6eb404ba3660b62004c0a5062200242f4800901520294188801d057219f4025934b013a4b8c10185b10141024676d80908143013c15c8e411bf10276188867d05de011c2f58fc30ae23f142eb4091a0d61e5a025c0e3003a0294054800900960ae4887867d06223b6c3cb822b008e027c29a92810dee0b0a025c04f0cfa012c758811f0ae203da025c04f0cfa0ae408a84a700960c3ca408ee0809719f415c941c8057015c0a69072801302a40528311003a0ae4004867d03563b6c01482d9009e503c835807700e60aa4019881e80533b6ca24934b0f2e49ec835861119ad002605482b9001200a425682d88053002404e80a4801302a405283110572002417982ef020a451488794810caa0e0416c804f022a41ac0ed8d2f022a0e048c0948124f610ec1338035055e0242004c01d0152029418882b901c6012c187864f01fa009c015802f005203a488780b70196028400440fd81fa04168578e2281fb443c47e89d101de0042074c027005e00a40ef910f00124e7c01a82308013460493d843b217e4274004903b01ce0ad2025c0a505720bdc0258209004e00bc0ec91450051012e05280e303120bdc02782b9017a031c0ff8edb0a6a41ac01891712176012c07c90fc81c70ddc054c0a506220e3c0f080a90cc619f40718011011e49345cb898b02b60552071c1ed0b32029418880a90cfa3ff417b82f305a20aac07480e3268e125c23b40e9814a0c445a984f881c7007485f80088153038c2c88051057207a405494811bf102a605480e303d2164402882b9061e474405e8df881c702a4052831100a23ff40718ef720ea06bc59082ab011e4b32071c2b9235a033c06fc1e500d64322054c051057202a484580a9014a007406f8051062207cc2f581aa81bf029405480cf05a20ae40f28ea1057201ac188908301bb372c27c40cf80a2009c90e81f30c22361a054c591003a165c2e68591003a165c9d18205244618b2052c2b9014a19f490f83090406520416982ad019e02a42c5810b0b2212d459b88da819f080c33e82b9055a02a4085817c81530ae49218024814b007415c80a906121f7c182867b23ae442ca3c80511ffa47440e680bd016e031c06580a51dee028401694b12762033c27c84f71ba214942a98104819f004405ac08f1d3d02a605485e9057202d2054c2b9015202d633d830b1eea375a054c2b901520b4a056c3ed1d3d02a6054803526f502a615c8f75003a3ba47e180a5055e4d3a052c1190eb20cfc35a8e9917de0fb474f855f09f10286335847a813b0c4427b40298056006c06e92d4803b41fc1c2801d005a00a415c8ee12865024600888d901be17aa046cc1f03ad022683390ce81030d54796808680e33c94100910a80df1b1427581ef22e501b61228d1480d70894424405da1d61072025c42b2769006612a8b3c802326540089133129e05ac152805d1301004615d804b131e2654917856b04ba245c00c896b27ce257c0088977044a02bc4c091650cde0e3c1d09211253234ea008c01912d6012c00888ff0a3626544c786010cbe51943d98feb129d0066025898f132a48bc12e89170c02) (ReplayFast.packedGroup 6 0x1d40159099000501d603a8fd50fd61b4c4a1833103362a7203ac2b900aa00ac3f980470c023f543f787670fca3e143d8865d0f56250c898807524224a1421081e11f463b04720821d1d7a0b0c7cb407581462a7202ac0470c023f543f287b10cba03bc0f0928500aa4fac3d54055973a011c3008fd50fca1ec407781e10b06159c8bf802b03d6079413d867d1749011e032846f065200aa020c26f027e00c2015c0470056010433f864904d500ae023802b0cfe0194050922b21cd00ae023814d0a8600aa023c0471faa1fac369805516c6186409c40558936288a023c055008e0d0406c4047808215f45088a09008b0a94061402b8056018c01d8fd50fde1d9c3f586d30fca0ae4022894304c62502022c04100aa011476f80a31415011602082631dbe011201dc0b500c900ae01580650076028427480ef03c2011c7ea87e50f6223e42c340478afa2baa01dcfd50fca1ec4023803b1332514c4e6403b808e3f543f7876704a6010402a803b0146265a01dcfd50fde1d9c3f587350fca1d0c3d8860903c647d49578bcf1fe20a7c04791af0b06061412382190076035c041856d04ee1cc40fe40479faa1fbc3b387e500ea052403a8fd50fde1d9c02080470a32011650680451fdd011e02380759faa1f9402089430a3201d49758a0880eb015412040479faa1f9c056402b808201542be814d143a24d40158e14808315f402a80411486332a020c0410f26079c04f8fd50fca1ec407787b72525010603a8041008e027e0508064808f121c29280630afa03bc0f0809f0cfa3f543f287b100ca09ec2b78d0c808301047ea8047121614644cf866915b6269a023c05514b501060208fd50fde1d9c3f2874312864abc19e8bb12215010602a857d00c60b049bc86091faa1f94a1680631faa199456d804704f619f47ea87ef0ece0b044e692b70081015602a867f04d653149e64055818a018c7ea87e50d5601544ce82b90f62037416c8107047e251410794b481bb078494294b4818b015433f878b14ce1e7202ac6a90afa19fc03280a1018a3f543f287b100aa093c0df40c58cca019405086a909d21a0c8b293ed0fca0e3c06280ee819f0a84061c665234d02fe30386d8816b13a49f6402f805e06a2001c5230286452473b89e509ba089c001853d137e4ca41a740ad8cbe4b2a054c4a72125029615d937b024e4e5a050c0af22d5027e930907480d71964035409d8cf61a7a04bc6790d8a05da025c04b1e810246083825a811f078c9bf40538012014a045c46f00c9014630c92850f66014202ac055133501f6993800880f741b415d937b1e4a3edc649804d0032375203ac08f0f150196004806280b71864028c7c510124624271404f9db63192025c80b0da64bba023c61b0ad2180404b8155042248c201ac2b705cd00162b8867d000a0ae48a24005806a15c433e867f0456002415c83cb03d221bc2ed802905a213d43f480051bf100d601a833d0ae219f400485db00520bbc9b885ce806b0f2c115804700123c2443781e9057215c433e8fd50fc63b943f2865d006a14746fc8ba50daa26c429887ab24e651f2023c0091e12470201ac2b925a6002401482d11e1214a496d90c7020634244278879070a00d2020d2f51f65000600080ec807f00047c94035840a176c7e58b788053176c01a802908b615c402f40358bb600a42e483d9269e0a0c31640298052176c78485710cfa173c5bc910707f60fd478c92dd28024924a20877923f62e2c5244029805200d42b885db009e4e8a01ac5db005218542b885c9000e023c74f83f70b362fbc2fb86870fd61b4c10a86348053176c5bc83fb0169009615c9002803b04445604009843e00740048025062200fc02384cd00960b445a9855f00a200a405f803501de030c27b40358c4e17a459c8040805302fc220842f045e3bb4014803516421a1c3f18ee500b633d446c405b8c4e179c02d8a4714464cdc50a4051804a012c023803f16a602fc2af82d10622002400e805108d611042178eed005200d423681ab0066017c2bb806500b621fc83584f680cb170446c405f8cfa4e8c91c85cc80a319f4012804b008e00fc5a982d10622007415c803500a2237427b4051817e15e42bb85710c2617ac4da86bf0a6a30bc130404f840a3f2a025c0250012011c188805f09ed011e0128009062200fc00e82e5008e012c601804f257242ba027c2d124fa1abc35980bf009e2f5a025c009003a0b94012831100960b4493e86af0d6602fc730804f8bd608ac9348a248097002400e82e5004a0c442f58009003a23dc15580611cc1011e004801d05ca00941888047009e17ac47b82ab00c2012a027c2e505a200a493e85eb02da183c1158a25009739845ec404780120074172802506220fac1f4804705a200a493e85eb02da183c1158a2517b5011e1f483eb001200741728025062217ac47b82ab00c22f6a01fc0250622002400e8047007e0b44172804f037213840258e350bd623dc8738056809f011c004801d004a00fc188847705ca17ac2ca84968097002400e857e807f009418880470012007401f82e4808f009418884f8807f11dc014c2e90bd50096004801d10e600940458b98804b42d47b3804d00120074439802516c205a4014803f01fe046c279403fa16a002400e88731ece00945b0803f009a05a401482b90232))) (q (q (ReplayFast.packedGroup 6 0x2242318541267e3a1c7408e7f1e0205d46cf827d089a39ec0008be280cf000c2d2803d008a017c22e8067231a1434284865126cd019e01e804500be169400c80671d0234c425e8e8280cf007422e906706b60f940ca83850a19017e00e85a5041a001c00c8065278e18a40448066808b021c01e801d0b4a0064022862f0192119c232812f27923a0a022c01d0b4a017a01ec03d0089017e833862e808b017c0224087880e3a5202fc01d0b4a0834003801900ca02249e383fd1d0901162d2801900ca021c022805f011602441fe8ea28123151c1fe8e9e81170ff400e80191d0a369c0c7835a808b16940224087803a169410680070032019474a8ea500be4f1c203800703f2151c1ad818f1b46169c6d44067800e07e475284bd1a690076001806700fa5154003828500320194048801d00de4d3c2ee807080fb011c1aa4067819602dc032847f0006006403380798bba3a12033c01900ca0244741807100de019a038c9850a6625f2037c1fb196e246a02fc97d1b3629e200ec0191d0651541428bec8033000c19e8065003219ec15c8009060e0c2400e807d04061774276809d25e2375c7ab804d21960444a4593b1102603241eb805e803b000c00c82b9067a19ec18480030386000c00482b90cf600a42ef8a29013a1abc8fb92f1003a3d5a00cc0190071013e00185df1e122f04693401980060cf40328bad22163c949bd804701ea0754026804f09da06340b1806f00e2006435a8695269d01be00180470bbe0172027c0031e4a4dec026833d2216073c5d680f5008e41b40278ae10bbe34bc96186a4809f4dec15d906500060cf488581d5000e3c949bd804d00323d6c8368bad01ea073c018806f0d620aec0438689009e430c02385dd0c4e01c403288a71a8a01e404282150d76394203ccb7f17ce01e425f897c810f0cf4885807103aa4d3a037c33d22164dec79281cf009a00648368bad01ea00c435a851f02c63c32032c00300ca01bc19e808b19ee177c0438bad22164dec83680f5039e013475b803100324d0c78640878006022c67b808723ba177c037880314ae027c5b48a00813f000c043806f0116477440180651782001c0fd888519ee177c52b856914a61b1427786a10ca63bb416a810701820e5c2428183149d022e0378087008e00e2037c003010e0194362806f06aa4dec15d804709de33dc35085df0ca2100c8b9851d0006013436286b500320cb40a18ad480df000c032808700de1b140e39488810f000c3628f6309de0022037c00300de1b14776800300ca03ec0038067183e47744d9406f80c23922032c0030d8a01942778a2e80cb3c94004803900123c941aa8df50e162f8c6ec82171c91017651a8792808f000c00483b300ba011c0e9934f00c7039c043405d80a63c92023c0030576011c34d82d326f60134347906d0012018c03780650cb63edc02e8ad516a64c7a037c00300c61764023869b05760b4c9bd868f013e01bc34a800903a641b41e28c930cb6028c35a808b0aba442c0658293295d018e00180470d360aec169869500c60f1477980a38a5213ca031c04700c61792032c655094a4b22031c00305761a6c169937b009a1a3c34a85950b1a1ad432d84a12591011e02980a500c6000c9bd804705760b4c83685e51e1619e47db810a80c7000c05280a3057600240e98007114e019410a8be500c62f9c22b85e50cf2346a052c2bb05a600240e981ed0b2e0aac03088a700cb2f4c0328e4a81470aec1698009010201c2037c003001202941e2806f0371027e256810a81270b44134402183720084111849f26a102460638f54811f3dbc3d7907281174b0400c407591f626148c1894a808341b415d86110a5e024ca4382391b920484020804f00ea11a4238817b011603344e982852409022e09d8c8315b23bf203ac0092072074c03a86c70d161a340968f730b3a3692041c3b127263f3203dc11b07a501d6796906708fd00ae1f3802a80cb0fbc10f406387d2087a02ec57100f5002e7ed800a80b7115402e405589d209b2023c37f0151011622b90b6807728a400140119d7612fc6a0400380060042015c00309cd00161528a02800700ac001822b007617dc3068599000a019466581e7015e05fa002c003007618341e58fd50fd61b4c01580050f262a3479f8a60807700ec00185210a1e0f2c8e08ccb0a46001603180030796001201dc02b0cfe4162002c00513c500ae00183cb01164704067808b000647040158063027205540028a468057000c10788df00c6001451040039faa1fac3698003249a00ac926804480574b6456640038006121c031802b0c0e000c023857d0cfe3f543f287b100ca0ae401d80ef03c2160c8bf85870ace0e3c6868055231e06e49a885e31b4d0156001802b0c0e3f543f287b100ca00ec02380ef03c2161c1c78914807714b4a42927f27e100ae3008003008e00ac01d806301de3f540f087e50f62160c94285671612231c33e82b9044a2b0a01dc0630572000c7ea803b0fc63b943f287b10006016c023807500aa2ad203ad1112509016e02385be80ab2bdc57f8d89152d000e0318047000601544b4820f128101567ea87e50f121ec433f81a1012202fa001c003008e01545478fd50fde1d9c02d93bf1285016e001804700aa2a3c1a0894280ab19947ea87e70582016c578400380aa) (ReplayFast.packedGroup 6 0xc0138d9d227e078415d847d288a41cc04a8f6f0cde0142019c007004e004c9ae8f2d1b3a419c014913f03c2008c837803312e2016406d803b170a00f44b9892512ce0a9423e804b0a2e34b46fe854304fa187c7f98179007d00f6009806f0c36389201dc007008e11bc0f3803b008241cc7da93508077001c4b88023002601845218dfd235601bc489403380264d740118f2d005241b415d8047184600cc196803b075a051c264403ba27e339c0f080270132005401d90ef00b900ee0038061001652ec47489f50cc217b2019d13f19ce3cba014c0130051009e0098027005300e41f0402791b201140098047272e062c01381b908ea06d2013c01311b201140a193968047004c0de401d825e031c80494d326b90066002801300ce2f0416c40118026018a006c0a7006233c2005c019000f002c003807f0049001e012802300f6001c0068010800f0074003911708ba009405784090742016a003c00700220aec444402380160074328802900f90076021851f004a0074259848b001612e41d083b1014200ec00886b520da5134309401d8066010c28f84b1004a028401d8011001600c435a802d20da047466986128023004c01c8025001601fc008801b92fa32dc4a2401186aa002c00d8025015e147c008905d097212cc201808480230284057801107fa35140594011815e147c005807d0ca212c41fa80111d69006e1aa8525007a006c055801d004e008c019c4030049008e01e80231d6a41740084027807a302a00ec03d0016505c048848922e5006e01e80050ab202a400d80b28017009403c801d00161024038802501423514a58911680170074005801b88ae027200bc03111b1002e012803b002601e403886af000a0f64005802700ee005c03980b1017602f47ed8d8723b207cc68f80331b39002e358804d003a002c4c1801b057a4512019c2ab0066015a00dc02500761ac400e947314e6020a005c02507ae028400986b100f20134357801d0016260c00d806b2235006e00d81e515e607542e940878c32249a000c1ad000102060458000803f007c000406d9b860002033cbc5000101360338000808b0b2c0004043809a000200ec04500010036009801c800b001402a8024800b004c00285610b3a0fec37a8ead001a081c3168579010100360329254800b0004002806500fa01c435781b90b3e00340b28092801b004c032807d00e23ab4002802f040e167c0dc948b001a028c37a86af0c5a17448c985cf0fe6430c16c8dcd00da057c4134005800a019403e80710372046c032807d000a1ac48a5400d80e206e435880a4800b00144a1806500fa01c40218ead1e9224141508e75099e2512002c06500fa022403881b92916021c7568f490026028c0f3819f000a0a9400680c31409003619b800d14ea0d0c3028b4b1f550016032807d011201c40dc801303ce067c0028ead1e920cdc051806101862402002c06500fa01c4a458087016a290c33092971f560d0c00240b58cc202d2043c0010d621abc03280870ae202b406a884f05a2027c96d404380ca01f40388ead1e92004c05181e7033e25bc33080bf018202e4062806500fa01c40218242818b4ba4061c3431cb903060fb833703a6281c1a1935c817f019403e8071128d02e650380b58c0a485a044c01300ca01f415580710146011c0308e7501123972056c053284902ae03885648153147c39740a5a0be37aa051cf2d21a9027e081810080bf019402f9234801f003c4a24089811236ac1cb407980f2000204ec51f07ca3c0424484b0812f23ac1a188ee8007025c0014091834a000a047c0e1000502360f880028117053c0014089836e000a00fc01f0005008e0118002810f4ffc0014085a54e000a040cec7000501fe7b6800280fb1a7400140798d2e000a038c6c50005019e346800280cb19e4001405f8bb2000a02ac5dd0005014e2ef8002809b1a6c00140458d32000a01ec4eb000500c616880008033006447a402d8026074a015c495021a0544015400f91de003c4a34007819202e40658459000d00a600184ed004b014c000401d80061b1428f8a29014241b435a80550c2606ec0f28229185e153c130401992860064009801d12de3fa448f401d8026247c00189430686000402991dd1b3625ca00cc9430672004c5388943054a48b4587401380060c44000400da2324c32004c66d0cde25f2003cd4d222d000600390b50001001e001800100fe000c0008009003217747428003000200242ee809d0d5e001c0e6802925e23d346c3804d040a0ae433d801310260ab4018800d07ae28c2009c003000200242ee8007039a4bc415c8065005a03d408880f90b8602ac0098f650d7e3f0c5b680030002019400481b90bba2e2c7b78da68027000c0008065001206e42ee802903c20ae4196821d011e369a003c00300020ae433d830b060e06640124001807a000479283548003000c01e8013003a307c00085dd01024d3a000c01d183e001c01e800120ce02043178b6f010900f601e8001003a0064032807112963a0c1528ed10562392201ec0030026006403c4013803a023403e8019003a001c85980fa8003000403e801d0b4a083400380191d0a17946fa801301f500062d2801d003200f402280010c5e419c23384650b110006022803d003a169410680070032019402f845d00ce)) (q (ReplayFast.packedGroup 5 0x502400f8b8116e203ac25f802b17ea0fe45f94009804a004c002835500021334001800f00722fe400d84bb07fa2fd2002c02500021334001800f00da007c89f81e1002200140048021097a008c4be4021854a2df2002c025001a13340078945129600144a44009802600240108925054a33f410d87331011008600680130c36366435e88ab1245000601080008047004c6cc89208043010c0014001804a003c313802500462ef40008c0d0042003c60e85a70c322b42011c0250026003c016906127e6008a000c0250026003c00083c7004e009400780211295009e012800d177a0084009800f03f6299430080870cda16a460e81e1203e2eba011cbf7183a186c401402180422fdc15290bd17b50086012800f0042004c15d802d27522ef45c382e3054a2f6c80f8087183900860098025001e200c1528bdb203e186c60e400d801a0092007c00f0119001e00381e6803f001c00f401d800e25c200cc0071285005e0038972802b001c48f400f80f2000a006c0530005002e3008674800b46d42b481348007004c001918d13be2eb401c801c800700140058013005a0d5401c80a7001a00540038013005a00e41aa800b014e07b44b88bc1249a307c06580b700060754007920508f9003e00381e702d6004c01c94bd0f561d7c7ae800e802b01240098c1f016e026477b804f004900360038013000a00b401c83550016029c5e0800303ce00c400c800d02d600540308d2516962f546cb8c9501d605e401b80d302a604247c6870128ae1ba4a214015802600b401c83550016029c5e08003183e032c05b81d504ca184423e400b800e004c016803902d6075414b903b20120aac5e48fd71fba409c001808f005e099c0f38971020e17dca2b8943128a45d44a340058026002c175800500720a048854005800e005c0058015055608dc00982eb000a008c80f8cf11c262fec8968ebf00de00dc0088259045a25cc492898b02d632bc71c86190c0209e419880d1275a3f02002c01700160aac11b801305d600140108259195e33c46a08daf0a6e34640a9809a8043004c175912c802f002c00982eb006244b200ac2ab002607b40479447146a407c32780810041002e00b8029004e492c014913f00660cf4885800b1eb6009c00a8013012d002e003913f067a442c0e78bad03c241b415d8047004e004c6738c23007600f432780ad2382051c57093a70b3602dc359809902e6005400589f5298223bc4748661262900f65d6910b028e011c0e7906d0576213c5708d2f1e4612341c6403b80ca15c402f809f2186213a019c02900264d74833803300ca00ec2b88fc50b9d00ee00990671e5a) (q (ReplayFast.packedGroup 3 0xe47568bfd1736021c0b5854700690026012800700220004266800f0016252c0048020801700940068001000a13340078015099e004c00d93df0c36008c005891a802b004c00c80171b320052003c025001a00142a18001099a003c009906106aa0cf4003801d0036252c00b898b0c0201a48d5807512ce0104489401180260bac009802700720aec0018011003e0b62013c025001a0004266800f00262f2400285430b3e2e6c00d8547129624944c58601205500861528bd4803700940098001099a003c0378bb720ce41bc30d8bc28013004c4a58343124900160128013000213340078003000a0d5401c80090036) (ReplayFast.packedGroup 2 0x4a000402a800280030034000898b0c02004c492894b054a2dbc0ab400180020014006801312924f7c65b40058cda186c3008005230a1f443e987b10f7e084c8da4005842a085c1f84001804a001c002854300260004266800f001207d4016820d27e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30731 : (runProg 6 (evenMask 217) (s30731,get4 s30731 0) p30731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h52 h56 h63 h64 h68 h76 h84 h90 h94 h96 h104 h107 h109 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30731 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,Z5208,Z956,Z956⟩,⟨(R u104 Z1855 104),(R Z6857 u68 68),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7588 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z268,Z4248,Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5510 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6968,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7737 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4769 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,Z5736,Z1386,Z1386⟩,⟨(R u109 Z2336 109),(R Z7170 u52 52),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3415⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z6755 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u52 52),Z7398,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3990 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R Z5242 u96 96),Z1044,Z1044⟩,⟨Z1929,(R (R Z6883 u52 52) u68 68),Z1929,Z1929⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7627,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4427 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5566,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2163,(R Z6993 u28 28),Z2163,Z2163⟩,⟨(R Z3120 u122 122),(R Z7765 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1472 u61 61),(R Z5784 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7225 u52 52),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3458⟩,⟨⟨Z762,Z4930,Z762,Z762⟩,⟨Z1740,(R Z6790 u68 68),Z1740,Z1740⟩,⟨(R Z2611 u122 122),(R Z7445 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4026 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨(R u104 Z1966 104),Z6900,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2939 57),Z7669,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4519 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),(R Z5615 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,Z7023,Z2204,Z2204⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7799,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4827 u12 12) u76 76) u96 96),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u63 Z1557 63),(R (R Z6021 u52 52) u68 68),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7263 u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3527⟩,⟨⟨Z811,(R Z4980 u96 96),Z811,Z811⟩,⟨Z1761,(R (R Z6816 u52 52) u68 68),Z1761,Z1761⟩,⟨Z2652,Z7494,Z2652,Z2652⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4095,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5434 u96 96) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z6926,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7705,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4659 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1355,Z5670,Z1355,Z1355⟩,⟨Z2259,Z7100,Z2259,Z2259⟩,Z3355⟩,⟨⟨Z683,(R (R Z4849 u12 12) u76 76),Z683,Z683⟩,⟨Z1614,(R (R Z6721 u28 28) u68 68),Z1614,Z1614⟩,⟨(R u104 Z2498 104),Z7334,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3616⟩,⟨⟨Z864,(R Z5008 u117 117),Z864,Z864⟩,⟨(R Z1815 u107 107),(R Z6838 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2713 u120 120),(R Z7537 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5222 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1868 u68 68),(R Z6862 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u62 Z2790 62),(R Z7593 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z288,(R Z4320 u96 96),Z288,Z288⟩,⟨(R u71 Z1167 71),(R Z5515 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3102,(R Z7741 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4773 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1390,(R Z5743 u117 117),Z1390,Z1390⟩,⟨(R (R u109 Z2345 109) u125 125),Z7194,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3425⟩,⟨⟨(R u7 Z725 7),(R (R Z4887 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z6761 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2587,Z7412,Z2587,Z2587⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3995 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,Z5258,Z1054,Z1054⟩,⟨(R Z1950 u40 40),Z6887,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7634,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4435 u96 96) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5588 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2173,Z7002,Z2173,Z2173⟩,⟨(R u62 Z3192 62),Z7769,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4811 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5805 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z7244,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3472⟩,⟨⟨Z778,(R Z4953 u96 96),Z778,Z778⟩,⟨Z1746,(R Z6797 u68 68),Z1746,Z1746⟩,⟨(R Z2634 u52 52),(R Z7452 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4034 u12 12) u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1100,(R Z5308 u117 117),Z1100,Z1100⟩,⟨(R u7 Z1990 7),Z6909,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z7688 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4554 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5636 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z7035,Z2212,Z2212⟩,⟨Z3319,(R Z7806 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z646,(R (R (R Z4832 u12 12) u76 76) u96 96),Z646,Z646⟩,⟨(R u63 Z1566 63),(R Z6409 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7275,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3572⟩,⟨⟨(R u1 Z825 1),(R Z4985 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1770,(R Z6822 u68 68),Z1770,Z1770⟩,⟨Z2658,Z7508,Z2658,Z2658⟩,Z3808⟩⟩,⟨⟨⟨Z194,Z4200,Z194,Z194⟩,⟨(R Z1128 u94 94),(R (R Z5439 u96 96) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2057 104),Z6939,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3021 57),Z7714,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R (R Z4734 u12 12) u76 76),Z387,Z387⟩,⟨(R Z1364 u28 28),(R Z5703 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2279,Z7112,Z2279,Z2279⟩,Z3375⟩,⟨⟨Z696,(R (R (R Z4855 u12 12) u76 76) u117 117),Z696,Z696⟩,⟨(R Z1630 u64 64),(R Z6728 u68 68),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u57 Z2509 57),Z7339,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩,⟨⟨(R u90 Z899 90),Z5016,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1820,(R (R Z6842 u28 28) u68 68),Z1820,Z1820⟩,⟨(R (R Z2717 u84 84) u120 120),Z7548,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3895 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z971 20),Z5229,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1894,(R (R Z6867 u52 52) u68 68),Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z7602,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,Z4343,Z292,Z292⟩,⟨(R u71 Z1174 71),Z5535,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6979,Z2136,Z2136⟩,⟨Z3106,(R Z7747 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4778 u12 12) u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1424 90),(R Z5759 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2360 62),Z7204,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3441⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1713,(R Z6776 u68 68),Z1713,Z1713⟩,⟨Z2596,(R Z7421 u52 52),Z2596,Z2596⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1073 u117 117),Z5270,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1954 104),(R Z6891 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7650 u28 28) u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4455 u96 96) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5602 u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2183 u122 122),Z7008,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3202 126),Z7778,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4816 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 Z1504 62),(R Z5843 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,(R Z7248 u28 28),Z2401,Z2401⟩,Z3505⟩,⟨⟨Z788,(R Z4966 u96 96),Z788,Z788⟩,⟨Z1753,(R (R Z6804 u52 52) u68 68),Z1753,Z1753⟩,⟨Z2643,Z7461,Z2643,Z2643⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4043 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,Z5421,Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z6918,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R Z7694 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4598 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1328 90),(R (R Z5643 u96 96) u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2244,Z7056,Z2244,Z2244⟩,⟨Z3326,(R Z7817 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z657,(R (R Z4838 u12 12) u76 76),Z657,Z657⟩,⟨Z1591,(R Z6593 u52 52),Z1591,Z1591⟩,⟨(R u104 Z2482 104),Z7300,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3591⟩,⟨⟨(R u65 Z845 65),Z4992,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R (R Z6827 u52 52) u68 68),Z1788,Z1788⟩,⟨Z2662,Z7514,Z2662,Z2662⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4215,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5464 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2069 104),Z6953,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7721 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4739 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1373,(R Z5713 u117 117),Z1373,Z1373⟩,⟨(R Z2289 u107 107),(R Z7143 u52 52),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3382⟩,⟨⟨(R Z703 u94 94),(R (R Z4862 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),(R Z6739 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩,⟨⟨(R u90 Z910 90),(R (R Z5025 u107 107) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z6847 u28 28) u68 68),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2741 u61 61),(R Z7566 u52 52),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3976 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5236 u96 96),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u109 Z1902 109),(R Z6878 u68 68),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7609,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z296,(R Z4387 u107 107),Z296,Z296⟩,⟨(R u20 Z1183 20),Z5544,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2159,Z6985,Z2159,Z2159⟩,⟨Z3116,(R (R Z7752 u28 28) u52 52),Z3116,Z3116⟩⟩,⟨⟨Z484,(R (R Z4799 u12 12) u76 76),Z484,Z484⟩,⟨Z1461,Z5772,Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z7219,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3447⟩,⟨⟨(R u71 Z748 71),(R Z4924 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R (R Z6783 u28 28) u68 68),Z1729,Z1729⟩,⟨Z2605,Z7436,Z2605,Z2605⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4013 u12 12) u76 76) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5275,Z1077,Z1077⟩,⟨(R u104 Z1961 104),Z6895,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R Z7658 u52 52),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4475,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5610 u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2188 u122 122),Z7018,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 Z3230 63),Z7791,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4821 u12 12) u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u62 Z1516 62),(R Z5864 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2420 63),(R (R Z7255 u28 28) u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3519⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4972,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1757,(R Z6810 u68 68),Z1757,Z1757⟩,⟨Z2647,(R Z7472 u52 52),Z2647,Z2647⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4071 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z5426,Z1114,Z1114⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6922 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2963 121),Z7699,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4614 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5661,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2250,Z7073,Z2250,Z2250⟩,⟨Z3341,(R Z7832 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z676,(R (R Z4843 u12 12) u76 76),Z676,Z676⟩,⟨(R (R Z1603 u96 96) u127 127),Z6705,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u104 Z2489 104),(R Z7322 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3611⟩,⟨⟨(R u65 Z853 65),Z5002,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R Z6832 u68 68),Z1797,Z1797⟩,⟨Z2694,(R Z7522 u28 28),Z2694,Z2694⟩,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4230,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5474 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2078 104),Z6962,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z3046 121),(R Z7732 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4745 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R Z5723 u107 107),Z1377,Z1377⟩,⟨(R (R Z2293 u76 76) u107 107),Z7154,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3388⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R Z6745 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z7380,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩,⟨⟨(R u20 Z922 20),Z5040,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1847,(R Z6853 u68 68),Z1847,Z1847⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7581,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5209 u96 96),Z958,Z958⟩,⟨(R u104 Z1856 104),(R Z6859 u68 68),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7589 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z269,Z4315,Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z5511 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z6969 u52 52),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7738 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4770 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,Z5738,Z1387,Z1387⟩,⟨(R u109 Z2339 109),Z7173,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3420⟩,⟨⟨(R u7 Z720 7),(R (R Z4883 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z6756 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u52 52),Z7400,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3991 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R (R Z5243 u96 96) u117 117),Z1046,Z1046⟩,⟨Z1931,Z6884,Z1931,Z1931⟩,⟨(R u63 Z2836 63),(R Z7628 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4430 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 Z1197 56),(R Z5568 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2164,(R Z6994 u28 28),Z2164,Z2164⟩,⟨(R Z3121 u122 122),(R (R Z7766 u28 28) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4807 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1473 u61 61),(R Z5796 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7238 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3469⟩,⟨⟨Z768,Z4931,Z768,Z768⟩,⟨Z1741,(R (R Z6791 u52 52) u68 68),Z1741,Z1741⟩,⟨(R Z2612 u122 122),(R Z7446 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4028 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1087,(R Z5299 u117 117),Z1087,Z1087⟩,⟨Z1969,Z6901,Z1969,Z1969⟩,⟨(R u57 Z2940 57),(R Z7671 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4527,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R (R Z5619 u96 96) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z7026,Z2207,Z2207⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7800,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z635 109),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u63 Z1560 63),Z6089,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2454,Z7265,Z2454,Z2454⟩,Z3528⟩,⟨⟨(R u1 Z814 1),(R Z4981 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R Z6817 u68 68),Z1762,Z1762⟩,⟨Z2655,Z7497,Z2655,Z2655⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4107 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5436 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z6928,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z7708,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),Z4666,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R (R Z5676 u107 107) u117 117),Z1358,Z1358⟩,⟨(R Z2264 u12 12),Z7103,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3359⟩,⟨⟨Z685,(R (R (R Z4850 u12 12) u76 76) u107 107),Z685,Z685⟩,⟨Z1620,(R Z6724 u68 68),Z1620,Z1620⟩,⟨(R u104 Z2500 104),Z7335,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3617⟩,⟨⟨(R u20 Z877 20),Z5010,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1816 u107 107),(R (R Z6839 u28 28) u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7538,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z5224,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z6863 u68 68),Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z7594 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z289,Z4322,Z289,Z289⟩,⟨(R u71 Z1169 71),(R Z5516 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6975,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3103,(R Z7744 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4774 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1391,(R Z5748 u117 117),Z1391,Z1391⟩,⟨(R (R u109 Z2346 109) u125 125),Z7195,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3427⟩,⟨⟨(R u71 Z733 71),(R (R Z4889 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R (R Z6762 u52 52) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,(R Z7413 u28 28),Z2589,Z2589⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3996 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,Z5262,Z1060,Z1060⟩,⟨(R u104 Z1951 104),Z6888,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7639,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4442 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5589 u96 96) u107 107),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2175,Z7003,Z2175,Z2175⟩,⟨(R u62 Z3193 62),Z7772,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4813 u12 12) u76 76) u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5807 u107 107) u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z7245,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3500⟩,⟨⟨(R Z779 u12 12),Z4956,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1749,(R Z6798 u68 68),Z1749,Z1749⟩,⟨(R Z2635 u52 52),Z7454,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,(R Z5418 u96 96),Z1102,Z1102⟩,⟨(R u7 Z1992 7),Z6910,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z7689 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4555 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1316 90),(R Z5638 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2215,Z7037,Z2215,Z2215⟩,⟨Z3321,Z7812,Z3321,Z3321⟩⟩,⟨⟨Z652,(R (R (R Z4833 u12 12) u76 76) u96 96),Z652,Z652⟩,⟨(R u63 Z1569 63),Z6497,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2477 u64 64),Z7294,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3575⟩,⟨⟨(R u1 Z827 1),(R Z4986 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,(R Z6823 u68 68),Z1773,Z1773⟩,⟨Z2659,(R Z7510 u52 52),Z2659,Z2659⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4203 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5444,Z1129,Z1129⟩,⟨(R u104 Z2058 104),Z6940,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3022 57),Z7715,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4736 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,Z5710,Z1368,Z1368⟩,⟨Z2280,Z7121,Z2280,Z2280⟩,Z3376⟩,⟨⟨(R Z699 u94 94),(R (R Z4857 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z6729 u52 52) u68 68),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),Z7342,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3633⟩,⟨⟨(R u90 Z907 90),(R Z5017 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1822,(R (R Z6844 u28 28) u68 68),Z1822,Z1822⟩,⟨(R (R Z2718 u84 84) u120 120),Z7549,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3939 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),Z5230,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1897 u45 45),(R Z6870 u68 68),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7603 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z293,(R Z4355 u117 117),Z293,Z293⟩,⟨(R u71 Z1175 71),Z5536,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2138,(R Z6980 u52 52),Z2138,Z2138⟩,⟨Z3107,(R Z7748 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z473,(R (R Z4779 u12 12) u76 76),Z473,Z473⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5768,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u62 Z2362 62),Z7207,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3443⟩,⟨⟨(R u71 Z742 71),(R (R Z4896 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R Z6779 u68 68),Z1723,Z1723⟩,⟨Z2598,Z7427,Z2598,Z2598⟩,Z3722⟩⟩,⟨⟨⟨Z35,(R (R Z4003 u12 12) u76 76),Z35,Z35⟩,⟨(R Z1074 u117 117),Z5271,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1956,Z6892,Z1956,Z1956⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),Z7654,(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4456 u96 96) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5603 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2185 u122 122),Z7009,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3207 126),Z7779,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,(R (R (R Z4817 u12 12) u76 76) u107 107),Z599,Z599⟩,⟨(R u62 Z1509 62),(R Z5848 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2407 63),(R Z7249 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3510⟩,⟨⟨Z799,Z4967,Z799,Z799⟩,⟨Z1754,(R Z6806 u68 68),Z1754,Z1754⟩,⟨Z2644,Z7464,Z2644,Z2644⟩,Z3778⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4044 u12 12) u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1108,(R Z5422 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6919,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4599 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5648 u96 96) u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2245,Z7059,Z2245,Z2245⟩,⟨Z3335,(R Z7821 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z663,(R (R Z4839 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1600 u96 96),Z6617,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u104 Z2485 104),Z7308,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3594⟩,⟨⟨(R u65 Z847 65),Z4995,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R (R Z6829 u28 28) u68 68),Z1790,Z1790⟩,⟨Z2663,Z7515,Z2663,Z2663⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4218 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5466,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2071 104),Z6955,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3032 57),Z7727,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4740 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,Z5715,Z1374,Z1374⟩,⟨(R (R Z2290 u76 76) u107 107),Z7145,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3384⟩,⟨⟨(R Z704 u94 94),(R (R Z4863 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1666 1),(R Z6740 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z7363,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩,⟨⟨(R Z913 u84 84),Z5036,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6848 u68 68),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R Z2743 u61 61),(R Z7568 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3982 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5237 u96 96),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u109 Z1908 109),(R (R Z6879 u52 52) u68 68),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7614,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z298,(R Z4407 u117 117),Z298,Z298⟩,⟨(R u20 Z1187 20),Z5545,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2160,Z6986,Z2160,Z2160⟩,⟨Z3117,(R Z7753 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1469 u61 61),(R Z5775 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2368 62),Z7220,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3451⟩,⟨⟨(R u71 Z749 71),Z4926,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R Z6784 u68 68),Z1734,Z1734⟩,⟨(R Z2607 u122 122),Z7437,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,(R Z5279 u107 107),Z1078,Z1078⟩,⟨(R u104 Z1962 104),Z6897,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),Z7659,(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4486,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5611 u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2194,Z7019,Z2194,Z2194⟩,⟨(R u63 Z3231 63),(R Z7792 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z628,(R (R (R Z4822 u12 12) u76 76) u117 117),Z628,Z628⟩,⟨(R u62 Z1520 62),(R Z5985 u68 68),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2423 u45 45),Z7258,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3521⟩,⟨⟨(R Z808 u96 96),Z4973,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1758,(R Z6811 u68 68),Z1758,Z1758⟩,⟨Z2648,Z7489,Z2648,Z2648⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R Z5431 u96 96),Z1115,Z1115⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6923,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7701,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4650,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5665,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2253,Z7091,Z2253,Z2253⟩,Z3351⟩,⟨⟨Z677,(R (R Z4844 u12 12) u76 76),Z677,Z677⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6713 u68 68),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u104 Z2491 104),Z7323,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3613⟩,⟨⟨(R u65 Z854 65),Z5005,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R Z6835 u68 68),Z1803,Z1803⟩,⟨Z2695,(R (R Z7529 u28 28) u52 52),Z2695,Z2695⟩,Z3833⟩⟩,⟨⟨⟨Z247,Z4231,Z247,Z247⟩,⟨(R u7 Z1146 7),Z5488,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6963,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u121 Z3048 121),(R Z7733 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4746 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5732,Z1378,Z1378⟩,⟨(R Z2294 u76 76),Z7155,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3390⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R (R Z6746 u52 52) u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),Z7384,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3661⟩,⟨⟨(R u20 Z926 20),Z5042,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1849 104),(R (R Z6854 u52 52) u68 68),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u62 Z2777 62),Z7584,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,Z5212,Z961,Z961⟩,⟨Z1858,(R Z6860 u68 68),Z1858,Z1858⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7590 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z270,Z4316,Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R Z5512 u96 96) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z6972 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7739 u28 28) u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z4771 u12 12) u76 76) u96 96),Z436,Z436⟩,⟨Z1388,(R Z5739 u117 117),Z1388,Z1388⟩,⟨(R (R u109 Z2342 109) u125 125),Z7176,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3422⟩,⟨⟨(R u7 Z722 7),(R (R Z4884 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z6757 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u52 52),Z7404,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3992 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z5245 u96 96),Z1049,Z1049⟩,⟨Z1942,Z6885,Z1942,Z1942⟩,⟨Z2838,(R Z7632 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z308 7),(R Z4431 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5570,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2166,(R Z6995 u28 28),Z2166,Z2166⟩,⟨(R Z3123 u122 122),(R Z7767 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4808 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1487,(R (R Z5798 u107 107) u117 117),Z1487,Z1487⟩,⟨(R u126 Z2386 126),Z7239,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3470⟩,⟨⟨Z773,Z4932,Z773,Z773⟩,⟨Z1743,(R Z6794 u68 68),Z1743,Z1743⟩,⟨Z2613,(R Z7449 u28 28),Z2613,Z2613⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4030 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨Z1975,Z6904,Z1975,Z1975⟩,⟨(R u57 Z2941 57),Z7677,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4539 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z5632 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,(R Z7032 u52 52),Z2209,Z2209⟩,⟨(R u126 Z3302 126),(R Z7801 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u63 Z1562 63),Z6313,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2458,Z7268,Z2458,Z2458⟩,Z3531⟩,⟨⟨(R u1 Z817 1),(R (R Z4982 u96 96) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R (R Z6819 u28 28) u68 68),Z1764,Z1764⟩,⟨Z2656,(R Z7499 u52 52),Z2656,Z2656⟩,Z3805⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4195,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1126 u94 94),(R Z5437 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z6934,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7709,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4679 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1361,Z5696,Z1361,Z1361⟩,⟨(R Z2266 u12 12),Z7104,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3372⟩,⟨⟨Z689,(R (R Z4853 u12 12) u76 76),Z689,Z689⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6725 u68 68),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2503,Z7336,Z2503,Z2503⟩,Z3618⟩,⟨⟨(R u90 Z895 90),Z5014,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1817 u107 107),(R (R Z6840 u28 28) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7539,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z5225,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1874,(R Z6865 u68 68),Z1874,Z1874⟩,⟨(R u126 Z2815 126),(R (R Z7595 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,Z4331,Z290,Z290⟩,⟨(R u71 Z1171 71),(R (R Z5517 u96 96) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6976,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3104,(R Z7745 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R Z4775 u12 12) u76 76) u107 107),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1392,(R Z5755 u107 107),Z1392,Z1392⟩,⟨(R (R u109 Z2347 109) u125 125),Z7198,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3428⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,(R (R Z6769 u28 28) u68 68),Z1706,Z1706⟩,⟨Z2590,Z7415,Z2590,Z2590⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3998 u12 12) u76 76) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R Z5264 u117 117),Z1070,Z1070⟩,⟨(R u104 Z1952 104),Z6889,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7641 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4443 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5598 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2177,Z7005,Z2177,Z2177⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7773,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4814 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5812 u107 107) u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),(R Z7246 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3501⟩,⟨⟨(R Z780 u12 12),Z4959,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1750,(R Z6799 u68 68),Z1750,Z1750⟩,⟨Z2640,Z7457,Z2640,Z2640⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5419,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6913,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7690 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4567,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1317 90),(R (R Z5639 u96 96) u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2242,Z7045,Z2242,Z2242⟩,⟨Z3322,(R Z7813 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z653,(R (R (R (R Z4834 u12 12) u76 76) u96 96) u117 117),Z653,Z653⟩,⟨Z1574,Z6521,Z1574,Z1574⟩,⟨(R (R Z2478 u40 40) u64 64),Z7295,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3579⟩,⟨⟨(R u65 Z840 65),(R (R Z4987 u96 96) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,(R Z6825 u68 68),Z1779,Z1779⟩,⟨Z2660,(R Z7512 u28 28),Z2660,Z2660⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4207,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5454,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2061 104),Z6945,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7716 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4737 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,Z5711,Z1369,Z1369⟩,⟨Z2282,Z7124,Z2282,Z2282⟩,Z3378⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4859 u12 12) u76 76) u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6731 u68 68),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2516 57),(R Z7343 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3641⟩,⟨⟨(R u90 Z908 90),Z5019,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1827,(R (R Z6845 u28 28) u68 68),Z1827,Z1827⟩,⟨Z2735,(R Z7550 u52 52),Z2735,Z2735⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3974 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z976 20),(R Z5231 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1898,(R Z6871 u68 68),Z1898,Z1898⟩,⟨Z2825,Z7605,Z2825,Z2825⟩⟩,⟨⟨Z294,(R Z4371 u96 96),Z294,Z294⟩,⟨Z1177,Z5537,Z1177,Z1177⟩,⟨Z2151,Z6983,Z2151,Z2151⟩,⟨Z3114,(R Z7750 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1447,Z5769,Z1447,Z1447⟩,⟨(R u62 Z2364 62),Z7216,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3445⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R Z6780 u68 68),Z1724,Z1724⟩,⟨Z2599,Z7428,Z2599,Z2599⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4006 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u117 117),Z5272,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,Z6893,Z1957,Z1957⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7656,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4464 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R (R Z5604 u96 96) u117 117),Z1235,Z1235⟩,⟨(R Z2186 u122 122),Z7010,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7780 u52 52),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z620,(R (R Z4819 u12 12) u76 76),Z620,Z620⟩,⟨(R u62 Z1510 62),(R Z5853 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2409 63),(R Z7250 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3512⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4968,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1755,(R (R Z6808 u28 28) u68 68),Z1755,Z1755⟩,⟨Z2645,Z7465,Z2645,Z2645⟩,Z3780⟩⟩,⟨⟨⟨Z88,Z4063,Z88,Z88⟩,⟨Z1109,Z5424,Z1109,Z1109⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6920,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2961 121),(R Z7696 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4607 u107 107) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5653,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2247,Z7062,Z2247,Z2247⟩,⟨Z3337,Z7827,Z3337,Z3337⟩⟩,⟨⟨Z666,(R (R (R Z4840 u12 12) u76 76) u107 107),Z666,Z666⟩,⟨(R (R Z1601 u96 96) u127 127),Z6641,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2487,Z7309,Z2487,Z2487⟩,Z3596⟩,⟨⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z6830 u68 68),Z1791,Z1791⟩,⟨Z2664,Z7518,Z2664,Z2664⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4219 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5467,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2074 104),(R Z6957 u52 52),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3033 57),(R Z7728 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4741 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5719 u107 107),Z1375,Z1375⟩,⟨(R (R Z2291 u76 76) u107 107),Z7148,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3385⟩,⟨⟨Z705,(R (R (R Z4864 u12 12) u76 76) u117 117),Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z6741 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z7369,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩,⟨⟨Z917,Z5037,Z917,Z917⟩,⟨(R u104 Z1845 104),(R Z6849 u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2744 u61 61),Z7569,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3983 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5240 u96 96),Z1023,Z1023⟩,⟨(R Z1920 u117 117),(R Z6880 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2832 56),Z7615,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4416,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u56 Z1191 56),(R Z5547 u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2161,Z6988,Z2161,Z2161⟩,⟨(R Z3118 u122 122),(R (R Z7757 u28 28) u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4801 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1470 u61 61),Z5777,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7223,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3455⟩,⟨⟨(R u71 Z751 71),Z4927,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,(R Z6786 u68 68),Z1735,Z1735⟩,⟨(R Z2608 u122 122),(R Z7442 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4015 u12 12) u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z5292,Z1079,Z1079⟩,⟨(R u104 Z1963 104),Z6898,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2933 57),Z7663,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4500 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5612 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,(R Z7020 u52 52),Z2196,Z2196⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7793,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4824 u12 12) u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1553,(R Z6013 u68 68),Z1553,Z1553⟩,⟨(R u109 Z2429 109),Z7261,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3522⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4975 u117 117),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1759,(R Z6814 u68 68),Z1759,Z1759⟩,⟨Z2649,(R Z7491 u28 28),Z2649,Z2649⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5432 u96 96),Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z6924,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7703 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4654,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,Z5666,Z1341,Z1341⟩,⟨Z2254,Z7092,Z2254,Z2254⟩,Z3352⟩,⟨⟨Z679,(R (R (R Z4845 u12 12) u76 76) u117 117),Z679,Z679⟩,⟨Z1608,(R Z6715 u68 68),Z1608,Z1608⟩,⟨(R u104 Z2495 104),Z7329,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3614⟩,⟨⟨(R u65 Z856 65),Z5006,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R Z6836 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2700,Z7535,Z2700,Z2700⟩,Z3835⟩⟩,⟨⟨⟨Z265,(R Z4239 u117 117),Z265,Z265⟩,⟨(R u7 Z1148 7),(R Z5490 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6965,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u121 Z3059 121),(R Z7734 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z5733,Z1379,Z1379⟩,⟨(R u109 Z2332 109),Z7167,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3412⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z6753 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z7393 u52 52),Z2560,Z2560⟩,Z3663⟩,⟨⟨Z943,(R Z5043 u117 117),Z943,Z943⟩,⟨(R u104 Z1850 104),(R Z6855 u68 68),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u62 Z2780 62),(R Z7586 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z5215,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1861 104),(R (R Z6861 u52 52) u68 68),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u62 Z2789 62),(R Z7591 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z287,(R Z4319 u96 96),Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z5514 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6973,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7740 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4772 u12 12) u76 76),Z440,Z440⟩,⟨Z1389,Z5741,Z1389,Z1389⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7192 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3424⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z6760 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2586 u52 52),(R Z7409 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3994 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,Z5248,Z1051,Z1051⟩,⟨(R Z1948 u40 40),Z6886,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7633 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4434 u96 96) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1202 56),(R Z5587 u96 96),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2171,(R (R Z6999 u28 28) u52 52),Z2171,Z2171⟩,⟨(R u62 Z3191 62),(R (R Z7768 u28 28) u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z519,(R (R (R Z4809 u12 12) u76 76) u117 117),Z519,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5803 u107 107) u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z7241,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3471⟩,⟨⟨Z774,(R Z4933 u117 117),Z774,Z774⟩,⟨Z1744,(R (R Z6796 u28 28) u68 68),Z1744,Z1744⟩,⟨Z2632,(R (R Z7451 u28 28) u52 52),Z2632,Z2632⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4031 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,(R Z5303 u117 117),Z1098,Z1098⟩,⟨Z1977,Z6905,Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z7683 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4540 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R (R Z5634 u96 96) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z7033,Z2210,Z2210⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7804,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1564,Z6337,Z1564,Z1564⟩,⟨Z2461,Z7269,Z2461,Z2461⟩,Z3534⟩,⟨⟨(R u1 Z823 1),(R Z4984 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z6821 u68 68),Z1765,Z1765⟩,⟨Z2657,Z7503,Z2657,Z2657⟩,Z3806⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4199,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1127 u94 94),(R Z5438 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z6937,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7710 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4716 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1363 u28 28),(R Z5698 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2268 u12 12),(R Z7105 u52 52),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3373⟩,⟨⟨Z693,(R (R Z4854 u12 12) u76 76),Z693,Z693⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6727 u68 68),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2507,Z7337,Z2507,Z2507⟩,Z3619⟩,⟨⟨Z897,Z5015,Z897,Z897⟩,⟨Z1818,(R (R Z6841 u28 28) u68 68),Z1818,Z1818⟩,⟨(R Z2716 u84 84),(R Z7544 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5228,Z969,Z969⟩,⟨(R Z1893 u45 45),(R Z6866 u68 68),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2816 126),(R Z7596 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,(R Z4335 u107 107),Z291,Z291⟩,⟨(R u71 Z1172 71),Z5532,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6978,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3105,(R (R Z7746 u28 28) u52 52),Z3105,Z3105⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4777 u12 12) u76 76),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1393,(R (R Z5757 u107 107) u117 117),Z1393,Z1393⟩,⟨Z2348,Z7203,Z2348,Z2348⟩,Z3430⟩,⟨⟨(R u71 Z739 71),(R (R Z4892 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z6773 u68 68),Z1712,Z1712⟩,⟨Z2593,Z7416,Z2593,Z2593⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3999 u12 12) u76 76) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R Z5268 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1953 104),Z6890,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7645 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4447 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5601 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2180,(R Z7007 u52 52),Z2180,Z2180⟩,⟨(R u126 Z3201 126),(R Z7774 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4815 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),Z5841,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2394 126),Z7247,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3503⟩,⟨⟨(R Z783 u12 12),Z4961,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1752,(R Z6802 u68 68),Z1752,Z1752⟩,⟨Z2642,(R Z7459 u52 52),Z2642,Z2642⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4042 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z5420,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6916,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z7693 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4594 u107 107),Z334,Z334⟩,⟨(R u90 Z1322 90),(R Z5641 u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2243,Z7055,Z2243,Z2243⟩,⟨Z3323,(R Z7815 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z654,(R (R (R Z4836 u12 12) u76 76) u96 96),Z654,Z654⟩,⟨Z1590,(R Z6533 u28 28),Z1590,Z1590⟩,⟨(R (R Z2480 u40 40) u64 64),Z7298,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3589⟩,⟨⟨(R u65 Z843 65),Z4991,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z6826 u68 68),Z1787,Z1787⟩,⟨Z2661,Z7513,Z2661,Z2661⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4214,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5457,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2067 104),Z6950,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7717,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4738 u12 12) u76 76) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z5712,Z1372,Z1372⟩,⟨Z2285,(R Z7126 u52 52),Z2285,Z2285⟩,Z3380⟩,⟨⟨(R Z702 u94 94),(R (R Z4861 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1659,(R Z6737 u68 68),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R Z7356 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨Z909,(R Z5023 u107 107),Z909,Z909⟩,⟨Z1833,(R (R (R Z6846 u28 28) u52 52) u68 68),Z1833,Z1833⟩,⟨(R Z2740 u61 61),(R Z7562 u52 52),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3975 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z982 20),(R Z5235 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u109 Z1899 109),(R (R Z6872 u52 52) u68 68),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u56 Z2826 56),Z7608,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z295,Z4379,Z295,Z295⟩,⟨Z1182,(R Z5538 u117 117),Z1182,Z1182⟩,⟨Z2157,Z6984,Z2157,Z2157⟩,⟨Z3115,(R Z7751 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4782 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1459,(R Z5770 u117 117),Z1459,Z1459⟩,⟨(R u62 Z2365 62),(R Z7217 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3446⟩,⟨⟨(R u71 Z746 71),Z4923,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R Z6782 u68 68),Z1726,Z1726⟩,⟨Z2602,Z7435,Z2602,Z2602⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4010 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5273 u117 117),Z1076,Z1076⟩,⟨Z1960,Z6894,Z1960,Z1960⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z7657,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4471,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R (R Z5608 u96 96) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u122 122),Z7012,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3229 63),Z7783,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4820 u12 12) u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u62 Z1515 62),(R Z5858 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2418 63),(R Z7253 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3517⟩,⟨⟨(R Z806 u76 76),Z4969,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1756,(R Z6809 u68 68),Z1756,Z1756⟩,⟨Z2646,Z7470,Z2646,Z2646⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,Z5425,Z1112,Z1112⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6921,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2962 121),Z7698,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4608 u107 107) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5659 u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2248,Z7070,Z2248,Z2248⟩,⟨Z3339,(R Z7828 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z667,(R (R Z4842 u12 12) u76 76),Z667,Z667⟩,⟨(R (R Z1602 u96 96) u127 127),Z6661,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u104 Z2488 104),Z7320,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3606⟩,⟨⟨(R u65 Z851 65),(R Z4998 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R Z6831 u68 68),Z1794,Z1794⟩,⟨Z2665,(R Z7520 u52 52),Z2665,Z2665⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4227,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5469 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z6961 u28 28),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u57 Z3034 57),Z7729,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R (R Z5721 u107 107) u117 117),Z1376,Z1376⟩,⟨(R (R Z2292 u76 76) u107 107),Z7149,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3386⟩,⟨⟨(R u7 Z707 7),(R (R Z4866 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),(R Z6744 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z7371,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨(R u20 Z919 20),(R Z5038 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1846,(R Z6852 u68 68),Z1846,Z1846⟩,⟨Z2772,(R Z7578 u28 28),Z2772,Z2772⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3984 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5241 u96 96),Z1032,Z1032⟩,⟨Z1924,(R (R Z6881 u52 52) u68 68),Z1924,Z1924⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7616 u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4423 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1193 20),Z5549,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2162,(R Z6990 u52 52),Z2162,Z2162⟩,⟨(R Z3119 u122 122),(R (R Z7764 u28 28) u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4803 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1471 u61 61),(R Z5779 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7224,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3456⟩,⟨⟨Z758,(R Z4928 u107 107),Z758,Z758⟩,⟨Z1739,(R Z6789 u68 68),Z1739,Z1739⟩,⟨(R Z2610 u122 122),(R Z7444 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4022 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1081,(R Z5294 u117 117),Z1081,Z1081⟩,⟨(R u104 Z1965 104),(R Z6899 u52 52),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2935 57),(R Z7665 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4518 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5613 u96 96) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2198,Z7021,Z2198,Z2198⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7796 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z631,(R (R (R Z4826 u12 12) u76 76) u96 96),Z631,Z631⟩,⟨Z1554,(R Z6017 u68 68),Z1554,Z1554⟩,⟨(R u109 Z2431 109),Z7262,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3524⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4979 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1760,(R Z6815 u68 68),Z1760,Z1760⟩,⟨Z2651,Z7492,Z2651,Z2651⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R Z5433 u96 96),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z6925,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7704,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4658 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1352,(R Z5668 u117 117),Z1352,Z1352⟩,⟨Z2256,(R Z7097 u28 28),Z2256,Z2256⟩,Z3353⟩,⟨⟨Z680,(R (R Z4847 u12 12) u76 76),Z680,Z680⟩,⟨Z1609,(R Z6720 u68 68),Z1609,Z1609⟩,⟨(R u104 Z2497 104),(R Z7333 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3615⟩,⟨⟨Z859,Z5007,Z859,Z859⟩,⟨Z1814,(R (R Z6837 u52 52) u68 68),Z1814,Z1814⟩,⟨Z2706,Z7536,Z2706,Z2706⟩,Z3837⟩⟩,⟨⟨⟨Z267,(R Z4240 u117 117),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z5509 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u104 Z2081 104) u120 120),Z6967,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3071,(R Z7735 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4749 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5734 u117 117),Z1384,Z1384⟩,⟨(R u109 Z2334 109),(R Z7168 u52 52),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3413⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R (R Z6754 u28 28) u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,Z7396,Z2579,Z2579⟩,Z3670⟩,⟨⟨Z954,(R Z5047 u117 117),Z954,Z954⟩,⟨Z1852,(R Z6856 u68 68),Z1852,Z1852⟩,⟨(R u62 Z2781 62),Z7587,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30731 ok30731)
