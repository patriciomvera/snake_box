import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36258 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539321) (lf 891795194960723990) (lf 286725)) (node (lf 90068884478223274941366282) (lf 7896071240443822080028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 9150548936441364922432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941677) (lf 138002265931850) (lf 1941677) (lf 1941677))) (node (node (lf 1269899) (lf 116557292929064) (lf 972881984257458214) (lf 1269899)) (node (lf 12953460881) (lf 100061598367784) (lf 12953460881) (lf 12953460881)) (node (lf 119311441748167) (lf 112157300310092) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307161204) (lf 8781397851398063046664) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5704425491) (lf 1008911876090232843) (lf 909835989131280454) (lf 5704425491)) (node (lf 106115691389105) (lf 7379562415175108132908) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765570287405265141786) (lf 1117019159479009382) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326241) (lf 6125012663782550487052) (lf 3326241) (lf 3326241))) (node (node (lf 532509) (lf 126453166162010) (lf 532509) (lf 532509)) (node (lf 127008023109831) (lf 8265042165009354391606) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007331) (lf 138001461231642) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 909818389160312852) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 3539327) (lf 972878684917268506) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 7822338307344378200092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972619) (lf 7896125307828606435400) (lf 14966972619) (lf 14966972619)) (node (lf 1941681) (lf 7231754255613330292744) (lf 1941681) (lf 1941681))) (node (node (lf 7526974222789667537028) (lf 900814492534374444) (lf 999900283755282474) (lf 7526974222789667537028)) (node (lf 30239992635415) (lf 954873077803057192) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 9150548947436481200212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140754267504860) (lf 882809989696618504) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1543675913) (lf 109960223211592) (lf 1071965570347958342) (lf 1543675913)) (node (lf 13356277955) (lf 900814490588217388) (lf 13356277955) (lf 13356277955)) (node (lf 14832804045) (lf 1130511267736879112) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 7969759128750899150860) (lf 3309867) (lf 3309867))) (node (node (lf 6644097059) (lf 125351439925259) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852041) (lf 963870381855916086) (lf 48933703852041) (lf 48933703852041)) (node (lf 1062975421309026468) (lf 1130500274633703462) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391835) (lf 108864402407444) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 918820094950866972) (lf 882809991575666724) (lf 4630814725)) (node (lf 7449485359) (lf 8265105201110486532124) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 8412679177889687191624) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1071931485487005704) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 1116987273641295883) (lf 882802289357127728) (lf 1302663)) (node (lf 9076653869361651925158) (lf 116554273030184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1008923970718351446) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 909801896888844296) (lf 3227907) (lf 3227907))) (node (node (lf 86871821664394) (lf 1026932871938015243) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681079912863791333380) (lf 963864884297777196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025162911) (lf 138001461116940) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522871) (lf 999903580276899852) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565667) (lf 85767947091996) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 1035927976967716918) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870067985174806694) (lf 1130525563669954602) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 1071967769371164692) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 85770967531548) (lf 828759099599880230) (lf 1630343)) (node (lf 35737416622125) (lf 1035913683316555804) (lf 35737416622125) (lf 35737416622125)) (node (lf 990910679573217476) (lf 9150620998433449492552) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147447) (lf 8191047997842755108872) (lf 8121147447) (lf 8121147447))) (node (node (lf 663569) (lf 1026920779659116598) (lf 972885284000301124) (lf 663569)) (node (lf 532541) (lf 123152416636968) (lf 532541) (lf 532541)) (node (lf 136903762026697) (lf 123152416637018) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326221) (lf 104463000043532) (lf 3326221) (lf 3326221))) (node (node (lf 253979) (lf 117657073041494) (lf 253979) (lf 253979)) (node (lf 7822338331541218279556) (lf 9150611975841031946284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025212121) (lf 1130496975025029142) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162439) (lf 972859988789870612) (lf 3162439) (lf 3162439))) (node (node (lf 1035923583015338118) (lf 774704904928591900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140427) (lf 8412634137495366893632) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030076604459) (lf 138003608961118) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 855780696290361366) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3391869) (lf 6272631660065350516762) (lf 286731)) (node (lf 95668988559498) (lf 8486367050803601473564) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695823) (lf 105560230543424) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 138003608223824) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 123154362794024) (lf 7453376409769309945894) (lf 42334217805837)) (node (lf 1499315) (lf 100062672109608) (lf 1499315) (lf 1499315)) (node (lf 122610110881943) (lf 1008918473831350348) (lf 122610110881943) (lf 122610110881943)) (node (lf 16711884985) (lf 7231916385199915925512) (lf 16711884985) (lf 16711884985))) (node (node (lf 3691175955) (lf 1035933474257109003) (lf 972888582937837642) (lf 3691175955)) (node (lf 140750441922744) (lf 864785692495446060) (lf 140750441922744) (lf 140750441922744)) (node (lf 6241869901) (lf 138004682154094) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 7231817308207136849932) (lf 3211559) (lf 3211559))) (node (node (lf 6510092317) (lf 136347495645195) (lf 6510092317) (lf 6510092317)) (node (lf 8486466157489772093574) (lf 7822338321638029361206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 59930162274341) (lf 1130534358689366042) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342673) (lf 909820588183601172) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 85770966990876) (lf 828753601907441700) (lf 1335443)) (node (lf 95119232770189) (lf 8412634117704157593628) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 8486421118188385828936) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 693629111150739464) (lf 958563) (lf 958563))) (node (node (lf 385055) (lf 954857688062918700) (lf 7453367404769078444074) (lf 385055)) (node (lf 1396180759362289686) (lf 1026930672914726952) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332287348821) (lf 116555346821204) (lf 53332287348821) (lf 53332287348821)) (node (lf 25636552798) (lf 972881982244192264) (lf 25636552798) (lf 25636552798))) (node (node (lf 172041) (lf 1026930675263766600) (lf 8191327257303536304202) (lf 172041)) (node (lf 13624729795) (lf 918828888023990316) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 137997836746760) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 104465953816588) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 1117018061242564708) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125765) (lf 9150548930943806783542) (lf 119310502125765) (lf 119310502125765)) (node (lf 13208400242012121219110) (lf 1130512369261789222) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539291) (lf 122058542137364) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074117765) (lf 954848892238331932) (lf 972881984123240484) (lf 11074117765)) (node (lf 11879702699) (lf 1008892084881145884) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1008916274136957000) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 6493929528659879837704) (lf 2056371) (lf 2056371))) (node (node (lf 1695903) (lf 900819990092513334) (lf 7969903263730184568880) (lf 1695903)) (node (lf 12953526455) (lf 116555346772008) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769417) (lf 1117010363385856086) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 972852292208951304) (lf 3350935) (lf 3350935))) (node (node (lf 6241361947) (lf 1117004865827602439) (lf 6241361947) (lf 6241361947)) (node (lf 125907840311491) (lf 963864885371519020) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269275294) (lf 1130534357749841932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473723) (lf 7969903243938975268876) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565637) (lf 85769020833820) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 7822320312737077985344) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040039) (lf 1130511270421233712) (lf 2040039) (lf 2040039)) (node (lf 3539301) (lf 828747003898052630) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760605864921497911300) (lf 1116978477548142603) (lf 104465954029606) (lf 79791760605864921497911300)) (node (lf 35737416605713) (lf 864785690750451752) (lf 35737416605713) (lf 35737416605713)) (node (lf 120960776315076) (lf 8265096220299510841420) (lf 120960776315076) (lf 120960776315076)) (node (lf 7986798679) (lf 7453223270889304653832) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 100064887128118) (lf 972886383511928902) (lf 11879456905)) (node (lf 4362575901) (lf 1117018059967332392) (lf 4362575901) (lf 4362575901)) (node (lf 1117015867454570708) (lf 1117018059967332442) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260687) (lf 76971182817292) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 1035945568885194763) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 7379562420672666271798) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214564942040) (lf 1130511268676403222) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293511) (lf 765696601867108372) (lf 3293511) (lf 3293511))) (node (node (lf 26940786663461) (lf 7527091322972686172188) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 7896161332227578953792) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535279146) (lf 138002266832970) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3359091) (lf 101165136740374) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 828755800259641370) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 7822320292945868685340) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1008911876761583680) (lf 7449747535) (lf 7449747535)) (node (lf 7449927759) (lf 1130534363252768862) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017453136398098436) (lf 9329000488) (lf 8191264187117543702566) (lf 81000834017453136398098436)) (node (lf 12282388627) (lf 963875879145439272) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 9150611993433217990732) (lf 122609976631495) (lf 122609976631495)) (node (lf 761917) (lf 7969786148149640167432) (lf 761917) (lf 761917))) (node (node (lf 118209782145171) (lf 1116998269764829248) (lf 1071975471321563224) (lf 118209782145171)) (node (lf 4765294659) (lf 9150449846254446313516) (lf 4765294659) (lf 4765294659)) (node (lf 6510321693) (lf 1130485978969063432) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 855774098549407756) (lf 3326247) (lf 3326247))) (node (node (lf 6510092305) (lf 1035951066443415563) (lf 6510092305) (lf 6510092305)) (node (lf 48933166964805) (lf 918834386655871030) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076771388835266596) (lf 138001058660388) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473749) (lf 972874282441244692) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 774704900767711243) (lf 7969759141945038684196) (lf 1089541)) (node (lf 792728653582860428) (lf 7896161312436369653788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 954873078205808712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 101164196724744) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 94564040146951) (lf 104465954111536) (lf 1187979)) (node (lf 101717107957911) (lf 954875276826345512) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 1008922871877861460) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018049) (lf 882780299124572168) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 109960223342664) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 918828889097732140) (lf 15235375299) (lf 15235375299)) (node (lf 6510338127) (lf 137998104690700) (lf 6510338127) (lf 6510338127)) (node (lf 3244337) (lf 101164465651724) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 136347495776267) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125705) (lf 100062672404534) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007335) (lf 1130534359494672422) (lf 15504007335) (lf 15504007335)) (node (lf 3318163) (lf 909835981346619412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 85771235835932) (lf 7969903257133114802212) (lf 1105927)) (node (lf 11745452199) (lf 1116978477548650524) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 8412724213885960978504) (lf 46734814781461) (lf 46734814781461)) (node (lf 1126035161941164210) (lf 7305586267904576503816) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1140957193) (lf 954863185889493046) (lf 111063426596938) (lf 1140957193)) (node (lf 136352328261814) (lf 1117010363385823272) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622509781) (lf 9150593984532266614870) (lf 123709622509781) (lf 123709622509781)) (node (lf 3547567) (lf 8781650052977196253192) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663780156267462668) (lf 116557561413716) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 1035922479141044268) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690051161) (lf 137999849668628) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375425) (lf 747680004065902612) (lf 3375425) (lf 3375425))) (node (node (lf 56628003282983) (lf 7379472334386467536924) (lf 56628003282983) (lf 56628003282983)) (node (lf 113263389532354) (lf 8412616123096857378880) (lf 113263389532354) (lf 113263389532354)) (node (lf 1876169) (lf 1130522265537675312) (lf 1876169) (lf 1876169)) (node (lf 3457383) (lf 855774099220496406) (lf 3457383) (lf 3457383)))) (node (node (node (lf 109960827576454) (lf 94560953106443) (lf 101166210482214) (lf 109960827576454)) (node (lf 11215908654132681342992) (lf 963864884028997672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 9150539935839179931724) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 828753600028393480) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 918839886160166976) (lf 118759604551760) (lf 1812111379)) (node (lf 105565935550638) (lf 7379517379178834346028) (lf 105565935550638) (lf 105565935550638)) (node (lf 52233044189211) (lf 8486529217773582450784) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277079) (lf 6051207673089068548108) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 1117010364392734806) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 8265006136212335362102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 1130525562327777302) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 891797393312530452) (lf 3490121) (lf 3490121))) (node (node (lf 1333091880732508196) (lf 8264961085922410414108) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388872717) (lf 8486457142587358347328) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 138004682752110) (lf 7315742821) (lf 7315742821)) (node (lf 3506547) (lf 891817189890899990) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 8781415875692177211418) (lf 1335429)) (node (lf 26941055082509) (lf 8412616103305648078876) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 9150611986836148224064) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 6051162634893771505672) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 136348770959400) (lf 7453277332776530870314) (lf 112710479093893)) (node (lf 12349489316) (lf 1035933474257109032) (lf 12349489316) (lf 12349489316)) (node (lf 122609976533143) (lf 8265105231896812109908) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056413) (lf 909828288926007304) (lf 2056413) (lf 2056413))) (node (node (lf 963870385950048390) (lf 954873077803057159) (lf 972885277557784644) (lf 963870385950048390)) (node (lf 5570617411) (lf 900814489514475564) (lf 5570617411) (lf 5570617411)) (node (lf 105180088500219139439820828) (lf 1130496974085505032) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3457321) (lf 7453232280287582666764) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 1117015860944044043) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 8412670160794827784246) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909316706469) (lf 137999715794980) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408215) (lf 12348686356) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 864776899422322716) (lf 7969786163542802956324) (lf 1409392645)) (node (lf 1062946280693858444) (lf 8486457122796149047324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632368042000) (lf 954873079279550536) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 909801896485748744) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 1026915282100977708) (lf 909831590145245232) (lf 1695889)) (node (lf 101717107859607) (lf 1035940071326973992) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 9150611997831264501844) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 891787498379329544) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 112156226453515) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 8412670155297269645356) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376087583) (lf 1130494775330652172) (lf 6376087583) (lf 6376087583)) (node (lf 3408183) (lf 891817189219811340) (lf 3408183) (lf 3408183))) (node (node (lf 55528357437477) (lf 864776894657396764) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495625) (lf 1008906379203444790) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1130512369530224682) (lf 16577781959) (lf 16577781959)) (node (lf 3473761) (lf 1071965570347876372) (lf 3473761) (lf 3473761)))) (node (node (node (lf 581639) (lf 1026906486007955484) (lf 828755801064947750) (lf 581639)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 8486529204579442917448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 8191029983444245594120) (lf 2023543) (lf 2023543))) (node (node (lf 139273) (lf 100064886997046) (lf 130854635896942) (lf 139273)) (node (lf 172627352502298) (lf 7114276904) (lf 172627352502298) (lf 172627352502298)) (node (lf 136904298930391) (lf 9150621006130030886998) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 747674506507747340) (lf 3178765) (lf 3178765))) (node (node (lf 120956816408716) (lf 116555346771979) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747289221) (lf 1008900881645305900) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338129) (lf 138004682096660) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 882787994900283412) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952419553286) (lf 774704903854850076) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112163810721930) (lf 7822338327135587500096) (lf 112163810721930) (lf 112163810721930)) (node (lf 61030211084331) (lf 138001998348358) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441003) (lf 8191102048734865047574) (lf 3441003) (lf 3441003)))) (node (node (node (lf 221195) (lf 109955994943495) (lf 882809991709884454) (lf 221195)) (node (lf 12953460911) (lf 1116987273641295912) (lf 12953460911) (lf 12953460911)) (node (lf 65426780905495) (lf 9150548943038434689100) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 7453232278088559411208) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 963875879145439243) (lf 909834889619652676) (lf 14161207443)) (node (lf 105015575691422) (lf 8264961094718503436332) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625001034) (lf 9150621011627589025888) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195163) (lf 7231799293808627335180) (lf 3195163) (lf 3195163))) (node (node (lf 999903581552459926) (lf 123151745499147) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 118210990497987) (lf 7527172402059630149686) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504023779) (lf 765696606900404250) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 891802890870751252) (lf 3293515) (lf 3293515))) (node (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8265105220901695832128) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 138001997496390) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 7305793441184017317910) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 8191246163922941165590) (lf 548869)) (node (lf 783720904639398026) (lf 864776896402423836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062970472097464460) (lf 1008911876090445888) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906676941) (lf 1130525565817438282) (lf 15906676941) (lf 15906676941))) (node (node (lf 1400971) (lf 117656804573224) (lf 7453367402570055188518) (lf 1400971)) (node (lf 864788446912544912) (lf 1008906378532012072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748119) (lf 1117004865827717196) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693419988264583256) (lf 6494019600652427411464) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5704491029) (lf 1026926277217255488) (lf 108864402489414) (lf 5704491029)) (node (lf 141300197695665) (lf 7527136367765052981292) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810525) (lf 137997837049864) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 6272586616372495335436) (lf 3195173) (lf 3195173))) (node (node (lf 794653) (lf 7114276875) (lf 794653) (lf 794653)) (node (lf 7896134315035445444742) (lf 8412616117599299239990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1035953273856082082) (lf 1130512368456482842) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 972868784883023892) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 9060024331) (lf 999900282681540634) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 7896125283639350624284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714443) (lf 918844281186779208) (lf 16040714443) (lf 16040714443)) (node (lf 2105521) (lf 7453115184498247565320) (lf 2105521) (lf 2105521))) (node (node (lf 7527046280383705464964) (lf 900814492802809900) (lf 909831589742592042) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 963880277192015912) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 1008922871206723668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986864223) (lf 891817188951375880) (lf 7986864223) (lf 7986864223))) (node (node (lf 188425) (lf 109957203165195) (lf 8191327255104513048646) (lf 188425)) (node (lf 13624713411) (lf 9150485875051465343020) (lf 13624713411) (lf 13624713411)) (node (lf 14832803997) (lf 1130512367248523272) (lf 14832803997) (lf 14832803997)) (node (lf 3326251) (lf 855780695619272716) (lf 3326251) (lf 3326251))) (node (node (lf 3422904355) (lf 125353654567012) (lf 3422904355) (lf 3422904355)) (node (lf 12101460473106039095364) (lf 8265105215404137693238) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892455) (lf 138001058676774) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 111063425695764) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 918820095219302428) (lf 891817190830424100) (lf 9463472261)) (node (lf 3154468903) (lf 8486466129995403804700) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 8486466154184659615816) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 6051207670890045292552) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 7969876242132420296752) (lf 1433735)) (node (lf 9076653869361651925142) (lf 1008922871206674472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 1026938369496268886) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 7969903241739952013320) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1035940071326973963) (lf 1286173) (lf 1286173)) (node (lf 112713432342723) (lf 8265105209906579554348) (lf 112713432342723) (lf 112713432342723)) (node (lf 123160269340878) (lf 1130512367516958732) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359035) (lf 7453367388276404027404) (lf 3359035) (lf 3359035))) (node (node (lf 15369281699) (lf 1008892084880736284) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 9150620988537844842550) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892581) (lf 1130534359763107882) (lf 1892581) (lf 1892581)) (node (lf 3424613) (lf 118753162035220) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122313) (lf 85771235967004) (lf 7305703377987562766374) (lf 1122313)) (node (lf 35737416622121) (lf 9150620974244193681436) (lf 35737416622121) (lf 35737416622121)) (node (lf 120960776315090) (lf 1117002666804592712) (lf 120960776315090) (lf 120960776315090)) (node (lf 974951) (lf 6272631650169745866760) (lf 974951) (lf 974951))) (node (node (lf 5436219409) (lf 1026920777309929483) (lf 999906881764573252) (lf 5436219409)) (node (lf 499757) (lf 1117015860944044072) (lf 499757) (lf 499757)) (node (lf 136904298930377) (lf 1117015860944044122) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 882782497342128140) (lf 3162383) (lf 3162383))) (node (node (lf 253975) (lf 1008923973335646294) (lf 253975) (lf 253975)) (node (lf 8412634141899923931268) (lf 1035922479409578028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490649) (lf 1130500273559961622) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211591) (lf 999881586956746772) (lf 3211591) (lf 3211591))) (node (node (lf 1035927981061849222) (lf 9150359765465805717532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 8486421113790339317824) (lf 59928820162635) (lf 59928820162635)) (node (lf 58830516477995) (lf 138004682702958) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 7969786155846221561878) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 7453223280784909303834) (lf 548875)) (node (lf 1417261) (lf 864776897476165660) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 1116998268757950528) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 138004682096720) (lf 7449960551) (lf 7449960551))) (node (node (lf 80999653353768227677749252) (lf 125351036780551) (lf 891803991053746214) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 1116992771199516712) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 9150593979034708475980) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 7305703361494888349704) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3691241495) (lf 105562176831552) (lf 118760007204944) (lf 3691241495)) (node (lf 140750441922736) (lf 8265006130714777223212) (lf 140750441922736) (lf 140750441922736)) (node (lf 6241869853) (lf 1130480481410842632) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 7305604284502109274124) (lf 3227943) (lf 3227943))) (node (node (lf 532497) (lf 136348770959450) (lf 532497) (lf 532497)) (node (lf 8486466157489704943750) (lf 918834385582129206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604257418382426180) (lf 1130494776941264932) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375445) (lf 104465416192020) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 85771235426332) (lf 7305658340891777351716) (lf 1597587)) (node (lf 97318390243469) (lf 8486421093999130017820) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 918844282260521032) (lf 53331750412361) (lf 53331750412361)) (node (lf 958547) (lf 738665108095533064) (lf 958547) (lf 958547))) (node (node (lf 647199) (lf 954857688331354156) (lf 7453376411968333201450) (lf 647199)) (node (lf 11437512780695877238806) (lf 1035937872303685672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603593) (lf 1117009263874228308) (lf 48934106603593) (lf 48934106603593)) (node (lf 25636487262) (lf 999903580008464392) (lf 25636487262) (lf 25636487262))) (node (node (lf 729109) (lf 1026930672914726923) (lf 8781623067663315697738) (lf 729109)) (node (lf 14161600707) (lf 8265060173910305767468) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 1130522262853320712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 882806691430170636) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 126450951569419) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 1008906378532306998) (lf 13490512069) (lf 13490512069)) (node (lf 13208400238163494748198) (lf 1130514568285077542) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178845) (lf 891820483057057812) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221601413) (lf 963856087935844363) (lf 7969876235535350530084) (lf 13221601413)) (node (lf 11879702695) (lf 1026906483659063324) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1026930672914874440) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 828744803935240200) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 900819990360948790) (lf 972874282441506864) (lf 1695919)) (node (lf 16711622839) (lf 1117009263874179112) (lf 16711622839) (lf 16711622839)) (node (lf 6510288969) (lf 8412724221582542372950) (lf 6510288969) (lf 6510288969)) (node (lf 3416479) (lf 999873890375827464) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 1117004865827602443) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 9150548925446248644652) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926440472734) (lf 137998775795732) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506491) (lf 8191264172823892541452) (lf 3506491) (lf 3506491))) (node (node (lf 15369281669) (lf 1116978477548240924) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 7896107289032050409536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1892553) (lf 1130512369932877872) (lf 1892553) (lf 1892553)) (node (lf 3359079) (lf 855768601662275606) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79174032212100) (lf 1116978478823964700) (lf 882806693175001126) (lf 79174032212100)) (node (lf 35737416572945) (lf 900814488306286632) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 8412670172889455689804) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 738665111048454152) (lf 7986798647) (lf 7986798647))) (node (node (lf 96766755176584) (lf 1116992771199516683) (lf 999907981276201030) (lf 96766755176584)) (node (lf 4094009373) (lf 1117019159478976552) (lf 4094009373) (lf 4094009373)) (node (lf 1117012018962530504) (lf 126450951569498) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293455) (lf 972854491231715340) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 1035945571368353878) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 140752589668572) (lf 1130512368188047382) (lf 140752589668572) (lf 140752589668572)) (node (lf 3342663) (lf 101165404733460) (lf 3342663) (lf 3342663))) (node (node (lf 22542605918217) (lf 7822239228152575868956) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688525) (lf 954868680159297600) (lf 51132458688525) (lf 51132458688525)) (node (lf 13355929156955920744490) (lf 16845881424) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391859) (lf 972878684648833046) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 7453250302382673575962) (lf 1106053)) (node (lf 59926403964965) (lf 7896107269240841109532) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 9150593972437638709312) (lf 5302214727) (lf 5302214727)) (node (lf 7449927727) (lf 630578715964833800) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293082253) (lf 136347495235591) (lf 972868784883367974) (lf 95118293082253)) (node (lf 12416606373) (lf 105559156588584) (lf 12416606373) (lf 12416606373)) (node (lf 122609976631447) (lf 9150621000632472748108) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711431637323710524) (lf 104465953783816) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118209782210711) (lf 1116998268757737483) (lf 891820483728162884) (lf 118209782210711)) (node (lf 5033730115) (lf 7527172396562072010796) (lf 5033730115) (lf 5033730115)) (node (lf 6241820749) (lf 1130488177992351752) (lf 6241820749) (lf 6241820749)) (node (lf 3375401) (lf 7969732107153134878732) (lf 3375401) (lf 3375401))) (node (node (lf 10625756967207314882576) (lf 123152416636939) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 40136939708425) (lf 9150503894947532996662) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418382180388) (lf 138001461313572) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490133) (lf 12752191508) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 774704907143184412) (lf 8781415881189735350308) (lf 872488965)) (node (lf 1062946280693907620) (lf 954848888949997596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396576851988690042896) (lf 8265096218100487585864) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 104462731608072) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 94567328858156) (lf 909828291610361904) (lf 1187975)) (node (lf 105015777091751) (lf 112156226453544) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 9150593983432754987092) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105569) (lf 7969876220142187741192) (lf 2105569) (lf 2105569))) (node (node (lf 50029725442067) (lf 1117002667811340360) (lf 50029725442067) (lf 50029725442067)) (node (lf 8338874188302428700867) (lf 9150503889449974857772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338079) (lf 1130485979237498892) (lf 6510338079) (lf 6510338079)) (node (lf 3309873) (lf 972878683977744396) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 136348770959466) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 1116992771199811638) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 1130500274902138922) (lf 16577847527) (lf 16577847527)) (node (lf 3342687) (lf 108857020432404) (lf 3342687) (lf 3342687)))) (node (node (node (lf 73735) (lf 1008892087498440732) (lf 972867685371740196) (lf 73735)) (node (lf 12819226795) (lf 8412724189696705167388) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 8486511190180933402696) (lf 51133264076869) (lf 51133264076869)) (node (lf 991349) (lf 7453160220494521352200) (lf 991349) (lf 991349))) (node (node (lf 139277) (lf 963870384875814966) (lf 12752191568) (lf 139277)) (node (lf 4093992987) (lf 123151745499176) (lf 4093992987) (lf 4093992987)) (node (lf 119311441764553) (lf 8486529212276024311894) (lf 119311441764553) (lf 119311441764553)) (node (lf 3383707) (lf 675616911396077580) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 1008922873824018516) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377215173) (lf 94565114265644) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338141) (lf 138000118136852) (lf 6510338141) (lf 6510338141)) (node (lf 3408193) (lf 792716001010696212) (lf 3408193) (lf 3408193))) (node (node (lf 56628540153895) (lf 7527046286976412385308) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 8486403099391829803072) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711983305) (lf 1130525564072607792) (lf 16711983305) (lf 16711983305)) (node (lf 3539303) (lf 828753600967917590) (lf 3539303) (lf 3539303)))) (node (node (node (lf 109960827576452) (lf 94567328481320) (lf 972878685722574886) (lf 109960827576452)) (node (lf 11215908654132681310224) (lf 94564040146984) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 47834326425623) (lf 8265105227498765598796) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 855775197792616456) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 954868683179196480) (lf 999917876880851032) (lf 1812127763)) (node (lf 105565935550622) (lf 7527091331768779194412) (lf 105565935550622) (lf 105565935550622)) (node (lf 51133398278171) (lf 1026943867457142880) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326231) (lf 6272568601973985820684) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 1117010363385823243) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 8412580088802280210486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 909811792090447892) (lf 3195211) (lf 3195211))) (node (node (lf 1333088032240467976) (lf 8412535038512355262492) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939109294114947084) (lf 954868681233039424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 138001863278660) (lf 7315742797) (lf 7315742797)) (node (lf 3252619) (lf 909831588400414742) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 7453277323980437848090) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 8486403079600620503068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731143) (lf 9150620994035402981440) (lf 7449731143) (lf 7449731143)) (node (lf 1958125) (lf 6124949611188743929864) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835717) (lf 819749699241558060) (lf 7969786166841337839658) (lf 112711552835717)) (node (lf 1458340) (lf 105560230330408) (lf 1458340) (lf 1458340)) (node (lf 9076798002144061571270) (lf 8412679184486756958292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105581) (lf 101164197216264) (lf 2105581) (lf 2105581))) (node (node (lf 963870386419851398) (lf 954873081225707592) (lf 8781623064364780814404) (lf 963870386419851398)) (node (lf 6644359235) (lf 8265042159511796252716) (lf 6644359235) (lf 6644359235)) (node (lf 15101305045) (lf 1130500272620437512) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 828755799320117260) (lf 3522857) (lf 3522857))) (node (node (lf 6644080675) (lf 1117015862219309152) (lf 6644080675) (lf 6644080675)) (node (lf 48933703852101) (lf 8486457137089800208438) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 1130525563267301412) (lf 15906676933) (lf 15906676933)) (node (lf 3424599) (lf 118759604551700) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 864776894657298443) (lf 104465954013220) (lf 2483134469)) (node (lf 1433647) (lf 954848890023739420) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 9150539933640156676168) (lf 1728595) (lf 1728595)) (node (lf 13651122103079349665842) (lf 74772159561736) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302667) (lf 1035922481624170540) (lf 104465416454192) (lf 1302667)) (node (lf 135802102669463) (lf 112157300195368) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901719) (lf 1035944469642133588) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 7969885227341442498568) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 112159514902604) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 8486457131592242069548) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376054815) (lf 1130496974353940492) (lf 6376054815) (lf 6376054815)) (node (lf 3424567) (lf 909831587729326092) (lf 3424567) (lf 3424567))) (node (node (lf 10773096719422698307588) (lf 900805692213231644) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270217) (lf 9150593966940080570422) (lf 14564270217) (lf 14564270217)) (node (lf 15503777959) (lf 1130514568553513002) (lf 15503777959) (lf 15503777959)) (node (lf 3490145) (lf 111056043720724) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122439) (lf 1026906486276390940) (lf 7453250308979743342630) (lf 1122439)) (node (lf 16040583343) (lf 8486529180390187106332) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400518164) (lf 1026930673317609544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 991351) (lf 8781325793804024987656) (lf 991351) (lf 991351))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 891820490707484740) (lf 3288473609)) (node (lf 172627352436762) (lf 136347495645224) (lf 172627352436762) (lf 172627352436762)) (node (lf 136903762043081) (lf 1117010363385987158) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195149) (lf 765688905285664780) (lf 3195149) (lf 3195149))) (node (node (lf 120956816408716) (lf 1117009263874179083) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907840311429) (lf 9150593961442522431532) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510321753) (lf 1130488178931875862) (lf 6510321753) (lf 6510321753)) (node (lf 3178821) (lf 891795194289242132) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952352403462) (lf 8264916049926136627228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263322349706) (lf 7896125303430559924288) (lf 113263322349706) (lf 113263322349706)) (node (lf 59930565173323) (lf 138002266783818) (lf 59930565173323) (lf 59930565173323)) (node (lf 3457387) (lf 6494019608349008805910) (lf 3457387) (lf 3457387)))) (node (node (node (lf 352267) (lf 109960223064104) (lf 891817190964641830) (lf 352267)) (node (lf 106114751766673) (lf 864791188308672552) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 1008918473160212556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117028512710705334) (lf 747672310303211528) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013756563) (lf 105562176700480) (lf 107764890861636) (lf 12013756563)) (node (lf 1581121) (lf 8412535047308448284716) (lf 1581121) (lf 1581121)) (node (lf 12765570287955625000986) (lf 1117015860944126048) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277083) (lf 7453160222693544607756) (lf 3277083) (lf 3277083))) (node (node (lf 253981) (lf 123154631229530) (lf 253981) (lf 253981)) (node (lf 118211393167559) (lf 7822320307239519846454) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369789635) (lf 1130496975293464602) (lf 15369789635) (lf 15369789635)) (node (lf 3375437) (lf 101166210138132) (lf 3375437) (lf 3375437))) (node (node (lf 7181017131) (lf 7379562406379015110684) (lf 7181017131) (lf 7181017131)) (node (lf 121509793800333) (lf 8412679173491640680512) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 1130522267014070342) (lf 7315497005) (lf 7315497005)) (node (lf 3449251) (lf 7453367393773962166294) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 909809593470238742) (lf 548871)) (node (lf 95669055742090) (lf 8265006121918684200988) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707854107422429315212) (lf 1026926274868363328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1130534361910591562) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 6040125447) (lf 882796791798988838) (lf 1663115)) (node (lf 1466419) (lf 1026920777309929512) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 8412724216084984234060) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307144792) (lf 7453250292487068925960) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5704425477) (lf 1026926274868150283) (lf 972886383914582086) (lf 5704425477)) (node (lf 106115624272048) (lf 7822284272944942678060) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321755) (lf 137998776573974) (lf 6510321755) (lf 6510321755)) (node (lf 3227941) (lf 828747003226963980) (lf 3227941) (lf 3227941))) (node (node (lf 4362313745) (lf 9329000538) (lf 4362313745) (lf 4362313745)) (node (lf 8486430125394151096454) (lf 900819988146356278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1130514567479771162) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 101166478606356) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 117656804573195) (lf 909831588668850202) (lf 1335435)) (node (lf 97318390292645) (lf 918820091930968092) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 8265060189303468556360) (lf 14966972615) (lf 14966972615)) (node (lf 140753462198448) (lf 630578719991365640) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 7527046286980976582794) (lf 918828891043889196) (lf 972881984525893674) (lf 7527046286980976582794)) (node (lf 1396146124410372118) (lf 109957203165224) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9076798001593970114710) (lf 1026937269984641108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640652382) (lf 909831587460890632) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 729111) (lf 1008916276754251848) (lf 8781623065464292442182) (lf 729111)) (node (lf 14161584323) (lf 7822338316140471222316) (lf 14161584323) (lf 14161584323)) (node (lf 14832738461) (lf 909801899371872264) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 7453277316283856453644) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 1117018060974129252) (lf 11208532131) (lf 11208532131)) (node (lf 12101460469257547055112) (lf 8412679167994082541622) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61029808136231) (lf 138001461329958) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473755) (lf 12751339540) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074084997) (lf 954848891969896476) (lf 909831589339938852) (lf 11074084997)) (node (lf 7449468971) (lf 963856089278496796) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 963880278534307912) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 6124994647185017716744) (lf 2056419) (lf 2056419))) (node (node (lf 1695879) (lf 864791193073483830) (lf 7453376415266868084784) (lf 1695879)) (node (lf 9076626847213796245654) (lf 1026937269984591912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 1035945568885227606) (lf 5973385289) (lf 5973385289)) (node (lf 3285391) (lf 8191264170624869285896) (lf 3285391) (lf 3285391))) (node (node (lf 1946378261) (lf 112157300195339) (lf 1946378261) (lf 1946378261)) (node (lf 117111478853827) (lf 8412679162496524402732) (lf 117111478853827) (lf 117111478853827)) (node (lf 1008928926440472734) (lf 1130514566540247052) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 7453376395475658784780) (lf 3391803) (lf 3391803))) (node (node (lf 11611185285) (lf 1026906483658653724) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 1116992771199942710) (lf 58829979639883) (lf 58829979639883)) (node (lf 16711999717) (lf 138001058758704) (lf 16711999717) (lf 16711999717)) (node (lf 3457381) (lf 999917870841004052) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4899086345) (lf 1116978477548142599) (lf 7453277330577507614758) (lf 4899086345)) (node (lf 35737416605737) (lf 1116978477548781596) (lf 35737416605737) (lf 35737416605737)) (node (lf 118761551708356) (lf 7896161338824648720460) (lf 118761551708356) (lf 118761551708356)) (node (lf 974935) (lf 6493992579054663139336) (lf 974935) (lf 974935))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 909835988728627270) (lf 9731940489)) (node (lf 499741) (lf 1035953265466703912) (lf 499741) (lf 499741)) (node (lf 9150593986187843240136) (lf 1035953265466703962) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3211535) (lf 891789696731086860) (lf 3211535) (lf 3211535))) (node (node (lf 778271) (lf 1008923970718318603) (lf 778271) (lf 778271)) (node (lf 8412670170696942895236) (lf 9150620983040286703660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564942040) (lf 138001058545686) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227975) (lf 738675003700232212) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981531652230) (lf 7084369465202851627036) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 918839884214009920) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475786) (lf 138001864179780) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3342703) (lf 104465953898518) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 3441021) (lf 828753601236353050) (lf 548883)) (node (lf 26941055131685) (lf 9150449837458353291292) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 8412724209487914467392) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 1130525566756962392) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000833945388945089052676) (lf 125353386082344) (lf 909818389563260966) (lf 81000833945388945089052676)) (node (lf 1466515) (lf 900825483422728232) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 8486529206778466173004) (lf 119311441649815) (lf 119311441649815)) (node (lf 893021) (lf 7453277314084833198088) (lf 893021) (lf 893021))) (node (node (lf 5838921751) (lf 105560230330379) (lf 122058542137424) (lf 5838921751)) (node (lf 140750441873584) (lf 8412580083304722071596) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510321749) (lf 74774642589704) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 7453178237092054122508) (lf 3260711) (lf 3260711))) (node (node (lf 794641) (lf 1026943869403299936) (lf 794641) (lf 794641)) (node (lf 1646665) (lf 8265060179407863906358) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426148) (lf 1130496975964553252) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391829) (lf 891809487940616212) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 774704900767711239) (lf 7453232293481722200100) (lf 1597603)) (node (lf 130304007577741) (lf 918820093004709916) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 9150503904843137646664) (lf 53331750395977) (lf 53331750395977)) (node (lf 958515) (lf 747672307484491784) (lf 958515) (lf 958515))) (node (node (lf 647215) (lf 963864887317676076) (lf 909820588586516522) (lf 647215)) (node (lf 1396180759362191382) (lf 109958276907048) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 66526426882133) (lf 8412724220483030745172) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105593) (lf 7305793433487435923464) (lf 2105593) (lf 2105593))) (node (node (lf 729097) (lf 1035937874518523976) (lf 1071975465952673872) (lf 729097)) (node (lf 15235342531) (lf 8412634126500250615852) (lf 15235342531) (lf 15235342531)) (node (lf 6510338139) (lf 1130525561388253192) (lf 6510338139) (lf 6510338139)) (node (lf 3522861) (lf 891813890684928012) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 1117019159478976523) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 1026920777310224438) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911075) (lf 137999850012710) (lf 16040911075) (lf 16040911075)) (node (lf 3211615) (lf 909834881834975252) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221798021) (lf 963856091493089308) (lf 891802891542118436) (lf 13221798021)) (node (lf 12819243183) (lf 1035913683048022044) (lf 12819243183) (lf 12819243183)) (node (lf 963886882651390098) (lf 109958277054536) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1859763) (lf 855766401699463176) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 918834388870463542) (lf 107764891713604) (lf 7600842271574581133446)) (node (lf 136902151184567) (lf 1026938369496236072) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967257) (lf 8486511197877514797142) (lf 8120967257) (lf 8120967257)) (node (lf 3449251) (lf 1071931485487497224) (lf 3449251) (lf 3449251))) (node (node (lf 1946329101) (lf 1117004867103031372) (lf 1946329101) (lf 1946329101)) (node (lf 117111747322053) (lf 1008900880974168108) (lf 117111747322053) (lf 117111747322053)) (node (lf 122609909481630) (lf 137999044263956) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522875) (lf 8191327223218675843084) (lf 3522875) (lf 3522875))) (node (node (lf 1026915284114751620) (lf 6715389547731715719196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 900825484630753344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16711999689) (lf 1130514568956166192) (lf 16711999689) (lf 16711999689)) (node (lf 3408231) (lf 6272631657866327261206) (lf 3408231) (lf 3408231)))) (node (node (node (lf 900799099506311300) (lf 94560953106439) (lf 891813892429758502) (lf 900799099506311300)) (node (lf 91880723694654925561987088) (lf 918828887084204072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775721031) (lf 8486457149184428113996) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 7969732104954111623176) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 111063023091786) (lf 1204243)) (node (lf 106115691372719) (lf 136347495776296) (lf 106115691372719) (lf 106115691372719)) (node (lf 1117015867454570696) (lf 1117019159478976602) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326223) (lf 999876089398591500) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 117654858416139) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 7896071254737473241142) (lf 56630687899719) (lf 56630687899719)) (node (lf 140752589668568) (lf 1130514567211335702) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408201) (lf 104463939616788) (lf 3408201) (lf 3408201))) (node (node (lf 26940786663433) (lf 7896026204447548293148) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 8265096213702441074752) (lf 59928551710733) (lf 59928551710733)) (node (lf 13355938164155175485482) (lf 138003206357080) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424627) (lf 999900282413105174) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 765696604417376282) (lf 1138821)) (node (lf 59926403964941) (lf 900805693421453340) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 8486529200181396406336) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 5534653800828964536328) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479126669) (lf 136348502523944) (lf 8191327237512327004198) (lf 112710479126669)) (node (lf 12349489316) (lf 1008911876090232872) (lf 12349489316) (lf 12349489316)) (node (lf 118211661586583) (lf 1117004865827848268) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105595) (lf 882806691161735176) (lf 2105595) (lf 2105595))) (node (node (lf 819742003734659206) (lf 1116998270033264704) (lf 7969885260326791331908) (lf 819742003734659206)) (node (lf 6644342851) (lf 7822320301741961707564) (lf 6644342851) (lf 6644342851)) (node (lf 6241820701) (lf 1130493675550572552) (lf 6241820701) (lf 6241820701)) (node (lf 3408169) (lf 828753600296828940) (lf 3408169) (lf 3408169))) (node (node (lf 1335331) (lf 123154631311456) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 954863182601158710) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789637) (lf 1130512369127571492) (lf 15369789637) (lf 15369789637)) (node (lf 3539285) (lf 108863999754260) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 819740903148535836) (lf 7305703376888051138596) (lf 2483101701)) (node (lf 1062946280693907596) (lf 8265096193911231774748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632502292496) (lf 8412670170690432434248) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 882780298318872584) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 1008900883591462956) (lf 882809992380973104) (lf 1302673)) (node (lf 105015777091735) (lf 1008918473160097832) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288983) (lf 8486529211176512684116) (lf 6510288983) (lf 6510288983)) (node (lf 2105537) (lf 8191237149027105013768) (lf 2105537) (lf 2105537))) (node (node (lf 6107144219) (lf 1117002668079775816) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 954857685043019820) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 1130488178260787212) (lf 6376087639) (lf 6376087639)) (node (lf 3326257) (lf 999900281742016524) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 774704900767809564) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 8412724203990356328502) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 138001058709546) (lf 16040911047) (lf 16040911047)) (node (lf 3408225) (lf 972886377069330452) (lf 3408225) (lf 3408225)))) (node (node (node (lf 188423) (lf 1008892084880637963) (lf 8191327236412815376420) (lf 188423)) (node (lf 16040452267) (lf 8486511165991677591580) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 1008916274808094792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958565) (lf 675614716265152520) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 963870385144250422) (lf 118760007991384) (lf 3288473613)) (node (lf 3422904347) (lf 125351037190184) (lf 3422904347) (lf 3422904347)) (node (lf 136903762043093) (lf 9150611998930776129622) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178761) (lf 693631310173995020) (lf 3178761) (lf 3178761))) (node (node (lf 10537353356) (lf 1035944471588290644) (lf 10537353356) (lf 10537353356)) (node (lf 117111478853765) (lf 1116987273641672748) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690018385) (lf 16845832212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 101165136265236) (lf 3440961) (lf 3440961))) (node (node (lf 88858040197222780681601030) (lf 7822194192156302082076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 900825485704495168) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040009) (lf 1130534360165761072) (lf 2040009) (lf 2040009)) (node (lf 3359083) (lf 855775198732140566) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1138699) (lf 100064618266664) (lf 999900283486847014) (lf 1138699)) (node (lf 11215908654132547092496) (lf 1026915279751708712) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 65427317907527) (lf 8412679180088710447180) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781975) (lf 7231871349203642138632) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 954868679756480523) (lf 1071978769453793374) (lf 10403111059)) (node (lf 105565935485086) (lf 7822239236948668891180) (lf 105565935485086) (lf 105565935485086)) (node (lf 52232909905947) (lf 9150612004428334268512) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490073) (lf 6493929530858903093260) (lf 3490073) (lf 3490073))) (node (node (lf 14966579351) (lf 1117010364661170262) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 864791191127326774) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181475939) (lf 1130493676758532122) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 972862187813158932) (lf 3244363) (lf 3244363))) (node (node (lf 1333091880732508168) (lf 8486322014807327686684) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 100344827939107644646129676) (lf 9150539929242110165056) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 1130522266879852612) (lf 7315742765) (lf 7315742765)) (node (lf 3375481) (lf 104463671623702) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 909828290133966874) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 900805694495195164) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449862223) (lf 1116998268758081600) (lf 7449862223) (lf 7449862223)) (node (lf 2105583) (lf 6272523563778688778248) (lf 2105583) (lf 2105583))) (node (node (lf 112711552966797) (lf 819749699509993516) (lf 104465954062378) (lf 112711552966797)) (node (lf 1507492) (lf 1116998268757737512) (lf 1507492) (lf 1507492)) (node (lf 8191327264458147414166) (lf 8486466160781729382484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105565) (lf 972878683709308936) (lf 2105565) (lf 2105565))) (node (node (lf 7896026205551422750854) (lf 954873077803057163) (lf 8781560015069509140550) (lf 7896026205551422750854)) (node (lf 5570650179) (lf 8412616112101741101100) (lf 5570650179) (lf 5570650179)) (node (lf 15101305037) (lf 138001058430984) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 855777397084340236) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 1035953267681312868) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 954863183674900534) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1130534359360454692) (lf 15906676901) (lf 15906676901)) (node (lf 3490135) (lf 122058139484180) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 900805696441352220) (lf 909828290805055524) (lf 4630618117)) (node (lf 3288719403) (lf 9150539909450900865052) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 963880277460566088) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 972852292208459784) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 94567328989228) (lf 972881984928546864) (lf 1433739)) (node (lf 105015642742935) (lf 1117004865827602472) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 9150621005030519259220) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 8191246156226359771144) (lf 3195139) (lf 3195139))) (node (node (lf 86871888846986) (lf 1008918475777507404) (lf 86871888846986) (lf 86871888846986)) (node (lf 55531042086981) (lf 954857686116761644) (lf 55531042086981) (lf 55531042086981)) (node (lf 105784551419033653416149022) (lf 792710508083281932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473719) (lf 104463000535052) (lf 3473719) (lf 3473719))) (node (node (lf 10773348921001831055364) (lf 918820090991149084) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 972888033719779464) (lf 1026920777712959542) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 127008828350631) (lf 138000118448170) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 972888576092618772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 1035913685262712860) (lf 7969759143044550311974) (lf 1237127)) (node (lf 1450033) (lf 1026906484061798428) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 9150611991234194735176) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 855768600722751496) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 1008906378532012043) (lf 909834889216999492) (lf 5435957257)) (node (lf 1414163271698956314) (lf 1026943867054456872) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 123709622493385) (lf 1026943867054456922) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 792710503452540940) (lf 3244301) (lf 3244301))) (node (node (lf 14765236364) (lf 1117009265149542484) (lf 14765236364) (lf 14765236364)) (node (lf 125908377182341) (lf 8486529189186280128556) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510288977) (lf 1130493676490096662) (lf 6510288977) (lf 6510288977)) (node (lf 3195205) (lf 909809593067159572) (lf 3195205) (lf 3195205))) (node (node (lf 127005875298467) (lf 8412490002516081475612) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 918839883140268096) (lf 1679437) (lf 1679437)) (node (lf 59930565173291) (lf 16845832272) (lf 59930565173291) (lf 59930565173291)) (node (lf 3506539) (lf 855777397755428886) (lf 3506539) (lf 3506539)))) (node (node (node (lf 614411) (lf 109955994943499) (lf 909831589474156582) (lf 614411)) (node (lf 12953460909) (lf 900819985864507432) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 1026932871938129996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 7969741112153366380552) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 105559156588555) (lf 972885284402954308) (lf 14161240211)) (node (lf 4362575921) (lf 819749697295401004) (lf 4362575921) (lf 4362575921)) (node (lf 12765570287955624935450) (lf 9150621013826612281444) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3522845) (lf 675616915288408076) (lf 3522845) (lf 3522845))) (node (node (lf 4362330141) (lf 125351037190155) (lf 4362330141) (lf 4362330141)) (node (lf 127008023060679) (lf 7896107283534492270646) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789603) (lf 1130500273828397082) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 104464745021460) (lf 3391821) (lf 3391821))) (node (node (lf 7181033515) (lf 7527136358968959959068) (lf 7181033515) (lf 7181033515)) (node (lf 1062970472097464516) (lf 8486466149786613104704) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941733) (lf 1130525565549002822) (lf 1941733) (lf 1941733)) (node (lf 3473785) (lf 882787995705966614) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155659) (lf 3375485) (lf 8191327228716233981974) (lf 155659)) (node (lf 94569476931722) (lf 8412580074508629049372) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062970472097415308) (lf 1035933474257322048) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906480301) (lf 138003205521488) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 9060433960) (lf 7969876236634862157862) (lf 1155085)) (node (lf 450611) (lf 1035927976698888232) (lf 450611) (lf 450611)) (node (lf 135804653084887) (lf 8486511192379956658252) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130745) (lf 8781415865796572561416) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237015) (lf 1035933476472012864) (lf 111063425744970) (lf 1237015)) (node (lf 1153027620231119024) (lf 7896071249239915102252) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241869909) (lf 16845881461) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 855768600991186956) (lf 3162407) (lf 3162407))) (node (node (lf 6509797393) (lf 136347495645191) (lf 6509797393) (lf 6509797393)) (node (lf 8486466154191170060422) (lf 9150485880549023481910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930162520133) (lf 1130525562596212762) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244369) (lf 104465013489684) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 123154362793995) (lf 972881983452151834) (lf 1597579)) (node (lf 97318390292621) (lf 8265060165114212745244) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 8412634141893413404744) (lf 16040714439) (lf 16040714439)) (node (lf 974965) (lf 675614712372822024) (lf 974965) (lf 974965))) (node (node (lf 7527046286980775231620) (lf 918828891312324652) (lf 1071961176328224810) (lf 7527046286980775231620)) (node (lf 1396180759362289702) (lf 1008916274136809512) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1777753) (lf 1035944469373599828) (lf 1777753) (lf 1777753)) (node (lf 25636552814) (lf 104462732099592) (lf 25636552814) (lf 25636552814))) (node (node (lf 5972877321) (lf 1026930672914726919) (lf 999910174259544138) (lf 5972877321)) (node (lf 15235326147) (lf 7896125292435443646508) (lf 15235326147) (lf 15235326147)) (node (lf 1008927826794610844) (lf 1130514566271811592) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391789) (lf 7969786150348663422988) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 1117018059967332363) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039078920) (lf 8486466144289054965814) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13208400242012121219142) (lf 1130511269750145062) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 118760007204884) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 954848888546885643) (lf 104464611147812) (lf 13221568645)) (node (lf 7449468967) (lf 9150548916650155622428) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 9150548940839411433544) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 6272568599774962565128) (lf 2056403) (lf 2056403))) (node (node (lf 1433759) (lf 864791188308672523) (lf 909823887121399856) (lf 1433759)) (node (lf 9076653868811560468630) (lf 1035944469373550632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 117654858448982) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 8781559980984648679432) (lf 3318163) (lf 3318163))) (node (node (lf 1946378253) (lf 112159515033676) (lf 1946378253) (lf 1946378253)) (node (lf 117111747289283) (lf 8486466138791496826924) (lf 117111747289283) (lf 117111747289283)) (node (lf 123160269340830) (lf 137998105182220) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440955) (lf 909804095912099852) (lf 3440955) (lf 3440955))) (node (node (lf 15369347237) (lf 1035913683047612444) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 7527172407557188288576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504023753) (lf 138001461411888) (lf 15504023753) (lf 15504023753)) (node (lf 3506533) (lf 6272586621870053474326) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4899282953) (lf 1116978478555529244) (lf 7969786164642314584102) (lf 4899282953)) (node (lf 26941055115281) (lf 819749693805658152) (lf 26941055115281) (lf 26941055115281)) (node (lf 120960574963908) (lf 954875277229064268) (lf 120960574963908) (lf 120960574963908)) (node (lf 974903) (lf 7305649318299359805448) (lf 974903) (lf 974903))) (node (node (lf 11879456909) (lf 1035927976698888203) (lf 108863999836230) (lf 11879456909)) (node (lf 4362575917) (lf 125351439925288) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638600) (lf 125351439925338) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3244303) (lf 909804095509004300) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1035945571099918422) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 1116987273641803820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095064) (lf 138001461198870) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260743) (lf 747682203089190932) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707295297670) (lf 7379517370382741323804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 9150503900445091135552) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355938164705535475754) (lf 138001998397510) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3482023) (lf 891813891356016662) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3473789) (lf 7453232287984164061210) (lf 548899)) (node (lf 26941055131661) (lf 7527172387765978988572) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 8486511185782886891584) (lf 6376005711) (lf 6376005711)) (node (lf 7449960495) (lf 1130534362850115672) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017446539126980612) (lf 126452897726504) (lf 7969903258232626429990) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 954868679756480552) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 1026932872340865100) (lf 135804250415255) (lf 135804250415255)) (node (lf 892989) (lf 792708306576998408) (lf 892989) (lf 892989))) (node (node (lf 84023517546408279781031942) (lf 105562445267008) (lf 999917877283504216) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 864785693569187884) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 137997836255240) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 7969687071156861091852) (lf 3309863) (lf 3309863))) (node (node (lf 794689) (lf 1035951068658057312) (lf 794689) (lf 794689)) (node (lf 44535120453701) (lf 8412634131997808754742) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604253569890156580) (lf 1130500274499485732) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424597) (lf 909823886718533652) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 774704906874748956) (lf 7969741127546529169444) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 9150503880653881835548) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 7896161336625625464904) (lf 53331750363153) (lf 53331750363153)) (node (lf 974947) (lf 792708304429285384) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 963864887586111532) (lf 7969903260431649685546) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 1117002666804314152) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 8486511196778003169364) (lf 5973401685) (lf 5973401685)) (node (lf 17249018081) (lf 7453367386077380771848) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261056275651919880) (lf 1035937872303685643) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14161633475) (lf 8486421102795223040044) (lf 14161633475) (lf 14161633475)) (node (lf 6510338135) (lf 1130534357481406472) (lf 6510338135) (lf 6510338135)) (node (lf 3178801) (lf 909828289194442764) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 136347495776263) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 1035927976699183158) (lf 14564270279) (lf 14564270279)) (node (lf 15504007367) (lf 1130525563401519142) (lf 15504007367) (lf 15504007367)) (node (lf 3277151) (lf 972885277557686292) (lf 3277151) (lf 3277151)))) (node (node (node (lf 882795696314450053) (lf 85767946993675) (lf 7969885242734605287460) (lf 882795696314450053)) (node (lf 16040468655) (lf 85769021243420) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1117002666804461640) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 7231799291609604079624) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 954863185621057590) (lf 108864403341382) (lf 1187857)) (node (lf 16711688377) (lf 1035945568885194792) (lf 16711688377) (lf 16711688377)) (node (lf 8120901705) (lf 1008923971389489238) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 8191327221019652587528) (lf 3514795) (lf 3514795))) (node (node (lf 6241361933) (lf 116554273030155) (lf 6241361933) (lf 6241361933)) (node (lf 125907840344261) (lf 1026915279752085548) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 137999715434516) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 693636807732150292) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 7084324429206577840156) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 8265042170506912530496) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040037) (lf 138000521101360) (lf 2040037) (lf 2040037)) (node (lf 3424615) (lf 6493992586751244533782) (lf 3424615) (lf 3424615)))) (node (node (node (lf 109960357789828) (lf 94567060045864) (lf 909828290939273254) (lf 109960357789828)) (node (lf 11215841098488869093392) (lf 954857684640038952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 954875278302806092) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 6272640657369000624136) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 900825487650652224) (lf 999910180299456586) (lf 1543675923)) (node (lf 864796144030826654) (lf 7084369473998944649260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117015867454554312) (lf 136347495776346) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227927) (lf 1071933684510261260) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 117657073172566) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 864791190053584950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140752589652184) (lf 137998776270870) (lf 140752589652184) (lf 140752589652184)) (node (lf 3457353) (lf 882790193923571732) (lf 3457353) (lf 3457353))) (node (node (lf 26940786647049) (lf 819740900128636956) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 8412670166292385923136) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 138003609010270) (lf 1941613) (lf 1941613)) (node (lf 3473779) (lf 882809990636142614) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 8191120065332397817882) (lf 1204357)) (node (lf 33538393350181) (lf 8265042150715703230492) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731147) (lf 1026926275271098432) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 5682227753418909384712) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 136347495235595) (lf 855780697632538666) (lf 112711552868493)) (node (lf 1507506) (lf 1026926274868150312) (lf 1507506) (lf 1507506)) (node (lf 135804653068487) (lf 963886874530332756) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056429) (lf 891813890416492552) (lf 2056429) (lf 2056429))) (node (node (lf 963857191810515078) (lf 918844284206678088) (lf 8781541999571487998020) (lf 963857191810515078)) (node (lf 5033746499) (lf 7896107278036934131756) (lf 5033746499) (lf 5033746499)) (node (lf 6241755165) (lf 1130494775062216712) (lf 6241755165) (lf 6241755165)) (node (lf 3424553) (lf 855775198061051916) (lf 3424553) (lf 3424553))) (node (node (lf 2617548835) (lf 1117015861950873696) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 8265096208204882935862) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789605) (lf 1130514568150859812) (lf 15369789605) (lf 15369789605)) (node (lf 3359063) (lf 111063023042580) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 819740903416971292) (lf 7453277329477995986980) (lf 4630585349)) (node (lf 1062944631225090188) (lf 8412670146501176623132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502259728) (lf 8486457146985404858440) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 891787497707831304) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 1008900883859898412) (lf 891817191635730480) (lf 1433745)) (node (lf 135802505339063) (lf 1026932871938015272) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882121) (lf 1026937270387376212) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 7453376393276635529224) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107160603) (lf 954875280517398604) (lf 6107160603) (lf 6107160603)) (node (lf 46734412161093) (lf 8265096202707324796972) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 1130493675819008012) (lf 6376087631) (lf 6376087631)) (node (lf 3359031) (lf 882809989965053964) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 819740897712603164) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 8486511180285328752694) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 138001461362730) (lf 16040911015) (lf 16040911015)) (node (lf 3440993) (lf 999907975236206612) (lf 3440993) (lf 3440993)))) (node (node (node (lf 319495) (lf 1008892087766876188) (lf 8781623046772594769956) (lf 319495)) (node (lf 12819226791) (lf 1008892085552283676) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632852) (lf 9150593976835685220424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958549) (lf 7969669054559328321544) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 100061598367755) (lf 122058542874718) (lf 5435957261)) (node (lf 172627352502314) (lf 126450683035688) (lf 172627352502314) (lf 172627352502314)) (node (lf 123709622509769) (lf 1035945569153761366) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227913) (lf 738667307118788620) (lf 3227913) (lf 3227913))) (node (node (lf 14765236378) (lf 1035944469373550603) (lf 14765236378) (lf 14765236378)) (node (lf 125908377247941) (lf 8412724198492798189612) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338137) (lf 16845881364) (lf 6510338137) (lf 6510338137)) (node (lf 3522881) (lf 104463671148564) (lf 3522881) (lf 3522881))) (node (node (lf 88859811084653856798556166) (lf 7895981168451274506268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263389532298) (lf 9150485886046581620800) (lf 113263389532298) (lf 113263389532298)) (node (lf 136354878750920) (lf 16845881528) (lf 136354878750920) (lf 136354878750920)) (node (lf 3391851) (lf 7453232285785140805654) (lf 3391851) (lf 3391851)))) (node (node (node (lf 106507) (lf 105562176487464) (lf 1071957877524906022) (lf 106507)) (node (lf 11879702701) (lf 94565113888808) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 963882477557563468) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 7305658325498614562824) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 963875882433953856) (lf 891820491110137924) (lf 12013723795)) (node (lf 864796144030826654) (lf 819749696221659180) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909840411) (lf 1035951066711900256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 855766401967898636) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 123154362794074) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 9150449851752004452406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 1130494776270176282) (lf 7181492323) (lf 7181492323)) (node (lf 3260747) (lf 104464610787348) (lf 3260747) (lf 3260747))) (node (node (lf 1333091880732491784) (lf 819740901202378780) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114897932) (lf 963875879414054976) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 1130514570432561222) (lf 7315693645) (lf 7315693645)) (node (lf 3408249) (lf 972881983183716374) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 101165405175834) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 9150485866255372320796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198023) (lf 7822338331533634011208) (lf 13893198023) (lf 13893198023)) (node (lf 1958065) (lf 6493884492663606050824) (lf 1958065) (lf 1958065))) (node (node (lf 6346382602072256233604) (lf 864785690750451723) (lf 909828291207708714) (lf 6346382602072256233604)) (node (lf 1499191) (lf 918844280247222312) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 963886875604074580) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1941725) (lf 999900281473581064) (lf 1941725) (lf 1941725))) (node (node (lf 188437) (lf 963880280480464968) (lf 972886377069412422) (lf 188437)) (node (lf 6644392003) (lf 8486403088396713525292) (lf 6644392003) (lf 6644392003)) (node (lf 15101304989) (lf 138001461084168) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 7453250294686092181516) (lf 3244331) (lf 3244331))) (node (node (lf 3422871587) (lf 1035953265466703883) (lf 3422871587) (lf 3422871587)) (node (lf 48933166948361) (lf 9150539923744552026166) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 1130496976098770982) (lf 15369543845) (lf 15369543845)) (node (lf 3359067) (lf 107764890763284) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 900805696709787676) (lf 101166076264484) (lf 4630683653)) (node (lf 3288719399) (lf 963856088204754972) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 8265105225299742343240) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 999873890375335944) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 1116987274648551468) (lf 7453367408067613327408) (lf 1695883)) (node (lf 135802505322647) (lf 963886874261880872) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 1117009263874359380) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 8781541966586139164680) (lf 3219847) (lf 3219847))) (node (node (lf 85772310036618) (lf 1008918476045942860) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926090784102505085681668) (lf 9150539918246993887276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025162959) (lf 1130500272888872972) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506487) (lf 972881982512627724) (lf 3506487) (lf 3506487))) (node (node (lf 11611185315) (lf 954848888546983964) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 9150611981338590085174) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 972870985852846122) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 999910174259494932) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 85769020735495) (lf 8781415882289246978086) (lf 1368199)) (node (lf 26941189365801) (lf 9150611967044938924060) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510599237829) (lf 1035937872572366920) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147479) (lf 7453178234893030866952) (lf 8121147479) (lf 8121147479))) (node (node (lf 401425) (lf 1008906381418037302) (lf 107764488208452) (lf 401425)) (node (lf 172626681348122) (lf 1035951066443415592) (lf 172626681348122) (lf 172626681348122)) (node (lf 136904298930389) (lf 1035951066443415642) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 101164465160204) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 117656804606038) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 1026915280154820652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 1130494776001740822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227973) (lf 82468740972564) (lf 3227973) (lf 3227973))) (node (node (lf 819750800901554310) (lf 8486276978811053899804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 8265060184905422045248) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564976683) (lf 138003206307928) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539307) (lf 7453250300183650320406) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1155211) (lf 112159246352424) (lf 104464745365542) (lf 1155211)) (node (lf 11879686289) (lf 954863182198259752) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 1035940071327088716) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264583256) (lf 8191102041038283653128) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 945853788618670227) (lf 1008911878707740736) (lf 1071964476205285444) (lf 945853788618670227)) (node (lf 175926223011888) (lf 9150404810258172526636) (lf 175926223011888) (lf 175926223011888)) (node (lf 12765561280206010400794) (lf 1117018059967381604) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178785) (lf 6051225687487578062860) (lf 3178785) (lf 3178785))) (node (node (lf 532511) (lf 126450683035659) (lf 532511) (lf 532511)) (node (lf 127008023044291) (lf 900819987072614454) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007363) (lf 138001058578458) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 891803990382395412) (lf 3457357) (lf 3457357))) (node (node (lf 7181000739) (lf 7822284264148849655836) (lf 7181000739) (lf 7181000739)) (node (lf 990904631520952460) (lf 963875880487796800) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941709) (lf 1130534361642156102) (lf 1941709) (lf 1941709)) (node (lf 3506553) (lf 7969876227838769135638) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p36258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f843bb51cd8d2a47328f8c0af23ea1bfa09ec081027945d634a82f105f209341864dff8c9218f402e805f058a383a6a4c0b505052d065a0817310e12d0617c82b510e3048c6b9470d82de4502378c1291ab107fe37887e10e1905060a080c310e105060ff82c902821b346e1869905ea02d405d816f05063754106820f1b3a35240248157013d21c60ff82b51ae605043668dc3016e09346ea820d041e36746a480491ab201ac0908d2e83ff05043668dc305e247b470783011baa08341078d9d1a9201246ac806b025234ba0a0c1ff10e2378c1648e0f05f2050405b8b4090e307fc6ff82f483ff07fc4384dff828202dc0618b4184ae09346d88dd503da07a46978d9d008a01aa438c8b123fa1b346e186470c7a05dc0b9816f1c2235cc6c480f323e238148c38dff094a11dc5a0486f902e1fa2436c3011bc51b360419200878b02148ba42f38d8e1c3a0ffc6990d2a191c31e817702e605bc7088d890a6a14b427b8e05230e12942b58b428283191c31e8a73028207fc0bb816f1c22362429a84f714e238148c384a483ff29dc43992011b8607f40ff86cd05e617c42ba886d10de21c453991fd240e0bc417a829f016e095c1268db11baa075438586c30dce0f1405780d501b6352469786ab808601aa1e2d1ef078a1aac2f2920b9032482640587d6a40f378c17d8a7710e648046e181fd10da21c48fe83011baa47cc705414190e629cc34c81730282362409a81571369481615a8114a4071c3c05786c70dd548061298204a3ff0edc8f051fd82be05840b18d891ae647ee04081409a1306740ea46cd8d9a383c684414181ea05028fcc26d23ef02bc39791f590061b8a8f9c0e304da1cbc35d86e3015e102c20691e6a3e336248f891ef00f213dc5a981fd02721be435f86e5015e038470551f1828a35628f7c419082a479e6ff91871c09383e06080c305f134268f386cd23da34248f78257049a36c46ea8e0f168a29e2707c1ed1c1e34ba8f7c6cd23da0be40b98d731c1e048c6974e0f9c1e01aa8f6c0b5016e0be28f5c05f04ae47a60d281dea3cf1b3417882cf1bc5478602d806e8d9b478436686891bc5479602f8257034a07828f0c5d123ca2c8c8f08d2f00ce29e28f0c8bf23c1479636691e3894e1d028f0ce0f00dd473605b80e9236b0c3417a4e0f8d2e191402280470b411d0632d86a7227e19fa366c7411c1e1b345b34e0f8d2a18f48e646cd8e8217447078b230b862d9433185770d4e206c36687cf0b4e0e547055141810205025a2c65b228122e6323863d070a0e1c212849e85e70bcc5b087418cb64782369c2b31bc50bce1798741169e342445c86ab102a206c36986cd0f161e6c8da84a709b2137c5a28b390cca110423e811f0a0e115a8dac2f30d2a18f43458e0f056a04946b948b9969e1a54323863d0a5214d45a284d90d160ad424f42f38e82478c1798b608e832d3c5ab852d1c2205dc3a080cb0a910bce5a786990d2a0bcc17c81771c2215a429a84d916890bce57d80b704ae09346d88dd5236a36c445c85cd14ea07b40388d2e85e30bcc06382f0a3c72bec33391e18d4e205436987f51a121a028efc25b0c32477606482f4a3af0d3429084608e8305dc8eb82f88da31b443a051db89aa1a2a8ecc1af03621942341c4570f261a0c367c6cf0ffd475e8d78b6116ae13348e5c653239614a48eac7f50da620548e9c65b0d5146a68d487428cd319a41b6847aa3a30a2414b51cf8ce64736165868aa35f0a248d751cb8cb61a0a8e4c1a9005d471e3698750a38b1b4c40a91c0a387110c26a8462a383199c35451bf888646f62918462a3771d4439bc8170e6d46e62af878d10161ed28dbc65322bd46d65ae81d314e946ce08682a8a36317fc35051af85960a5a3f6c7ed0c751e3e3fd878e8deb1b3c37a51ad8f4e1ef43a5479f902e1e7a8d5c79f2353205c3fa51a78d9a1cec15451a588f6468e3c58797902e1e5a8ced19d0ca1468614082790199467e30d86a0a33b00a40158582a33719b425a9199821a11f28cbc5210c060d5c1fe47b78cfe157c3fc87fb0f6d465633382a6a327195c255843d08a9464600b802b06c1463e04181a7231b094c101518b80b603a4035518980b60eec03743d386520f4a8c3c085083e0ca41ed518584de460e38388030e5d1d9e3b387e10de146061c2917f8b5e16e4328517d817e0314017517b8caa164c0d5c6930f861fec40641a9835206ac328517980c2107c1c15177810a34b48bac42107b545ce21480cca2e31474201516f80b601aa8b6c51d080d45ae30386a0a2d3016c074806ca2cf016c1dc806c8947200c3c143d3810a107c1e9449d8946190424e51658d2a1a642b745479a4e13dc69645438a8e03242a151638d260bfc404880b0ea545860e581c3005d457e33084cd0d054576323915b8a4a1a828acc509078617cc8abc4f90d261e7c8aac817100d17a62f983c30bd1454e32986810b1a45463fb87c190161f028a7c21b0e571a4c39587e7101d4536323914b8c0e452628e86a0a28f14dc28084170d49451628483c309fd450e28284fa81fb03f40ab51418d021a9c89fc7f5227b205c40a513b8ca6197c25d8682a273194c2648684a26f194c3308682a26b1114223802ea2670a1c17082d6a26344c425984b7179d44c65e584c917f144be6008c1309622f5a33fc6530cfd) (ReplayFast.packedGroup 6 0x344408f8d0e8d971b2c30c51858d863462378c25b047e015c0ce86f1081218642d1918524254966324864724b205cc0b780fea4b3494412d924ca4af494412d815f2499495602d82b523da01aa926d24d05f1494e0b181611ab548862e091872441494612e9248a49f080405786c50e39493616482f4a49701148c452498d2e1a543125247824635b2922c1231ad548ee6dd91871b711b0e0918d608d77015c12080af0dce1b0c38586e30d761cbc91d52438106094c102820904160654378523ba4763422920d1fd1a1148e63f9870aa46f07a40f68d149b1b08641078d8c9b3b005c8a04d518fe61b5a42fcd27230e348a03ac1410482001491b8075248201740b982b505e20be417d80bd0196094c6cf811523f635dc0b092390d3200ac1ed8d5102ae36ac0a285e110be293c05784f70dc636bc35d85490dfe153c0c9407580ea01e403d8d771b3e05bc6ce5237819e036c68b805b246d4906002923f9abe047c6a8523d81ca01aa91dc29f05e20bec1395239882e106c6d591871b51484602a80af2422043a91bc0db01aa345c3558d38a46b205c3a1523381920be2918cdab0b4a37da917c8050db547de8fb826ea2ab18ec34991550fd148b6354922b8d26455440a5229a27a1efa437c58d0c7621bc3df52278092027a912c8050e3947f68fe870aa447109469f52219b56349c90980db2309487e0b08147015e02346eac6e310061b623b4c04b01451c1e34c804302b51b2605786c90dd91b1e383870f0d761b1c36a87691ba94876361921b8dce02ba90cc0af0dc61b9c35d86c30daa1d946eacdd500d1485e3f98764a42b015c02c8da8a42706740eb51f58d2a192431e82c5061a0bc26f1c31708ee0dda6ced14104a600a41044d7d80ae075468481951b66094c1044d3f8932153253bc5e1062e13dc1e64733a30e37f235fc0ed01e61c346bd40058282001435f8695061a0bc415e8d65023e3552365c40904e11afe8f986cd04ae017c34c82b305e247b417c81df05f602ec064815f02ee05bc00c802d032a06940ac83db0d961afc6be8d3f1b1e36cc6e98dcd028e13dc10889d88d7f01543998a770d7e08341078d3694ef01546cb8de314ed1cce34c81591a7636346bd8dbb1b8208640a384f713b11b2e0b980bb0d9a36746b0400584ae017c00281a50d96001412b88b10e6605cc8fa804900be01aa908c6ef23fb1fcc37351f59aca048c68e473384ae1a548da4271815e1bac13886c70e6537fe0b381691ae1375600183709b6301e403d8d7a9ab3038c06d8d28800b001412b805f0c9235640ef4d9188ee043a369c25700be1b2e15981de800b1a5c12b807f1b6208cc0a08019005200b438686cb1b2202d4064815f02ee028c04f83db07ba050c00281730da50016014870d032a006402f807b048a375402a80051bc635f46e98dcd01e6107427b85e1079647d409c4de383de083435f806b1a4d1afe122807b082e1784100871d0d7e1b9406f80ae800b363c6ba8d9b1b2e03cc06f80049b23095c02f82f9056622c40358d911b8a07bc68e4dd58d2e095c6d882331b3a0be415982bd1ac93676014870d005a03240bb817307b6358c6ae8d5b1ada35c410685e109ee2d4a369c6d31ac11b2e0a086490d963566159829491631a5405a91b48d9700a4386802d00321a5c12b807f1b6208cc0e782f123da0be417d80a3013e03240af817702e60f740a183db0d96358c6b08d711aba356c6b6824100f6037c20e84f7041a22c48fc46cb8d2e08cc02a86d314ee17843658a8894ef091403d8dcd1b2e380c10680df083a47e2365c5e114ee2b6417182870cce0a9c39c86cb0e8a0b6427b8d9b041a374a369cdb31af637046dd80df048201e40798005883a13dc00241418d2e05046ac807f0da609ec12b8d9d046636c60d682089b3b09ec6f18b41860221b615982f084f71b4c6ce8d5904f636c443681eb242121b68fe86d31b3a36c40cb80571ab201fc13d81411682375412682271b8601ec121921310da0be417a829f0602075438587f31bfe1b9c0668409015d21b60a08d59044e370c121807b00ae05dc70891ef015e1b9c361870b1a120a7c43652139ab209ec06c92119a5e010c8b7486d90da0bc25a0c6d31b3a36c40cb8d5900fe0504105869704ba08cc129820900521c346c480791682037c3784b4184a6356403f8209003e09ec20491ef019a05dc70846f1847e015c05791f90dce0bec36182f10e160a7c0ea46d39ab209ec0a0820b045208ac0248dc31baa01ec11e86f10182057c0bb81731c2235cc8f7805501be02bc37386c30e161b4c6d88b4123f2342417d829f05e12d060f6806b1a5d1b4e02f8257034a1b4c0ef46f19682030c3788d2f1ab2012413d806aa41f09b48c181d4968335640a0822b009209ec34a82f5061a2d048b78d2e9ab3483c0b98d73023e3562907c14123e6093443682f4a41b201437c51f38d2e08d411c808304a6480213dc1410d2e02c405a80b705ea09ec8f98235240f08e4900c1a7041147ce0a080b5016e0bd413d8dd505f647b405c80b104161a5404b80e507ae382c1868d2f1c0a47f4159805300fa36c411f81ed23e51dde40187608df7103402c8169015e1b8c37386bb0d861e0c3b284310a560dba362c8050dc9001609c86f90df61afc36286e50eee02bc00283c6828305046f151f58df6)) (q (ReplayFast.packedGroup 6 0x4b9453b8de8a5cb352c39792951b6221c40af805324c237c46db8245015e032406380c101764b8e1ed92b306463792970c2451ac2370423b860f198d4b7e6ab817325961cbc5a08d65824635926abc1451aad4b7623b8d6ca5b717841e652b38dce1fcc3b2830f005a014c1c992b306e121c6930841b083238440ba88708947156425152d99682378296bcb411ac948660299218a5ab461c70152d388ee4842965c6950d2e498431252bba59637ba957c6e3015d4986957872e9abb4ae46db472f9aba05cc3978da4a38f16d46e5472fa5760324063872f0c32168c6ae8173259a048c0af805324c2471c6f7807901b24b5496881ed25a54b5620a84191bd2461c6f352bb8e5e35740b992bb047e4b4e30f8dc6a57735740b98da48e5f35740b9872f255337c41238da48e5f35740b98df11aba05cc966872f1bdd1cce3998e028e5f03646ae817325764aa49698da5018e1cbc0f681eb1b1d1cbe20e815f00a601e405786e310061cbc0b980c7017636dc6e38205041609ba969cd5d02e6352c6c052a99aba05cc6a592a91b014aee95d8d74a58b1b5496252bb883a03640af805300f202bc95486e310061b646ae817300f2031c05d8db7040a4a6c10592bb1a814aa606c92a8a56b169495a52a99aba02ec0648173083a057c0298079015e1b9440286f90e3a1dcc95483d707ba461c37188030f0637ac6f38559072e10c2954c079083a057c6d291c71a0e37a427b85e104020f2c1e682d305aa1a8c9694d5d8246352c6ad92cd1ae202ec06480c725523584104802d07b635b427b8d5f034e35740f586990d2a35bc2b5855915a54b4690181d6a553048c9668d712552357c9648d4b1ab601e40af80c9018e014c12192d11ae618642d192d503ae1c3c3d886eb015e03746b752d583da187c6b152d18246357c12192cd1ae24aa49648d4b1ab601e4682815f00a64b446b684f70bc21a8c16982d501b202bc37288050df21c743b9820107960f34969c5fb001a0c7418f9155029204e2968cd4b1ab601e40af80c90176014c8c383db1ad60c3c19185a51ad20e4c1b887650fe61b9c967c0d9015d4b360918177259705d46b352c9818e02ec0ca819d041235820ecc1d92307460c13952c784fa1b32962c385071a01a2961c80b0fd618ea960c54f086d471e06380bb032a06748e352bf88d6153c2a152bb80664aea95ec5a30c314aee0a3808a92cb1a6431e86950c8e01ec03e8dbb2476461c23b84a50ad636f42ac8964a57308f46e352b78192031c20984171bfa38442dfc5bf0c314ad61c98370a567168c0f052b18ab210da957c0c9018e4ab62db8618a3df10748f751fda3fa0762955c0af0dc6200c3978272a553105420c8d6d230e35aa953c24d24ad1b1600880af0d8a1af2900c7b10e4135560948d549b1f363c6d9808324014a9615a9264844b069c11252978ab24a5a951c80325431e0c21b529f80ba05d424481168ebf1fcc3af529d8e9e1daa94dc07f044e08126eacdd5015d4a6637280aea52f103c251c0af086e128c3715295810649ea112c083044a081a369c1a50da54a4e28284410a5613ea8f4c05f23d14a460b7824d05e94a3e92d81f10e321ff292dc65324b54a3617082fea5171a5c11c823725130924104528790321d1640587449aeb35346a5d1f50252048c6a54d4d9aea3532942c7890e9e1b82941c7210f621b7a93cc0e704560a0a913c07f01ce08ac9134d75a4fe35d493c81291a26016c022806b016e02d417a8d80a5031fe43aa46c98d921e2293fc64924fb06dc14d5279a4f2495293dc1ad04a2082293cc64905920a5a93bc24b03bd49d634092738d261fdc40588088e331f9c38c52718c9201ac022829aa4df005c021815d027d47c68f88192a4db16d4252526786fa1292341c653087e131c28386828d9f1b3c3c951e9849647a2932c30105e1496e32d8680a4ab499492e925b24d6499c92a407580ea3682935c649053549a640c87a190161e82933c30102de0be412d9248a4ab36046a6811f0252356c689804524a94996178925a8ff31fec3fc52638dd602ba930cd8123ea359a92fc79d0f7a207a3c6c80b0f1949763248296a4b736048fa8d67023e355a8e3c2091b6d1d0e8e38742a4b3199429786a8a3f702048fd525782de0be28fdc207040a00a40639140a3eb05b48fd51cd850e0b628dac029002e073414d4d91887e4552538ca7124a1353e05a91cc8a8f151c6894a7194e2096c6a7869504ba46d26bfc1370a72361a538c25b1a9e1b3412e863d0d2a191c064815f02de05cc0bb86191b620c348fa85bf05e2129414f8d911bb237846bf8a730a6a29c26bfc41904c609ac6b28d7f08ee48fe07992109b232c2458385351bc1354e11e823f1b3d1afe02a8dc11b721afc0b58d909a9f09746a780751aa6096c8c286990c7a191c0ab923f00be0acc8f682f903ca077c05d81770b7e0064252809f1a6a27644e689d7021a14d46b8518582e60ad417c4d5384ba01d412d816f249934d66a98d31028a34d26a9c14d028e35326a7d18524ae494412d86cd0d32191c92c801700860114023870d240a056423380df1a9e36c40f48d529a9f353c08f8d5c9aa71b3437889b514de040c6a9525980b601ac03780b90b9618628c2d259230a481602e81732409461636692590e1a36c492880df24ae461437881ed2427) (q (ReplayFast.packedGroup 6 0x1e40298d971a6e0c5c01981338266022a387c25925591bae3758df7081637e2375c413081a3802361c2550b6a186235dc8b10d861aec8c38dfd0dd6366c6f781611c2235a4122841b00f2014c0ce870f0b4a372496846eb91621b0c70886bb230e37f420d8dc11a8e1bac6f74d478d86370406d8d470492374a6e4c1ed1ba51aee36186bb1b3703747044d7f84924a6a35dc8b10d86384470184171bde1aec6b4cdaf25b2001235dc8b10d8638443758dc100f204c43878dd303da35fc35d470f82f2093495982f48dd701e40bc8053010649ec1298daf04120be41238195034e0a7c6cd81eb03aa1c3c3d886eb10e3058405743c1a58a022c1e0813382660042361c0d90d8622c46e48d691b8609148f7816900f2014c05786e30dce200c3f987830eca48ec0028a7710e237aa91dc8b123de01e40b486c31b9235a46e1824500a602bc37387f30eca1b8c4018783049648ec90ccdeb1b4f2d046ee4d699ad2369c06d80dd1bd609346e74da7916237243618d691b86021406583db06460c3c11d918723de05a403c8053015e1b9c3f98765243209349678da70b4a4b9290cc8b11b86014c53b8da5256a37926b4c0d90d8622c46e182451b92461c8f7816900f2014c05786e30dce200c3f98783243235a496752e580ea368a6b4c70b0eca21c46b452cf9b86379c6d492eb1b95486645891ef00f205a43618dc3048a014c05786e70fe61c2c3b286e310061e0c6e49187243248ee8c3817910e248766f382f50602376290ccd691bf137c60bc8da524320bd26b4c24502f2014c6d68deb033a169417c829f03b521c60298397010a14d4296836f08620c3c1ee83d88d8705e443892951b6e095c17c82bd0d8521c64588dc31b9202148f7816900f221c46f880cb0476094c12483db14ee36946e383230b4a036c0f68d691bc937c643888b11b8637240bc8d471be24aa4120824705ea368490cc3011b4537c60428209005a0f641ee81a7040a082c8c391ef02d201e402986950d2e02bc37188030db24b1490c929b0c49370e0a08df090e337248c388b123de05a403c80531b86367c6db824710e2351c90e92ce90e322c46e18d9f048e21c46e4808501960f5c1ed83dd061e48ea967c6ef02f20be414f86bf1ac246146da523ba47636f26a3c0db01a203746de8dcf2536351a962c033011d48666a38d391a8634dc1cb85a503d648626e4c4f7116247bc0b480791c0a37249628dbb1bd2095c12680d925d94b166e484f725d1372645884f71c0a4b146dd824523de05a403c8053259e22c427b8e05258a36ec12281790dce1fcc3858de905f20bd414f92e71b9236aa962c8b109ee38148f7816900f24bbc97292c4a5df036c0688dcd25363512976cdab1b9a4bae0f686baa5d3094c6f452c580a6020c93d82091b56007c0168195034e091c6cb80af03d600d437192d11006168c9629230a5cf014c68481ed1bb60c046e652e5817e22c427b8e0523de05a403c817900a649ec1048dab032a069c1238d97015e07ac37387f30e160754970c29f05f237a296bc1ed25954b362058053062e0e5c1b852cba3063422959c3011bc1372615e92ca8ed3082c3b44da780a6106490e80530eca1c2c1b883931b4e37240ce81ed03ad352e6a580ae9b33200c3c184329ad30e4c90c48b191624acc03c92cd010a108c1eb83db07ba0c3c6cc823b04b637ac6b48a769b331a5c966808508460f5c34c83db0646101c187801b004200b41ee9261230e22c40bc8619019a025c07380950b86172c0e686c325c24b5c6cc8deb25be373a970ca771b2a372c96fc20d14e14b3645892cb82464b52458c8b11bde096c8c28de0916301749668a7704b605e417a918509ee4b2c0428423019a0a0445852cd89ee4b34965808508460f5c1ed83dd061e4b7c11d825b247637aa96fc69709ee4b2c042842307ae1a641ed8323080e0c3c1ee805d02f2033430c80e7012a172c96b8deb230a22c296bc135072e48ec0fe8a1ca59737a412d92caa59b01740bc86990d2e4b34042842307ae49841ed8db70646096c8c28407019a039c45852cd9b7637a412992cba30a376a930c08304aa0824016842307b548ee03c8d6981ba0e5c37d4d4b8dce3544034472f8b7e37e20bcc0d91aea4b3439792951a96498406380c902f24adc0a082452596355e5a08db49a97498439792cb02f235a491d8d4b252a36c40af8053015e355c5a081731ac9355e37288050ee61be46d8815f1aae04e40068db71bce37c48c392db1bd11bb637680aea5ab35c427b8d6ca56f49141228de70b7e37c2922d2951b6d48ee966923b248a4ace0918d70a48b48ec27b9245230e491a922c179248948ee0bc817314ed35a606480c71ad247bc6fe92b725a935a62df8dfd081e37e253bcde71bde461c27b8de890e348ec27b8dc082f335d496f8a7710e249846a5872f252a36c40af80531ad24acc05792e506d618f432384a502f24b840a052b394ee4b2c6a5872f252a36c40af86e5100a1be409c80f325ae359a6b4ca7710e249846a5872f252a36c40af80531ad202bc95992e582ee4aee6db82451be14ace39792951a9605e40a082450d8535a6966812314ee21c439780c9018e030405d8d7109ee35b41ed92b3064635a253bc87124c2352c39792951b62057c029810702e64aec6db8df1048a02bc37288050ee6) (ReplayFast.packedGroup 6 0x1dcc6838db71bce370c8c384251bd237bc1f1c5e10e6a0f2c18e831f05aa0b4c35183e107c645526abc61f06e604cc03c817900a60e5c6b481671aaa370c6b384211bd20c5c39a87750fe61d946ab4d6986e64a5430f92bb026601e402980af1ad21b9440287731bde370c2108de9062e1cd26b4c3970c3e0dcc099807902f2014c05786e70fe61d946e18d691aaf355c6eb4d698a520dac31e8647094a359c23b8cc70c160dd26abc24b00be0ae493b81e50052168c08e846b06e935560b48dee8ed71b9c3f98765259a37a235ec5e11b690f6e3298b4487a31a6434a856b1b5e1564670860b19bd0dce0bc8373049a0bd41808d54878347f405743739bd61af46d2837302f21dac2a685490c3e11ac2a783d1072e0f041ed476b826601e421284290842379c6e18de90b4a0c5c96687350ec61be640287728d7b1034208840b0c3e479a1ebc08507ad0f6e029839707b50dce099807900a60dcc3b587331bde36946f3816900c2461c6f4861f2552370c05786e30dca200c40286d50df21dcc39a830f001e1af41c683850b46019c9684733881e102c3994d4380a602bc37188030daa01a400092d090e309fc066476b86e604cc03c8053017e032c2048def1a0e379c0b49187084e37a49548dc3015e1b8c3728803100a1b6437c871d0ee61cd4001800d001e0c7418f813905ca1dac6db82d50bc208041e586a30bf60f848aa476b9afe08146a0820b07ca023a39ad2db078e36dc1f28d7f1a811af68c38de9026601e402986990d2e0c3c001800d062601a409c8de503d6050c6c983ab0b3e0134913840306c51aee0f5915287b70dac1b78375061e0c5c6f892311c090dce1cb840d00f2014c6f78da502d2187c6e192a90b4a02bc37186e710061fcc3c18765086e14bc1ba413381b20f6c1b986bb02f204cc2a4854d0d321a5435e8df887b704cc39a870f0ed600141ed476b82661aec0bc854d0a920dcc39a870f1b86104494a846b00f21a6434a824b07b60be414f82bd02c215bc2428db91ad6091491f47358d7605e409986950d2e1cd41ed86250a92153434c86490c7a1a5412682f505f215bc180848905891cd61b981330c3e1cd411d86190b6a471c11f8da88e6b04cc30f837307b607660bc805304b60bd417c861905f60a7c2d185b5238e36a40f681d887b70dcc35d8179026615341e8cde7244612146b381271bd90dce09983d11aae0dcc38780051bd50dce6ab83d102661aec03c805306e6370c20d8d430db621c21b9cd5707a204cc90c876b08260dcc1c98d69010a0f6c1918df286e704cc1e88d570d7605e42a6846b06e6096c6f54373a43205e402986190b4637ac6d68dcf1c220bd40f6837305f61cd290ccdad047e373a3b5cd5707a21aec0bc81330a9a11ac0298deb04b60bd430c82fb0b4638446d68dcf06ee07b439ac76b04e61d3c39a4e11861e0c5c6f88e009aaf0f4435d8179026615242a7854d08d6492469cc397081a014c6ab825b07820dbc18783171be237a21e8c3d11a7248626eec2bd05f134e61e8824b02f21aec09985491b2e4a542a7854d08d601e4029840d072e355c6e18d391bd236ec17c8245053e0af40b0923f1ad934e602981330d7605e42a6846b0a92153c1cb840d1a71355e20686190b46355a1e8c1330d7601e4029861f1b86106c1e88ddd1a8621c63b287f30dce21c26a1c41b06d605e42a6846b00a6350c18783171be248c46b483749be302141ed4ddd848e36b26a1c41b02f21534235805306ee16946d643d18266187c6e1841b0d7605e42a4854f0a9a11ac03c8053072e350c1e88ddd1be209144384ddd80a604cc35d81790a9a11ac2a4854f0c3e370c1cb8ddc9be30dac91885a5010a0f6c6cf802d2511377620d8d5787820dd21e8c41b06d61b8c37388030fe61e0c3b2843106de0dd41ee830f07a248c26a1c3970266187c6e1841b0d7605e42a4854f0a9a11ac0298d39862e0dbc1e0d2a30ec104ce35d86950d2e10a4312817901961aec212921d0d7610a434a86970c4a05e406581331bd60bd41808ddc82671aec21486950d2e189469c86bb0842032c0bc81331bd20be415e92468267102403c86bb0852370c099824500a604dc05786e70fe61d9437188030f060e5c18b83c09a731aec2148dc3026609142108409019601e40bc8053026e02bc37387f30eca1c2c6f8819d0b4a4b3497081da82671aec21486950d2e04cc31246db8482091c6d0413382664a546ab8db682671aec20480cb00f205e409b81351a861b6c0998d7f1b6e0bd41808db482671aec2148dc30842102469d81331a71350e35d84291b8610842048dbb1b5604ce12381328db700cc18b83e5011a1b7436d87f3100a1d943c28d429c07017c12580cc9b93104438791e69b370e742184d97810a0f6c191802107ae1a5c12580cd01ce45b22dfc2590b7d365602985a325a207b48e34d69872e38023ebc7d71016351e40c86a49a87014c1cb836f257e10c21e0c36f08d64b042a14133810601e402980af0d7605e412482251afe0814104820b032a04cc69b83c11bed34de34c8695084a22c62a685490d7b12142b743c18dca201435e86e310061b6403c80531b2a350c01a83c0826701e402980af0dca201435e86e310061b6445880351a6e36ac69c8317026534de02985a503d64b42458c6e5100a1af437188030db2)))) (q (q (ReplayFast.packedGroup 6 0xe3421b472f81061a5c90382048e0f010c379c5cb00d91bc637480ae8dd7010c02d923c8d87102c36140a98dd602a2377cdeb1bd21a6434b8d41080605641f2814714591bae0318d1f016a030493846e7808a462a36dc043231502a603180a91a3d1b2e1d9806c815302a40418249041203a400f801900d51afe6ea808e81531a6434a861f1a9a36dc0548de91b86178435f88b106d629dc36b46bf884a1afa054cdb70c3e353431e80630c8a170468f8de91b4a379c6e1805b01d216942f086cb01511b5e6f786990d2a15ac6f5855919c11b2e09a8a610e0e01aa361c0e1015d1afe6f486950d3215ac6f784f71bd6370c2ac85e119c11a8e0318d1e88eb018c0708d2880e7011c03943cb808648f21b9c4f71bc10af694892a706020b1213dc409082616fc6f341d983b235ca13ac3c3154907f62db81e080c7018c6ba41d98bc235820bcc47508e24552099c7770da902ae0578d990dc5018e06c8062815336946e186450c7a17046f385a519d5018e13d83730152018c0ec8179081202ac09980791b9e1c3c6d681ed0de207ec56c4179857a373a056c40924c21b0c375406386e604cc05681d902f205040028275079607f402980630c8a18f456c860b03f617849108ad687c7461c2e043cb83b202b405482bd9b7a094c1e5417983b202b4054817904b60be41f1823d0d7e0a7c03c8dad057a1c3c6b786a3168203cc0b392d28d7f02b41f1823d02f2076412d82f9053e0bd417d805325ad0f8e0ec825b015a02a41e5c17905f20a7c17a82fb00a636f4041927b0d9a08246d6820b032a07b411f920e84f70dcc92441d9815237aa056c0a906e6373a054c37301521024056840d0822102c8f38dc903b209ec8c38de884f710346f340a986e61a5434b80a90c4907f60f692e4815302a40bc81fd04b60be413d870f056635aa13dc37304f60f2c0ec8d53047e1b0c6d443cb82f2096c17c829f00f2014c21484271b5237f40f6823f02d2490c05792411b7109ee6e584270d8616fc0ec872f1b6507f605481fd04f61c3a0fec0a902f209ec0fe81671aaa379c69f8d6683fb02a40fe827b06e604cc03c80531bce36948c386c303da08fc6f48db7015e06743728d95100a18643b980bd016e47dc105820f041a35046c9804901460f740fd83ca84f7109c6f340a986e61a5434b862501520e5c099860904f6096c30c85cb0b8617246258c4f0caa2d1213dc0a90e1e05e413d8d550a9a1524235854f1a7109ee054839706e601e40bc805304f64ae405786e30dce200c3f986d50eca1c2c0fe8da503da350c68480690b460a7c001861906de030c235810d0236359a13dc1fd04f608fc6d2427b815201e402980af1b6e498412a92bd0ed507f61b98dc681530dcc34a86970c4a02a40658179085207f46aa8ddd1bfd07f6211842901524a54065839706d60dcc099817900a618f4323827b05ea0be417d829f05660af425283e30d9608f435f81fd198d1b2e1cb837300f2014c05786e70fe61d943778d570d7e378436592dc8d7f374c23b8d6287c70dac6e08dbb1ac20c5c35f84770de64a741b7427b884610a41cb837300f2014c13d92b9015e1b8c4018783086e37bc37387f30eca0e5c0298de9062e14bc1b7427ba48a02a61b986950d2e02a43124275a5521b6c13d40a981960dcc0bc8053085209d405481691aaa36bc6e982f505f207b417d829f07c64b2c6e043e3819602fc1048205032a082c90742758852032c1b9807902f2014c1f182f9053e09d46d78dd303da08fc05792410e6509d61b9827503f21b5c6a9872f8486368236bc27502f2032c1f182f9053e0bd417d8423072e0dcc03c8053015e1b9c3f987650e161b5c36592e71b551b2e03c8053015e1b9c3f987650dca20143b98133062e4b341e685a303f61b2a36bc0cb00a6373418b836f1b8a11dc8c28d6284eb032c0bc83e305ea0bec21180bf072e0dcc03c80530e5e08241028029034e082c3998761047e362c01a81ef00d21b5c3f9873104e91d8606580c506e605e40298da11b9a363c18b803503d601a436a88030ec20dbc2358477022e358a399c0cb017e05e417a82fb0e5e0814105842300a602bc37387f30eca1c2c39986cb23f2168c0f692cd1b551cce0bc80cb05f20a7c05f8da11b1e07ac6be472f80a636cc6cf823f03da4aaa1f1c0cb017e0e5c1b9807900a60f8c6db8209034e36946e38d93047e07b401a8d4a87c7108c05c80bf072e0dcc03c8053257202bc37188030f0610cc1ee8da51bd2371c1f283df03da47dc6a087691bc90dce0bc837304960f8c20487331ad21cbc8f78dc3082e35926b4c7330812104c20c8d659c1238046cb85488e671024206841108161ccc8f385490b7e365c6fb46a3884e37e21f1c3e306e6369c3514d37815e1be43724b4188523822351cdeb07c705841f1837302f2092c5a043e382f235941f18def1a6e379a1f1c07900a61a8c1b9824b1aca4adc05786e5100a1dcc94a81330c3e341c6db8dc31bce461c1f18de89acb1a8c1b9824b252a017c099807900a6187c95d80af0dca20143b98db71b8635a46f4808525c51a8e1b9824b02f21a8c5a0c2f916820af46b24d6b884e37626b4c31725b5355e1b7800d062e043c6b6473599c214bc66346a39aae1a8c6aa84251bcd1a8e6ab8373252a187c95d813300f2014c05786e5100a) (ReplayFast.packedGroup 6 0x1f41e4436f80b20dba1bbc05906ed0dd602c837483b7015c0ed41d780ae075a087c055021d0f1e03e83c6811b01dc046445b8cae116a22cc65708b1115e32b84568d03194c34046858ca61a1222ac65708a9164e32a85928b1719542c5458d8caa16323f0c7fb0fd91f3e3fd87ce8f371fec3cd473b8ff61cea38bc7fb0e2d1f0e3fd87c28f7b202c404477d90161df2393c80b0e4d00463f980108e0b1fcc382475990064aba35cc8030d711d5e3ac87568e9b1d643a6472d8eb21cb238dc7590e351bf63ac86fc8f771ef43dd47a78f7a1e9a3cec7bd0f391e4e3de87928f031ef43c047718f7a1dc23edc7e70fb51f463f387d08eff1f9c3bf476f8fce1dba3e2c7e70f891b0640b86c08fab205c3ea47cb902e1f2a3a7c74f0fc91ece3a787b28f131d3c3c447b18f621f8a3d7c7e10f5d1d76402875c8e072014381469390261a4a406c8110d2520264048692900f201c34947f1901e1a4a3f7c80d0d2518ee3f8863a8fd31fbc31d46c18fd218ea008c6c100211ae635c80108fd7017c93b47ab8a46470a3bcc67123b51dde041918c814f01fc05340a380fe028a0efc05f03bd0f5604283d487b302141ec41e780be079a0f1c05f03c5078602f81e083cb017c0f2420981060822101c083040508160418204840f020c103438580c20e1208ac05d0229046e02e811a823b017408e407180b601c2050c07f0141027e03f809e814b01fc052411980ba046208bc05d022d01b602d806c8277020409d413f810204fa1c3c061070d0e260308388870701841c1406b877e01aa3b9c06310bd1dae19491788ed301148b4476580c634ba3b0c0631a591cbe0318d2a8e43018c694471d80c6349a385c0631a451bde0318d208ddf018c68d46e980c63462372c0631a2d1b8e0318d148daf018c68846bd80c6343a1b9c0631a1509ee0318d12815f018c681406f84f641f485c90252146015c11f8079033a058406f83731e76083c0a382010e3a1c8440287b10dca1b7c057808b006200cc01e806f1d490dce1b98ea50d5704a47d145e39d0a16fe0948f8887d7397c0948f7287c339e40948f8087a31adc8a443cd8c0e08ca1c5c147028a3b9a1b9c04300ba48f218fc6b7229509ee13d907d217240948518ff300ae08fc03c8167033a037c3758f3b041e051c100871d0e4220143d886e50dbe02bc0458031007a01be87c805b00de0eb4883840d22010b560f4826e857b42bc03c805b00de0edc1d890ad215242ac1f8803d081a487a13dcea502463fca0ecc78308690506030838a80d70244324863d00d647d415e406b812201ac17892c700d609ec16a81d90122499412682f917620f2c02181771c1e47b456c861f02820c7c67581d307a236b218fc6450c7a1b2c2e041d99a9a0244126806b03b10b5613d8d4d0122093403592650d32056416a8d35149d0b5604882f902ee0dca13dc09100d6499430f86bd0281076617c817724ca0dca035d25d053e0244126807d06024a9417a92530176030405a817703b201ac048824d06020bd405a80c104f61aac048824d06020bd405a82d5050509ee14f827b0122093418082f502ee02d4952925302f201f40318d171a5a346420a8243033a0a0c10582010b7e1c7213dc1d90122093418082f502ee02d406080bb254a494c03e827b00d708946bf86cd2512082c00c806b00c6344c2a38d151a1603cc01d814701a6022c09c86d9063b200c37b427b8122093418082f5016a09ec14180c10d560b5634b86e7046d09ee03183e083b30244126830105ea05dc06480b5254a494c0bc825d00fa357c6ad8d05259235c496a84150506082c13d8d6103b2090c604820105c21c7c39082d505fe1fcc3d887530e161de440581db079a1fac331831d063e18ea13dc091254a093418082f502ee356c96a8d0504ba1a646bf81591a66051c13d8a03144a0b841f683eb22c5076603e8d6103b2090c30c8d6f0b46038490181da84f71a6434b840283fb01dc06a82190076022a048c0910bc609ec02d869900d648f405a81fc8bc747d42efc06324250f8668c861f0bc234ba1e5c0631a3909ee040869924dd07f60ae813c82f3015402b8d5e812302446a640a980be07f2048cde901224a546db8db10dc602a46e185e100c6347c02f83cb0ddd02a613d81611b8e037c94a8d5d0152379c02c80af0dd21f843d786e5100a1dcc18b8db71a0e37ac38784291bde13dc2ac86d7078e14f42ef85e307c20b4c16a81788e0f06940e646f38816105c70546e39bd2024494a8db70c3e370c2f080631a3e03a402f86990d2a1a5c6f586ef008601b41dd83b91bda15bc1fe8de50aba0f7c64446c386fa12822dfc8050dca11d4057414981d21aaa054c4270b7d02466c080a91bd249246eb8da50122052228cc2550c310bf602d804500d902462148dc701be058434a830b1b4a08fc02b80631a3e016c03c8deb0d861b8c40186d905fa031c05a86190e0e1bcc6a08031008a051c1f280910e5e363217ec6990c9218f434a85490a9a15bc26c8489058e0b420a4c16100f2371c06f8057047e37bc20a80af0dd21f843d786e310061eac27b86090d2a0c2c0318d1f00b6341c34c8deb0ad61b5c2ac897b180614f417e86650d4e205440c88171016201c3f581491b6e0954104872f003248f20a4c5df0bc60b54349863b02920f8421e85188e67)) (q (ReplayFast.packedGroup 6 0x356e32d8d5b1b2a264432d867f097e12cc4ab89691b370d4c6ccc44308c936566ca8d9b1b4e36641a984689b4f196c6ad4da18be626aa6cfc6b30add366e28d8d9992ae131c3424d958cb624bc6ca867e9b2f1fc43ed85ea9b2b129c26184b712ae25a428d8d938886118a6c7c7d50e4936363fb86849b170d5c2d04d7f894e15926bec6b30d4135d63c787469ae71adc1844d7192fe35be29684fc9adb1e4c3ff867e9ad701e403e8d29087e1e8c6b4c78f08ad359e12982f49acb1d743c24d638fee19fa6afc6b50d4135762be857b005d21c613b88709a53141c6944d5b894e19fa6abc5ef0d41355603c807d0a06146c4bf8d2912ad3546939867e9a8301f403d8d389a7f1fe43ec4d398aea17aa699c6b70d4134be14382de9a5310fc27f4d2384a6495a685c32107520e0a684c04b01411f961eb8df1064645b2099d22f0ec501a61b8813300d11d9e02a84770fca1d9c08748138a3e057236fc043014115b630384048acf15b434e85668db703ec09d46ab81d2178e02391668b7f05b408a42bd839a0a2c14b40d98642126415e40d181ae00f41f8808e8007000c06885e3213e03a47c4916f023e005c7ef92052145034606880d901a2000c69186db01c23b02068c00301a216fc36f92a50d551b7e09181291eb905262c1865081a3000c068814887c3148c35041499c72047c6858ea481a3000c1f08243029203421c5c525014503463738f7320161b6c786814d01a105263738243033a015c0a486eb071634ba0a4c6e701d2016c03d814922de0e2c00a80311a5209341808d09050605841058201244a480494c86df1026022c08f8efa9a5f3cbc068903c9a533cec068904487c334a41f04d2d865a0cac3284d2b8a3a0ff2694c00301d23e0408f906f1fae342483e4d2788861182691c0d301c23d1a690c7e10f4613e268fc3030d41347614482949a371ad41844d1987560e1268bc40f0eb1345602e81730199344e0ba81149a23188c3504d0fa3760bfa685ce53254a3a62684d2051763005c8b74b41849e0a0a56bc5210d4129860bb80f0901f134c22191d690171574218403386220dba001c003006642ca388c6150e9e1c42019c0030066427a401c32506c90eb6289869281e3096c8b9403380064074078819d047e200c10782012402035403d8057000605840a38b4124c600cc018803d1d324374876840d21ca0eb48f0480380063cbc00186eb1d3216fe0948f96857b10941c1406fa25610748944003800601bc84c8a611e4a4194121901b028e034c0689037008a01e402b8f8f007204ac8f090c9076e0ec486390bf218a0fc4206880281a30844407403380660344405406f800601bc078823f057a404c786819d1ee6037c0a6803915ad0af615e85bf047e06745d8803316812ec60948ee6857b037c11f805717623c7c7428d091fbe48147c4801702560af2684c11f1f11341e1f8808c9763341c0188bb11a1200e401e91e107723eb2684cd0902563b9a684d1891e91341e0ce816100f2037c11f80571682388c6838efb056a05cc902811b1dce005c076812b1e9212242468f4b1e8a106490d8011062247fc7a14d07847e06745a0811f1dcd34161dc91e09a0714842314bb19c4600e471c4b4181be051c56bc20f101529de34482d081e3403c078905a80071bac0018a619d1a04a47c740038dd6000c2f1471f816e02d417a422f845e1a8237fd235100d000e0378003016e02d492646d585920be218ec02d06c5000e530819d00ae08f403d86eb0e3a01fc037800303d207b47348e5f1d8201240b080e3063a1d6493186ff240208041058265013e028c0a183dd032602ac2a7855d0ab20e347618ec50d1213bc27691970886121c1f5c1a90399000e37583eb14c201bc38f816101be015c11e807b00fe04a409681231f763ef47ae805d056a05cc08d881308d612343ac86ed1f621b5494e839700d2000c1b74a6181e2403a38fc0f10e3e01ba18ec409081e10342088ec51d6e3b1c0bb80610639205e2358544902710247dd840f08223efc7e0817706391c7e06f816100ae08f403d871f016e02d40728e391d82051408f812b1ca63b0c15a811b05de123424482fb1d6e3b1420c855923e11c7e0ce823d0e3e0804105820d10251c7e03f80df02c2067402b823d00f61c7c912920124724a640ea829f0dd638e408f812b1ca63b0c02e81730236122440b8ec5083a3b1a409c6eb1cd20124409809e92cb0a7c90848b99aa201a2458c42706420e1242fc04522dd205e12d80cd081210a493181691d8907663ac81d8902b0c441b84813814614940ab481184b60bd237dc1ab0b210c7612d80cc81e301bc1f0906f01be08f43758f19041e051c407902d008a47848b780b5211a3e041c6814702c203c401c811f0256022c7eb908f0db20ad408d83b709120ec418e90832122422409c83f106221bea407c03b0332202e045928304010c9619383250ca1202640687bb0abd1bee03c86fa8d7f01dc35f480580ae4b421e0c0570781200e069921e8ff701848c046c780b21b1a3f9c0dd1b351fb620792b08fcf14a44b247e5882a378a3f1c06111711b2e898912e8a8f0184365407580c6151a002c00500e901a602980688b1f19542c745918caa16420eac05703a9023e03b808e840301ec100413980f204e21b8c05906e1022e03b808a8793) (q (ReplayFast.packedGroup 6 0x194c0428083097e19fc3fb87bd225e4b0c45e85db0bba427a451c89d10563d2445185230a3621ca451c8b3010a01fc0409037106604d4782901d1f920434457844310e6134481084cf1146475c4538d6d87ca407a439c833030622da415d0a9059e3974415902d113a02f401281df21f23f2c4198d6d05ca21cc0428015004a020484788b70d6e1a844598135226217f445388bd039a0f0c807900b03d2406a8b3c2e50a2a44fe45981350ca644a2898c5ff1121423e288908f0bde357a6b6c83305ca198432985031ada22ac29088b3114e04d488091298d261d348e64d6d9066131c2818d6d020644a2897c43f116544a684488b2a20317cc45e50f9a05a0c047e58f3b1065423e329908e9fe701fc04186051fe5438626e8460a05b01fc041827d2059432634f8234a18f01fc04090c58a46056a851c07f0102428a361c6750d8535462568d509bff146c6ff50bf8f62498a7b4c1471dad20ae1678e5d1f9620ac7b49013106e218c85cc2870a06194c7e04fc784ba18927b4cfcb03f63da41808f3b10c53da6415869d017a02ec855482b9e920b3c72e8fcb05c6194c4158f691f8e404c41b885722be0a1c3fb874505ad3f1e0fd8fbe9ed33da40fd8863030626527b4c08301023f1c0418081023e3da24d1c1fb0dfd2246042807f080520ae35b8fcb041642a400a80250d4220ac80981fb0bfa17fc0e689a31122251a415c83710c60a1c41585ef05c607ec16b87470f8617f442d81b9216715d42c650ad90a226140fd9012a1570be41855013a026051c809807f0106051476d50a9817a02ec04282f90121224603f808110c622447df808903723bfa7dfcfbf10c5428e28f8158a1331fbc848c7f90d09423e939915ea11b0f0c27c5089887e115a841c66d236541f621e84af08ad39767a48e5d1f9621ac09a898aa0cb1454336810d095e040c23e91a308ad416e0fd83c32145411621f84c108ad40f61e185ea9cbb39747e5886aa06f01fc040815a9f9701fc04081549cbb39744d981fb2025397646180b100fe00540418081205a0c047e5916f024639726bcc5ad0ca11bfe041808105ba35e437f502d8c0208d23a4c7db0e9140963f887c50b15404e03f808301023c0c0a68f689fe7071c11b4fdf85523e043404fd7a4561a9a7e0c2e303693efe09a89849e7701fc0408f259e4a3cea7c4c6611f113eb67d3814b1e7d3e5e8d3881a9f1f01fc0408f05029a3daa7c4c2a90cfe3e0636888009ee7469c3a34f6d8f261ffc89b4f4d8a5a13ea367c6cf08ad3d2e338868a9e93008c05d81149e8f1f8440d4d699ad21fba7a2c94308a93d0e3298d509e773db40a68f069e4b05140a38ee09e3f09440d681e09d8f092c74c4ec38096028a75bcac515620ce45504ea58bea182c3de88191cbd06d62fa81fb100e48d416b41b3836606d43284e99834a078268cc3211a313a3620b83170b4a0dda742c07d082a1d62734c3df07e23cea72fc6630d4d3846870839d21e1383e21383889c1709241014e09a2a21a02702c449092e0cb432842ad80ba0ab2700c51f1bff13446c94dfd8aea16426fcc04d100537de1f283df1dc537ce3c787d89bdb49a427d42ad80c21272152c2a50c660ab21e3c4f7078d37ae126828285ef093417b4de984ae077a6f3c0fb22813796026802e9bc715fc33b86509bc316843018605014d376606580b903c200640364dd382da03d408e4dcf890a373621283889b53107c6d44dcb9ec23d8c2428f5a845b08b46e4c0e70145371e89b913f0d513716292809d02b936f612682f89b7344f43524db78ae616326d9c7cb0f7d21be2b9886e9ad71eec40f49ad8f1e206a4c8c6b10d4125fe28d86a092d3146c69949578a3611823dac27d06191df61a6846887e71ed41f9877d0baa26b2497c63d0d411ed64bf877d135a01e403e8db3132214146b787a7103e1ed44ab84d524b225a23dac52d094e141403e80791ade1e8c3cd878f0efa26b421f8d6b08aa36dc4b484db0f6a24ba6dbc4a70cca047c23e4db38efa26b44bf807900fa136426f896912ae199429a8d290f4e207c3544dab85c20b6a6d4c3290709365630086a09ae31f0c3ec43699286116a1afc35f00360da26adc6ad0d41239e02583f906460d821f9c92f07e6255c03c807d11ce36524cfc64d0b41250e3c9880c92131abc35048e787e6255c4bf877d135a1ed4283843f0f461e3c26284548f6b0cec47343f38efa26b403c807d00ee25fc3da85030a42146c4a18991085a35bc3d2877f07e617dc473c5cf133d1ed64bf807d00ee11a4231843b088624244b487a30f42199429a879b0f6a12e423e88e71322150c282855f22523d3421683f91285239e320877d135a1abc345877d135a043416588e68efb1df44d5c7f724b51df63be899f241226ac6a0c5f11a8135563c687c10b1618d422a490980f201f421d844312fe25a4280c5350a011df66b889910d66356c3fb87a11ae226446aa877d128624246d0c5fd0d41242603c807d1b5225fc1ab8daa8efb17f43be850912fd1df66ad87f70f4235c44c88d550efa1fe4329807d00ee36843f783f5066a36a435086b705c224226d6c1c7053536a603c807d0c8e119c6d44dab9a52255a6b8cd5b0fee1e846b84da992ae3656694897e9ae301e403e8d710a0a25fa6adcd5b125e196c6ca8991099219fa6d3c6790949) (ReplayFast.packedGroup 6 0x3f647f685d512a93f6602f805d00b63f624ced02b03de418a470c8e103a6267280fc1e903d63a424aad021203e25527a5d00f1e95408681089630996247a810c4b50972249280fc06100ba110c250495592aa1314260892492ab254c265891a919f25540e988ce91b7236c0e9898e9fdb031406086710a953d2e7a5902100ba401c7f68123203d40867a58fed025a407e030805d00b63b3c72c846f1d793fb67a58fed203e0174030849d20420b34469c88311a6074c2e48966a04301747a58061093a23dc0c78962a03f017402f805b212a3f6673f81271fb13fb602d900f1d3e3d2c807805d00c2127487990eb1fda0e6423785d5123d406e80d812d2036017480ec1231fd5406e02e805b20273a740928e4aa02307fc718805d00b63d5608f8e4a83ff048c0948f54821f076c0ff810ea01f031406085489e971a247a5500b80ba016c72c8fe9823e38fa7cece9f1fda04847ce4fe7a3823f2617f8fbf8eae20827c7c925031e23ba3cec12302523d7a39fc79d0e7d3e167f381231d2d267e30281c7133e0a527aec05f00ba0a241624f4f9112063c43b4f4b80ba016c7f481231d353d261dd80709e7745bc00c81de9e3708fc40246c78d8e075a77ec16d1df3123408b4ea586220e441b74e5d832e377612381d6917310c445c8786928f010c4a34d51808e47fa3bac75f0ee9266e8be8384930b109c1c2498184ae37724b7c0b9016e18624b0c3f912bb0c8c1ea4951a3b2077a4a6c3310ca1251e072806c8e2301642d2807d0bc206744a3871103ad251e4a3874f84021c8c3a78614928f099c85f861491bf1fc43ed85e48f4b1f6c3d248d9822e0b1a468c7f70f82162a466c443117b19e432848a38bee228a45dc44506c522ce19d88af8aea162a455c51f0ad5228e19c858a8faf1f5c2f244518c6a11442c8489d8d3e055a439c7810f8d1dfe3f8877f07ed218e146829a90af141429684f8909b181c04e8234906717e417381b904ca088a37fc04b014d177630585a88bb740b400142158f2e11f2001c82b1e92177400186b7214608542ed86ff115e20cc345884d117920ce41980850102137c455843d020604348328f4f1eba13dc459484d817e02f405d866f1176186417c860b21b11bfe41590a3017a02ec041884d10c607ec37f484d90561adc2ed80bf0176020442681350a9a408c42b81fb0a6a25ba42bc08301024042426c82b109a07ec4c2484d817a02ec04186ff85f2427210ac0032146085441588c310d6251c03f8081129a022442b898a80070854001882b0bba0a1c42686ff1316230c03f808110e643144354873929a01fc040808910af04d478246ff933626cc4c58505118617d40fd852113160b8c03f80810dfe04d40ad886a909b0854001899b0bba257446189b3107f143432b8f6a906f1f0c3a345458372164a001cfcb0006227441586b1106e1de42a2884c906f000c44e86b1105620dc4198857109a0b8c7a588cd094e2124286865710663974404883f010a01fc0138015085a210c2e785ff06ca100241bc0bd01760be479d4545817e02ec04089610a8a228a001c82b11a221cc4c28837010a0204041800309ee3e3c431487391b221cc0fd90130a5a215a46cd0ad1165234646885250a46140c41585c9017a02ec04282f921a2236446f88b312a2260417188e98cae3a9246fc3c30a5a24fa46cc9950a5a2612468c6b12152234435048d58ae619548aa48d1905602f405d862105f20c1a466c4db1e95232e4658efd07be3be2465c3e507d23ff244ec46b105602fc05e80bb0a8a0be444e90d6914704d4811489d8a5e14d44bd4837817a00940ef45dd842a20ac47685dd106e2362428c64f052d20de03f808110a220dc8628851106e2274171807f0102228c0ad88df11aa14ac468843f0cae1494466915911d1229e2ea84e69147234446f86b1004e00547a584db119640dc29288cd06c210b419b90de90a3060c46f45dd905623648518837026a214444e45db89b23d2a10ac82b0bb617744538215114620da4d1c65f1aa1251e28e91309147236409a88518106020480881fb11d10856854882b0bb6177445388a310a2251c10a896912f50856329807f010602042858135050e0b8c8088f05042a268a4a3c5db0bba20ac45388a310a20a1c17186530bde251c285813513471a4c3a682d8928f1774451828712f61a7c34d856f094e13447c4810d12c1214642b88510a36397433082e30ca644c4421850924e924de3fb86809147176c2ee882b114e268c4518653128e3c6c7b58517226224da7b5c2871f813c6e0fd85f5050e0b8c03f80830a2a1bfc78d814b1f09251e2ed85dd1056229c4d188a300fe0204898894701123efc7824d57a27a1a9a451c849114644c442148a3850e194c28988a29347176c85c85db0bba20ac45389a30a3a251c7df8d569347140c42b897b026a265414382e30bea268a453d0a3010a020c81b8525127e25ec4ca81fb0786427a2eec5db0306177445382e30ca6431c428850522be1fdc3de8e5d8bea218a453cfcb114d22de2928402914f1774424850d050e194c451cfc110c517767e588368bb720ac854889d114622ac7e588330a2a0b9414386610bb622dc35b85dd114d35b67b581471dbd229e45588a72202459a6abc08500fe02047828d6d2039177645b851505ca14746ab913e8bb7))))) (q (q (q (ReplayFast.packedGroup 6 0x372c02e805b071a38ac36b8d7ca0370a2414d4dcb80ba372c1c983971ff93f6629084669f87141c21f84549c4b065c7124fb9804203146f84f1980ee01f478c4f0f829a05147874fb3823e00327d8c6410c9e0b1a7c6c02100260fec7c64faba1ea43bc2f090a0811708640454f0b801a04a4785442b8a9e10aa7c6c45f06c13dfe21588529ef307ac81a442b8ab210aa7b1c14d01a602327afc679058d38ae01080130a3638aa7a5c64b08cd3c2e785800c9e3719fc7a583a49e17016c030805d023e3942470c4ef09da148418dc44308cd0036006831b11c13a1606280c30c3138e603b823f01aa1bb26e5c05d00b6393c4afc38f1ca9238602d88e11c7501d629480c50182018402e805b00420074323863d0dae37c48a084a508ee01d44af44dba2ba1494233431b9b960e7418d84da811f08640474dcb801a0c6c030805d1b950c6e1cb8393001a017478540358a3e1c12006cf1b1ec61a241c6831b09da004c010803506c2117c00689618a521c16359856a86370034294806100ba3c6c1c68021002600d41b0845d094a190c1b181bd8b3e0a6a01ac03500b638ec01a812300ba3d7a01ac035072e00341ee8419037a016c18d805d1c4e05ac062805101c210d43c18e850eb238e403b89611c2506f62ac800c806b00340308fb30ab2018402d8e371f1a01747ad816b081e037402f8f7f071a014401080131f56486c37687050f1200d41b183dd086900d62c2859f1ef200d40f58197037907560cb81d49f1b017c0308f7f047e091c7c6861f1f713eae062806100ee01f477289611f613e660fd91329ec7018402d8e311f2a0e5c7cc4f618c9e190c2524f5d8cbe19fa78dc0611e363d747da83a11f653d761cc83971f853c6e030805b1fb238da760c39721e13aee1d090e69d1b06744024e61a3aa496a715c51d06c138960f48f1a968b016c5a286ee9b7318843504d0da5be1ba25a2c0c500be016c0108df112e301ac38e48259d820fa471245638a0e422226dc06100ba048c800447f83d640fa23cc67f1b721fd2239c39722310a8e75d9115073a447a006c00d00c2016c71b805d02463d6a006c00d072e39820edc1231ec506860918f60801b016c0d0800d09b613647ec400d8342016c71f8e8d00b63eac235805b0d7a0e3471e847f090e00346ff85610ac63d72006c05b00be38b402e8e271a1a0e340288827132e38ec470840d03b6038480d8e41001a168c30f8e2f00b6017c71688890bae07a42cf8e2a801b209c006898e83b7017402d81631c4d003602d831b00be38b402e8e271a1a1af4028901b001a39041428d788343016c02f8e2d00ba389c71880c500a2058c0928e3d1c762384206838f01c21a24151836d08e611e40d0831b03b601dc03e8e1312c238e218dc05b00be38b4123823f1c82187c71741db82c6498c17981da8343016c71e8e310d12017c7168d0d032e06840cf8e2b0f7e1fd42cf858f0cfe26920edc10d03b5067e0d0819f0d810a8e02d805f1c5a01747138d0d00a220944b8901b00b634345a2400da436485c1bb800d06360c6490882a32021406e2d282472436485c1bb800d06360c6490882a30542404633f86c10fe93f6671e8fab872a38ea7aece3b11c2406c3504e8d8a9e3a32765c5750be21632746ce8d1d953d2e3b887fe9d97016c215900f1d9534463108d109e17048c7fe4ed18ae6162a762d05303d6424a75ac5211b253a362158e6180ba1e72725c39321bd23960a681451e1510ae21588e507420e3426d80c5018213b42a58f5c9b97048c7fc442b91ca0e84215805d0252048c6e54e298cb61a92472c42b00b601848078ebc885f181c04e8406885710bc2158395072e239430e838d09b60314060805f00ba016c02880210a923b3c73f8e591da2091c7148e6100f2059c376929d1be23b14746846b09d938a600e80c1228123961c78397018a030402d88e50a923ad270bc52308cd23961c688e51c2e136c2774e17872a3f62472c3951c2e23947ec4e17818a030402d85490ec123961c6892d11c925564aa8e13028e38a24aac14d028a385a496c021002617fc2cd836291cb117c3504069a0c63a5a000c00f000201a22a2c5f90a8919a621e866889b7255426d48e180c223841cb839d1f552386030805b11b738dc1c78e3491a7017402d9010919f141491644db89b6236c344805d03fd136e46d868900be016c73888db09b6138426a88d31192233c48f48d391b6136c26a868900c2016c46988cf0b9223941b68e96919f043446d868900ba016c72544dba042136c46d85d50042004c7a585cf06ca1a24467887b00b62204453888c919f173c2e4802100260d94030805b119e238483281d31d2a3a5c1c7892ca0cb016c46488a786763a5226dc8db09b6229a467c8cf1101136e7a590210b9e236c34480210026136c1b29065119221ec0e985c9125941960309063872e0e7486d502191b61a24810805f00ba40ae0918fd2a043017c02d8e70a0370084009859b06c93fb630286a091b7403c7f688db00ba048c8034fed91b6016c8078ece9fb3403c7aec06100b63b3c1cb91229d3f10f422a48db80c2017446d8889201e127444184b10baa21ea46dc8db059e406a46dc12d11b5255633982cb1eb9236e4aa8f4b00c2017402d8e9f0596049472883950aba3e3c2e688da9d3f016c8078e9e92ab) (ReplayFast.packedGroup 6 0x1a9a984c43b08c14c1e22184d508c14c1609884fea60714342828ca8a60314442878a2ca5ff0c8c1ec479b8f361e8a97ec50f0a0a320297dc5110a0a293a97cca5d0bf227828ffc52d23fd4bde287850518f94bd697a85090a0a322a97acce30a1e320a979c6770b021942978cce90a0a33d2977c5350a5a3342976d2ed19c6142c52c52ed8a0a144452852e18c96190497043598a4202641ac8406a5d710b42af52e9990a142466e52e78a0a2702972c5f5169d4b8e501850514094b860ee85c0a5bf14d466552dda2a219fa86dd0db24dd4b6e3299098a5b319d432852a78be217d44ee51c58be24a9a2adc55b226e1fd42a991c497bf4b645ef851714094b66287851113f94b5e28b89c2a5ab1f643e785a8a5a7013423352d184ca458a905c60b24de482c72f52cf966a141459b51018c024402966d2cd0a0a142c51a52cd994614445194fc78c123f1a704c5f11c1222ba965d26f24164ad2964c5f90f794b1e21e8cc8a577145495d52c58a0e144c63e52c1867a0cec61552bf8a0e143467052bd8bee0cf47a252bb8a0e143452452b98f861d5295bc04d06c94ad630586630d494ace21f8f44a5630cf46aa52af8372454a956c5070a26143463d52ab8d6614746bf52a78bea2c32952c51d0ac93cee0748f3aa547389476c523fa47e1f1a94dc5130fe14a662b9865d22a54a3e33b82c49e8b195c7a2528987ea21cc2c852838cba1a0293dc6090c4949de02480a6929b0cbc4a652718fe21f6c93752698be249a2937c5770c161792647cc8f0bf217dc5984c8f96be17ec64752698bea17cc5965257811220343c0c78107e9494e2d085d106c1493602480a0a48f097411952458be617c464252438be617c46485241a2a21a1291fc79308b548f62118624a4770cf4918c5f711a148ae8859105071e43f2911c65b0cc633f2910c5750be2487e0d5858ca43b096c31248df8aea17c446f52198cea1702909c1351431484629a84f8a41f199429a922ca40f060c5035201899e31428ffc52f198547f6290835908cd47be3ec87c3115d24ce006893291df00344774931801a24c28f3c0c90229476e014802b0412032c6f851a7818e03248d351d58c1633928e3c34f085d34e62f88d38a377199c35351b3a35a34a28d5c45921eb1e4c3e34d979b2e18a431585eb0f4a13fa6cbc8071b2e1e7c87a51a78412465e0168df0a31b445440d50db8cb6436c3ec49439286116235fc1e90b51035e06b86bea31712cc2648c2e90af10fc42b515f887e215c32d915ea303112c32851798a6a33328b9ca0d22e628228bbc44b0222369a8b9c60b0e8145a667d852d19dd38467088e9ca2cf040c341515fa3561a0289fc4231ef144c600f80c3041144be8ea867e8bdb15dc30585eca2470d44203511f86b607242d051158ff2496a880c27d1ef143e63de89aaa1e715d4870c65b22a54286006883c9237003448d48b98caa22e2822c1d3251d12a625e84bf0952311a810d2870d4d22e62f885751b2d037606e88b88e2308f43884dc78cce371a045c0df011509ce07182728ecf05ac3b34f638be24282078c07f01e1023e01d808e9c73015c71c4f3b84963cea77ec507208922ce2f888b29a0f035c6834501888214026b7c5051add1fb607087ec8fcf041c3f34dfd8a364382157c1af055d36c60b890209b1305c409d4d8580723d8a217c525085d1ed635a87b49b0717c46fe498182e626026bdc0f51df916fe07a85be9aef03a42a34b4580c645da4b2c07900fa36148c38d8300f635ec94a8d7724c23624322863d21e503ce09f802b027a03246f8816f012101d600f80c30412007406091411b62017402d86d704f603cc030870b004203146f8871d08262d1402f86e5047e01d43b0854d08d6059c04880df12ca0be2785c5b11e1500062d28000a1eb18d427f50f38b4a17041f950f1884a121468550eb89ba159286dc7f90d0143662698460a1af1c9c10f50d1837217e46db50c58496079285fc1f31b6e1f0438a42af855e078a85cc1a503c51b1e32782c48003000436350ad885242a60bb8548a04f141c81350a1867a37f2813c5150a2628927d6cfad204d427e28d8462a13b19e433b8386a11f0cf419d8a9ea11332f419e8c9281e3016c07280f08dbf039436f5065834e073281fc0d708221afa81ac581005d11e632d84789ef31ad431249858b6a26124cec99d03da3de2810c4210a913ece07a92049f1b18041414f7f8a3e1acc6ca4f0b8c7e191432591d9049607826b2c04b013d1d761cd83f1007a035c20683111aca3a943b192170eba1e1c19f84c1086135961cd83f1007a035c25784b5067e35942184e43895e12d425d8cb29c5703a47a44ddd80e2478405c801b0705372e2fb858a91a319742b988d10d0124b62fb9152885716946ee438b8166004c1c5809e801b10ac7d98f0b001a04a402e805b1cae0e5472a442b801a04a44968fb31e1600341c6805d00b60084009842b1c2a05347158dcb1caa0d847bf845f02b938ae0068fb300ba016c2158e15029a24b46888f7f1ca93446292815c8857016c7d9805d00be391449686d711a63c2c1c68dcb1caa3e34206842b0d1234444cb8e49047e38ac02d805d00be39141c6802100260d8c2cf8e4303d22222715c3dd104e038402881d902ca3982045c14d011524b67d98f0b071a372c4968f0b1f66)) (q (ReplayFast.packedGroup 6 0x50263a28daa9fd70e740fb48bd851222f2272c2e323990cbe14491d109de194415d93e0857f4fe42fe94050af616840db82bf097a021c9e0931d05ce496c9df87f70bea1c9c0fd8220857f17f44a393f9005650142bd85c3283614947f583fd065e0afc29283fd1b5236c40ab914102da50742728ff7023e3e9a7f5c6230d4213bc39742bf85e2502414484ef0ca20adc15f8feaa83b13bc24e4db19b62055aa0dc01b0056028c05a80e712de4504312869d02ad3ea675581291f514b1e9ce92c71955506691e83d6a82f2dec5c084bf170d4f869f08fa6a82b500c14b54138cee4fec32854118bf6088a4cdc3211335503e145829aa6271334989540d858a502e07c8650a8131a548ef8624a80f19e48c054058b3e4f9aa01c28b051a00baa00c34b27d54fee14793faa7ff03241c24483891e120c32853c1a7824c729fecb5b0a5a2d529fdc291005d4fe60e393e6a7ef3a2c23b8e4890f7003443d53f584b207829f9d1df01214fc626384cd18654fbe3188454a1b717cc86d533d8a5e332298ed31d267a32ca9f6c2e10d524a1c16d53eb90c60a6c145802ea78b00347c753c3a78a4f0a9f4c523226a118a6bec51f1af94f5e95693d718253d7e85685490a8605d47af53e7853a4f9614d828905a14f8e0e38238a043027445b44c985c2408416d44bd89922f5c5fa84bd1825132626484c3097e2f3a9efc66317854f5e9ef93d6a7c33fdc0908ea8a68713049a153df981614b460953dd8e76206a484c51f12114e9e32d93a6a7b72abc56584ab15a115b6292856ca7b30a1c8cac1d323294f5e5f38c0b17ea466c5eb53d59956313c88c8c82a7a703dc2505119885a44629e8cae303a633e29e7c509241d446619b84bd223146368c68e28a79b147c6994be997d213149e64be997d212e45e453c3a7862fd29e2c4c7278945c62639170a79b12bc5e553cb8026008402d806106ce0ef29e4c65b1c114f1e32d86551c12114c87c53bd898e4ef29e2c4bb17d145c625d8c969ffb3ff426284af188d1f963f29170a78712bc60047e58fca0f3c1e253c1898e133c58a53bf898e133c61c53bd8976327a9ddc33b03553ff665084b918753fe67fe8e4f072e3fe23cdc66d08820f0c284853523321e6c27c53b98942344c24d53b7979604345b451d78a3e0d348eb8445276a1a6c1fe83c50acd4ed628f856e9143003445045eb83f217aa82bc66319b117ae1df85eaa0a340c482885e120ad17962ba85e4a7670f0c63c51998a6a4662859c65b216546662209198a763147c9d7c4d71b3d10d69428434a6c74d8c7e153ad8a3e13642b453ab89c6367a8dcd1b9100d4ea61688294a74f19943338ba8a6a711049a953a5817215329d1d3a30a0e142463853a39956144c64153a1867215129cfc33d0676308a9cec43f08823282900c4bb1996203c900539b8a0e33729ccc4bb19954e5e2bb85e6a72b2e5c2838baaa61f4ce498753938d6a468418653918a123222877c50921dd40d633a86510aff15fc81a538f8bfe0d341fe538d898e2cda9c5c53516854c2619a9308a71319849c05387868e119a9c2c04d06c6497e01681cc88fb199408691c124be11f29c1c63909f51c063c48700a5271d6c94950b38be206e485953818aea17c4957512f8cb644ba920d2410b194dfe2868ac0a1234964848881a842b08543fa537d88ce0cd42c9532785ce4c9a9bdc5f121654de62698d92a6ef01341f553758bfe101a9b9c7270ea54dc6224857f25b14dbe2fc85f116cd4db69428430a1eb43d47e151efa3de4d5a9b5c0e3048247da9b4c5f90be22cf2859c67f22a242ca9b3c2d1052d4d4e336810d26a54d962209353a6a613ea9b1d0f51b051bc637887af0a7937b633284410a6a37b43545361956a1424569534b80ce4d2c2a2535f8a4a4d629aec3350809164619a8590a6b7143496753598bfe356a9abc5750bcd06ae0d588aea6ab14342828ca48b53074c2d453538f3611f29a8cc0505ce2d3a9a7c423129a37c29a6cd290f4b1e942f2534b8f8e1dc41d34c8fa4d2323a9a4cb0903722a4a910c65524414d1e87a8592a68b127c25084250a914d0e26584b5185d4d062948e60a67f13142578c3ea67b132c61d533b889245826abcd570f154ce621083d6a66f11243285335877e0cd41fe51b98f3e13ea8cdc337085a12f48dc8fc28f471e8c3c78fc28a571104295919aa6670cd47e1426984d20984378532784ca3f9a6a3c7bd1a8d464e19b91928eb704c40ab46b98d721d6c1a052ada55a4c9a998c33725654cbe19b8fc2a65b4cb42fd85f316794cb663785f516494cae21f9144a65300640168360a64f4c9c287850518cd4c9e634850919454c961e1915ea61b4c342f985f516513d3621f8f4ca6474c8c2f985f516554c8e64485fb16b14c7e8c3849aa63b13042628c56a63714342838ce2899313245f6531984ca0bfa264c4c91791462e2868507180512a698d84a923164c6298dd31f263a4c6a990c50519554c7e64c8cb3096e30ca98ec4ad098630fa98dcc57095633427f5cfeb02463a7298ccca1096230ea98bc4b516954c5625a8cc8a62712ec2678c3ea623155c2ae910ca21f442c2ac910ea61f461c1eb91e7a3ce1292877c8070f3e4512871d0e30be617d459950e396ce17ec64a4f35a1de438c1f48f34a61b2d4c2fd8c80a61717f46ad4fc99f92) (q (ReplayFast.packedGroup 6 0x249415684d312a6129c4bb86831f86040c19e88531b8a24f29abc00d0b962492045c039011509ce12082728adb02742b645e58be21792966c5f126ad4aee290938ea23f1adc4554d8ba5764b32457c607223d10062f888ae81e3180c6c540d582ee03c2047c0d5011d0ffe200869f07fd472602291c8a59319549644d6b8abe35ac35453d78caa1ef29e0c5090fdd464e2899192a5670a3414b52a9836e164a945c52d2381101603f8085080944c608884a101fa127a858d3fb280d36fe07280a2916f141c959432f97a6182c5ea427f8252047c72442778cb60cba0dac43f08b1035e2948568812b17f404a81b51b7e071c2e1823704723c7c13f913104ee0d6c03681c70bfa08e429283dd046e170c1059317116e00a485886230c3e36a406484090842456c8a08d670ec21b8c954921506e61c8413d81690076035a898c0950bfa36fc0e382371fe609dc9e0928b22624f561ae9400a78302546df81c704ee17f4291859511ce4c5a9d9c3d901214cf6977933d19c54e4e83481eb1d254cde1eb8090a51709dc2fe8237010608e42ca862311ce4a2c35053318afa239a997c0812282030401742778bfa08dc11c85a104ee15f4104532d8cf24cda991c96f0c494c5e11b823904ee0822986c52f1011215e0e594148f471e8c42b525383f636aa8cdc4cd18d13d560fd821a9c634c5c5ad41ff83fe3d54718519180ce0e92538c6ef14e20dca8c0c1f902620b6a895c5fb0a264b4284dc34b088a119a818c6330d513c9e2fd85f517c93c8633a918091cf17f44734dbf812a36fc0ae4e57810a395a789cf1321363c9c10890389e273c4c10682191e413c4e789820f2061343637780911a1a1b8a88cc0b1017a0a0a858c5fd1be20f5c1a48406849309241024fb581963ed284cc04723c136fe0da851f0a4a148c2818dbf097a426498e4dbf8a4a06d428f85231b7e4f5c99885230a3e14940c793d69b7f17f46df87410d3a49ea84cc6531cc2155c99182e121f105b60b681169bd742c47948219207536fe292851f0a46140c0da9099223236fc2778deb21a944660da8d4921321da4291851f0d3202541498155228203d42cb82d1280e13bc25481a09a93031c6a45099812a06d484c82831f7302d47dc5099812a031c7dcc1551bce0a6a6f5c71f1bd52d064b78b409f6b02e414141b5812a204c04a81b51a0f148c0ae4a718d9a29c410786e8807b00f468341b5812a06d40ae4f83834e081a6dfd3c1263a131c7c141b59b7e071c29285031b7e1ad404a85fd036a4c749e084c71f060c3418582c902aa05bc7d7d21d05f13e0e1718653036e09749df932d03f6453a0dac5250a0636fc35a80950386072c8f0909906121ddc7c184ef0b86167c0da8faf18ae2b8c0338eb2836b466c0da93d49f0713bc2cf86850fea44f48e98f8326463ee27c1c6530a5a4c347da8f82a1330b240aa84ef1f8b16fc0d04fbd99924ecc66d4f83966a2c6488c8b289b7f02546df815c9caf0c8c0174dbf812a0a742e186b50592395c27785fd0a4a3e0c28181bd0b8636fc98e93c10ca6496c9df87f70bea0b8c3de4dbf9b7e4c8c7dc8cfb191633e467183c30c1644aa7dcc6530d0a42643fb878d05c62cdc5958b1b265e2d326dfcfb923363ef43668fc5036b06d432b8dbf03f632fa7e2ccef195620fc5d94fbd8d6a0c2c8248f3f04f2084410290a49f73194c3a08e610a5a4c347dc8fb585c642627c1c3d90af60c8c2d04e578c3e0c2c71ec2bf04b648ca473c019005a494a0d0ce57034238f21b0cac303a632ba0dec27d047102562fe807f012a1ad40de83611afa01d4455916509d6150429f91a127260c2c7bc82c904b60be20dec5fd0a461a843238649037a119a1b0c095128e0d840e380490d6a17f447386a109de1cbc35a85fd0d4204ac35e48e78d6a01fc292838b014602dc05a80b901ce4e4c36a830a86c302548c885fd0b86025417d89470a4a0a6c14e864f0c8619341468289055e1684277804b11ce0d84a118321041609f49dc84a90a86046472b8fbd1f6a104c7c14e57823e04a472b4faf9966322c19b8c569f2304a47d74f839f063e447de8fc500ae08fc0b280df00fa09c2a12c475015506d6871919b0a5a0b8c91686330cc606d468054238bfa3b0c073896f1ef1508635a827d04660c2c9fec2530411466e5998b55167e4ff48cd51918bfa1ad44a386a10c8a0f2c37185a111ce024418086ef2322055a686c6cd1a19464647380910e1a50148c8809d040e3432a02c02d0052450438680c927bf37c404840958bfa501404a852308ce11a432384431afa13b2998cb5b05ce4cc299dd33b11794cc69568c8b18ae32cc67185fb26614ceea03933aa337466c591531985ce4c629d2c6a923824f7a04ac9470bfa02546be86bd0a3e055c8fa811f0dad415e05a93a489eb1d1496184f505b13ee65a9860b16a10cbe3329056857f096c30c40fd884a0e1204ad3f92842070c07e82bf280a17f42cb80950a4a012403f83fd1be23ee4065842322fa500c14186250d2a0a5c19784a9089622f4168432f8196032417a894702ae03d427793e081fb508402482bf27f2170c03f85fd07b2028c05980b50172039c38f896f070a1524312869d0b2e4584a0180fd052e055c07a832f094e1274254432f928e024419782d0a8435014a0fc5fd283b1684a0dc64d0535) (ReplayFast.packedGroup 6 0x104e3ac8eed0d5637dc77180e901c2102c715916f1dd6005c4058787242e104c237846b1da605d408b47598d5637dc070840b0ab210c43c39217082611b47158eea8947102c070805900fa02a43ac8eed02ca128a3acd217082611ac3ac816302c23b4c0b68ed48eb302a402c807d081603843ac8783242e205c070946d1dd5205e205807d0776492c76b92a31dca4fc42a78d5100e23b8c05a80b9071e205c20952a39b9e168c2dd92a2a7e3102c3c18d511dc637dc1c78430815308ec11e823f04823b6c76c80a91ddd3a361c78ee3008e0e348f042d5841a0b52688c2b91dbd1d3e122874e86eb0acc76f430f80f63a32055c1e900173b5c77480018b4a106c07180011c26492c775946d072a1e1c90b837106ea0c3c18b800b08da3b9c776842101560f52000c0e3048e07b41cb800091130f741ea40ab82c605847698ed51a222222005c3171dce0c44771800b0482038c20680590dda02ac3c483dd0fda50e4776538d82c23b526bcc5a50622106c1bb45b38b6635e2764c3ab130911ce76484731d653b261c783931d914c7698e84cf27e13f3e514818117c13c1626384cd19593bd660684bf17dd35b67828d6c9de3122c2408650892f124424b91d8842315cc2d5420f841e08441068ef4841f3bc41078fcea41b48349c654718a4a0ff27ddd4711f760fa4774547187e20f7c77348e7805a06c44738366a8df17042eb546d881a15741ca8436a8d7006c1c254698f0a1be41e454679fa6048c738546582e204f2a31d463031e060c4dc5463952a06044e14a31a8c628c42628a12a8c712e42578a10829f053c419546185ce0ba44e849ad935a3f0aa2fc0e900e14e4628a851718d943be2f990ee88af10f42568456a35310fc7b8c10308ad3c3e89b91a9226525fe359897e828f3c3c0a3497b89ba367a49fc35321b124ee4bd893f0a0a24ea4bdc5090a1e25ea7b4c4dd213d1e961e185f30f4a13e27b2c6571a8d237e32a88de9d07181c8ad4e8182423e4a737cf691ec9399605e80bb05e9398e22084fa9c3f3fcc88c48e591ca3dc23bec77d1cc638641068e1e9cc7083c1088e649c3b39bc2f08e808efb387473182191d051386270877c9e97190c14a4591887618d42c88e169ab718046ad40f18a420d5c7a580f0a5fb17cc28b87bca5bb4b7420052e3a5c614442858c0299c34bf49c88ce0a8bb08dc07380a0a5f74bec52b850b19c1516e17585110f79516619e8400a2a31b9c1864873a2a2163a152c5ab28ae0a921fbc5f707ee21cc2c954578da21f4a0ebc23f03ad51562b99024835717c40d55453899a32ba3bfc5f70efd514633b82c68b5319ac2d4524785c244cc17f81f9248d513e1709162a7a74f4c9dc544d83723b2aa06c4850ed5413616082c502e6503446681169eab0b8c7aa4e6b9cd60e64826431d80320c72a25c28b052951261ce90c288c314841ab8460a16342c401754478cc21aec7c0925a8d77074c35d54458d2e08cc6864e298a5a38a23bac51f02750d0618983c90eea0d026dfc0431b7d510e9ef83230121510645984c325b9469674f843d234950fe14382d68e07110484641bb8e121c0c0dd50d988864362782c14d1e093c060a681451e01000620d8000a87b0954104501d8a4211a27bac6570a2a1ef2784c145029a3c227b8cf711dc93d9e7b38ed8828f3bac0a38f749edf051c7b74f71828e3dc27b3c1471ecd3c160a28f04a027404c096901ca0b7416c50e4fe3a87a04b40918fe2a87b39240928e90a877009c1b1543988422572713c1251c4d02a60d680a8a86f05bc09e54358d6e0c2aa19c5b10ca150c6079827a9c5f005ca18485382ea046a13fc85304fe38ba781c07b00f23c0aa18c02b06c550be52a818f141150b650b852d14294c46357856ea21f4c44887542b93e2270c0e98a5484a306b412881dea85302dc8b7416d81ea05b2a13c41f06520502785cf0b1d8e1682405c3951015157e20e84110abd0aae02a80570555508e3008232a82b09640f2540782e6046a848c4b32121500628d86b321d54fde28a810308b51a9632e860b0d493d1e7a386a8a71f193c321849ea71b2cfc2608b5aa41b13349c641398a7a04e490687aca6af1484203531f8fa22072957c60922014a8616491d0a35b0b943de500b8ca60b9428b90f89f2f0b2468e48b58aea1f143ed88b50b193d4e13e8e738d6a0c2a72bc3c5263d36260268e569a9746b427d49978cce3e5c8e0498f99fe17dc64a498d81c610ca4b1c0531a9524f68ec81e2924b16ec68c446f881a11bc75248ff81060944066441388260c5c1b7488981ea3622429c12902463d4a0edc05d201604a40ed48278cca3e5c92c46cf8ae624b235dc287054d18fe02f805d0c9a18fc162453b8a2a3d0a0e8c88903a2265c00685d512490ab621e86cf0cfd07469ab898f127a23fc0e8825d0cba1a044008757251907469ab898f1ce6074432e893d0d0220043ab87f5227a1fdc3c688ff10a6003449285d1131a15cc413806100ba016c1ed86110d52169429482ad12c614ec95082ff27ee1a3c35d52a180c2016c028826b03da1d649508eb89ce724f406180c100be017402d82f51ce6048c7ea493d927a25de30483da92a717c43e092091b6e22d645a92cc927b440442948b5836e07e41194853a6ae263c00689250ba226342b9865d116a17e495742ad801a)))) (q (q (ReplayFast.packedGroup 6 0x1d145a1830f0cea06b414381430cb2131c3428f89225e1d043fa810b0212107429e873702721eb415382df244a067412182012882172c61f430f8f1a131c7e1833d1b8a31ca179c287021a12ec7c441b1835a19d40d8827285ab07ec14382e305ad09ce64c8ca3097608ee32c86850fea1e5c8cc41b185c64b243a281ad287e07ec95f41ad8cee496c3fb87c103622ed40d68af90bf208ec137c6430c82385c129c29b049f0cd4954423b8cee06c45da81ad15f2496c3fb939503bf0b8c96441ad8cee06c45da925b0fee1e843c686751746077c5cb84ad028206b45c6420d866a10ba0d6c677172e06b49998baa835b19dc33a8ba3172e10f40d6856c83bf19040ef83351c2d077e33b81b1176a19647048bb8836319bc0ba41af89da118a0d6cbab272a0efc90841758b8e02520a0c43d067a144c22a411d838a0a6a087d31b264232ca076c6072041037607380490146489c2928d5f24f102ae1fc92fe800f037c00340a98d3a0572005c0e11a2d00060058ed300023792042c1a50eb1014e2da8e0e80830a4c3ac4037a3b20782004c06d1bb251aa003c241243500060008eef000e3b941d9898500364782003c0011dde010476e80a91dd203840058ed302c6015420681251dd60eec84c924b1dc63b5c1c780072436485c06e80ed1db207a4004400780f621f476d81e9086100060208edd00163b4c0038d111dca3ba401b8ed901560002003c60900823b74054800b1da6058c1d98edf00a63b64042807b00fa01e476d8ee71daa1dac6d4846b0b46001c770829f1a4502161d98ee90822010476e800b1da60214776812525463baa042cee901c210440058ed300aa010476e80a902c60ecc2ac81d907ba02141e98ee6810b3ba484c8df680a70ecc7748d310b76205c6ec82af00a60cb41c4932d03c50106405808500823bba042cee9023a08340878ee508263b9a020d45f0d563b8c77483b31dca01042098eed010a3b9a087c423049e1e0a07ac0471a09002e76f800b240a3b82076c40d071e205201bc3bb08263b9c2068e2b00e235448f080dd1dba02e4771801b242e0e3c3c3888913190006772824101c200dc76c80010b4a3b5c72e92390e6209bc16a820b1dc21b3476d4037877600dc398921701bb10340388d5123c202dc7718019071e0c440f085a306e100de13982fb1dc23b7c1598a76801f0c84764400b80163b4c00b800f1c2604948c48eea801f11bc005c1ad00163bbc12d8ee0801706b400584a31db9002e0058ed91dbe03dc07c8029057203b40f1400b835a02dc00b800b03da02ac70985471dc9002e06f81af035a032c07a8ed500f20374015810f1dda10740078e1300163b9401b85a307660e1201bc0df061e3b6c1298ee08017037c2d28e250015003e0d7805701ea3b5403c80dd2436485c93182f3023a00dc77285a508560f04007829f06ee11ac08d4037835e03d476a807901ba06b406580f901ee00ac6988037071a1fea01bcd4312c6168c01b8174821f043c02b80df035e06b407a8ed500f203e407b80dd0056498c1798ee10196094c76d819d0856050477241af81ea4e320a0cd31093245fc0a041ad9dc2047417c82b51dbd03b6698811d023619d4a1940dd81ba08ec01481df06ea037676c82431db608ec014820880a7037469884971dda06bc0d88ef11dd6155477781ad1db600b400c8053070a24941c68ee3230e10447738fbb084e1784189946880a73bbc76d824500f6038405c841f06f63b9c2f093f10aaa104402983a1189a10dc29c86c881bb00b40a0942701da0e1c20484251dce3bbc77680dd1db206b476d85e1075e0ecc1d58eeb1c263b8c6fb8555062651a43f940dd884a3bb420480dc8793059494b40dd871a0ebc1d983ab1dd6384c7718df70aaa0c4c01b87f301ba1e140f586f91dae0f240d385e11db51fb614792e125e510c676c85b71e3d0106772838d0862168c2d28ed907763b1c7758ed700821fb2218cee5062210341c68371242e1e1c3f64085810a047421084310f06128e1268ee08863384c1de81231dbe3b4c2448853056a3b82213c0e11dce3eec2058430841b109c08e824f0f0600546bb400981c2015c1dd8d511dc600241c78eed10fa4a5a004c4131dce1084042811d00123b740748e030c3e3b642d28eee8013168c106924b1dae07a476c807123c202dc004420d89463a9405485a308263b9c20680e100b2016c106940b1db625bc77785a51e3e3b62106c421010a103402c811d019a083476c85a51dde2984770420d823a23fc12c8edb1dde01ec106936aa81701ec10691f6a547037c25192a31d4b492c76b4d11824a3baa0bacd191dc500ce1c78032823b05d408e437586ea3b82237c1231da505d66f280b5024a01c41dd8eea823b3b4c0b98ee0821f104477440ed884e0502020c0410622038420680590f0e1e2490b846f1d4a0dc4769846b08da168c7768f1f02ea3b6c03d8199048a004437680ed1a220472004c01903c1001e0038009021d4fc60368e129a23058c6888ed29d1b03dca054de58246384a40bc3b30b7637641c2480b802a02140588ee700da3ba41d984131dc91e0e02d80e901991d661928de488273a3420944a382be058c0b08ed31daa122407a81168827038402c840b00fa104c76e80a909461e1c90d816502c605847768ed31daa03d4a36929f1dd5) (q (ReplayFast.packedGroup 6 0x4ccc918854d26664dbc488923111ee20e428f88ef0d66159425384dd227623cc3fb878d0a3e1acc03a84611b4223c40a08902a6670744999852d11f54cce06280c10a92076a41cc839266623dc9c1923191de1754488807500c2016c26b9230a6674ccc9b7c5d511dd4cce99982d0a4630ef42e885cb066a240c483923108c223c2999d33305962442999d36f0fee1e3441c88ef266623cc4bd9383830607424bdc51b12f54dbe165913b12214dae17182e513c54d6e02682bca6870b8c17289d0a67f148c234533b8172028a999c5150206115a77fc617288535c66b885e49cdf39bc0a681451dfd4cb60dc872d8e5a3d52893cce90a5a33d220bc411083a105c89352d7a5ae128a990c9fb026a2f32786c07700fa3c3298dc1351bd94c5682b8566a5af06942e592d6a5e7195432b8cb8a5d71374970c51b08d146e689a84668eff144c19e877ea1630b8440b5005a65a42c2465c64b23711e0e46587831df60fc48024a238c0e45b24d1ca21145e288c81389a2a15f01ec03e90aea23b1034208840b22394b5e02292d6a5bb10a42a652d7a852078293ac50f25ad08060ce82430401205e329927480130ecc40b85bb005a002405b81e0826700cc09980d0a5b330a4636833b1919346e28b8513142105ce0b98d1b1a914b563868154a563474417852a988d64c4c25a8c56a54b4c4c62384cb19a14a8e0b88421228200ac6f84d65880635941fe5297a52e32442fd8b60a52f17e42fb8b32a5134dbc5b085f519fd4a062b988a28f0b1e142e052798cc614b435442db83f20b6a687cd0f27b1495e32a81aaa49f1d143d082d90c72450a912ca170a16312290ec32101f9486e00a943aa42308f406f8786a3df14b489751d98a5a20228ebc287023e3e22818c7a90f4e1d3440f90309c4f04b40958e26846301fc118424d85ea093490e51d5822203fa8e4c515026a10fc6a5cd4b2399202609a850b101141760cc819720b9255e2218956a37303fc2bf51a9900e48b491a86331de540c68188ef2a33744f472f4d238c9a348a8ccc4c7233546262f88cb0a2932fc43058bf29fcb3e4c08f8fe489f313e4608818114ad44fe4fd818f142d03ee07d813e88f7110429a847aa22714848d84eb78bee3ada883c5072351177633185dc9eab17d47aa47038a121c0a87cc4dd23ad3b5628d8ed49c4b1adc7124033881a00ca847c521270d29c68f98a7089c314842704d2b8bfe34aa810c27d284506f630081bc9e0701dc781501d8be24f1a7fec05b23913fee30094209347195c4d14fdba3a64e927afc4291ebd3f362fb92889f7f1abc9d64fbb8cca46627a6c4cd26291c4620d87109de70b8416c4c2f985e3ff2777c54f26b53bb62f891ee9d73141c7a6428f851e4bca758c5ff227d3ab6190832b08cd1b1e61e852f1891037611580dc87f3012c19183f906c511ce32086c685470a8c2398399072a0e4475842a385463ab41cf839b1d713ab688983a11d5901a603490e69a0b1acc95242578d6234120f2c25703c913e60c1818f14150f9e40688b70f4e0f9c27c4937a50224da775c4f91dd30efca384d6b8a5e35aa773c60107c13b9639d82a69dc714bc9164edd821a3b72770c1a728793b7e0e981f49dbb0a1c4134edb8c6e0a9a76cc287210535a632b8d689daf19949468fbf0d513b5626f84629da71adc9da4215842a19fa764c50b026a46e227dc43f0eb613ea75bc51325613abe1be86750886126a752c65321f1389628f85689c331d5c17f4e138ae616a2707c1b91c31380e3008d329bef1acc28e856a86eb1ad41ba41bb83d2065c10c803b03751cae2f885f9161d17762bb85dc84470bac04485170e56088a6f2c6550cae30d26ecc581041135de2fd945a9a87174404a4c2f899e12ec2638c2e99334d0c99f8c33097232623c3c07b249d083e3c3820f1de534c62bc92d89a470b0c1628257006d34466888b0083cf095c0f34d1785963472688c18113a1341616782950c861a2a665c573084d328e144933a95f30a1c961498d8f9e16a2219c40d0865258e96d8553225d24de2668684924b182c9cb48ffa34239ca444c2890ca1205640a815c90a7143c97548158a3e42b2405c5f1277520268e988190e8a1e849c182d88fe70b8c17089ce883f108420f43698cae0da23d6ceb107ca3aba3c1c8cb1ff51d263a48783156d1e1e043820f1f9a08647ed47859a5a0e0a3c1ceb70e920cdc5544749a11e3ada37cc3f107d2441a1f3c3df07ce20221e3c415078d1aee35d94570b51179e2f3874905ad1b366ae81c703611b2669683868cdf1a7c9ea941c8aab500c9ef86508a8f17ec2fb8b4e895b12fc7a144a98052005c0e644a3808a478224bc2e51e850cc619883d888df14849ac44618bfe1acc8a444318bee17c4640442ba3aa339a156c66d095a0ab2213c33d1b95107e1918df08827145450a43c19c860f0426384cd1931102626394528783390c6688e43098232821bdccc50a5e337a1bbd26f0aee4b521bac27d060d021602f808486e30cd496e431388861182187c28d1b5909ce17585fb24ad08ee1a6901c836318142d041ad835a19d433786410362148c3208463076a385a0d8c523035d06b60d6827303620c4c11d830e862719d433784a9095a171c656430f8362170c66e4273836219d42e18cca8363196449b81ad05e606b433a81b104e6) (ReplayFast.packedGroup 6 0x1d62020c00d008121ee0068d8890ef0034a094875801a357242bc00d10ad21c60068ca290cf00349f44861801a500a42ec00d27a9216600693ea908b00349fd4841801a21c241ec00d14c120d600691a0905f00348b040cd801a0332017c00d005d20a6006913490471f342d4427584ea2ab23f4d46113f60bac58047c98a0e144c61147ad867a283a3cec2e105ca27ea3bac5f70be230aa396c5150a26283a362c1b71d9518fe28a850d142d18ee15a94068b0f197c21e8f430cfe1fdc3c68af90b0e3a7a2b2c607132113ee75b8d62867f131c19f415b813a15b40ad83bf2609138e2fc85f11641104e283841288ef04d48838d7523990e2e1c58eca88e7181c04e823688af198440b438b8e5a1f221b3c57507861fa431d87db0f4e34e4169914483570cf428982e103550cfe75b8d8c855b0b8c1708b00841f0cf45e441d1a5524a9203ace8d022d01463d68e20801b014400682cf11a5017e3458643052d0176188833e80b7146c275400d80be003444a887b00b6220423b807480b7017402d8dff09ba220c25d81a080eb0034414805f112a21ec028844f098e040c2b292a109ae21d47b6845680bf003444a81d1041e017c43a8075236d083e006889503a2133402892a110ea46dc3fa8797041d0a0e30183d0841f220c7dd888680bf0144164805e80eb221c3fa913d251621d2030c5f72781017e31f805e80271adc186400d802624cc009800d00c2232403a891b098e44dc3fb878d041e074448d800d08ee42848838920841f004c03a891b098e153c277856480eb003400980611192194c0288075050607448db87f7055a228410786b51abe2b5c29189171aee4282156c2830c02014400981d100ea1ad41f0818321410a0e02880750d6e146c3508d95041f003400980611192228400685fd12524e24498406180260184006891f09760034897853512410186009820f00c2017422186790942369c25391ca841f246c10784c700a244bc29482c91189083e275805100ba016c16490128407241c14d41db8536193c70b410b8536193c23140c5a0aa3b3c0f5909481871ad46d0401f83d23a3a009c01303a2007c06180c50216017402d811f1ca9042e2ac81da818b04a4061c01f00ba004c0e8805b0186076c2ac879c818738fc2ac8e3a81830b948e4405f80a201d402f805d059211cc45e40b382163e22010c50d0a5a13ea00fc013201d00762ff8d5e8027004c02880c301824a8417c8f5280271744010801d0166147428d88ef09ae158425380130a3e03141ea838b01821dd42818051003e07341b38f97191e080c737820f115a229414181da841f0bac0dc92db1349080e433882f10b220d49c488608167014435b80750026007c2308da1039a02cc9e5812f825e0a6a059c07500a21adc35084611b421884009801f039a030c10180b30146138c26b84dd055a11dc107882f020622a2107c05d00b61df4090820e855b004c00f81cd0186080c05980a30d8a22fc44d88ad1152229428982ac89c7014435b80750026007c2718f968f07197440b46f58cb6145c40b456580ba016c0d044e39b42073223bc0750166004c4098f7f08c2028a141c06100ba239423b8782825f193c84f405191a604bc34484e300a2172c499405180a2159409784e3094e1a14400875726320a0c2e588a08507138c2e5828289c7234c09786890aca01d427185d70dea06040c781d109ba3dfc230884510ce217442c923b10811bd6469812f0d12138c009801f039a4f9a362c05d00b6083c091877c89c7159403a85d10bfa06049e28d7d21410a0e2b2807503024f147bf90a0833f1d5c98c412f825e067c2e88d9f12f614749e5419f801a3e3c0cf800d0aca01d47bf81811079067e0288565018602cc02e805b050622841328fe280a321ec446812f09ae220c446887b025e13744408051023e223425388fb09c621ec09784d7033e1fdc3c6807520fa144c230887e833f19fc7ae865d12cd04be43b856480a3017c02e805b00a239140948f5080a323ec44784e310f62234253806100ba016c32e867f0ffe1bd44858e51025e169472d83b51caa393c206803f0622223443d8565031e074426e84d702fe062c27184a70cfe1fd4329805d00b6014441188831102187c080843d04fe067c11f86c4921704a4446890b0b4a478c271490b80c201747ad44e3912a21ec44684e31e9d241e32784669207028c0aa488d911a223c47dc5cb10f5223644688950baa21ea446c8fb10f6174444648fb91f6018402d83bd10f523ee2b988d325061fdc3e0867d066a163c0db93e491e7193c14d48f1813a181c11c48ef8ba24f2a462c06100be01742398da690ef063c0e846cf90a2385a22bc8831052220428a84568acb23bc2b285cb120d159636788771222159468e944711891b3e47785d1120624440db88f30d9e23c247bc6b30c4923ce4858013003e23bc2e881cd0c0206dc48185731d0a244432e856500ea0314060805d00b611840e886250d3a23ec479880f11ee152c2978f9c91f712fc33f87f70f82163c19a83fd11f60efc8af490b8026007c47785d1039a18040db89031222197403a86230d4248c447884610a42074447984bf26f6242a918c8ef0ba2240c48886cf8cba1b3a742c5a31d0943ae28d90ea922323bc2ea89109073142c8d641ef83de39f22b2c0c50182))) (q (ReplayFast.packedGroup 6 0x60c48c42018a360802396c4d112ad1c8e35a8dc70a5250b422dc51b05e6284c100c4d10ad1061e0d68109030e388c100845b186630c42c3c2e523b1116e25f8c4905ca04d439642019c4638fc25384c718620b9432988091d9e14a42fb8d05183d061e0d680b302121a143fb845b0402061c2c344138c7e14446194187850e1a143fa87370cc20a9c3fb874505ca50fc0ce91cd026a1d041238dc7083a3e240b582ab0826312424b81df0be2061c3c345878e8a0b946bb91cc84031a143fb874505ca50fc8e68135050e1fd439b8661054e371c3a0841d1f1205ac2a78d7705ca198432984131862125c0ef85870be2080429e87b30e4523fe17592c888b71a143fb8a190e821824880934313a2104c96441ad8212194c4d589e7170623fc8d681398be22e12059c109027206b4059845b123613345e7491b8302246a48cc13518911f262ab8e6088b71e74342912f0fee1d148e6942d026a2f340c48c48816706b4059851b0d66129c9a0856881671e7434287f70e8a47346bb93210a36060405941ad93ce06045b44139821204e422d931d0f3a06b43e484a7097a246460f85f71a363a9248cc4a7097a145475285f70e5a04d461147c99aee1cb68e68553a22a1d1a0d6c4a71422286425e8a0f0e5a06b225ec6b306e1116e09c84a702121e745c189e716f6505c28a8b7f101214a46828b79035b17dc7524139821206b409c43718a3a15ba0d6c79d0d0a1fdc3a291cd2642060448e8a1082732e0c4f38b6916f6196c89785150a52125c0c485f702722e020c6c0131ae636f40bb911e8213042425e818d035a129c1b884cd0a46364c50b4371899a2e020d6c45b035a154c34287f5227a4a2c3fb865b0ca60dc462645538d0a196c3fb865318aa0dc62ba8af90876148c1b8846688b72e0c5c086850fea44f43fb8b7f12ce38a40ef860922022bc20c6c4bd263a042425e818d0f9106b634287f5227a24620c6c741050e3e240838dc70a521a143fa913d0fee1e342778919031a140c29286c7035a4a2c618939f023e116a0c6c4ef1b8e1d0420e86850fea1cdc3308287054e091c7c4816b055644f43fb86b505f630d494585531246077c0c68b1904e2180413e8dd10d4130d66198c49023e1a0a0d6c6610ca631542ba860b15f2314c21d81ad093d285e1798c3e923331449458c4a916b17c445a47c99b4e12f608481ab8d6a147c0d584a70add06ae8978529223d04e66fb8b78821306ac25e810902722f3c266891882731f2409c46c78d8e14b429a8c3e8f93129c2918d9303a104e61438523226e1fdc3a2875b1de504260d584bd0f9204241798e01179504262918143142e02cc253888f213d02ce359854f050e194c89b8dc70e823e243fb87f90a5202cc20e82f302121d142b48df71de6134461080610271285e1798e0118811f263598a170c924d9a25ec1ab0f9212f461a8c331cc214b46184c3582864c7448ec2870cc244dc6e387411f121fdc20e8165023e063c17981090e8a1a0c09c8ef2897b12f45e789199b8e14b45e647c985e206ac61a8d210a3e153c143866102861f245e48bd5098e0bcc2f891371b8e1d047c480b31e861fdc20e81090a0e1d1409c91cc8f93153c14387c9123a246461c85751afe129c6c48125132d362635980d69aff0bcc14386610ca644dc6e3874101661fdc20e860f031613d437847c98f9240749df47c98cc2371c2948df70eea1f247a14d218a3e1acc14386610ca61a446c482e1055a36540488bd5179a0efc2ba843f1a422be42948d7f1b1930d661a8bd11256249c2a78c5b1aeb198426382f31b8e1d048eb8165083a183c0c586830de124ce04e852502b106ae5c18b690356063c5c041ab835624cc7008d74835706ac6d3d417170247bc5bf41ab96d22e142f88b7b05c2196c3298da7035648b47a18b790a524aaa413c10d104d233e29688ce9e5f043429a89968e7f313c5eb8523170e223c23184a70e7e311c7008f2b831e315a39fcfbb0e7e3b62767c1350a1644a274fc88f08c524ce29184a71b2624ca746c2870cce317461d8de5087e141c8aa8e858aea318a72ac5131d4938fe2638c349c47131c5084e21898e2dea0adc52502b535de9098c4a8827104c6bb8a109b4f2dec2838b7e9b130b845e44d778a2a142c6184d75970e2dfc5be8535225d358e0d982069abb19548124d399a5a1fea651c2810c492b5e0dc929894c301344144a17855a3b9c3ce49a583f64b324b3cb810a0a2dfa499cb8709762df2498c7bf0faa4b32494c443110124864148462923f287c48dc4cd142d245e62e84cd18a1244628585171845242e2848a0e920f03fc8fe802e91ff279c2858b7e91f723ec28b8511184923ee50b850f141d23be2338203088e11140e281bf005d16de2db85ad209908b60ae804b0459234e4698825904a0f941ef8f2a904b43741f88f2e80a3014441283df07e2388a469cf3121da0fa486f48c988ce232499f48cb837e20a2464c44309d922ee291810b267e427c02688ba918b317425d8c40917f12ec61048ad989e12ec61e48a982da055a452c29326b522862df8156913701d416347858c96193c3c2489582de055a447c64f26cd223607380a4801b00348dc4887801a232a441c00d20091b3600686cc8aff00342bf4881801a40d2337c00d0cdd1556006855490ff003447f4759801a) (q (ReplayFast.packedGroup 6 0x14243d245eb9fe61b322b6c857053911ce23985eb0ad94eee503818f14a54ed60c789f0a75b4acc08c539f85c64e7a9d2c2e513994e7e17289e0a73327941758aeea72f0b944f2539585ca281242ed0c710b94e4617082e3161d27f69c889fd05d62c0a9c8c2e705d2274a9c6d38d161e0bac505538d85ce0ba44f0538785c20b9450553838c821e129beca2d09f628ea9b7c60112fd4c161a1916ca5ef19d4326930510c14ba697b92e8a6d319d41be844309a64ee29a1d2a71bf9445688a8b02849f093c3675333a18e4c860ed91b705354c161bf85c0a60706dc9be53018122461c20f84a4a5f314142888a4a972b2e5428a850713dd2e565ca850b13d54afe327908f259d4aae95f92aa89e7194c33f87f70e8a4b0c16c82d709e607ec57b52cfa3fa2182966c4a70ade0f02962d35519594aae9818cb0a5534aa4527850914594aa628585171901295e9808a570a2e3222953c3551ed320a47b4415b866a056a952c2e305ca277293fc2e105ca281a93ac51b26f149c62669398a49f148c9bc496792ce2b0c2878ab0a46312ec632504d869a23ba7f1c1db1c2e072c8264dc984563722764c4410a6a3b22757c4d31d5d3e3e7f185171f1d4236266908c92af409c4ab851718cf142c63351cba39648c44de523b8a0a289a918c5091381472e28b850b156531268e593911891268e4d18a3b0a2628b24d1c5150a2e31ba4abc691204e255c4d15213938a145c55b51ff85ca3b3a5d2c4bb174947be2698d98a3c73dfc1688dd696f747fc5bd51d9a48a33ca653c601194e40827b3c49f07521292780cf011ecd475e9628c6b0a12329278fcf1f173130c61708c30a2f32e6465b8b391f322fba846c4c7172d0dee1bd852d22f1321635984dd27692c6621f908c8e471c8c58c8c84a3974e4451c49df85c60b944ef4bb7976e12fc5cd51c9937a17cc4e451c58d9e46e614b91b786aa0d1443051a18c9e4f4a8b0c861052d21fe05b80b501720be443f514585c20b8c57750dda1ba144428b8b8ca26b279428a8b6aa26349d455a8511137944a68948b049c3344dc70c8800977b2ef457d85f115f92ef62fa85f9177944a616a8bf2a22b0b545f250ef8e56471460b50ed898e28d286fd2a725f143764f4850f13e1295e9808a56a1434da459c85f5196d376e6ed8b890a2e27aa6edc5150a2627a26e8cddb0a2a374284ac9c70a2e2ae27b6c0891ed941566538232a09b070c41450358a46426c0858463088e20ba58ecb1d162617cc5904b1d8bea17ec61544e389c62c742fa8c5aa04b1504100501d94e20c2a807c5170a162e2a586cb0d05aa305a802cb73031e2ed27f1ca4b0a1228a27c7c50b18f93db608180009ebb2b844e481ad15b13d3e17282e313693cc617890d49e1f07ec7874f1f8a0e2eb2777c465001a3a3628d84ec9a37166468d4e859dde4b3c2838b4c9b273c7c6c94e3f80920572711c44b1aed246e1a5891a91031a6c4404ded8c0a34ca611cc23190e144c6574ddb9562145c4df4dd18a2626f26d3c60527c5364e0f0824b0465246e2bc835d123510a628d84290ad53636285851718fd36260bb93449aff01ac6ed4d778cf244c2690c181285d346e22e8650902305bc4084ca7a49a08d264dc82f0af621c2628c4bb098e326a624c513145530f619b85fb1e8930d62f983c324e130c61718b0c984b14142868ca6984714342878c6c8fe70b943f94c21805a006c0e64c1f888612925bdd2df19b92c662898cac915b22b41624a178a0e144c55949678a1a144c55a49578a1228ca465c11d1195248e328869908c5247e4b88a70923b04d4877491b905221da48cc2e925f9245e9468c0c889b12a422648ad85120ad414b4775915a1dd462d4911831e3142485d2fd278228ca456c7750be6309a440c69f0add1ede32d85050a5a1eda404c53523a5088e2fd82228eb7142c98d473f8a2a141c52547238a1e1434635463fa3763f1c17f459193ce145c5bc458785d23dd222dc4491101104e31f841314210f864e8851716250d9e488890b1429061e53588ff137504260598b870212287c0c38c57189e06b6172928b0a5a04d49278818830f31740c38a1f189e142c09a8dff1bda311a0c3ca1f1876313c17282870caa199c09a843f239a1d1c74287e0821304240598c5d170e061c62b86b5189e06b461d8c630aea17c414386550cce1414945852d1f8220647a38b230f8218041f0927f0b2106b61438c4f0caa199c296843f1d0a3d1a0c3c1090166317428f8b87030e30ec700881302ae311c6e9894702623b6408687390dae1d147bf84e51645061e28f8c630aea0a1c32a8667030e06b43a387e1087e313a0d6c75b2399061e631865505c62c8c13e8f7f1ea647cc627809d087e0d9c61640d781ae48b2084c0b318ba061c5eb82e10caa2e1c0848a1f1d9e313a0c3c5f118c504260598bd7170e318c39f8c5d0be20b847468c4e8167042405981ad030e1c8c22d8809122e161c2668c488b0f0b9435a8653026a161c76785f7184a4954889480988b6042405981ad030e1c8c25386b51232202435a9341040222b2404c2e50ca6202429a8ecf0a5217dc1008d0518412466625850b05ca35dc6258ded101231043d9c5290401116e08480b3035a061c391891f0d6a4d0422d47238d6a1a143fb87450e46371c17291cd0a5204d41798c3d0402) (ReplayFast.packedGroup 6 0x27da127c217041a2dd433e82d1049e063c5dc420d8cc219fc4008757042e08342ee938d0666060417f89c904ca2782199c20d042e198433f87f70f1a282c199888f042e1774587820d1416198433f87f70e8a19f416889b5140a18fa4dac217041a13e2447c2170bba2c3c1068a0b15364e34330867f0fee1e343e08c1721de15140dc93f10b1a0cd46088635111e1cb45f985151ee1223e10b863f85e62ffa2eec20d0cc219fc40087570fea44f410b867d0c7e0b849fc85dd111e06049f2937c911f085c27c45dd8cfa0b4410b820d0bb918fe10686610cfe1fdc3c682170cfa0b4450583330bbb180444784f886672fcc8838c08841b085c33e82d1041a0ccc31f89b50bba198433f88010eae4c644db49b58cfa17744da48a195764f0456c463f8cfa0b4410b86610cfe1fdc4008757041a0ccc45082e10fea44f42ff82f10c7e375c6be8e1904ca26de0c78b588c7f17fc4da86b30c7d228627989b711422b9c98c8b5e9143228475b9319166126de564931916790cce33e93f9066526d60c78ae091432b2475b8aba905b063c644424f965a3dfa106c661042e19f4168820d272219f46a1824e8bbb17f46be809527d6377a127cc1721de093a279c53b2851083610b867d041a350c60b420d842e19f4168820d042e198433e82d1049e17dc6e28be4849f19fc3fb87c1049e2fcc752850718110836330867f0fee1f043478691049e2fcc75b8d55041a2f92127c24f0539085e4da868510021d5c10b85dd09e619f4168882d11424c6410b85dd09e626dc4da48a18bfa1a143fb93b514ce17d4450888f13b920b65de882d136e42cc50449b783022732416d3b5105926d610b85dd09e627949cc8a7b15de17d49f88b710cfa0b448598b7325b617f4447913489e7177410b867d05a226d44db867d09e6350c5de44f38cfa350ca1484f305ce42cc78f92da89e72bec2ba9241036e451414a92db050a196c27949b78cfa299c17385f525b6350ca148a7f0a0e2a024dac5dd042e29ec577867d2166350c5b945dd8cfa4fe42ee482da5b626dc2858a808bbb085c41685dd05c226d45ca92db0be228260c089f2936b18042ee882d042e19f4168888f1369277653f8587136d26d60c092f291432a0c9f889b6905b19f46a1882c9063471c04a482d842e19f4168860128461a143fb87c1053a06dc76590048bbb085c33e85dd27f22dca2eec5750be219f4a0192408adb128c9f3453b8d9e431c1a5856c86f3251c0ae42178cfa0b441bc89dd042e14ec0c086610cfe1fdc3a2867d27f217744008757263219f49fc854f0bfa20c4416888f1aea27522eecf99136914ee10b818113ba085c33e837927f2198433f88010eae518c0c78cb0842f198433f87f70f1a19f41bc89dd27f21ff43e885dd042e22842fa87f30cc219fc3fb87450a7644a2450cb05220e2c2210bc67d05a20de44ee88a127f2085c2fe888e940b134439683130dfe44540448f328bbb26e425685c3141112b60e985dc842f198433f87fd0e321fdc33e82d114d22a5427785c3042e060c5f681031f35085e3308a05139e27ec4ff8a090bea019c0e98edf095a085c0f94a95952a198433f87f714d21ff438c8b0b0bea0bac9f88bcf00ce36c45ef92da9b6303c40db85c303e6074c6074b0b83062c2a54ac67d0b8645ca534c65313722a5491d8a6899634c644ed4b0d869621824eec3790cfa0254450c5d106f1115e86294150c490de6330940b0cfe1fdc3a2837908ae2c340c08f0f13b9115e1bc867d28160b4445086b324fe32c4281851d08ae17cc7e74cb18c021a84596c2f11bad2286a058379240d223e28d897f19624fec6ef43798cc219f4a05867f0fee1d141689413066650a49e383790c924ea46ef4379986235f423085ef08ae3c3c8bc851316590cce33e82d106664fa4a108f7e8667223c33e82d127ce071474083330a4a2282199c67d111e4f9c74081c505a20a5c3278643051a4c3c7e5864d0c86193c33e9161066646849e2837f0bad0cce33e84ef06f20ed419948a1852e1934321864f206e2284798916109de0ed41d783331b6212927c4c18f19b93a0633e82d109d23cc2447c67d05a2148c9b386cf111e118c95882851aa23a4c7408f88a8271984a05867f0fee1d14a098b0ca8530a749ad86cea82719f416886012826508e6be93e9284319249d4c3cb24964ea2a09d40b0cfa0b44a098a970cfa3cc4a2384ef282f172c60a5413952e0a748e284a317a24ac40338e92a817198433e867f0fee1f047659403836e4f9a9fdcd5107954fc628892daa7d70eec1e553e99bbe3dfa658c97f0c8e119a637cc6f0a1e32c29f2c6b30bfe18fa9bed37d14b94f8e5ec83c317d54f562f98b02a7a7190c8d053cb85c62c0a9e3cf0f031e2d5a9e2c64323420de443053bb836e0cd42394dd39ba6055a481c11b1ba602d448153b585d20b9c4e6523b8bea516a512d23b14494bce9da89e48bd70bc435141b190c617ac0d8864d0239481e9dd8181240e3032967c64f259d328e2ff8ca2816719f4059447b8cca11ea3d2c1a50f49217642e8fe3a18e3f8a8e2d0c7238940d686390348217148c085508f8d320572786c0791e193bae32992f291cf111484740438d32010c0ae48578a0a3baa35dc66b0d750dde305837684e7145c13944ad8a1a12b2005c16500151e9600c88e68d9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x444c37f84cf1c32019c25c8c79148e33540448e0e88bb3c0419a8555057a0b2435a882b059e3cd422f845d1aea0a6c3248643257e3b046ca86ff0c4217bc6b188a11b3636c43be8b5515fe2d2c3cd8b669b6336c457648a18cb619fc3fb87f90f8222847c18aef1d4a3ccc70492a49f0715147c792a51d4922863298f4f1d4a22847048f8e9f0347b41854f35857a0b248454f13803200b46584f01857a0b3c2aa88f31e0213b42324f018aaa146c1014eef953e29ac55789bb0a2e39be1758ea4967b39bc0f58f0091432cf44504ec1857a0b3c2aa84ed08be34ca736c06700a1392e751838f1d4d37a64148eee857b31bc15e4c7598ea39b2428c61b28dd0af615e86b7061a155415e8851052a146c32486211a652a566f48e7090a31ed42aa82bd0a361adc54a88509aab146c2b74a95a6b60a5c3248da090a30af42aa851b10a11b6e7fc8e4b0db5257e2ff8a94857b0af414e46db92be394215ec2bd1aaa167c36d4d558aaa1ad415e84ed03a21cbc88987b51842355402683629aab0af436dc55509da3b0215ec5c90f6a173c61083870f6a173c2aa935b1aaa150c36382bd0b9e30843b0846f07b207340248f831e26187c36d4f139f563cd46154ed98b4a30a215ec019057935562e7935b00d107466aa81d09bbf133c6ef485190a2119a6aad3131aa93b064288464824f41cc0938fd29cf73b0473d839f21093b061d0839b1ce93a7635a84a300e23e5c05b80b5050242aa736d0e91d823a726f4d06d072e41c236dc2cf0d620c322aac55520c6251c0de940f1f2e31bc03882cf053602d414084eb185e1b6c10381471e26278c4e689d70cc219fc7c08ed88fd71fac6f4830a83df07bc80f8e6d03da40e20f7d06703de40ba827ce6d20a60e5c827508d95e22c8ca238b1ea0c7418c16784eb185e15547cb908b8536421e146867a9d8b3b140f5839d2095418e2aa829ca06f2dcc1c1455589461552807c59f05453a7e15181088aab3a7c16784eb185e155435a830b0c760682802d44921950fee35a810927fa0fec15185b52201155674f82cf10564a8413e830109d630bc2aa80170cf704640d04555985e13ac0d08119023603e401584a90192170c2cb867b0aa93a7e74f81fea00339f4843839d21253f3e12182471d0d3d767ae8a889f973f2c73d83951ced3f2e1cc83a121153e6e0e98c289ee3090c12390a69e674e7c96d4f31a4be0d9278fc2e51d913c3e20383d69d7747a48f583069d3f47449d64e998b6a0a8a740c87b0646070c1b24d719ae23b2a1fdc35f22d60fec8644e1d9c3a39e2725c39d07264002710c04d0539386625c8b4a9bbf12e4568482b859220aa6d8cad115161e6c56d4d9f8946426410146f78e421bdc1c7870a9b372af4599877d80ce1df26bac34b06ba167c6584b7599aa14d4674406980d22dd47258e9a842f0d1c10b4d55899612e46684cb1859220ac42c4c7598ea3a6c1ca8e9698eb0e6475d4c6f89460a72633c4a3213222b614d864f08c90bb61678f97051219cc1768e991159304655e83c315b50e2e0dc838a91671454081833b247e22ca5dcccd10306291a5d2c10d17752e860fd8b3e972b14542838a5096eb418c1c78e9496e7032c919480b8caa202a23bc2e508ed2dc609a9254967b0b944e4487590ea21144664b2d8a1e142428b8a4892171a444858c671441169e4ea8517164911b62bb860b256a11b42d34afd897631d2577caef0a2e14244ec4aef93a6142c5944ae19382141c4df49ff93fe142c5f54ac98f82482420093350bc91cfe39f8ca50a1628da54ac7e51a09289e2858509144d2a0e52a850b19bd29ee4e1850b15a521de6f1857f10ed29a680789e90a1227ba4f8c9f10a162eaa533c2e1272d294e63785130a1a32220adc15b1f852916041807f046d28ee7e183352839177628a85dc941715d470493bb1d95242e2f9890a941317cc5f0420f8672083a4abc68d12ad27de326828d051616841a4835b005d27b69629355273524fe84d820306ba216248cccdd0a16294a37ac9470d5608e22eec50714050ef6a1383bc8b2306fc42c458b8aea162c98486c086274bac95381bf025d085e9678296841b085c10684c70bba0c4c199cbf3030228ea189c5dd0626083426684cf042e0ccc27c927503022872199c21717aa49d46084313841a131c25d82170cfa2ffc64f831303022912189c4a70665093e17486f4842f085c10684cf098e17741278b6b1c420c4c2f885d117310c4e4f582e9172a3a92127c5dd041a133426784bb042e129c48c89ed13ee0c4c504851b127e279c2c88b7905d2093a504cd9b170127de26784bb0ba22df24f6cb6d16d22dc44dbc51b127d24662ee820d099a133c25d8217094e26dc4f689f70e5a0cd448c93c91705246639683350ca6203c32d86811c121fdc4f98919171d27de5da89f113ee0ba42819257066a36624f6c4bb13da28242858ba094130ba45d28a058be23a924dbcb6d16d249d45b845dd936e085c106908d094e17724fbcba326f22e024f2c67d0ba230ba4eec4a7206926de10684a70cfa0cca4daca410a1633024cfc2d1133d223e0c08a348c7f071c1a981b08bbb147c6cf4217842e0832199c5231d3d093e2f98ea4842f198434087f50e6e0a1c09282a8841b085c1068a8916ea1a144008757049e4c6457e424f842e08345ba824f0302) (ReplayFast.packedGroup 6 0x11ac221800d1b321a7434c84a71de20c2c3f58651231e121c2479419060e0d6c13f83270c121d040288c2c864f0c9c73a8e7f1cf2386c70e8e2d007e10541f48340889b0f0c1bb4327864e39640b2844c864f058c193440d82ce0b3c35a830b081a13bc98e872f08b6149c6ca445b89520692206c013059e175c33a8167052620ac164845b1c5e4e1418e840d0eb1116e009844302ce0b3c35a85d70526119c34f86990b661892226ce511c92394c72d87111c8d1116472895507263c247b7800088373c8422d802e860f1b6c18383a3823e236c71d427f825209fc09181ed1ea10d6e5358eef0bf62a7a193c27f06b6047c72c8e511c8a393c72d8e1508320c9a1adc0011c5a390471a8e3708360c9e6bc929d1c710c1e09481231eb20e4c7ad41e7a5b6272a0b3c1e702ce0c1c35b80130bfa0a6c32786490c8619341468da10b423de42b0800f06164814252430783ce059c35b82c9002617f4a0d85a10536190c18391a083cf059c0f3926b08c1079ea07816703ce0a6c32786490c86193414682cf0bae1adc164801306161fac90283270d3e2144242856a864f34cc7bc856124d9079e16480130536190c8d0828d03ce0d7ca07816710560b3c2eb85b50b764bdc02786b7061648149c7854105f202dc7fd80a483cf059c6ff801282cf059c0f386031056506c2d0834906b621620f3c6b50592004c14d8643059e059c41592bf09de46840f385ff060f003c31241e7859e059c415829b257e0b2427781e685db00ac1b241e78bfe175c0848e990c49059e167882b02ce13bc10b86b503cd085e337893e83cf0a6c18582c905161fac167816709de129c32686430c92004c08481e7066a117c35082ed0bae214410b8d9506d6012c3bb9191094e1db43b787c10f721ff418391391b36214c2969169080233a2183c76d0f820c1c6cd8cf527422d6a183c76f0ffa496a176c1e7059e059c27782c905360a2c3f5845f0c921a8419a864d0c8636547a785ef0212129c428836b1eba0bb420087c70f8a1dc43fe83a3060e10b43428abc860f29ec7528ae285db271457493f115b9079e167816709de0a6c32784670d3e0c2c14692050c86004c2eb86250b6a079a10bc29b051a48144158cb10c864bdc1bf81e7a15a307a0b3c2cf05360a340b3931d1ce6069690281a082cf004c14d828d0c9e118c34e830b0c86193c9028d89271d030e2fe85a08153133c2658ae28027004c0b391e100e2251c00b80e901524b54185405f84ae0d7c90d831d0216298423140138186017c0d285cf0186059c02f81a5059e38842e4821709ce0d7c1b280131ae64d7c016832312e20bb40f3421784ae0b3c863829d042e0a5c9c286491ab506960b384eb09da204c04a804b057a0d8c19081a4857b148c0ab90c70d6a444c1a382171b8a50140e68cb0834b148c0ab80951c5e06949c2870d1ea5069604a881300960d8c19392a10d6a0c743f5829b0c92190c428897e80bf017c0d242578a4614941af405f8d6a0b3c02f41a581861ad40b381a5012a095c085844508c5095e0b3809501861ad4617835f0e5e46c20d2c0c302ce148c292809506bd030e0b381a50186095c15e82cf0b921b3c6e6911f09cd0af63b5816709d613b486381db1d5a34ac47788131c7e4cec1c1425781861ad40d2816704ae0b3c2e486cf09ce004c6b982ed0e0a05dc8ba8db884af1ad40b384eb012a431c0ed8e1711de1904323864b1c7e1a8438388508187113435a82bd034a059c3678ed319321cbc3508621060e3654061825723a2308481b444d8d6a0af40d281670d9e3b4c64c872f0186017c15192a102110af612b86b5034a059c16482cf012a4cfc2eb8c2f0e5e1a846ca86210bfe308408482a30b760e0c8008b731d5240140f6874921f9095e35a81a502ce0bec0ed8f9704ae30bc04a872f0d42188430d85ff0212036e15185d70b4616ec0f790010e92412c759911b2186397412380db230506960b385230a3e139c0d281670b9e02520d2c1a502ce148c28f8c990d6a474414b86430d160af20d2c1a502ce148c34c82cf0526175c45082a30b5e16e42da86511a5a440422642bd9c2204220d2cf9702ce148c28f8c992115059e2aa82bd059e059c6338e8d1b3d059e35a82bd10560b3c2aa845d034a059c25381d10a36427c23484458c8e11140268425a2260d8a0d2c1c30b3e072c6f44167857a117414986b510560b3c16485550bae0694026842502ce06fc13e8d95105203cc2068347120e492431d8efe881b4bfc04891f323da49320b3c555057a0b24167882b08ba0694212804d0bae1ad425493850e0e419408c857f07ba17fc88981790dca1ba409f896504f61cbc36b824302ce13b42a7840d0e161dac68580b91ac91036390863d06d610342e081d90c3e356437744258a42117c717867a834b155415e845d059e1ad4164877d08ce11a432386a10d6a069430d84ed0c96191c32085d710a21e14212856a8efb0af42aa82cf0a3613b41648465088e19ea0d2c1a50fd511763be855510c60af4415845d06ba0d2c789802e88bb117415e88a1859e0b24084477d88ba0af416782c9283e042222ec5550d6a0af416782c91e0211740e88ddf0a361df413e90211b2a1bbc12892370dc91df635a81d10a36377c25388a11b421df2450c8a106464bfc1e28d049143343418080908efb)) (q (ReplayFast.packedGroup 6 0x2efa028c59f0bad004e95080510d6a004c07d80c900dd03ee0288013050209f40018279019a05cc00981fe80df36f418440518d6a004c186404f809e39ec0f68e9b07363a52027c04f00a20e7c1d090c080a33a3c1cd8e88809f4014748401380260b24167882b009e0144037814701f5057e0b0816304f647d436b4147812a12f443f8df7021212142a0853f0dee20d4a21883d249103ee0378051009e0b3c00980fb09de191c70b91fd059e025415e40fba37e4c74397406f80a2013c41582cf0592004c07d8e0101f6191c31e806f01220c0437791ed012a04241af8147223e121437b41478d321a542b4883d24a103ee323863d00de0244180863d0d2e191c04a8f790bae096c85685b5064d0146027805101bb149400e4051809e0b3c04a8051009e037412b822d1a3d0376028804f1056004c06e80c3223d037602882c9059e004c02780db09de4c7407d82790c4203747e2815481f7014416482cf0026013c06d84ef263a09e4180829b0212193c321895120023aa476287491f2101460278051059e0252028c04f00a2095c41582c90d6a36540ae887f1d8501460278051059e004c06d84ef286a1adc28f856b02ee4f347bf889d0e1a379c8da40db8886385a028c6b506160b3c35a85d70026013c8df8ed3263a0b2417d80510b6a1894880869f0212036c25480eb8e1a055a028c2cf05923a7a027c05106021a8c02740a9a30e4ee40158e5680df4c3c01583d880cb06e4591404f80a20c0c41582cf0592004c0278293244e01940e581c30b3e11a4037911305060ffc277931d077e36a415183a3034216fc0a38a1b13ce511c50f406f80a20b3c009882b009e0a4c03281c3039611a42ce8d1f0b2e167c0e382c9244e06dc12e80a9094e3bc40378dff09060c1c1ad80eb1436279c8228a1e81d703ac3428c2d18763db459140eb8fee1ff4393871903e203ac13f82eb01125042037c5971de2129c2cf81c7036e097427784430ca21964247830706b603ec0f8806f1436074c4f340eb963e074c578406f838e0d6c253850300de42342fd82eb01d63d0c22640fb8e36200433f8c570306287a054c051002620ac05485670187150429f88348153013c00980650b3e3664028859d0a4e347a032c0510592013c8f4829306060b3c00985d704fa188430f8d5f095202a4889846109de4c74032864b243212540d040a984fa12a430f85d70cea47a4913938501520fec2e08109094e4e1428184a9066204fc22283e91cda28a451689d3145e4e244f440a99b32019432581a52431019633a86510b5e4ee2027c05110560b3c1648013009e0a6c10b80a9050613bc03240a9859e004c16480510602013c41582170536193c321828d05160c0c3f5849109de030c2cd8d1f0a06158407d833509de153c253825d05f6170c13e861f0dfe382c97f855512aa1174054865b0cfe1ff43b7815f06d60e94243415f894a04540af84ca8aab15541ad8b1d00de03ac59e844d1436511c4f3455580ce3c9422e44cb9e06255422e80a90cb619fc3fe87190996286c76f89e68153298c53280a913f1132e32d867f1e361ff402c87190ede07d41d380e11ee244748f8445d9e9e11744e540c38c9a030a248c05105920a6c02780650025121e50a8a0f20b62742032c64323420a342e180650642346407e80c9022a4e3a226cc61170e313c20bc66b03a611320f3cc1115d902a60e98e1c80df0d6c5bc8c2d288e30a2032c6212839013e0288301060620ac16782c90026175c2d1867504fa09e4310861f1abe0a04281829b0c9e1934146828b1c1604244a885c125ee0e0441a815f009e118488984ef263a03ec8c38ea900ca012c0a390df03cd019685790011ee23b147ae905120ba06840328d13100a01bc20b840b2259013e28180a5191e013c1af902508be03ec243849100ce02a2248c14703cf019c7a781e6890f255475484cb099e296222dd10b073a43f21fdc5af1de1069629384910acd059e0268f3080a3059c16481a50396071c02886950616116c8f6809e87472a845578aa522be2a9a028c1a500a20b3c009882b02ce0a4c0e581c308d21ad4141859f11c216740e3830b1ef2096c856896f013e0ffc6d4923d1a2a12720d2c82b059e0b2400985d70d6a069437786470cea0c2c8f692510b6a096c41e8327a30a12920d2c2cf0d6a0c2c028846122264c7427785d702ce0b240d2802907f612a2075cc5f170a511c63140a7814e392c1c9839d2205029e87d8ea1072e43da028c0131056059c14980eb0396070c0e380a708b611a416480510d6e0c2c2ce8e3d1ef109fe7cd8b7881d7059c00980511bfe0d7c149882b059e0b242eb80eb037e07143008f790b5a16d420d86f7021103ae16782c90212059c93b805101d60b3c35b830b0952481425385d700260a4c6ff835f036e1c3413f856b090a1114193806707461b6a193c749138a26fc4e49363138109fe13f8481060d03ae16785d70026059c1498051105603ac0df81c522ca0c9a075c16700a21adc185882b24ee15bc2b380eb0d3e20f47bc44698af2106a1f4cf4f07d211768e492da88b71a5480e440d833a1d3a1f4caaf088a272a193d1010b5a106a13fc69f0d3216cc7bc4051859e103402884ef263a1cbc35a85271b4101460b3840d038e072c053859d0b3e165c0e18585052620ac16782c90026) (q (ReplayFast.packedGroup 6 0x2bd21d2d25b0fee3adc3e083a51846077c59743a5a1a20e921a0c3ef11a21c8c1a083ff16720b8c3f5434187de2344391865b06821fac60882e3288e2bea1a0d25b0ffe1eec3fa87370fee1e34009838d11a249a44f487110ac600fc1a08b9527b233c21f7c3ef0a3e4d0438243ef800619f403743418d1a11e43db915f07de0d02470c28b11c127a633f87f70f1a0ffc7e187110bf227a2632c50918c931264048c4c961f3c9c9ea8b0e963f032c8ee499d933a31ac73348758c961914691435d88860d2c6bb835d069621d245fc4cf117d2bce1da856e95df03a411c4247848e40fa534c6790ca2128415a809093bf135c76949d195022b6416a8a72814b02944b789d09217146c38248d19a663e5c33e93e6839f130c7e1406f80de34cc0e7462b8bee17e4579428b8bee17e453641cf841a196c315801324b61fd439b88d1163e0a2c1ed82870cea0df47308b25054e18242948107039e129432585c091a3234432d8c8f102e29a432d88170a06496c3fb87450f82473473084f1204e2bbc9c08545066a436465448d18cb64a947c78c8f102d18ae7a7833100261a342818dd12426436419a890b11a24252198c65b24b6205c3fb88e1259217dc536428b8c562c7a037c33105164a5c9b5806e8663085c53082f105a2174419848e194ea17ec55b452ba72640ea145cd33041a0a2c6938c8f0a5631246e894471bb514ae32d881711c22c7a1d2d44715e50a2e1458d2704190a2e14d8d33041a004c327828b268646dc32d820308ca140c25383a525b64a947a789df0cfe4a643fa81b90f2e14aa1d2c3a516f644ba699ca61041923867a7862ba88e277a037cae100de297c5288a47145e19549e7406fa74e01bc32a88070e6e18ac5d48ec9176518ae1438ecf11c20aa2037c06f177e33a45ba862b026a352a693c5cb002507ae82f903303d63a1a68fca47035a2ea268dc97b0025345613290968a77148c14d853b196312a4642c15702ba01242aa47838f064b6a381ccd519d233fc3818c9096b30c940a4465f96b217c45ab42158cbe08523c1c783081124c60fd893092a325447184c7d8dd6175c1dc840698e7272c55e808914f131ae4ce8e7703d23a2a633cc9119d20f0c67f421b85ce086c9b99318926324c47654c5f97ce30741e18c0a829306a40a44c29a18e23bc1aa83451687164401742d38f4248243de82d3265506be29181af142205745a180b5184b45040ab4b4381463b0c5a14c1185c62d725dbc0491b912e86868920c972b2e545da49c99586131c4e44011820200425cacb9709f62e325a1c04903b52846254886290bb28449b045e9990a004a169c2d30bd106be009885d0a4640d426981ae8a77217429d90351fc60a4c68d47eb8fd64b6a4c7d243131d2cf68b38ce68fd71fac40b4b35899a43b2592c661050e3f7a58fc2e327492c360f482a695c32b845288509145d2b8628b850b1905221e326888694d706e415e4a618ba2004a4a9c1e32172512a411c57512a6208a520d4071ea5275e26689d6943304748b049d7897629024a8c4cd09762d0a295c951030627644e6852b13ad2846282850f156527fe67a8a5f031230624f4cb2909f62cd24eacae10a16145456049d1911a18924e4cadd156a13ec56149558976333a48cd2f91231254624b89da835f070c0e5800d10520d4c0d7493f99660cf464547b982ba1ee40ab490b90c64da2472c2e105ca2832470c10d1991236e6508cbd06da30ea37dc6550df523562698443237211922cdc59b19fd231665c84c119e91976462865d189123163298f430cfe268c81387f70ff2242a450c09f01ce1dba44ec7f325b5214e0bb824c90a317e44e9482b8cfa133c46248058f96201a3bec18f0ef918be31782bc8f5b1eb428a850b16690ef61de83fc8fd719743308bb68f73012c2aa47ad93aa141c4ec4785984a337c2838cae8efb06044ed455f8ca6131c21f901088f3157c29884788eef17dc34947718bee17e459546db86ee1b6c0c78a588edf25bc47b471ba56a182c4a988188e23151c63e445b8bee17e458143938726116c58846ff8caa515222dc39308b51b6e1bb8a0c8cf717fc1a693568cdf0b843de86930ea61d349234659867a46ac21346438a264af231dc12d024a3932310c64306fa468230dcc1d05d22992265c2e3099517763638fa88b7328443d68a18873f129c69381d0850716e41cf82828b7343dc750839921f916761ae8b0c873f0e7c1c88ea2866313ac198459b83f62d822bfd22b0afe43ec1ca90f68aff0e441cd91028aab15540ae457998fe4a6463e4555814602d48a044cb85c22c42248ccbf0c1632f2228cba1197d0da63f883691e8a1f14228448f8c5e3f5a243c2e1279511a633386a71dca206a22ec45d072a0e8475f445d9d9a0e64890445b85d2278a1ffc3ff0bee17e4592444da8ba08ca1ffcb390bf631aa1fdcb951956142c51e43e98bba27fa1d2c5f90bee274c5798b2b035a2ca21d1c1fb11850e4e17582e714190dde0c1818118250d6e67c852f19b10cc661790d4864f442485285e122210c262888c7a8607116c75442bd8caa487a141cea90726441213fc43f11a909e62639230845b12ec2668c7283e3190c3279266834b19240b9c4a30535004e74e801282c3199c0e98376828f13446aa40fb8d321a5c04894431e1d01be52f8ce923fe) (ReplayFast.packedGroup 6 0x15f6302857d0382168247fcc3b0a2630b23d2cd491f6a15320f0c5fd1e161e940f043c185220f02366c5770d99158e8d18562916f10fc45b9157066a3ba242bc33510ad21fe12d85c090df14b4145813520611f9621780ed066a0efc3d147018e022b0c2838ad28e0314149bf43698caa0da22d4ca8f06762a3229dd32300e114464a683d889b72d6c0c189e284ef09dc35444b39a060d8c232444d8b0a4b6419e8b3a836706cc2264309965a0c2221cc65510dd10262888505096628fa184ca25144e0c220c9d18b03250f0622591d4874b4fd4763862486a3026c1a88a2284df0cec19c8bd8846319246be40c7818e032430c422f810608c20f2c01d041906be29280992245064e5f5850517d90076009867d0166050c35a801d0a3e17a49d8865b223e4b3433f87f70fea1f043c68797015201bc0db8ecb074902a6009854f071a0bec1ee85ff08c21f94375872108ea057c0c987010871007635a8013016619f413784a7003a431c291933309b6118c68381af0c8e08ba00ec26f002602cc00e806f036e46642fb92990b96102200ec4a70d6a004c33e85250bfe00748ae892f07820f6c0548609012218942e581e524ca35fa137c6b5002602cc2c285a9238a4ccc0db865b0cfe1fdc3fa87c1227a3b2c26d826f0bde17dc6478c89190209f4317426f836e0a4c29190c70b264c0c13783350c8e23bc29d44db8d6a17fc1a684da8b5319f42c280b30b5201bc0db86b50026196c92d937b0fea44f443f827d0c0223fc2fb84310c5e322247fc5850cfa02cc2d486b5002601bc0db865b26f621fc13e860124b61fd489e87f70f8236dc52a487fa4b61fdc3e0865b26f6294c2c28c8f1b6e3a942e588fe8b531ad400985250bfe00748ae892f0bb621fc9358a5b0e5e0f2c27487b7075e172c1da84a9184216a4a3893df078a479a1d2c9d1074a2e4463b8fbb190127465ce8c9f1f7632a24e6c09d0d6e423c8a549a38a4a431c826492d869a4cfa47fc2e316c51ede1da842e8b531ad42ff8b7306020afc31244799f66055a1e8c5f914d50a2e09a8eb8816702cc1064137869a04da13dc60915910926303827d0f6d04de35b914d1bf902ce23c925b0fea44f43fb87450caa161409b80b3049246b447f85f1177a197c9458b52816702cc09b80130bfe496c3fb87450cb619541e882e504f620e48d68f7513a20a2c2d3c97b0f590a2e9c0897b195109ee2f885f916e22d4a09bd25b0fea44f43fb8745026e09240ef89db13b24a2c4e64249a5f6156c16a828a826f02cc009838d0bfe496c3fb87c107ba19f42c2851d07a2018c079896507b618245378f790b9631f46b282490b4e431413d86e50e42461c7e79215026e1044a1245a793b227048688a4c851727c4288828a8af329ec28892e68ab7156c282850b13b5156e5a6851113b10a2e28289ee816708345d081b705161a3c94c86910b0a004c059865524b61fdc2e5892c851716145d081b70af20a2c4e983ee8517004c2e585850af202cc145925b0fea44f42d485ef04fa1ad42ad89a30d6a09f492d87f5227a17bc2d3862f18fd268e3178b8a8b5317bc55a827d0d6a18bc55945a78ffa1f442b992af0b51156e5c69447190d0a2e2c28ba1036e02cc2bc828b0b4e27f44d183ef21ba2f7c92d855b1002067c59549a38b0a02cc4d149d3974206dc8798a568b4f161469380b30af2169c4e98ba1036e3a9494c8b9493a702cc2bc85f90ee2060c4e945a7974206dc34792990b4d0a2e4de913114da0a2c73740b38af228b45e08ba1036e17dc94c925b0fee1fd43e0913d0b260ce40598c6d0b96060c4fa4c6d85c24e525e0cba1036e17dc59683ee945b15e45164a558b9633ac3178cf6945b004c2e585f7174206dc92d92990fea44f480589f594aa27d49458a4c8af315e410649a38bf2116c0c089d2925b46b451545a7965e0bac5154579802624b45d081b71782169c0df81c5205a3da42e5865b253215e22d3cba11782004c49681b713460fbc4bd85a693472e840db865b145a454c17585751661169e6ed89a31ba24e242d345798af228ac8b38c6c978311e4647492d841a2f0433080130bee2e840db9299125a1a042ba87f70f82164c19e92a907de4e7c0df902d038a3da42e58cba98d736dc8cd87be9783004c5d085cb036e196c2fb892d253215d45e04c37823e0aa2611c33527911eee29a87ba98230cf422c4a2d8cb628b44de938113a52e8680d806f04192e56643851114552cee19c8c368b4f169c289851513a528965968a248b2300642c84b3985124f4a57ac02b1c45289e2828a268363071c0d84a6f8d6a328a52dd16f008a49aa483c8e7120d16de33b85b693d30b848d449c98cca3b8a3bfc6570efd258e1708962879303841e4496784fa329a4aac2fb1a4122ee81a88ba916b19946b547eb8aee1eee22086cc8f6f440430488b4899b13344aa406f88f201ba391c6010c4918be93d8e2889f7172c52d447992ee44021f7c62f102d0e96289833d27de13ea037cf970026172c0374215821a08521a0c33d0b250cc61b5849c80df0cc433e801300064c84037433187de196c468834113921334198896724b61fdc0ef8a6d09f629ba198c8d112ce0cc41718a748683496c3fb87c107de234433e83411e0a2e84204434187de496c3fb8341074a1f0423c8b3b1846077a23cd0d1288e)))) (q (q (ReplayFast.packedGroup 6 0x2d49258447022e046c15d82b10dd602e407d86510b2e0a420fec0df043207f40c0826c8c430fc401e82afa50a0aba018c0f50c421b8407486e700e245bc0188197a21604ac7d240318ebe034c08d84470572075c188819700ae00c437583b3002200047d0875d1f4d00460958f3f00ee0fc400886dd1b091d7e87e812b1f3d1b8631090bd02563e2a310c3bb1aa21baca2f807123c242ec79190b51f1602d400b83f1023e36147f086dd022e3be490b846b006642da08dc0d30c2e0b4473980d30c2e0b4400986eb01d21b9c79d916f0536005c37084470ebe075c2df811b1a263c943108567221e50aa370c0d30c2e0b441dd801281a71bac79480d312aa354486990cd07e23f947c98d850dc21e2444a807123c2128c05a80e9002e37ac511489587620abc86746178c2e22544aad0d502563e4a44ac6171aa243344aa90d30dd622540748deb016a3ca47f28a23002e17548f04a23822e3be42358133219d255630b8f9302563d2486a48958946185c375924b076603d486a8f2921a643343ae90ce91133fbc08f8f9e90ff00047c581bb1eed075e840812b1ef906ee0cb81bb03d2075a30bc6890c2d21ce2518a5a90db3df408f8fd48c2f0b2c30b475f888e16fc0aa457f82664412188d04902563dda02ecf77023e3f42008c75f21fa15fc882805d062200423dcd42f12aa060c60746178baa185a326c12b025a38ca0f6d0bd210207b4754461780e2478405a8017022a111e223811f024a3e9a223cf5702563fda1f5c2e725a103b60f2867701d9012e026804b262d0d6629191bd267e111c3dc40ed81da079429185850cfa4a849f38cb10cfa079495093e7036e0a248e890c701da16140df8a6b023a20a419a91bd094e0fac328857106b10fae291864525fe172c048836310da225417a8ead10fd0d1e30e919e81db03b432586450c9a47f46e2834686b321cc34243478b0a0fac14d40ed86b247f42c281e51446185c1a385cb012203b48f081cd0796343415989708c2f0d6444481e4868f47f41a385cb23c20f2c15986a2868f461c2c285c124c2185c30f8df1109a0d1c61081da9447288c1474a278c2e1702511d40507c7148c0ab43598bfe148c323864f06b222440f2882903ba0f8c95d8a2287c74d3c1f14a238bfe0d64291889110520774221864f0c8e456c06e861d11524e0c58f94508df31be47348f3c915b36dc84485928fb733b45d981d315b511ce2f8865524ae48843f88335036e1f6c23946c989ae389231dc5091869177632b929a8b730d4c7f1455585c21fc2237c1351b0110ce0dc8a8a85df0bc4048427b8d6614742ff827b0c4908ee26e823a8083486c717831d00810abe1c784328237046408d8017016a45ba141ce270341086e2ea80c482e7099410d40c580260b442e48013018a04be32481730bd5031606280bb002602f41778023023200548f085dc818b004c1688a2d0d5a0314097935f05063b9c2918cb08507004c1688689018a004c168812f26be28b41af8293094628fc0098a2d05e20314168812f26be0d7c14984a321721a1c364854b1932288c87e8ea9210244140f690bd176e187c79f910b22220fc476c412f80260b4434480c50526128c00982d1145a04bc141846f1c5e0c74343875885070bb4513412f818a0a4c251801305a204bc9708a3f05e20aba097c0c50946004c0978c9905e23aa40948fa6825f03142518013145a118414182f10aaa16fc08d80b5249a04bc7928a30825f43f47d685b8818b031400982d10c764264097463b80260b443448013018a28b44568d03088e18ea456c8ad002638bc31dc1190aab0684178863a818b031400982d1145a29ec9af8a5b06be155464c84e700260b448438a3e8aab28b453d801305a24d7c1af8a5b018a1a247bf851f26be28fc1468555054529ee062801314f601c46ee9099016a02dc17782d10d1215fa53dca7b09ce004c14d828d144f04645134a7b80260b4434480c5145a004c230835f05070a0c537cdcd0acd0316062829b0b12004c146811905e217761688689082516263008a52882718ec9f0412f8d1222b2062ca2d00260b44062812f26be1a2402f412f818a28b400982d1025e0bb408c868900264264513412f818a004c178909905a21a2409782af8a861772062c01305a21a24516801305a2104c9af8a5b03b60a6c14682af023216242a58c990189152e28f9310818b004c0f78d491f6a152c36380c48b132a8453e8aa30e9204342578ffe8827004c51688ad1bca0bc43f4829b051a0abc08c8a6f1932104c5118ff72092420487e93b703d2481c2c4916294df0a6c146811914de4c540384a6f8026289a536c9bb03022a32535c52311dd296e3758fb900e1295e357914a85db005c17645a98b522a5a52ac6550cae2b12529c6eb15de01c22aac387003615540ab428385e20a0a51fc2a30d0e1b22516c0130b9e0b42513c1a117d228960c08a3094472a9c4fec18f1519118e89f818303022f3a148c29123390036414800d076e118a4fad06d083241d24f8d1190106226448a88c31a2a0e8e1d189b2858345bc96b8d4f0581276e5eb89d3185923a65658aeb14f223a45764243a7b6090a4e9ca1f04462c8a121caaf157a2b2c5688a79087a30f2111c265044506760ce82430f0d27467d28f9f000204cc7d0494d908a00bc44180f30781) (q (ReplayFast.packedGroup 6 0x175475882cd032e37c211bc27d23e5038e95680e3021e3a146c586910326089e92d87f710021d143ab893305fe097409882db109906662be85d3265105a64788ee11099038e7428d8b0a06356c324811d01c60bc435185d510e5038e324863d0596345c16083ca815712ac33440978122247c36983ca80771a6430281990076167c11484068077066494a826d01e6259432486450c7a191c1ee8605041607f41a783490dea50c437186e500ae025c11c837312e200ec9308b450e421d940b48246812f4a54372805701060f740558097044e024438e87210dde102c071823f24f61d944c2883d0e161d8418b83c702d234da0ccc645115e09b4302820b038e08dc6f083cd01561aac04889710dd21c74371847502be260430f81990de6370c36b85e1048a01543c3426d8b9e20c2112d1a72281087e41882138ba6004a078caeb064e03c453183b316ca06e416f40f1842608943a9872701e2324c575826d18360b8413285fb0112087c0fd8d00844b2bac1368c1b263206245b282af19f103c6078821387aa2d92078c327036e2bac1368c1b05c24c640dc875319fa1d140788cbd1eea084c1128daa87ab09b460d82af031233e2193c32707670abc67c826d031e306a193caeb04da306c5b2931904ca1d4c3938f551a010b7e6a18cfc855f1acc300832704da477c15783b30c02111c30f876f05bd0abe1ea8a63055e32f428a8464855f0ecc35986010852146c22382ae88cb174467e844f0caa09b460d83d514c60ba41d98609088e324c84485f7091e3572223cced07aa298c359914b01e611ba1eacd430a3e0ecc359860104da187c1a393f30d4631f4a0c43b38d661804193c2910c490b7e2eb80951b4e34240d842918d66082c1368c1b04ba2bac94687550e2e33b416f8f7f14c60a448a58c9285bf018ca0181f6855f4cdc3504291a51a1d4489e87530f421d1417081351b563bcc31686390c66068c97e8fc9228e1d3a136ca6104da0abc65e8d0119fa4a845e1828705221d1c40d86670d521a9c2f082df09ee33b2136c2af197a33f4680826d05221f6495785e4852315d432a92a117860a1c33382910fc10abe68092a117860a1c13686b504fa180467682af192650641e1832719f2004c0d6882714c6493c66c435b8cce233a193c96901221c748f985e90dbd0abe1578cf912f6175a157d2a1178609b467681ad14c6027433d801284db0abc67c826d14c64a845e181ad19d90abe009832719b20abc67e89b7197a4a845e1866704da298c5b2828719da11dc09a84e5024a3dca157c26d055e2d92193cb6504da298c9508bc3050e420c39c8745044a1392136d2a117860c9c1368c930026147c40981571b7e16fc14184a709ae3364680879b19d90c9e67c8b6525422f0c0098d01107e0b5465e874d249e20841ad8276862326b494543058a0a20343d3929285770b243da4225826a33b20d3c2c91f2e069c11293fd06090abe53182bb055e324a15dcaeb0372004c4bd8cbd0a2e040c67683dd211232f42fc81b50f221f1445642af8b0a298c28e85ff08c231f4676813528610a4621f8cec84db050c054911e83fb168434b865083d30e342d082a30af626120ebc6530ba2496c58e927283ab32ac6418337189d06ee41e807f1029065e00d80fb0d46055600982f081f7251c03680b923da03ea08dc013041903e60098b6881eb14d402240d38cce0a9c9ee91c080eb071c46840458026011403a82f081a3182c2f88c6a808b011403ac07523a1011603a8aa3008a310c5be81d312a641a203ac013179603141658075030202545094075808a031416585d680bb0b2c0624045808a18242e483db188d011662285c91546311c0228b170cb64e042e18c40808b496c40087570c02004c5e5928d031e060461f92511afa284a01fd04f1cd60e841ca8e66806317cc937402980260b42008cc610c16318a004c6eb01a6046c14f803101be03d4008802907763d248f080b5002e00fc08f80091e223cf479b8ef705724a7c77c8f171e823ce402b823f03d201740b28419071e21f49014009807e1bac069811b0062004401483bb23c2006c00b8f49017202d407a80df053e053400480450572045c2358075208e4104310904280eb086404586dd2472017483f907b026641e202ec23f03d20752022c0d300620044375811b00523d2405a80b90776478400b801b007e047c00480f501be222402e8ff11fea022c1f882ae80130eec0048ef9070a21b402e85a3037500fe37580d3023600c400880290776478400d80171e9202e405a80f501be09740008f771f3e3e9410c83f101a20abc7d08009070a168c43f8ef910d900a614f844706220ae40eb823f03d207543849239245e1cc40fe8f3f02560002008c0f50236034c30b86eb008a4b5c251924b22de0ecc223875f032e075c05880b501720ac415d805701f600a432580f900ea36642498883221e159c0ca914102aa3c9452c8b351f4e00fc00840298dd601148b780b901f6046c069924b088e0aec15880b1032e03d43af84a3076600a423581110ca23ff42cb8c2104162744095857f1e7d00a692580f508ca1bac022916f017203ec08d80d3088e0aec15880b5016e00c412e8617022e05b4014802b02aa19442cb81cd059209b46ec85b3046a432434d86070ade4b341ea832709f109b6069804522de) (ReplayFast.packedGroup 6 0x174404a888d0156170c07893390a9e038407e8d190056234c09d8d6d145d0386304800b0b4a439c872911d18be01f4070888d1e5a0f9464a8949145e18340be81d880231acc2e185d11b9a02ac0b6824705be173c078803b0a520044073836d1b42146c2b08491095643a2055c16d048e0b7c53085cf0d6617f42e180f10ba214a401d8d7d15c2092c6e6866301ce02ac2b08da0815703c4008836d0ade0be428d8491015612ac8d2879903aa1e3451d424b8d66051c2a085fd0d66170c2e8803b03c20b4414486790496122412682c684972bd464d93e683c3092c0f042f98ed2403a16fc5d100764ce42fe86b3012205dc009824c848f174401d933911a2091c5db8769012d091e46881c711a2004c7da820d1a92165c0fec8710a9905b635986090bfa1892073c24719b500ee2e78d431bee14742fe86b302da170c350892f0c8e1914324803b03fa107c073416d8a3a17f435986a1007605b20b9c1fb02e50b6e2fa8ea4859b32545f3860b0583198c7e442af88ba4492123c5770cc631e47de85f30c161f5a122c57b0b4108f605e80bf0c31086610c8aae843f145c2fd87ee843330b45918a1f17ae02241328d3d13a507ce00988d1155e30b45918a1f17ae02241328f228327196c33e83db0d023984400852900ea1d5c6a185c31bee064c0f885f526322aea0f8cb310c162cba0c9c5f30bf606044f0416d8bfe167c2e19375009222820b5d0df088a138a073c5ff08063594073932282b710cc5df414d86fa19d425281f10c8e192c20d413383a6002a093ce6513e1049619a9470821f10fc0ad40e9884a4ada045c0e901160a241658295036e043a045cb97024a0d8404580e9059e033e4a9800a811f128c529408b81d217246578127195a033c59b808f036e022a093c5cf01d1043e08781258b9203a2087c10f0d5a03a2087c08b01d20b2c07485d501d219cc345924b079630cc27385cf021e01a402682891005043e92583cb091a120443a88bc81172e5c85c8361019e2cdc0e381c5021e2b0c656800b01d230cc8f080670d12022c73e410f8baa03a60748cad196603640f240e99966033c03a8b3681b332cc0748bed019e2cdc06c82e101c63a940678b370bee31a4113888e81d3033c15d8b3681b301d4656403d8aee182c01e40cf81c62b0c06c8cad0bf206e40678cb305c60fba067c0cf17da03962ea801281b3033c5308bec819f033c06c85f9195a174404a888e81b332cc17380e31d49033e56182e701c6173c2e48cad195e02de2b983d0811f2fb43008663011e32cc94188010eae038c170928d102e060412e85f7146a08e404e8c68811f345c5f68b970c02195407191890cdd023617382651f91022e2538ac3263a30cc2e486ad195e473c2b98b9703a619ac0f987150e261f043e5858f07220842023c51d174100f62fa81fb050e179a01cc8d3157a074c5c94033997e040c532400b80163f4c08f8f7a8017043c738803320e200e400585e320d605b42358d7b0776492c715906d128e40a48308f15043204ca01cc0e920e500ce0878e7100163dec095907317623544835900d1ef6051494f907500660e341d8907113ea03842ac803d0dd63c52019c0710017002c0458f1480173dec838803320ea1564207800b019e00e40a6803d20d6011c9b6808c808f41c405c83dd07ca2574837403d87e24db401e4033a0ae0364019906d090a126404790728067011c83580e51e2a41c41f8846b00661d8c91780b681b3011c83590711ce204948369467091241cc3ae80d91e2904962428499024d011e0238e7101d2354483940e982563dea06cc0e51ce2011e0238244816f03941238f14811703940c94047891240aa007c3af0916120469c400ba0e202e46d1838d001641cc1d0839b072a39c4835906d01d20394190800f20c23c541c190770aba090405b9075008e05943fd808b092a01547e940b7a0e2002c839839520da0e6c835838d01b2023e0928fd2808f41c40059073073641ac1d08e71008e0e548368321016e41a2045d071081e01dc06781d907ba0f941e9906e80170abc1c690710172022c00780530b6a1234242821f1b523f4c83a80e901ca209478c805520c23c5404786d9001608f428c905881170abc1c680b920ee0b0483a82cd20d6342c2468fd300aa05ac0459466816f02d405b80b1108a0be2045d0710822033c07480e520c23c5412080771baa022a166c2c120ea41c420880cf073a39c407480e520c23c541f8808f0ab210d2160d07108220abc1c680cf017202d4878940d090a41ac8378383073a01f41ef802b1ce203a40728ef920c23c547e9808f048201540b18dd4855f0e348388a9520da0e3c84c906a8117011c04783e520de0c8c0458f7a811f023c925902881170abc045859f20510abe1b183dd048f36147bd4245825a41ca10fce7120e22a541ce8d1920d5064e738810f82523dea071c21f01c6064c08787010b92173c3c289ed046f4c6495c90d0821f1c04087925b10021d5c10f81932632038a10fc503043e3e5c11b8245021e007446889ec848b0b3c4c88649052908de2ff92ac843f4ab42ff821f14c227b210fc503043e043c35882cf132245441e5421f8e02038c32d93812555038e07192a101c6362c9568e85043e08dc087801d13d908de74292ad01c6362c2818565013a08dc048827d06ea))) (q (ReplayFast.packedGroup 6 0x27f455381b51376070c92d87f7002205b40c3850b1549070e0da89bb155e194c92d87f700ea05b45528aad0be220e20dac9fd154e1474557887910fa17fc09d925b0fea35f489e8721155a0f6c8e9860f0791064e2f88a0a82db249c495801315522f44170816d18ba194c32d868107b6398440087f9083a14a40b289110eae37dc9468c2704d6098c93187b11896175c9e085a30be618520b6c5c9235e2e0c5548c5927b21b444108e5f0c16316a0b0d3d11775001671e800482b7128c2c441518f1a1e84087414b8be640f20a3d0d11b6612b209fd31905ce435c3a9413b928e42642034133a5420072075c2eb043d039e4a9813281c31cdc3df40a590c64ee203fcba519a101ce0ad8afe80a715d437d403f85a2471201dc34d0a42134c999870709523f6445480eb1f6100e60db93328067384c6d98ed0806345b437583bc802300ec02d803111a2174403f8011006629840e392a9277e4b6c0c98b0e8067004c0e3938c8023014c02d803b006223442cf803906d601fc2e1803f0ba217f43598013038e02943f980730066075c0088081088901ce346865c80231acc01d85d10b8600c4468859700b6004c10682890bfa071c05281c3039600e41b58011006601cc8bb8883027e34d2039c03b0062174400988d1038e016c02987f303ae00cc32980390cb61a1403987f71e860db497e85f5164d014e008805280e700c42e1803b102e17cc0c98be280b7173c6a14033806201fc2e185cf0076350c0198a21147201cc51940338b9e350c01d80310b86174400880330f261ffc92d403380b600cc19b8a15143601ce1e190da8067283c515860b0065016e02d8a1b039e293202dc60b00b62854019c4c30e8100c603f85c30b9e1744008803b01e2350c0198a65145e287c51e8a5100e60cdc01887d90f1e016a019c5d10b9e350c01d85c300fe03c407080e70276052c0a38cbf0cae318c19b8cef087e4e8c01989428297004c30d4147828e173c03f803b0ba2170c07880e101ce04ec65f8c63066e33bc21f93a30d1e0fb401984590f161e5489e86fd02a213dc7ed41478b9e00ec2e885c300fe03c407080e70276318c65f833719de10fc9d1803308b21e2c3cf813509fd00ce2e7803b0ba2170c03f80f101c2039c09d8d43006504ee2f9813b19562b2c20b8b9e827717cc9d1813b03aa0cdc1e18aaf02c22e1a09dc13b028e02ac5d9413b8be6182c2bb81e715b600c49a6813b0fba052c3c040e781c201fc01d85cf2746170c07885d101ce2b2c5578adb15da0cdc0a3c1030275039e07085cf0b8600e403f803f0ba200ec00980e682770f0c0da8df30061039e07381811839039e07880e718be2f5c6058bf500621f643c784c5220d039e17493a301e20a240738cab1876236c1e1863b0cf202bc28880671a49039e2f9860b0cc6195c7eb40e18b9e174401d801303022f9a055c60b095a4c7c8dd405b9f86014e2538566807302ac02985d10b9e170c01c802b070a004c9fc8fb4807302ac35980110ba2014c2e7805b0b8636a401f803b00fe07844b888ab0ace17f400993f927ce02947da91190b3e003c64d82930071014e02985fd11ed014e2e885c3007e00442fe86b31162014c4c2856b0ace122c246832d08921a6432885a1052607fa055c0110ace17442e7807f007e13ac05580e10cf200a47c240e180fe173c2e884eb01560044252844b08923d8435985c30bfa004c14d8297105e399453b81c3074a0b1a055c07f0b9e1744275803f0156033600993e681571c2c2cb848301563a5c0948f9481570ac4014407f8022242a039ca6514a20f0c517405b8ad6016c2b3404f80fe24d4222886a807308340788039001500fe2e885fd0d66170c00fd45f0a75004601d93390d66013c01f8177012200442b08fec802300fc2e180c70bfa1acc31285cf007e350c02781771ea6170c063801f0ba237340558011007614a43598247052215bc06680e70a364b1c070836d144a449201fc01f0b8617446e685cf009e02ac0088529007617f4359905725ba00fc123829101ce04ec28d8561258e03841b69121224a0abc1cd8073222d04ee00f92dd009e44042a680cb0d6600ec99c82f501223fb2070c0f118c630b43668c4e819b30746058c010fd62f9a027ca61003e17f435987a50b8600fc0638624807f4b74312401f94c2007c05580cd0d6600ec00885cf0a8214fc2fe85c31a8602945a0824701e20e4c01f8765009e2b84359814700764cc47058b410b9e438c6a1839301e2078429488e903d611443318f64809f097499c859f0b2e07f417b82cd0df243fa01fc5d128bd007e2fe85c30ba21dbc03886b30bfa189401d9339015603342e1853f0c3209649f982bf028e173c6a180a50ba2013c468839315c223a40f9801f0ac20d1a00fc5d10bfa07bc0f488b1133a00fc7e58399072a007a027c53f007602ac06685c30d6617f431285cf1a8602942e885410b3e1cb42cb859f036e186412c933927e60afc0fe820d0fe62b8410c88e9014e26142428e0506060a4c02740cd8a7e15042fe8841019a170c3b740cd8b9e14fc2a088411a8600ec2fe86b3019a415412a862481573fcc2e880130bfa1acc88c85c3047a1892008c0110c1217f435986250ba2004c70f40118d6602ac00885c30bfa474422b401182da00ec008853f0a8221041238a610b9e) (q (ReplayFast.packedGroup 6 0xb8c32d80e30bf2205a0f9c5f903e606e41758ea5028615e20f9c14301664a8417585f907de496c3fb8579029e4b8a0f3c4c709762afa0d9c5ff0c4906a600880bd9bfe044c02580bc829302c4009411387c602c4009804b0162148c8e182d10b7e05744a381fe817b1b6c0599206816347bc1aa84d30096110c05e8023016202ec8b781150bb6044c05d8023022a0b4480940bd8b9602f2088ccf30306297205ec0bd23de0d149bc869d0d3e235422191b7036e493c1a983350222203c02581490ce20b4413e86250c1225bc4b381f903520f6c0f38aed1ae22ba20d4c3db01e2263c0d48c67241633fa0d4ceed00662f1205ed1ef06aa0d140258859016202f41178a450bb63e32089c67124ea4d12088c4d30c7a110c32481128097110c33c82890096134c08881138c8a248a088d01b051206cc02591ef0cf2110c0d484d316b21b0c088804d068a45f475781131bfe1522053c6b51dcd012e0d980a70096175a053d01b038a0a240f988cd0cf2029c17e828f02220b1c6e28023286e221a17ec1f3014e181c2908289112224a2053c443051207cc6f181b306c6119c0f986790512148c28184431bc606cc1b1828f119a15c480d81b71b32004c8f082fd12523994163848d014e05b43ba879d05790bf633c8111078250dc163428f83e60a242d888cc83e7406c2218699051e07cc17e846683e7406c221869909460f2c0f982b32886119a0f9d01b08861a64147828903660c6c01584a3005a191434b86790b82187ca1e82351bfe119c1fc8f5f03e6307a18dc4430d324b4c322831b05fa4f7c6f8834f09a229a403642fd8c8a19e405c82fd0796289c15982b926010c6e34c831a869f19e49ef8df1215245dc60f84a303e50a3e34c844306fe119c221901b0d324b4c34b81b306c62244221901b0d324b4c0d98363230e19140df9099012e02744a641f38796481404841b3851236b2036c3cb1a9e01b2025c289088613541a7804b06ae0d2c1a981b30d2a19143bc85c525fe024453482b50fc506ce0258605069e13541448443119a34c42cc8a4503e5012e8e1834f09aa0a2433c84430d3e1a642908523119a0c940d9828f0b9a012c25941b38b06052400c81b2869f1354983869d239d0d26088844b078219e4a328f66863b2a7413cc9cb03122b8a136c01d1e09094612890c50465046608c8a41002e240a07bc0f7069238bc18e827881ef110c9dc84a101ee09b213cc279133509b6225802b002e09b46cc434988863664250921d093d0c9e2cf8df884f3005c00d93ff022909b649185950965094e375885f047108b634c83790e5d010e372804301f507f619e9347048d072666a931b19d107068ec92450bee3222018c031094e19f40e081c9045a07f4938903500ea275c4a885f51cdd07f60fe81c0845b08b40e041c983820724116c4cd03fb133c4bd826c839317c40e084a703924c4c0fe925b0fee1f0412941fd839217c40188ea505ca275a0e4c1c12792129c4bd84bd04da0ce445f41c180624ef44f28c510be23a949de89e518a215d42f881e50cfa43840db8f9705c24f0a018c22d038207f42848031094e072425d8c7718464cfa136c4bb0089070601884a70382072413690f9206a20aa136c031094e072481a81fd0a122bf20fec26d094e196c34087f70f821fd401885030ca609e40fe8ecb050a49f213cc4bb198d09b601881c913ba12ec6614031a2e2142413c826d0382140c253867d18a230bc301834f0b8e00c2136d3bd04da114c9e4426d845a12ec6328c96845b07040f7c4a7097907260e084a7039219f425e8956839312ec0e084cf12f601120e0c1c12626038c0e484a709763304284892d0459072633e85051e9907060e08409136a12dc912918d25f6182c0e441c18aa2070497d89b50cb612dc34086c70ffa1fd43e8913d03de07262e58a8283830c9c07184a704da24ec1a48b7b11a207040e48866869309b467080e30d1a129c2ba90e1036e042a136c3270aa2038c281826d013a181c25d9201080e308c66743279356154419387450976330466784f105aa494c5d192a117f10c9e9c58b4c81eb03d4627431788fe3a6a189c1c705290c0e16585d509b2031217cc77d1616273a17bcafb003a2bfa17ac4b126190b7e8638a6a829f0b9c2fc8727029e4f5a166c1b90ea61d543e087171fd61512158c1bf04710abe21f84388523071c68b42758bea05ca135c52d17d5098e35784df1daa1904221805d0d1509662ea84df1176472a129d333238a4cfc149825284ab1374189424f8a122c62002d2650009092e30189f6811b199c04642478a26304211ec5231851087e012859082df05bc6f34219a2de25bc2e591e083fb17c42c541f386a60d720f7c66308d907ae1dc86f483d33c1446241e18a2619620edc39f2639076626288b283af0134740403d85c600f20dac4c1084e0cf487a4187830e06d20eac2f10395073e35687ab1dce031427941cb832e4eca0c3c187039e072c009935f09460f2c35182cb05e1073e0e58187036a49ac9af41b5839e05b454f85f7155a061c13a920b0369073e2e781868397004c53641c38b9e05b20dac5c91555061e5578187153e004c5468aad0be606d412789ba836b2ab455781b5036e496c3fb87c11d9602540b641b5830e2ab455788d102da196c704833503b61d220c3c013155e) (ReplayFast.packedGroup 6 0x340a042c2cb0096340c276809108c101c60268025243607342908607112100de1448013006e19dc94782c31cca0a540ee867721320f2c1448085064e0a2448d8022806f0a2401b82c30ce601447a54037851200dc0288298806f0a2433982c523ca345a00dc46109d9003e007802b065a006c1448027005a0ca401b809111060cac43b83890192045c05c80711a5a19cc2eb801109da07440d04037801e0cb4195801b0056009c01682890026478401b806d110621dc58f8388806f0a2415b82b50bbe34b2007c013006e003c38f8070801f02fc0098037163e474415982890196003c1c140cb86d61dcc03586ef130a494205fd1d1059600dc00993e70946082201bd09d051200dc3b58383070e024406485bb0b5e226a01bd09d051202fc2468481058e00dc1c093df043d00de6d483850122032c01b40bfa3a20b2c009821d017e0e042eb8af5012a004441788d10db508761c293df0439087e144848d1de216f4a28421d851245fc24a85bb28a1082615a8282840f087c0ab809e840b42e412841ff8306060460141f3886236dc0f9833918fd07ce6c18db719d505de08e882882df0b3c2e480ce81774a848f640838022263a040c0b1010214a4a00933c810302c4040808304aa150a041c1352046361c172850b028602c40c18083059202ec5dc8bbb0882352a05dc6b721d5020e9b783768103174404080bb017e431c435898b05ca04d42858083016225d42a685351cc61ea43a691cd11da408c16481811229020e4d48899002a020c0128081118607340dc83a3201105a632b83ac82a7349c078414985ce02da054c27d02d2440204cc5cb01e101f600985cb016e03c203dc149017901e63e2945880ef17d4492401d866a0b7a000c0011356007403c807b2811007600e925b0001007603b8a610fee1d1400092a1003a238c03c807b1a5d01de03b8011120a0004486925b1a7e350203bc901000201e403e925b0fee1e840bb400183e600040b7809903022402000c0770d5e05bc03c807d00f600043ef87dd0e9a1e9c0a980110152142c694850109fa14a40ff82e91b2e22e42f98df7128107fe03b809911ea081447c40a9813201e403d81fe800301dc35780010152054e03c807d1306142c694850109fa25643d9896c815301f403d80a8800301dc03e807b0f4e004400080a98bda054a000c00101520264486898313420ba42858655101a17dc230894482df00040f9885502de01dc000884f00f201f46948501108e212c102c51b238507ce000807900fa060c4278d6f02df1ea43a6816e833f19543bb416f8002026403c807b1b5620ea03bc099122600040c088688003000403e807900ee1c943cf898903e600044c480770e4a1e7c03e80791a52256c700816e80ef00040cf88c102de026448980770022269c4198896833f00040cf874b0f4e26240b78001013201e403e8d2912b606a40f9c50112e5067e04c891300f201ec6d5416f8002266404c818f1225000604c819f235e00040b781f305e201f47d1807900f636ac3a587a700fa081446e8d6f11ad081603c807b1b561d1c39d8667050e30da0f9c07900fa227c48088c705c647343a587a702ef35bc47e416f800201e40bb8529235e05bc44f88c705c6473494391c082df01ec03c81770a5205bc9f6417783e605dc03d91af05e23e1c2df811f1fb905de0bb81f3800207cc10282070196465a0f9c07900f6405c0f9807b00f2406410489930c16054a104c07900f608220f9c07900f6405c304807900f607cc104c559202907ce03c807b120213240b7c66302a717241f9400182a605bc03e80771e1a47d477d811f000105be10481531e0601dc03d8d3b03e64a44178816f109a19cc28841f382a607ca104d1a71ace05dc0a9807900ee3c1a0f9c07700f63c720a9c15312ca1ab477380e3013a08240f9821d127223f44a782e10cae201c2fb85cf12f9087603c807d1ade14b43d3881f031e47048d788c6841301e403e807b120225e404591b31b5507ce03c807b246a07cc0ffcdab11f907ce3cf807900fa35ba0a9c15303e5067e28f819f03e7356c03e807700f625940f98d3b02ee35120f9c965280a02740f993fd0412024406583d683e725948fa807d00f635846dd87e7254637020cfc6af00fa01ec0cf896523f636ec95188aa833f24242ea85ff0a3e152c26c805d053a0a5c1468c848133039404c4177a3b60892054c0f312c9026604c81ff136235043ef874d015221a403c807b05ca0b74143819e815302a40f980990a3e1adc03e80770bd227344ad894b1362087428985f30ef60fd419e88ab134e05dc6f6830f22822592054c0991362230444b85e912b608743df81430d6e00444d388ab03723d8c054894a843b01e403e879f1a5226220f9c099286a09747a988c11362225c0f981ff8022269a0f9c5f500ee01ec0dc8d411b1e087204cc09901ca262403c807d1ade1e9c40f852d25424704475419fa54223aa04cc0e51331008e011802b143212a201fc0b3003a19f401f403b826607fc2fc820b0cfa067c0f9925b0fee1f0414785230b0a4f9c0db815d0b26026419a933f00762322147c1ff033e148c10585850cfa32c49f341f3833e07fc105867d05a213ca0cfc5f90cb6082c3f9881725c6496c3fa913d03e617e40cf89c3045f258c2a891d2833f496c0cf880083ff))))) (q (q (q (ReplayFast.packedGroup 6 0x29844cf4019a0aa50f400c80a10561023e06d80ef19a618144b581c700ea03c404781b10c7e032c2ce805d1431023e06d80ef19a618140e3807501e203d40cc8d93011e0a4456780fd00ba31bc178852a81fb03bc66980db00ea174c07840f581de334c06d896b038e01d412580f106260a4410d40ef81de17c466b40ef811e2ff432a80f5235e03bc07887f50ff20b8489e87ef04ee140c11785290e0a333207ac655011e2ff45d38667041a03c407e881901ea333466282e1119d03d604780f505e2175402e8dd681fb023c10680f1174e036c30091c106f603f45218f7f04620bc408e85d523c21a8a07ecba7198a19548ff40f581b6023c5fe8f7f26de290c2c38c9c81df496c8d780f081b72d1c0478bfd159e4c643a987c1168e036c669944d19ad036e5a385cf01e2004406d89371999036e567808f26322ff2047c0e5011e2984669408f826603c2023c02d011609ac0238bf501b645248c64047805a022c13580db17e22a3c8d78b6b03a60a1c069402d80222fbc06d8bf1005a2fd4077860124b61fdc904808f036e011c5f991490be249bc56493e2811f00b45fa925b0fee1f040088bef1d962fca016ca8f01de18040088bef01b62fc42ea8bc900ce03d426c808f00362dac0e980ff217e06dc08b8da901fa0bbc016832114ae078c1378e74822f2ce414d40ff8be22fca07ec0fd0acd03d654785d501b62fc48d780c501ce2daa077c011160a2fbc06d8bf1151e43443df873701de006c9ec8b6a81df004407785d517e903be5f78b050bf2036c5f88ad7151d03a600d81e481b7172406d85c317dd036e5fa81e5019b172c00d40cb8696091204bc5d1003502160dc81b70caa2bc40098b6924fa192414282e10c02356c281808503f20b5c3a681390d250216331823304ba3f243058b848003000435c40078002001a038c0010de10196000826880a30004376404f800247da026c00104e1010600091f8804727543d6931907d1006e144800f00360114038913b0fee1fd43e0913d004601d40b6829b036e3b2c624403797aa063c62a4023801e47440098071059600dc011806502d900de8e882cb0082006c00980710062003c00886b302da138c01b804d1a22006c00980710062003c0c390b30372013c5ea404d8bfe03b48ad84eb045900de00784e302da004c156801b008a01c489d87f70f8200c40c3804d01da00dc85980510a89013603891d1059601345d040718036003c8e882cb18c6004c5eb8f2b008a004c5eb807104ba0b843328011189e03d40b684410d52195440c915904f630b2038c01317ae011407a8ed68037003c8e882cb00e205b404b8085012e406c0db800f00e205b476587c50aea17c48e886550596061c00990e10036012c2aa818111fe371450f4097801e01c40b691d10596061c0098bd717aa496c32d85f10fee4e0470487c124122c040258bc9041e2f1c0c9879d1eea27ea042cc63031e315473086b30a5208046fb8c39067e30aa038c5c3001e474416580130bae0104032c09508c501469608c38809f003c0c3925b21c21fdc2ba8b21029e2872026c00f02da195427180130fd206dc0c3804d07de276a026c00f06cd00de5898e551629008e01d8b1b031e2c0200dc06517ae318c13a8b22801f003c00d808500a201340388037019a032c165828912fe13ac01185ad09060c1a011c00f006e01c40668051009a025c35986a10ac20b2c4bf84eb22ee032c14493710a0635f42308011010a006c31287ed244e008c0e2802f265e013c222885b10920cfc4214023a44e097425380131a9204f40b58445113a008a066c097001e006c01b808500221a7c34d8601095201c42b5929f060d032e02680370596010204bc04d05960332042c04d0596004c2b64071809a0b2c009856d0036003c1514051834a006c00786f6806f0134165801b006e191c34c805108ce13ba028c01b009a0b2c01b869903b6003c6fd8df5071e381a01bc01b001e014401b84a3054500de028801b001e00dc43982a2806f013416580510036003c00986db006e2e84303808f0545014602682cb00360a2400984ed09de036c02588cd00a200de36d88d1006d014600984ed09de036c2cb8036809b006c007806909463472020c0110bad006e02885c30035008e4f189cb14be0e2c532401b8512003c00d8051053619dc01182b5057201043228a272885010601182cb009a19dc1448325064e010404b80710a42118430e87ed039a02144904023809a19dc84c828907960c9419385b700461fb4038802e810b012c2764051802602142cf85cf00a102fe9bb829a812f01340744085a35e175a028c8d10022025436d40378db6009e17c803b240d006e80d80370596006c33b8050803700dc1658051009a4264007828900260a7c2d1859f00360bb41b2835f02ce200c0eb80270c0e1a5438586d70d7a024404b871d0e3e03bc1158625107a1d9c3b0401b8b3e00dc02682cb001e42641448071010a012c0df8177003621ec1fc83231c5e03fc25984ed017e1a8c23040bf8c0e004c9fe929104690216026828900261c1c0e68c21270a0b1c2c085210b82187c1a38a71280a1c7c103401b806e167c03890990512004c0df801b1c5e1d6434c8091012e1c3438f81572499006e1448177001e004c48380850566006c32288110b81006e165804b0036) (ReplayFast.packedGroup 6 0x6d62e486ad006e1de463781b509be29bc63a41b5802606960ff8013040e280a09bc0a101d2173c5aa8adb0ba200dc00d801318164c6413287550e2e170c3ed806703e903a60d2801b0ba2069492d88010eae1fdc00d80e9026e05bc0ee81eb041e00ec964823b036a2752107c9d903022c220f5cad5169e4c6460241dda542069605981eb04022eb40d2944703b908062e8813883d702cc09b865314e62a0456a8287002215e47e08ad8836b1a3407481370cb602cc92d801b0fee07ac01d93810476084a074c1b5174206dc100830900223e3c94c80e90b960872100c1b502de3a920dac139026e17440da4137826e080415d820f0be2293c0c08c08840304dc0b78ea50a06083c92d88010eae1fdc3e087fd0036080411185cb043d088e5d086c52551087e300897b042609ec564824904ba182c9468c06843b3634526421382de293c7ba8ca8841f01d45258137057608260c08c04826f080403a816f01662eb40d2801307b6154ca1f82091d4a3e3c09b873e84131764673420180ea082c32d816f040202cc5d68a4b15aa246466e81a5050e511c0099091198602c465284bf092e44dc6e387410fee1fd429887450e6e50fc15385d90819080610082fb03fe081e0c78a4884030aec5018183180507ae2d3855a83c73b6c2d541dd9a4e33920b7c2e505c207745018a4b02de2944059925b1f2e1fdc0db87c11d96293a0b7c9c1235e05bc2e489ef03a629320eec2e103ba01d41728a03042629420eec2e305ca27620edc2e305b507460c981c782720f6c2e5842a8327196c34088010eae1fdc3e081e50be23b2c0e381b71f2e07440c98a03031e4a341ed8a4903af097408b419383ca196c34087f70f823b2c0db8f970be220043ab92090272064c999934905c24a34752825d04f6038a0e8c65b0d021fdc3e081c99d9606dc5d041c783ca196c34087f70f823b2c0db81390ca62e840e385032359071e2ff87c11d9606dc7cb8ac90c16172c0c08c068387214451441b58e22151c2fc8b28834b0a7c106419981be059402741878392297a0b6c6b30c0235f4a0c871c829f1e24028412f867a0da207fc2f123c503e6303851f139a01e400d813b05e21a8c7bf408589821f9203cc09d0f6e257a006c97b182600340c18a0c801b245400684dd04aa08ec1ac400da49e300433293330a462454609852f00f22f9c2878085037e071400684b502ae04c4605854326ca048c7f4408580f24ccc29185d1196101e6609924f1802148c2e88c190caa268c2658b11181617e41824045806e006c637806705e23a4a01bc0ff0b920114009803717a6060450d406b8372088a022c01b0026011403c80ff12120bc443986a2808b053c01b801317a6063c62940438caa17e41f54037802600dc00d80450f9a061c02184ad00d6279c1748b68808700dc021406b81fe173c0b68045030e1f3400d80f9244212b40424045806e1e7407f85cf02da195401b80f90f7a17c4021ca1d03022f5201bc01b01fe06645bf80370a5214b429a8b811f7e011201bc0ff00f204bc0cc8b7f0086182c2d185cf02da15cc10280370d1e198c3eb871b078601ac9af8b788333010c0558186808703fc2d1812f030e173c0b6857300f208143568b85189a074c021890926be3b9c62a8c2b036a30e201bc037170a182c2bb812f01f203fc2e7816d16fe237c1e1847316f100de00980790b4604bc102818701fe074c021800b121200dc03c85a3025e08140c381d3008603e407f860b00ba044c2e7935f02da1dd46f288051c2505262fb8fd6825f03fc2e7818701f205b4097814900362bc40558b20825f004c097816d160203e40c382ad016d04be2e780fe81f3140c07f80f9025e004c00d8af1023b0bc43568d9501f71924351811d01f504be14f850300f203fc3568013025e1a820b5c1a50d4503e60b5818701fe173c0b68237003603e20b5c18701fe070c0b3d0d10f7e1cdc9ec414f8b9203fa03cc07901fe1a5c34f8d5a80f3061c0b5816d00260ab434f869701fe4d6403c8b01178e2f548d781b902ce07ec5b48d83106e50fa03cc69f0d2e03fc9ac814f02d605b432a8013055a17bc0cc8b131642071c58a80790bb9071e07f91af15e2199c34f869726b21a6c2f781cf09be0f8406b41998d3e1a5c07f9359030e05ac0b68655037209940e38c2b044646bc0cc8a1d0a26073c61c41c7830e05ac0b681a1837209d20a7c69f0d2e03fc9ac818702d6004c0b68655055a17bc0d087f103321f140e3814f03a209945899459164107465808bc717aa06e47b141c781fe46bc34b8013039e118a0d0c0ff235e23ec0e780e2833305ac0b6865500260ab42f791630d262c049968bd482d71a7c34b930b01fd059e0098bd50aea1a7c07f820f238601142e4832f0f762f320a7cb1504ca011a09cc0130036083207fc01b023603fa084c43f0a5a215c7e140ff821203fc59141178d6618240d94109989e004c00d818717ae2e1c0849327002214b462b40ff8142006c08440fd9412305a07ac0470a0e2c22077c51d1121036e28587bc8197004402d82788143071c2e885cf14c218140508a450496006c16883128143174400d85cf14c20b4430285c304a202840f585d10b9e02542e8801111a2173c2e1800b02c2032c00580f103a62e1c5c9842d062d032e46880110b9e298418e40a18b9e)) (q (ReplayFast.packedGroup 6 0x1f203aca0100ea011c04cc65b0113459c0024075827228040218ba117b6496c3fb87c10ff206dc32980eb160e01d45fd807d9d962ffa038d1c1176901764fc866d148d010e02186070a420d3420288ee8087148433d92bb0ba2239c6f880b90192010c1a68202808712a40248c25013d00e632781768067037c027400f8d6a09f4300862f000b00e42e780890072003c0028c050132010c01b805d008e0cec262803317ba0d7c2168c0305e243f426c807c806700e43568043001e026401985ff05e214948ad813b0d45017604c8043007200cc03881cf00ba4972044c00f000a3014549808900e202ac19a807c81570264002800f16de010c01b8a9300721ab4044807117ee043425c80330a464d2c584815b1dce374c36b4089808600dc033800f000a011c19d84c5074e1db43e08401181101f6002800f008600dc01c803300ba2a4c63786cf00ce229c023407180721eac019400f8086004a002c0710072173c04c800505f600e4019800f041602240c7807c801f00146728ad501322eb417d8b4f26a209946874005807246bc002800f00722a0457b82370b922eba04cd1af007102560ac91810469010e2ea8038801f00e404c8005071a003c021818f1755010e1c6800f00720bec0448032800b010c0198039000a0bec14f8089031e2b4a044c51f1efe0bc42ea83790d450016021860100660a7c04485a303a6081400580951efe00146d240958086180414f80330112168c10280390156074c356809519521eac77385430e6a36ba04ac0390112010c0e9829f0b46180401982050b0a0bec2ea8037023a095c0ad833b00ce39d2044c071008600e414f82fb00661754044818f19bd022628f8f7f05de065c04a83d880e3172401c40438072010c539808916a5010e021829f05f601c498c81b90ea61f0428180390b92025401c81f30133175401b40718086140c01c829f05f601c404a8a1704b22b0204ad35905e217540b54071808600e401980e309e61eac42e84e100b9010e0c780390d5a199c32a8033012a0b9c2fc8043245a458c3f78fd715a622140c5817f0a5209043c7841d0a3e37dc9d5856900e22acc01b84df23262b0204aca7316a600e4044c5c901562d4203ecb4d0142337201cc07d026e083401c8089032601f2044c039011201f401981db0132004404a85b901c50266044820b00fa026492d4089811200e403e807503a201f2044c137161200e403e925b0fea44f401982e107b6474c3058b5102de155c4b18175011105be03e8039169a00440e84039807201f492d88010eae04dc6048b5326322b6204cc8010eae04dc0f5403982de339c019817b0072027433d801a807305ec03e803301da496c3fb87c1007232046759281013100e6019817b022601f492d87f5227a1fdc3e0803924b2331a01cc07d006603b463d8cdf0bee4a0494c8039006d05ee0b7807d24b61fd489e803302f60b848e982270a52006c2e5803505c201f40718783034a17dc7c441a5831e31ea0bdc137181105ce02c85aa826f01f4099813700b600ca0b7c07500f904de0e3807c81530ce404cc97b006d01f60548033013201f497a93a309e638041ac84dd02a501f604c8b5505c604dc6748adb02de099403e8c0a82df02645aa82e3026e33a456d81b90152320c2fb865503e9054e00d80c4813305bc56d80990026076204cc153013105be0a980cd01e1054e56d80a9190604dc67485f7131600cc0a981b7037e36dc3df913d0e6e4f645d98289003605bc08981772686332492c8ce282df2b6c0548c83026e33a42fb8153036e36dc3df873727b22ecc3e28655274615549508c0a82a72b6c0a987bf0e6e4f6480d8bb282a704dc67485730152320c01988a3199600dc9998caa826f350c01940a9806602a46a18ce8815300cc0548dc516a902a60548c0b026e2ecc0a982d519dd054e3a2875326322b6a054c137176600cc67780a916aa00f40a94137806604dc0b780a916a905be0198525026e33bc35a85ff0d4207ec0d382c91b6904de605813702de2d542fc8adb19de06e40b9416f8066053e03c801a826f338c0c78c0a81d30cec01b40898d1a28149724033806617540d2403381d200cc671818314a100ce07481a5011200cc570823b07f50226074813719d217c4677403381d2077460586b715b6294409b8ce9034a05bc12e803316aa06e412f82670112320c0d98cef0c1224c2044c08915b606e42a78987071a25ec655833d02060fdc0fe86351f9a102c0bd814f086d00ce0b7825d01d2077460586b715b604dc67481a50c023de42e5860901e200cc8a5835119de08641e58823040d00ce07481a503ba302c09b803319d105be07481dd181604dc67481a502de07fc019cc830b9603c4880860915b625ec3da8cab05920cf40198bb2840f0b245d941ff8d6e452c1a8910104fa0864377416f81d204dc6748adb16aa06e432a816f03eb453c0fd8cee83bb03a40c08a50834b03a400d8013034a2b6c0ecc029008906d632a85f7033e458c6ae917b0da218dc58641a5802604dc0d28209149506960d28013006e06d4501804703b230220dac1a5036a004c00d8037031e06045248a330d5e0cec26281dd0a06409c0fa860722d604ec2f541f58f5a008c13282cd269507760b7880b149d06d600989c103022a4a0d2c013036a069400d8dff0189) (q (ReplayFast.packedGroup 6 0x174456e4023803a194c17580eb1eea2adc0218ac4803b04cc92d87f70f82009c00e8ba1036e3b2c3fc8005005e194c9c38060803b00740db803e803b00bc92d802b00461fdc3e085f7003a164a01fc8f30056026c01f811a813700ac01785f724b61fdc3e08139013604fc0138ba1036e164c19a8dfd0b1a15c46db828926061a6432886770f71026e2919303266500be017802b004e008c04d811301da029c5ed8be324b61fd489e8be5000a14d435240a78082029a04dc0b3004e2e840db925b0fee1f047658023005e0aec5f2402f85f6496c3fa913d0fee1f04013802b0b0a19f401180bd005e072463b9259191100be01780228057079492d87f70f82406c0db802b01f2008c765813f0c02009c5f2814f105900ae09f80230cfa011c015802f8c02053a015c18f01b1009e0f2925b0fee1f04011860702720a24013802f2036026c95084f9068600ac9828461097a34ac913863d09ae0f3c47b85cb0e1e0afc06388d881370d0c217402783ca0a2492d87f70f82009c017d27d1d95009e09c814b0a3a008c02181e501de371403e80f5013600bc303802707fa0f146f891db0846054491388f682a314741e686230ad5009e002813924b61fd489e87f70f1a008c19a802700623f0c4048c9e8297008c0f28dc5029503d609c80430046181c0f280ef1b8a01f498b80f522da052e27c813f8576008a07ac023038a06dc09c925b0fee1e343e08335004e163c2c980310c6a1a3415d8455066503be011925b0fee1f043038a4501de06dc7658995031e4a8448740e7a4b620043ab928d1f8e0f6a013c3491685008e0998027004500ee1458004804f00ec09f89ab01ce194c013872b01ea1ef2013c03b027e26ac07385850ca6009c07187bd031e197a013c0e7004e047201dc0e70bf2047401d413f827e03b40a8814b000905462c2810d0075052e92d87f901ce194c03081f107b504c62918cb1053504260848004821b04e406dd0c70159009e2f885f924b61fd489e851f000a04e440493af1691008e01380e70272008c021810d0262496c3fb865301b60012098c585191d043609c80230086161408685f70385043632980e724b61fe40118139008604c408689bc8047039c2c280050046142c0a590ef1d49052e92d87f701ce194c06d85ef029d008e92d88010eae1fdc073815100463a942f7814a82a30fa496489ce829f496c400875702970f6c946860904ba23da013c585004d04fe021813882634f0400240e781ce496c3fb82890f820a6c0db8ecb2721039e0739144821b039c243810d023a04c209bc97b027104c601d8b2b16061f244b1410d821a161431583ff08b6006c4bd8136821b121c08681310bde496c1ed88010c121d5c17f825d11ee04de0c787708263113c75280e3023b3a94730850312c10436581865b27022f9207cc5f70681039e14f81e4815b137402f404d866e00da020c04d0d2e09f411c86eb009a1a5c13e8233252a082c17d86ef0dca015c11f923702be037c92880ad0081013602680938d321bac0ae404d87961a8c34c86950d2e082c17d815d06021b4c23c815f0126027411486ef02f2354c92880df03761d84a0c804d082a1c72060c0c10dd6204a060c51f04fa380ca1a8a710dde024c92881bb223d02be073800515d202bc60c801301f2297c1728135021a135c9508bbf0cce0a1c8e687470e764f641548dff01e2041c65c837d093a14a4060410d81f2297c0c18cf481f302bc60c80f9023a449a07cc005015e306400980e7249e32e44ef8cf501f2021408640e7815e306407392a1177d039e1438cd51e5e0012064c29f01ce03c2057c0c90302297c17d80ae823b004c29486c916e9043665c800519fe324412787a7103e470415d8bbe8217141429688cf100e18c43cf914280bf4cfc08591bd06b2017c8db88ca81f303e40c18a5e81f303e42a781e9197214347758b610bfe4a24002912705c622da07cc0f9252e32442a781e919723bac5b0800505c6035a07cc54f224d035e21f850d07cd02be002851f18320b8406b813101f202e4648808318ce02bc3a982ff04ba05b43758158815f142467f8c1905c248243de86270c5202bc0a540f995d22d842cd928904ca04fc043815881af33fc60c8ae901ae2d8492987432631035e67f8c1905c2035c05c80af1922020c63385091b2d035e28f86670cca2efc66a80cfa75e006a057c59b015e1424978850b192203e452f40af983202bc064c18f19e902be2cd80cf0192166c0fc8c1905c2180406b8cd516ea061c9078ed71efe097411a8947015d03262cd81f919fe3064170868d248617647e4825d109a27fc0c386b30192035e359859b0c0200140d48cb90a0e3bac0fc8cff18320b8400d8bbf05e2035c12e8235128e1a8c7bf914b14be020c8ff40d79f9217648b140cf819e172c91140cf8c021acc0028c19019233545ba8ed70d52097440c86250f42172c06392dd0e0609346f78460819333fc60c82e10352135c65c8eeb087e141c1b88c910106247406b851f14bd02e60a780fe81570274683407d837e503a03ac07500fa01d405585c9011d02ae54881d30b460a7c03a821b019d01f68d78b6c80eb300433e807524b61fdc0558bfb00fa011c9e18eb717b6001428381df02a22c1a03ec0ab00fa2fea055c05b00e901f603a8139266606dc92d87f70f82) (ReplayFast.packedGroup 6 0x8c05080190272008c04180270156043a00cc0190106008c05e80f5015e17dc32a809b021e3c7c002409b8046020c00c80fd0136040412a80c9803603fa04dc019031e0432011c023021e009e00c81810219008e04d80831a8602bc0bf8655000a008c2828509020204e402181ef097a134407a85350882006c01340238032043417380228107001400c810d0106063c080408381060324008817e81930064086808301360b9c08485070cae008e3de87532632008a041c1090a0e195c00c810d05c20324087851f01f20414041920f019d020e00c808281f3082c00c810d01f2037c041c0b90105037e143866705c21ef4403922d289e1ce491a85390a6e037c153819d226503261058109026a032404181a324aa11820d1c10904160324041851d0a0e4c6c067c0cf01e9032609a8019021a0b84283865701f227a440385390a6e48d46d582d9034648448b1400180020322057c001015d01fe000807e80bb000402e41bb8002347a006c0010019032e00080ca810700040414081800202020d9c001063901ce000807282c300040b041af80021b6a093c001024d03c600080f08357000463941a98002090a0d3c00109b50696000898e832f000449f419580022b820c9c00111c906460008392831700041fd4187800212420bfc001251105ee000837682f30004265417780024daa0bac001252d05be000939c82db0004977416b80024bb20afc00110c90576000891482b30004650415180022ea20a7c00119a105360008c1282970004638414380022e4a09fc001166504f60008c788273000464a413780022f9a099c001191504be00089ca823b0004517411b80022962088c00113c5043e0008a64821b000460e4109800232fa082c001178904060008cfa81fb00044d940f9800226ba07ac00119b503be0008b7681db00045cf40eb80022b8a073c001112503660008b3e816700045ad40a780022c4204dc00116cd02660008bba8113000457f407980022832038c001157901be0008b4a80c70004568404f800229e2020c001153900fe0008a8a807700045234031800227e2017c001159500b60008a3c803300040168a61015e1ad400c8a6500823b9c65f8e83192a0cf40608cfb000a0aec5e284c106210066000802d0c0209f40098005028604d40178cfb11ee172c063896f027a00646a6831e805f0004002802d035a0aec5e2402d94c200045768b67015e349c07890d10f7e1cdc9ec92a1178900ae28784c1025d009e000847d1789008e0008aec803b1744610400184020002007c50b0009000609c80270046003c000801d0086323c7c78ea4804f003c000801d2549008e0078001003a4a940008023003a1cfc7524023801e000486f80992141003e000800f004600740884023803a003c09b8cb70002297432d8b3c801f1804007802304fa25dc47b40238c02003c000802302722e8402180050d66196c00e80e7005a459c50340238002007493f8023036e009c7c7802b1d49009e359925b0ffa1c64230806303ee09744bb81b2801f009c09c801d07b6182c00740278306496c3fe87d10002008c00e8027023627cc25684fa804f000400e82bb031e281a000c02725420004017801d000a496c3fb8653027201e408691d700561ef4170802d182e2f84169860b282d00ae00e802b01f900be00e8c31023a00ac8774027841a06ac000400f8b9633c2000c13900023714013800f000201bc92d87f70f421e3400e818f26663bd40188004804f003c000925b10021d5c01780272666038a017c01d013a23c40de825d122d009e00e865b00de07048588c0c801f000400e8023001e0aec0178c0d05c2089c0e0802725d24b6a017c0230002003c15d800524b61fdc3d0878d037e0714013802f031e00c6282801d008e305c087932517c100be86382df0a460ed44904027803a129c01891bf1e09003e10680a704da083400285db003a1a143fa913d0e6e003c5da8071164a4f6429492df020e33c40df81c50299000600e8139071a009c10686b5005e17bc3468c8f177a456c1ee8043035e19841438f05226e001432490a10abe1fdc3fa8683020a040421f878d0e6e1154155829b062a07340ca8000805f009c1068139004600bc999803a805f009c1068139004600bc01dc0e31d4a172c00e867d05c60bdca238b5c805f12a429180431909009e09c80270a464ccc0218cb0804f009c92d87f7003a194c07187bd254230c2013d25b10021d5c0118027254243ba013c01d031e4c645ab40238402009c017801d138a060c011402f82720074011924f159a063c1798a9725422a12013c0230a9e0074071802704022714562802f004612fc32d867f0fee1e843c685ff021100be01184bf0cb619fc40087570fea44f400e888b156e00bc96d85fb11c2003c54b91d3251a064429885330d4e0904027402f8046196c33f87f5227a007417082e3152e003c53a40278046009c25f86850fee1e8401d4027803a080456240238272007401180270022007454b802b8d660b8407385ef0239008e00e802b0022196c01789c50046146c0448ac48047004400e802f138a04e435a8ae724b61fdc3fc802314ea180413e91011b2a172c002896f026a094ca1840238bea008a017c01d002204e42f493b1223e4a840f38ac5159a14a4542843d042900ae09c801d004f)))) (q (q (ReplayFast.packedGroup 6 0x22a014c05b00a2004477580af006a00a40bc80c1000a01ec2838071005d01ee00c8011015e4b2440387530faa4a340eb89a480ef003c035c3eb030204ba02dc03500a205e4035801b0112016c00c406b81b20044775851d01820194002920f275e01ba02dc011015e15d406c8eeb0182199c14380651b220012028c02900a2063c0594051805201440c780ea80a300a407180c107d6195c7758051012e03b2028c08d0b86061a014c1790182029c0238657005202bc00880e3100e1f542e180f1003207ec03b40298082011c0538179018206e400c85750052003c05f80b700a100a601a81790032016c04380a703f601040dc80470bfe0304292802900cb141c0024029803222e401483bf26b9016e05380410372011c06081fb04421ca43e190d11b06014603d80f0806b03040288035001e064402d80af1dd601ac065813700ca029a067c1b90051032e02d8eeb006a0644007805101821ef43a9818126320442035c14b01b2011c035802c80b700d400881ae806b016c02880af00e23bac05780c1006a199c0bc805101961ef434987530e9a033c98c813f067a06d2067c0a705aa006201ac03500b63baa01ac17900a2016c0578071019600d2038c0d900e2011a065c05101c6144c008813f026e02bc038c1a1003100d6060880d0f261ef43a98061006a04fc04480a70036063c05980110d664ebc05792cd028201ba01ac0c100a24c6409b803500cb06e419e802880a30304020802f009e01c432b82e702d2144c3a6880d0f2601440308065007e006c0c780eb00221acc9d780af259a050403140659f320062028c02f0cae0304020804f05ce01c428987bd1032039c0d5812f289e06240d9818502fa098400880af067a1dfc139840b00ca01443d787890e66006c0d4803f08d647048ff853c818b074c234406d8b9601b2061c5f7019d030605280bb815e17c400c40b58e7213d400240a58022016c2e88013003602842e1800501e2032c052814d00f206b407740a5814a4c643a980b10f420264076828b006102c61328104814b0364059886f022101ee2e580e8809715d400c402980a6006200fc0b100f637fc00f8113035d007e05a81b700f6007c05780a50096004c01484f3001e06449108018816b029403d804b00260b4414e40699d2604a47c9401f814a01ec00f859f0026031410b401f8b8617f4052807b0096110c233869d016a007c03440b5809601ec0528dff0b8636642218467016a1a640148dcf091624f40058161000a00a4637852d1f3902d622184671b32029403d804b091a02ec05a8f4900d102ee01492b3022902c600980a58ba2172c03d80b109a646fc0bb807b09a646fc00780af01e215cc02180b102ea02ec6ae807b09a646fc05883350e5a02940dc81a6814b029409740bf801e1bea05dc07b09a646fc00780af01e215cc02180b102ea0af2052c18301d501ee05285c900f502968e1869909aa36642e786710096110c05883ab26ee029203dc4d51d6a36642e7867101ee012e04b86790096110c144801b26f247bc34c80be80c30014292851f0a4602ec030807b008e04dc0a686570982035a03dc0bb0a3e0014291852500c2063c099808b0cae10fc03d40618176147c00285230a4a14b4099808b00b6018405740bb806a149417081370a46011c28f80a3000a0cf426087a307860062051c2e102990186002843f00c2190c3c7809f8256091a03dd159003101b6078806d01e2140c0c98005013e17dc03d833d0dfd027e0d7851d026e060408e407b832619542fb807b025e00bc09a851b021603aa03dc07b0a3600b4041c181008d01ee1ee81930a06149c05b85f70caa161433188cf245a02cc03d816c80db140c00285250a3e148c02ec05d0bee01b40a6819705c21bfa036c6630bee1954467927905c2206402387c119950176099818f026d00d66a180ae8007000c06185410d6e22047d7830a802f004c0728d1b002e00d402e84d702b2129c95080ed005a003c0028535028a4d4a02ec567006a039468d92a10a5203b4143811f132d00d605e801301ca00d400b92a1020604bc01881110cce0a1c0088461015e05d40dc85cb01e20abc0024035806a005c68d86b7002603949508019002202bc2ba8eeb01e6001434c8d35275e00c40b7805d00764b3457c87991f7500d600980170d6e020c950926b0092489c7c0809e802f147c0ab803502e2450401a851f02ae1adc0368813018250d406a8461002e02ec05140d582e2004434b914123f64a8c254944501aa1892036c51f02ae05c406090a310261adc1408835084205ac8a08091002e0c040518d2b15e601b20b5c51f02ae05c414080c1102611846ce80a2827306ec0a741278a0a142409940cb8b9e032a087c38d06dd00de1cb803680cf019c01b410d898a00da084c3a1006d017e81a805e81b7174406d410585c2343a030c65500c103167f98126801f065400781050316010c0978013003603140224105831605ac0ca84d10979040632b8b5d182a3234173912a81fb0ce401b40cb8196010207cc4d7097903d62168036819f028405740c78b9603c2034c037005231d422f8068817b020c00940ab81d601c401785f70055026e0a186bb00e1020e88085cb04fa1ad47a9825b061a031c36a4027804e148407681ad0059009e08e81ad0285008e17a80368033) (q (ReplayFast.packedGroup 6 0x9c0374017802a000400b897b0039005e00a80230002036c00090c7003e00140b685430a460054011800b05be017c1d483b71f6e22a475e81212005005601080030326003c00a800d004602bc00b85f7023a06240994017802a008c05786550fe2005c3e280fd08020062010c001002a008c00f90c709da017a00ac6b30002146c011800b0006007c00d82f1039636540148153219e37740028e9300ce0082006c001000602bc32a801f00ea008c09b85f7005a003c0158193001a00540a6851b0c021acc00d81d50d4100b6000802d0046036c0018001003e054c0228040805b000c01181370002007c03a814d0a1e003436580f511690036001800d000100ae0578003004604dc2fb8001003e01d432a817900560534287800d002900ae01580030046057400080ad004900ae00180a7015e008c09b85f70002003c0c8802b008202a4067402b800601e40c1814c804700ac011801c805700ac35980010086148400f815b22d6054c1e5402b804600040218521015e1954001801f0036054c2ff813b05e23a4c033804f008217e403b40238002010c00f90c7257e054c14b401581ea008a005c00b0002007c015801509e500ae000800b015e000c16f83350056010c99980db001a06dc17080050032069409380528057002c00090c700fa00e48de801f09da002c00180c8802b00540a9402980020096279801f02a50056000933309520052005c00b0002007c012813d023a1d6c0024025804a000c00780af0caa000400f80c300520034015803b005a0012015c029004a000400e800526de03cc0404029804a000c0578655001e064c0618807227a1fc43e2819f0e9a082c000801f01fa006c9d38ed1245a1a9c6ae92570b26106431b819b0e9e0b5a012c00b004a05d40018191001e02bc32a8001003e009c03a920f0009009e0ba800f015e195403540258006029c0c081108017000c0058191001e02bc32a8001003e05fc01280a700de04448b18665031209747eb811701650096005817f003202bc2ba80030322003c32a83d100ee0102010c001003e018c3ad812e8017000c0008043003e006c178802126de0094002800b0a6a150c755803722190096021815a8043006c07d401d800606ba00bc001003e04f44e481328017000400f813880074a8405e8001002625ec0098001003e349c00580150ba24e9c0578003030600d200ac0010ba2010c999823d238a0a4c098400b8026174405e8a108007000400f80510235000600e8003004202f40528001004a00542ed81cd1a39000601092a1053a02940578021017a038c00986b50182308475d800b002e05dc14b82850b96229443080f102c20004024866307ba00149ba827f004d005e01086b522a20f2c00980dd0b96000601080bd014a02bc0db80170d6a3aec00580c102c20004076802b0111005e01080bd009e0b8c0554003803a008405e80170026135c14b82890006159a00bc01d0042005c009802f005200142e5800100b6018a014c01d005e00440578021002e00c40a8818d001e0a5c83e82850f16012c0144031a5420082017c021005e4a84076402f805e008400985cb000100760108013059200740178031002202bc0768021017a03642e5816701e100c6010802f017a036400980e305c6174405780b7018d007601082c9003a00f401f8099029e390c274807f000a05b42a1805b200e383401880dd023100fe01080130b9600440578021002e0b2405e80f100ba022401f815121a21f1c3c9806520f9017605e80f1002202bc02e806300de051c00c405d802e001402dc4af0ac63eea01ec021017a0b240098019007a004400b80af000a15d421f85cb01e2182c0f080f9013500f60598099007a031a01ac0f1016602640b080eb050e0a9c07090d08063005c081811a803b195c01082c9002602f4060850d006a040c00e8031025e05dc34986d10b964f64078401d803200842608013017a016c2ff80dd0ba200149358093015e14b40db801d168a04949b1405b804202f428686570182016c05780050b8614b407892cb0cc6182c1e18d4705c604fa02dc021017a143432b82c90026161402d81b700e60a6c14285cb01e2182c7b580c5009d016e02d80d101e1016e693802080570b8c015814280a300c476e803a806b008400985cb000a03c42968efd0f1644f495a80188053195c21e86650d8100860148601006a00843598f7f017222ac99c8853012100b6170920e804300b401a80c100c2006c002802901423bac028825d0042172c02d402181c603043de88070ea61e7c946802080a300d400280290142180402880f101c603040308eeb015e016c4039235012a027402e4021808e00840a6405b81e2038c05780a305c2011c042805c80a303340164035805a006c002802901423bac05780c1001e064c01a920f007606bc03693ae806b00a40508eeb000a064c060800f010620343c980a1015e10fc08182471ad2129c0c0817b097a04da016c0290142001401a81931dd60304057820b00a203b48ff802c80a310fc02880ef030200c2028c00f050e47fc333807902be45542ba80de806b00a400280a11dd602bc30080ff006a011c0a680ef087e14b4143866700963d1a01ac0e3018201841709163100e203412e92350f26025404e8035087e063c099809f0c8500d606080ed06b6) (ReplayFast.packedGroup 5 0x55400586a3229635f42268023002d0026022801d040a00f4004401d803e0072004c2e115be1954071805722c60974004864d005607b202bc5f119ed0156003800d007a2a1c0158003004a002c00f80211735001e001860b000e006c02a80671511015600d802b000e000c02a800b004a055400f8ea9021a29fa02ac0030016000c00d802b000e182c0128155003e00845ce403b804a055400f80211731001e3058007000600ac012800b053e055401d801f00930084021403380ce04340158ea8800f000c14380490ae6001400380b1004a007c52a800b053e055417386630066041c15480b5132d012630580070162001457340338056104a003c2e1000a001a010c0670041001e30486130c22182c00386630066041412e8b5f008e1c8a019c02b00060a7c01281550016007c0028ac511160a1c086805d1d52048c15440078056184430986630caa15cc00380490006015c02a810700c2017401980590a521d4c96182a103c60cc401240578ae6198c02b805d050e0aa202cc7d30fa21d5c40e82ff0332470202bc05700b20a92024c0070caa15cc143866325861ce48ca40078ae6012401586110c26198c21d863900c6074c8ca80d30e7a1cec29481650fa21d5410882ff06d6016418c8471000e126c90b810f0049018e31c866300c60aa439e805d0fa2015c0b94063800610ec024802b00aa041c0308529093e0092019c03305fd01867f3803382c600ca02ec6d10e7620843aa86a903320bfa008c05d00210126024801080bf006c0aa4029821200a200bc0171471010602180e9009a0102007c00f02010006131800080bb0c0c000405b801e16a2029c00f14cd01460079462809f4d7c000404b89b20002024c6870001011e3568000808b003c6074043801e011a020c00f17c100fe00789b8807b003c178403b801e2a6a01cc00f182900de0078a98806b00042e78b990be22e72018c017146d00be00b89be805b005c4f5402b80021a240084029800600040088689004f002c00d81551d4e04b4885402582a60042011c155021a0d7c87e4021821a3aa200ec0110006054a00dd1af0001006600085cf1589005e0078082802b000426c84bc802300048d780108027063c56f4011800200442ea81548023000c0058068801f0394000400d8b920002005c01b00260bc400440058b9e0002001c5d50003000400f8003000a3fcc2e881b10b3a054c18940058006004400e80010006174401240038006005c00781790176001400680150046002c05786550002007c06d812706b2201c253818f0f2e11ec0a7400f802e000c0c8800f017600140068023015e1954000801f241e))) (q (ReplayFast.packedGroup 4 0x460008005007a017c0058011003e03a4750802b21fa0424013401f801e00f402f800b00362e3c033804d1d410046002801b008e00ac01140018036004400f8a871572001432b80010cce0b84289814915c9004602f800b006200140338011007a012c750403180be002c002803d0062019c7504031809a012200ec01d0061010600e8040806b007401a402d803a00b200cc01d0031008e00e8022805f00740174055803a016a025c01d0899012600e92d8808f00743a44043808e456a01ec01d06bd00e600e8042806700745584029803a2e2200bc01d002d008600e8b98803f00745634013803a29fa007c00703a646ec234881b0c6e2632004c5730d750006003800d001217fc300800115ca003c008c01d19690006004800d000e000c2ff802502aa002c009800106be012c22690fd00523a82004c00d00aa001c00480210022000c01281550016007c3518d7d002e03a423080228043001c0068003002700940aa800b003e004c0198043031e022a009c013006d00260048ae500722d749938529007a33c476e808f003e0082022c00b006500f657280110006341400780011969002600e800915ca008665a803d0022000c0aa800b004100f601c818f19e100260228009007a000c00e800b0056063c0248036808b007402380110006) (q (ReplayFast.packedGroup 3 0x1a8c002810d000e013c01e8041005643f2003c039021a00340028011007e00dc02a93f70cc6001c6ab4001801a017c005800100121a8c007804f002d003e02f800b0002002435185ff008600440c089c680130024012805f001617fc00786a300860054028401180be0112007c0050016006c0078011005600ea008c5ff01d215cc00780070cc6017c005801b0d461a9c02188191036014c3e087cf05821afc2c7400980be002c00d86a3000a17fc021802d003a00bc00380088003006c0008011000a007c00c8013008e00cc2b9866b000e372c91486a6803f006c33180070d4e003c40c8021005200d43e080fd1da1) (ReplayFast.packedGroup 0 0x6000402f800b0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36258 : (runProg 6 (evenMask 217) (s36258,get4 s36258 0) p36258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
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
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h29 h31 h63 h64 h74 h76 h80 h84 h90 h93 h94 h104 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36258 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R Z7273 u104 104),(R u1 Z6 1)⟩,⟨Z1046,Z4982,Z1046,Z1046⟩,⟨(R Z1973 u104 104),Z5623,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6656 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4150 u84 84),(R Z7601 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),(R (R Z5094 u84 84) u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2217,(R (R Z5728 u109 109) u117 117),Z2217,Z2217⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6817,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z444 12),Z4443,(R Z7776 u31 31),(R u12 Z444 12)⟩,⟨Z1637,Z5235,Z1637,Z1637⟩,⟨(R Z2321 u61 61),(R Z5864 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3475,Z6919,Z3475,Z3475⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4632 u109 109),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1808,Z5447,Z1808,Z1808⟩,⟨(R u121 Z2548 121),(R Z6260 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R Z7101 u74 74),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R Z7358 u28 28),(R u65 Z27 65)⟩,⟨Z1101,Z5002,Z1101,Z1101⟩,⟨(R u71 Z2018 71),Z5654,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6723,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z295,Z4206,(R Z7649 u28 28),Z295⟩,⟨Z1355,(R Z5128 u84 84),Z1355,Z1355⟩,⟨Z2239,Z5759,Z2239,Z2239⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6848 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4482 u109 109),(R Z7826 u104 104),(R u12 Z548 12)⟩,⟨(R u65 Z1689 65),(R Z5254 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2391 126),Z6000,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z6978,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z827 1),(R Z4679 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1836,(R Z5473 u109 109),Z1836,Z1836⟩,⟨(R Z2611 u122 122),Z6408,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3735,(R (R Z7138 u31 31) u74 74),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4078,(R Z7531 u31 31),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),Z5022,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z5674,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R Z6747 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4247,(R Z7707 u104 104),(R u71 Z327 71)⟩,⟨Z1389,(R (R Z5149 u84 84) u109 109),Z1389,Z1389⟩,⟨(R u12 Z2255 12),(R Z5789 u109 109),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3321,(R Z6869 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4531,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1735,(R Z5277 u109 109),Z1735,Z1735⟩,⟨Z2434,(R Z6068 u31 31),Z2434,Z2434⟩,⟨Z3579,(R Z7006 u31 31),Z3579,Z3579⟩⟩,⟨⟨Z897,(R (R Z4913 u84 84) u109 109),Z897,Z897⟩,⟨Z1876,(R Z5499 u117 117),Z1876,Z1876⟩,⟨Z2665,Z6484,Z2665,Z2665⟩,⟨Z3776,(R Z7162 u74 74),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4106 u117 117),(R Z7578 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1184,(R Z5047 u117 117),Z1184,Z1184⟩,⟨(R Z2183 u122 122),Z5700,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3022 57),Z6776,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4346,(R Z7744 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5174 u84 84) u117 117),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2282,(R (R Z5819 u109 109) u117 117),Z2282,Z2282⟩,⟨Z3380,(R (R Z6892 u31 31) u74 74),Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4592 u109 109),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1760,Z5301,Z1760,Z1760⟩,⟨Z2481,Z6188,Z2481,Z2481⟩,⟨Z3642,(R Z7049 u74 74),Z3642,Z3642⟩⟩,⟨⟨(R Z966 u84 84),(R Z4933 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1926,Z5602,Z1926,Z1926⟩,⟨Z2735,(R Z6560 u28 28),Z2735,Z2735⟩,⟨Z3823,(R Z7239 u31 31),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,Z7308,(R u1 Z13 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4986,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1977,(R (R Z5628 u109 109) u117 117),Z1977,Z1977⟩,⟨Z2825,(R Z6680 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z267,(R Z4162 u84 84),Z7612,Z267⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5098 u84 84) u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2222,(R Z5734 u117 117),Z2222,Z2222⟩,⟨(R u116 Z3117 116),Z6831,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z496 12),Z4451,(R Z7783 u31 31),(R u12 Z496 12)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5239 u109 109),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u62 Z2356 62),Z5950,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3500,Z6924,Z3500,Z3500⟩⟩,⟨⟨(R u16 Z774 16),(R Z4643 u109 109),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1816,Z5454,Z1816,Z1816⟩,⟨Z2579,Z6292,Z2579,Z2579⟩,⟨Z3696,(R Z7112 u74 74),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4050 u84 84),(R Z7491 u28 28),(R u65 Z31 65)⟩,⟨Z1108,Z5006,Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5658,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),(R Z6732 u74 74),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4214,Z7661,(R u7 Z314 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5132 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2243,(R (R Z5764 u109 109) u117 117),Z2243,Z2243⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6852 u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4490,Z7837,(R u16 (R u12 Z557 12) 16)⟩,⟨(R u65 Z1698 65),(R Z5260 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,(R Z6012 u104 104),Z2401,Z2401⟩,⟨Z3530,(R (R Z6992 u28 28) u31 31),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),Z4688,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1846,Z5479,Z1846,Z1846⟩,⟨(R Z2635 u52 52),Z6424,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3741,(R (R Z7142 u31 31) u74 74),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R Z7535 u31 31),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z5029 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z5680 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2960 121),Z6753,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4322,Z7719,(R u71 Z331 71)⟩,⟨(R u90 Z1421 90),(R (R Z5153 u84 84) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2259,(R Z5794 u109 109),Z2259,Z2259⟩,⟨Z3328,(R Z6874 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z656 16),Z4545,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1744,(R Z5281 u117 117),Z1744,Z1744⟩,⟨(R (R Z2451 u109 109) u127 127),Z6100,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3594,Z7023,Z3594,Z3594⟩⟩,⟨⟨Z909,(R (R Z4917 u84 84) u117 117),Z909,Z909⟩,⟨Z1894,Z5588,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6504,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3783,(R Z7178 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z164,Z4115,(R (R Z7588 u28 28) u31 31),Z164⟩,⟨Z1196,(R Z5060 u84 84),Z1196,Z1196⟩,⟨(R (R Z2188 u74 74) u122 122),Z5710,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u57 Z3032 57),Z6800,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4356 u117 117),(R Z7750 u28 28),(R u71 Z366 71)⟩,⟨(R u62 Z1516 62),(R Z5181 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2291 u76 76),(R Z5826 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3386,(R (R Z6896 u74 74) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),Z4603,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,Z5431,Z1764,Z1764⟩,⟨(R Z2503 u80 80),Z6204,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3649,(R Z7056 u74 74),Z3649,Z3649⟩⟩,⟨⟨Z971,Z4955,Z971,Z971⟩,⟨Z1931,Z5608,Z1931,Z1931⟩,⟨(R Z2743 u61 61),(R Z6580 u31 31),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3833,(R (R Z7252 u28 28) u104 104),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R Z7333 u28 28),(R u1 Z18 1)⟩,⟨Z1082,Z4992,Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z5634 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2842 63),Z6708,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z273,(R (R Z4176 u84 84) u117 117),Z7620,Z273⟩,⟨(R u121 Z1277 121),(R Z5118 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z5741,Z2226,Z2226⟩,⟨(R u62 Z3193 62),Z6835,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z535,Z4462,(R Z7793 u31 31),Z535⟩,⟨(R u1 Z1663 1),Z5245,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2364 62),Z5964,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3506,(R Z6950 u31 31),Z3506,Z3506⟩⟩,⟨⟨(R u16 Z778 16),Z4655,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1820,(R Z5460 u117 117),Z1820,Z1820⟩,⟨Z2585,(R Z6364 u28 28),Z2585,Z2585⟩,⟨Z3712,(R Z7124 u74 74),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,Z4055,Z7508,Z35⟩,⟨(R Z1123 u94 94),Z5012,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2052,(R Z5664 u109 109),Z2052,Z2052⟩,⟨(R u57 Z2940 57),(R (R Z6738 u28 28) u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4221 u109 109),(R (R Z7688 u28 28) u31 31),(R u71 Z318 71)⟩,⟨Z1370,(R Z5138 u84 84),Z1370,Z1370⟩,⟨Z2247,(R Z5770 u117 117),Z2247,Z2247⟩,⟨(R u126 Z3303 126),(R Z6858 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R Z4498 u117 117),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5264 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2409 63),(R Z6032 u74 74),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3547,(R (R Z6996 u28 28) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R Z4715 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1853,(R (R Z5484 u109 109) u117 117),Z1853,Z1853⟩,⟨(R u116 Z2643 116),Z6448,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3756,(R Z7152 u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R Z4092 u109 109),Z7553,Z88⟩,⟨(R u71 Z1167 71),(R Z5034 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,Z5687,Z2145,Z2145⟩,⟨(R (R u121 Z2964 121) u122 122),Z6757,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4332,(R (R Z7735 u28 28) u31 31),(R u7 Z335 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5163 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2269,Z5800,Z2269,Z2269⟩,⟨Z3339,Z6882,Z3339,Z3339⟩⟩,⟨⟨Z677,(R Z4560 u109 109),Z677,Z677⟩,⟨Z1751,(R Z5287 u109 109),Z1751,Z1751⟩,⟨Z2455,(R Z6120 u74 74),Z2455,Z2455⟩,⟨Z3614,(R Z7040 u74 74),Z3614,Z3614⟩⟩,⟨⟨Z924,Z4925,Z924,Z924⟩,⟨(R (R Z1918 u109 109) u117 117),Z5592,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6520,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3789,(R Z7206 u31 31),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4123 u84 84),(R (R Z7592 u28 28) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1206 u56 56),(R Z5064 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2200,Z5715,Z2200,Z2200⟩,⟨(R u121 Z3047 121),(R Z6808 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4426,(R (R Z7759 u28 28) u104 104),(R u1 Z392 1)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5210,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2299,Z5838,Z2299,Z2299⟩,⟨Z3427,Z6903,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z4614,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z5436,Z1788,Z1788⟩,⟨Z2507,Z6224,Z2507,Z2507⟩,⟨Z3658,(R Z7061 u74 74),Z3658,Z3658⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z4959,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1937,Z5612,Z1937,Z1937⟩,⟨(R u62 Z2777 62),(R Z6600 u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3840,(R Z7258 u31 31),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,Z7342,(R u65 Z22 65)⟩,⟨Z1088,Z4996,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5641,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6717,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z291,(R Z4184 u84 84),Z7637,Z291⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R Z5122 u84 84),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2233,Z5754,Z2233,Z2233⟩,⟨(R u126 Z3198 126),(R Z6842 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4473,(R Z7808 u104 104),(R Z543 u76 76)⟩,⟨(R u1 Z1674 1),(R Z5250 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2370,Z5984,Z2370,Z2370⟩,⟨Z3512,Z6965,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),Z4667,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,Z5467,Z1827,Z1827⟩,⟨Z2596,(R Z6384 u104 104),Z2596,Z2596⟩,⟨Z3718,(R (R (R Z7132 u28 28) u74 74) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4070,Z7518,(R u1 Z40 1)⟩,⟨(R Z1128 u94 94),Z5016,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2056 u56 56),(R Z5668 u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2947 57),(R Z6742 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4230,(R Z7699 u31 31),(R u71 Z322 71)⟩,⟨Z1375,(R Z5143 u84 84),Z1375,Z1375⟩,⟨(R u12 Z2251 12),Z5777,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3317,(R Z6864 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z621,(R Z4523 u109 109),Z621,Z621⟩,⟨Z1724,Z5271,Z1724,Z1724⟩,⟨(R u63 Z2417 63),Z6052,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3574,(R Z7002 u31 31),Z3574,Z3574⟩⟩,⟨⟨Z877,(R Z4908 u84 84),Z877,Z877⟩,⟨(R u116 Z1860 116),(R Z5490 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2647 116),Z6468,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3761,(R Z7157 u74 74),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4098,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,Z5693,Z2161,Z2161⟩,⟨Z3018,Z6761,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4340 u109 109),(R (R Z7740 u28 28) u31 31),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩,⟨Z2274,Z5809,Z2274,Z2274⟩,⟨Z3372,(R Z6888 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4575 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1756,(R Z5294 u117 117),Z1756,Z1756⟩,⟨(R u16 Z2463 16),(R Z6168 u74 74),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3620,(R Z7045 u74 74),Z3620,Z3620⟩⟩,⟨⟨Z942,(R Z4929 u109 109),Z942,Z942⟩,⟨(R (R Z1922 u109 109) u117 117),Z5598,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2723,(R Z6544 u28 28),Z2723,Z2723⟩,⟨Z3805,Z7224,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4141 u84 84),(R Z7597 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5071 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2209,Z5723,Z2209,Z2209⟩,⟨(R u121 Z3060 121),Z6812,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4435,(R Z7770 u31 31),(R u65 Z428 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5215,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2316 u61 61),Z5845,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3443,Z6909,Z3443,Z3443⟩⟩,⟨⟨(R Z754 u80 80),(R Z4623 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1793,Z5443,Z1793,Z1793⟩,⟨(R u121 Z2535 121),Z6245,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R Z7088 u74 74),Z3668,Z3668⟩⟩,⟨⟨Z1023,Z4964,Z1023,Z1023⟩,⟨Z1957,Z5618,Z1957,Z1957⟩,⟨(R u62 Z2790 62),(R Z6636 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3860,Z7265,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7275,(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R Z4983 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1974 u104 104),(R Z5625 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2815 126),Z6664,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4154 u84 84),Z7606,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5095 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2219,(R Z5730 u109 109),Z2219,Z2219⟩,⟨(R (R Z3094 u28 28) u64 64),Z6818,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4446,(R (R Z7777 u31 31) u104 104),(R u12 Z453 12)⟩,⟨Z1650,Z5236,Z1650,Z1650⟩,⟨Z2348,Z5874,Z2348,Z2348⟩,⟨Z3489,Z6920,Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z4635 u109 109) u117 117),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1813,Z5448,Z1813,Z1813⟩,⟨(R Z2556 u117 117),Z6268,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R Z7103 u74 74),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3903 u84 84),(R Z7359 u28 28),(R u65 Z28 65)⟩,⟨Z1102,Z5003,Z1102,Z1102⟩,⟨(R u71 Z2019 71),(R Z5655 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6725,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z296,Z4208,(R Z7654 u31 31),Z296⟩,⟨Z1361,(R Z5129 u84 84),Z1361,Z1361⟩,⟨Z2240,(R Z5761 u109 109),Z2240,Z2240⟩,⟨(R u63 Z3228 63),(R Z6849 u31 31),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4483 u109 109),Z7827,(R u16 (R u12 Z551 12) 16)⟩,⟨(R u65 Z1692 65),Z5256,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2393 126),Z6004,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3525,(R Z6983 u31 31),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z828 1),(R Z4680 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1839 u52 52),Z5474,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2613,(R Z6412 u28 28),Z2613,Z2613⟩,⟨Z3737,(R (R Z7139 u31 31) u74 74),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R Z7532 u31 31),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z5024,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),Z5675,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z6750,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,Z7708,(R u71 Z328 71)⟩,⟨Z1390,(R Z5150 u84 84),Z1390,Z1390⟩,⟨Z2256,(R Z5790 u109 109),Z2256,Z2256⟩,⟨Z3322,Z6870,Z3322,Z3322⟩⟩,⟨⟨Z652,Z4535,Z652,Z652⟩,⟨Z1739,Z5278,Z1739,Z1739⟩,⟨(R (R Z2448 u109 109) u127 127),Z6076,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3589,Z7010,Z3589,Z3589⟩⟩,⟨⟨(R u90 Z899 90),(R Z4914 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1879,Z5501,Z1879,Z1879⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6492,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3778,(R (R Z7163 u74 74) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z141,(R Z4108 u117 117),Z7581,Z141⟩,⟨Z1187,Z5049,Z1187,Z1187⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z5703 u117 117),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6794,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4347,(R Z7745 u28 28),(R u7 Z344 7)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5176 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2285,(R Z5821 u109 109),Z2285,Z2285⟩,⟨Z3382,(R Z6893 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4594,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1761,(R Z5303 u117 117),Z1761,Z1761⟩,⟨Z2486,Z6192,Z2486,Z2486⟩,⟨Z3644,(R Z7050 u74 74),Z3644,Z3644⟩⟩,⟨⟨(R Z967 u84 84),Z4935,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1927,Z5603,Z1927,Z1927⟩,⟨Z2738,(R Z6568 u28 28),Z2738,Z2738⟩,⟨Z3824,Z7244,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,Z7314,(R u1 Z14 1)⟩,⟨Z1076,(R Z4987 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z5630 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),(R Z6688 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z268,(R Z4165 u84 84),(R Z7613 u104 104),Z268⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5100 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2223,Z5736,Z2223,Z2223⟩,⟨(R Z3120 u122 122),Z6832,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4454 u117 117),(R (R Z7787 u31 31) u104 104),(R u12 Z499 12)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5240,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u62 Z2358 62),Z5956,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z4644 u109 109),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1817,(R Z5456 u109 109),Z1817,Z1817⟩,⟨(R Z2581 u52 52),Z6352,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3707,(R (R Z7119 u31 31) u74 74),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4052 u84 84),Z7494,(R u65 Z32 65)⟩,⟨Z1114,Z5007,Z1114,Z1114⟩,⟨Z2035,(R Z5659 u117 117),Z2035,Z2035⟩,⟨(R u57 Z2936 57),(R Z6734 u74 74),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4216,Z7667,(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R Z5133 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2244,(R Z5766 u109 109),Z2244,Z2244⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6853 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),Z4491,Z7839,(R u16 (R u12 Z559 12) 16)⟩,⟨(R u65 Z1700 65),Z5261,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,Z6016,Z2402,Z2402⟩,⟨Z3531,(R Z6993 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),(R Z4695 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1847 116),(R Z5481 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2637 u52 52),Z6428,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3742,(R Z7145 u74 74),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4087,Z7542,(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R Z5030 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R Z5681 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),(R Z6754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4324,(R Z7723 u104 104),(R u71 Z332 71)⟩,⟨(R u90 Z1424 90),(R Z5155 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u12 Z2260 12),Z5796,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3331,(R Z6875 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z657,Z4547,Z657,Z657⟩,⟨Z1746,Z5283,Z1746,Z1746⟩,⟨(R Z2452 u127 127),(R Z6104 u74 74),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3595,Z7024,Z3595,Z3595⟩⟩,⟨⟨(R u90 Z910 90),(R Z4919 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1895,Z5589,Z1895,Z1895⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6508,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3784,(R Z7179 u31 31),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4116,(R Z7589 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1199,(R Z5061 u84 84),Z1199,Z1199⟩,⟨Z2189,Z5711,Z2189,Z2189⟩,⟨(R u57 Z3033 57),(R Z6801 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4363,(R Z7751 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨(R u62 Z1520 62),(R Z5185 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2292 u76 76),(R (R Z5828 u109 109) u117 117),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3388,(R Z6897 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4604,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨(R (R Z2504 u80 80) u104 104),Z6208,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3651,(R (R Z7058 u28 28) u74 74),Z3651,Z3651⟩⟩,⟨⟨Z973,Z4956,Z973,Z973⟩,⟨Z1933,(R Z5609 u109 109),Z1933,Z1933⟩,⟨(R Z2744 u61 61),(R (R Z6584 u31 31) u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3835,(R Z7253 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,Z7337,(R u65 Z19 65)⟩,⟨Z1083,Z4993,Z1083,Z1083⟩,⟨(R u7 Z1990 7),Z5636,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2843 63),(R Z6713 u74 74),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z287,(R Z4181 u84 84),(R Z7623 u104 104),Z287⟩,⟨(R u90 Z1316 90),(R (R Z5119 u84 84) u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2228,Z5745,Z2228,Z2228⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6839 u28 28) u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z538,Z4463,(R Z7798 u104 104),Z538⟩,⟨(R u1 Z1666 1),Z5247,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2365 62),Z5968,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3508,Z6955,Z3508,Z3508⟩⟩,⟨⟨(R u16 Z782 16),(R Z4659 u117 117),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1822,Z5462,Z1822,Z1822⟩,⟨(R Z2586 u52 52),(R Z6368 u31 31),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3713,(R (R (R Z7128 u28 28) u31 31) u74 74),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,Z7511,(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),(R Z5013 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2053 u56 56),Z5665,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2941 57),(R (R Z6739 u31 31) u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4224 u109 109),(R Z7691 u28 28),(R u71 Z319 71)⟩,⟨Z1372,(R (R Z5140 u84 84) u109 109),Z1372,Z1372⟩,⟨Z2248,Z5772,Z2248,Z2248⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6859,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z606,Z4506,Z606,Z606⟩,⟨Z1706,Z5266,Z1706,Z1706⟩,⟨(R u63 Z2411 63),Z6036,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3550,(R Z6997 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R Z4716 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1854 116),(R Z5486 u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2644 116),Z6452,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3757,(R (R Z7153 u74 74) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4094,(R Z7557 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z5036,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,Z5688,Z2147,Z2147⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6758,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4334,(R (R (R Z7736 u28 28) u31 31) u104 104),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u29 Z1455 29),(R (R Z5165 u84 84) u109 109),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2270,Z5802,Z2270,Z2270⟩,⟨Z3341,(R Z6884 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z687,Z4562,Z687,Z687⟩,⟨Z1752,(R (R Z5288 u109 109) u117 117),Z1752,Z1752⟩,⟨(R u16 Z2458 16),(R Z6124 u74 74),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3615,(R Z7042 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z926,Z4926,Z926,Z926⟩,⟨(R Z1919 u109 109),Z5593,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2706 116),Z6524,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3792,(R Z7217 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4124 u84 84),(R Z7593 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1207 u56 56),(R (R Z5065 u84 84) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2204,Z5718,Z2204,Z2204⟩,⟨(R u121 Z3048 121),(R Z6809 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4430,(R Z7763 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5211,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2302,(R Z5839 u117 117),Z2302,Z2302⟩,⟨Z3430,Z6905,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),Z4615,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1789,Z5437,Z1789,Z1789⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7062 u74 74),Z3663,Z3663⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z4960,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1948,(R Z5613 u117 117),Z1948,Z1948⟩,⟨(R u62 Z2780 62),(R Z6612 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3854,(R Z7259 u31 31),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,Z7347,(R u65 Z23 65)⟩,⟨Z1098,Z4997,Z1098,Z1098⟩,⟨(R u7 Z1996 7),Z5645,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6718,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z292,Z4194,Z7639,Z292⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5123 u84 84) u117 117),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2236,Z5755,Z2236,Z2236⟩,⟨(R u126 Z3201 126),(R (R Z6843 u28 28) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4474,Z7814,(R Z544 u76 76)⟩,⟨(R u1 Z1675 1),Z5251,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2386 126),Z5988,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,(R Z6972 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z821 1),Z4668,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1829,Z5468,Z1829,Z1829⟩,⟨(R u116 Z2598 116),Z6392,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3719,(R (R Z7133 u28 28) u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4071,(R (R Z7522 u28 28) u31 31),(R u1 Z41 1)⟩,⟨Z1129,(R Z5017 u117 117),Z1129,Z1129⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6743 u74 74) u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4236,(R (R Z7700 u31 31) u104 104),(R u71 Z324 71)⟩,⟨Z1377,(R (R Z5144 u84 84) u117 117),Z1377,Z1377⟩,⟨(R u12 Z2252 12),(R Z5779 u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3318,Z6865,Z3318,Z3318⟩⟩,⟨⟨(R Z646 u93 93),(R Z4524 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1726,Z5272,Z1726,Z1726⟩,⟨(R u63 Z2420 63),Z6056,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3575,(R Z7003 u31 31),Z3575,Z3575⟩⟩,⟨⟨(R Z885 u26 26),(R Z4909 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 Z1864 116),Z5492,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2649 116),Z6472,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3762,(R (R Z7158 u74 74) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,Z7572,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z5042,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2162,(R Z5694 u117 117),Z2162,Z2162⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6763,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R Z7741 u28 28),(R u7 Z340 7)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z5170 u84 84) u109 109),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩,⟨Z2276,(R Z5812 u117 117),Z2276,Z2276⟩,⟨Z3373,(R Z6889 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4583,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1757,Z5296,Z1757,Z1757⟩,⟨(R u16 Z2467 16),Z6172,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3632,(R Z7046 u74 74),Z3632,Z3632⟩⟩,⟨⟨Z943,Z4930,Z943,Z943⟩,⟨(R (R Z1923 u109 109) u117 117),Z5599,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2725,(R Z6548 u28 28),Z2725,Z2725⟩,⟨Z3806,Z7227,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4142 u84 84),(R Z7598 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R Z5089 u84 84),Z1222,Z1222⟩,⟨Z2210,(R Z5725 u109 109),Z2210,Z2210⟩,⟨(R Z3069 u127 127),(R Z6813 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4438 u109 109),(R (R Z7771 u31 31) u104 104),(R u65 Z430 65)⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨(R Z2318 u61 61),(R Z5848 u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3446,Z6911,Z3446,Z3446⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z4624 u109 109),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1796,Z5444,Z1796,Z1796⟩,⟨(R u121 Z2541 121),Z6248,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3671,(R (R Z7097 u28 28) u74 74),Z3671,Z3671⟩⟩,⟨⟨(R u29 Z1032 29),Z4979,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1968,Z5619,Z1968,Z1968⟩,⟨(R u62 Z2792 62),Z6640,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3861,Z7266,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R Z7278 u104 104),(R u1 Z11 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4984,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1975,(R Z5626 u109 109),Z1975,Z1975⟩,⟨(R u126 Z2816 126),Z6672,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4157 u84 84) u109 109),(R Z7607 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R Z5096 u84 84),Z1235,Z1235⟩,⟨Z2220,Z5732,Z2220,Z2220⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6823,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z455 12),Z4447,(R Z7778 u31 31),(R u12 Z455 12)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5237,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u62 Z2351 62),Z5886,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3491,(R Z6922 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4636 u109 109) u117 117),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1814,(R Z5450 u117 117),Z1814,Z1814⟩,⟨Z2560,Z6272,Z2560,Z2560⟩,⟨Z3690,(R (R Z7108 u28 28) u74 74),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3939,(R Z7364 u31 31),(R u65 Z29 65)⟩,⟨Z1103,(R Z5004 u109 109),Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z5656,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6726 u104 104),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨Z297,Z4210,(R Z7656 u31 31),Z297⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5130 u84 84) u109 109),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2241,(R Z5762 u109 109),Z2241,Z2241⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6850 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),Z4486,Z7829,(R u16 (R u12 Z553 12) 16)⟩,⟨(R u65 Z1694 65),Z5258,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2394 126),Z6005,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,Z6986,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),Z4686,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1842 u52 52),Z5475,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2632,(R Z6416 u31 31),Z2632,Z2632⟩,⟨Z3738,(R (R (R Z7140 u31 31) u74 74) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4082,(R Z7533 u31 31),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z5025 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z5676 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),Z6751,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4318,Z7712,(R u71 Z329 71)⟩,⟨Z1391,(R Z5151 u84 84),Z1391,Z1391⟩,⟨(R u12 Z2257 12),(R Z5791 u109 109),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3324,Z6871,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z653 16),(R Z4539 u117 117),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1740,Z5279,Z1740,Z1740⟩,⟨(R Z2449 u109 109),Z6080,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3591,Z7016,Z3591,Z3591⟩⟩,⟨⟨(R u90 Z907 90),(R Z4915 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1885,(R Z5504 u117 117),Z1885,Z1885⟩,⟨(R u116 Z2694 116),(R Z6496 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3780,(R Z7167 u74 74),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4113,Z7582,(R u12 Z159 12)⟩,⟨Z1193,(R Z5052 u117 117),Z1193,Z1193⟩,⟨(R (R Z2186 u74 74) u122 122),Z5708,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6795,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R Z7748 u28 28),(R u71 Z361 71)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5178 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2289,(R Z5823 u109 109),Z2289,Z2289⟩,⟨Z3384,(R Z6894 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4595,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1762,Z5305,Z1762,Z1762⟩,⟨(R Z2501 u104 104),(R Z6196 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3645,(R Z7054 u74 74),Z3645,Z3645⟩⟩,⟨⟨(R Z968 u84 84),Z4953,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,(R Z5604 u117 117),Z1928,Z1928⟩,⟨(R Z2740 u61 61),(R Z6572 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3825,(R (R Z7248 u28 28) u31 31),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R Z7322 u28 28),(R u1 Z16 1)⟩,⟨Z1077,Z4989,Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5632,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,Z6692,Z2838,Z2838⟩⟩,⟨⟨Z269,(R Z4166 u84 84),(R Z7618 u104 104),Z269⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5115 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2224,Z5738,Z2224,Z2224⟩,⟨(R u62 Z3191 62),Z6833,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4455 u117 117),(R (R Z7788 u31 31) u104 104),(R u12 Z503 12)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5241,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u62 Z2360 62),(R Z5957 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,Z6926,Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z4650,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1818,Z5457,Z1818,Z1818⟩,⟨(R Z2582 u52 52),Z6356,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3708,(R Z7121 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4053,Z7495,(R u65 Z33 65)⟩,⟨Z1118,(R Z5008 u117 117),Z1118,Z1118⟩,⟨Z2041,Z5661,Z2041,Z2041⟩,⟨(R u57 Z2937 57),(R Z6735 u74 74),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4218,(R Z7673 u104 104),(R u7 Z316 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5134 u84 84) u117 117),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2245,Z5768,Z2245,Z2245⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6856,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),Z4494,(R Z7845 u104 104),(R u16 (R u12 Z564 12) 16)⟩,⟨(R u65 Z1701 65),Z5262,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2404 63),Z6020,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3534,(R Z6994 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),Z4703,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z5482 u109 109),Z1848,Z1848⟩,⟨(R u116 Z2640 116),(R Z6432 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3752,(R Z7146 u74 74),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R Z7547 u104 104),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R Z5031 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u109 109),(R (R Z5683 u109 109) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2962 121),(R Z6755 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4328,(R (R Z7733 u28 28) u31 31),(R u71 Z333 71)⟩,⟨Z1427,(R Z5159 u84 84),Z1427,Z1427⟩,⟨(R u12 Z2261 12),Z5797,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3333,(R Z6877 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z663 16),Z4548,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1749,(R Z5285 u109 109),Z1749,Z1749⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6108 u74 74),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3596,Z7031,Z3596,Z3596⟩⟩,⟨⟨(R Z913 u84 84),Z4922,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R Z5590 u109 109),Z1897,Z1897⟩,⟨(R u116 Z2700 116),Z6512,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3786,Z7203,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4121 u84 84),(R Z7590 u28 28),(R Z190 u84 84)⟩,⟨Z1203,(R Z5062 u84 84),Z1203,Z1203⟩,⟨Z2194,Z5712,Z2194,Z2194⟩,⟨(R u57 Z3034 57),Z6802,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,Z4364,(R (R Z7754 u28 28) u104 104),Z387⟩,⟨Z1584,(R (R Z5188 u84 84) u117 117),Z1584,Z1584⟩,⟨(R Z2293 u76 76),(R Z5830 u109 109),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3390,(R Z6898 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R Z4607 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,Z5434,Z1773,Z1773⟩,⟨(R (R Z2505 u80 80) u104 104),Z6212,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3653,(R (R Z7059 u31 31) u74 74),Z3653,Z3653⟩⟩,⟨⟨Z976,Z4957,Z976,Z976⟩,⟨Z1934,Z5610,Z1934,Z1934⟩,⟨(R Z2745 u61 61),(R Z6588 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3837,(R Z7254 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R Z7338 u104 104),(R u65 Z20 65)⟩,⟨Z1086,(R Z4994 u109 109),Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z5638,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2848 u56 56),Z6714,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z288,(R Z4182 u84 84),Z7627,Z288⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5120 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2230,(R Z5748 u117 117),Z2230,Z2230⟩,⟨(R u126 Z3195 126),(R Z6840 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4464,Z7799,(R Z540 u76 76)⟩,⟨(R u1 Z1669 1),Z5248,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 Z2367 62),Z5976,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3509,(R Z6961 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z811,(R Z4660 u117 117),Z811,Z811⟩,⟨Z1823,(R Z5465 u109 109),Z1823,Z1823⟩,⟨(R u116 Z2589 116),Z6376,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3715,(R (R Z7130 u28 28) u74 74),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4062,Z7515,(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),Z5014,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2054 u56 56),Z5666,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2945 57),(R Z6740 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4226,(R Z7697 u31 31),(R u71 Z320 71)⟩,⟨Z1373,(R Z5141 u84 84),Z1373,Z1373⟩,⟨(R u12 Z2249 12),Z5774,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6860,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u29 Z609 29),Z4508,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1712,(R Z5269 u109 109),Z1712,Z1712⟩,⟨(R u63 Z2413 63),Z6040,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3551,(R Z6998 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),(R Z4904 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1858 116),Z5488,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2645 116),(R Z6456 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3759,(R Z7154 u74 74),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4095,Z7561,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),Z5037,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,(R Z5689 u117 117),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6759 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4336,(R (R Z7737 u28 28) u31 31),(R u7 Z337 7)⟩,⟨(R u29 Z1464 29),(R (R Z5166 u84 84) u109 109),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2271,Z5805,Z2271,Z2271⟩,⟨Z3351,(R Z6885 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z4570,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1753,(R Z5290 u109 109),Z1753,Z1753⟩,⟨Z2459,(R (R Z6132 u28 28) u74 74),Z2459,Z2459⟩,⟨Z3616,(R (R Z7043 u28 28) u74 74),Z3616,Z3616⟩⟩,⟨⟨Z938,Z4927,Z938,Z938⟩,⟨(R Z1920 u117 117),(R Z5594 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6532,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3801,(R Z7218 u31 31),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z194,(R Z4130 u84 84),(R Z7594 u28 28),Z194⟩,⟨(R Z1208 u56 56),(R Z5067 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2206,Z5719,Z2206,Z2206⟩,⟨(R u121 Z3058 121),Z6810,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4431,(R Z7767 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5212,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2308,Z5841,Z2308,Z2308⟩,⟨Z3437,Z6906,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z749 71),Z4616,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,(R Z5439 u117 117),Z1790,Z1790⟩,⟨(R u57 Z2512 57),Z6240,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,(R Z7064 u74 74),Z3665,Z3665⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z4961,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1949,Z5615,Z1949,Z1949⟩,⟨(R u62 Z2781 62),Z6616,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3858,(R (R Z7260 u31 31) u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R Z7356 u28 28),(R u65 Z25 65)⟩,⟨Z1099,(R Z4998 u117 117),Z1099,Z1099⟩,⟨(R u7 Z1997 7),(R Z5648 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6719,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z293,Z4196,(R (R Z7643 u28 28) u31 31),Z293⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5125 u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2237,Z5756,Z2237,Z2237⟩,⟨(R u126 Z3202 126),(R Z6844 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z545,Z4475,Z7822,Z545⟩,⟨(R u1 Z1677 1),Z5252,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2388 126),(R Z5992 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z6973 u31 31),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),Z4674,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z5469 u117 117),Z1831,Z1831⟩,⟨(R u116 Z2599 116),Z6400,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3722,(R (R Z7134 u28 28) u74 74),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4074,(R Z7525 u28 28),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z5019,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z5672 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),(R Z6744 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4240 u117 117),(R Z7701 u31 31),(R u71 Z325 71)⟩,⟨Z1384,(R Z5146 u84 84),Z1384,Z1384⟩,⟨Z2253,Z5781,Z2253,Z2253⟩,⟨Z3319,Z6866,Z3319,Z3319⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4526,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1729,(R Z5273 u117 117),Z1729,Z1729⟩,⟨Z2423,Z6057,Z2423,Z2423⟩,⟨Z3577,(R (R Z7004 u31 31) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R Z888 u26 26),(R Z4910 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1866 u104 104),(R Z5495 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2655,(R Z6476 u104 104),Z2655,Z2655⟩,⟨Z3763,(R Z7159 u74 74),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,Z7574,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R Z5043 u117 117),Z1182,Z1182⟩,⟨Z2164,Z5696,Z2164,Z2164⟩,⟨(R u57 Z3020 57),(R Z6770 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4343,(R Z7742 u28 28),(R u7 Z341 7)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5172 u84 84),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2279,(R Z5817 u109 109),Z2279,Z2279⟩,⟨Z3375,(R Z6890 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),Z4584,(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1758,Z5298,Z1758,Z1758⟩,⟨(R u16 Z2472 16),Z6180,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3633,(R Z7047 u74 74),Z3633,Z3633⟩⟩,⟨⟨Z958,Z4931,Z958,Z958⟩,⟨Z1924,(R Z5600 u109 109),Z1924,Z1924⟩,⟨Z2726,(R (R Z6552 u28 28) u104 104),Z2726,Z2726⟩,⟨Z3808,(R Z7229 u31 31),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4143 u84 84),(R Z7599 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5090 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2212,(R Z5726 u109 109),Z2212,Z2212⟩,⟨Z3071,Z6814,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R Z4439 u109 109),(R Z7772 u31 31),(R u65 Z431 65)⟩,⟨(R u16 Z1620 16),(R Z5218 u117 117),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2319 u61 61),Z5855,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3458,(R Z6912 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u16 Z761 16),(R Z4627 u109 109),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1799,Z5445,Z1799,Z1799⟩,⟨(R u121 Z2542 121),Z6252,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R (R Z7098 u31 31) u74 74),Z3672,Z3672⟩⟩,⟨⟨(R u29 Z1038 29),Z4980,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1971 u104 104),Z5620,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6644,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3862,(R Z7267 u104 104),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3873,Z7287,(R u1 Z12 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4985,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1976 u104 104),(R Z5627 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2818 126),(R Z6676 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z247,(R (R Z4158 u84 84) u109 109),Z7608,Z247⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5097 u84 84),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2221,Z5733,Z2221,Z2221⟩,⟨(R u116 Z3106 116),Z6828,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z493,Z4450,(R (R Z7782 u31 31) u104 104),Z493⟩,⟨(R Z1654 u94 94),Z5238,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2354 62),(R Z5918 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3498,(R Z6923 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R u16 Z773 16),(R Z4641 u109 109),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1815,Z5452,Z1815,Z1815⟩,⟨Z2566,Z6284,Z2566,Z2566⟩,⟨Z3691,(R (R Z7109 u31 31) u74 74),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3947,(R Z7366 u31 31),(R u65 Z30 65)⟩,⟨Z1105,Z5005,Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z5657,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2933 57),(R Z6731 u74 74),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z298,Z4212,(R Z7659 u31 31),Z298⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5131 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2242,(R Z5763 u109 109),Z2242,Z2242⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6851 u31 31) u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4489,(R Z7834 u104 104),(R u12 Z555 12)⟩,⟨(R u65 Z1695 65),Z5259,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2396 u109 109),Z6008,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3528,Z6988,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),Z4687,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u52 52),Z5476,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2634 u52 52),Z6420,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,(R (R Z7141 u31 31) u74 74),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R (R Z7534 u31 31) u104 104),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),Z5027,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5678,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z6752,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4319,(R Z7718 u104 104),(R u71 Z330 71)⟩,⟨Z1393,(R Z5152 u84 84),Z1393,Z1393⟩,⟨(R u12 Z2258 12),(R (R Z5792 u109 109) u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3326,Z6873,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z654 16),(R Z4540 u117 117),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1743,Z5280,Z1743,Z1743⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6084 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3593,(R Z7022 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u90 Z908 90),(R Z4916 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1893,Z5587,Z1893,Z1893⟩,⟨(R u116 Z2695 116),(R Z6500 u31 31),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3782,Z7176,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4114,Z7584,(R u12 Z161 12)⟩,⟨Z1194,(R Z5058 u84 84),Z1194,Z1194⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5709 u109 109),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6799,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4351,(R (R Z7749 u28 28) u104 104),(R u71 Z363 71)⟩,⟨(R u62 Z1515 62),(R (R Z5179 u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2290 u76 76),(R (R Z5824 u109 109) u117 117),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3385,(R Z6895 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),Z4602,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,(R Z5308 u117 117),Z1763,Z1763⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6200 u31 31),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3647,(R Z7055 u74 74),Z3647,Z3647⟩⟩,⟨⟨Z969,Z4954,Z969,Z969⟩,⟨Z1930,Z5606,Z1930,Z1930⟩,⟨(R Z2741 u61 61),(R Z6576 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3830,(R Z7250 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3877,Z7326,(R u1 Z17 1)⟩,⟨Z1079,Z4991,Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z5633,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2840 63),Z6700,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z270,(R Z4170 u84 84),Z7619,Z270⟩,⟨(R u121 Z1276 121),(R Z5117 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,(R Z5739 u117 117),Z2225,Z2225⟩,⟨(R u62 Z3192 62),(R Z6834 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z519,(R Z4456 u117 117),(R Z7791 u31 31),Z519⟩,⟨Z1659,(R Z5243 u117 117),Z1659,Z1659⟩,⟨(R u62 Z2362 62),(R Z5960 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,Z6928,Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z4654,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1819,Z5458,Z1819,Z1819⟩,⟨(R Z2584 u52 52),Z6360,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3710,(R Z7122 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4054,Z7497,(R u65 Z34 65)⟩,⟨Z1121,Z5010,Z1121,Z1121⟩,⟨Z2048,Z5663,Z2048,Z2048⟩,⟨(R u57 Z2939 57),(R Z6737 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4220,Z7674,(R u7 Z317 7)⟩,⟨Z1369,(R Z5136 u84 84),Z1369,Z1369⟩,⟨(R u12 Z2246 12),Z5769,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3302 126),Z6857,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4495,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1703 65),Z5263,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2407 63),Z6028,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3545,(R Z6995 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),(R Z4713 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1852 116),(R Z5483 u109 109),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2642 116),Z6440,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3754,(R Z7148 u74 74),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4091 u109 109),Z7548,(R Z87 u74 74)⟩,⟨(R u71 Z1165 71),(R (R Z5032 u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z5685 u109 109),Z2136,Z2136⟩,⟨(R u121 Z2963 121),Z6756,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,Z4330,(R (R Z7734 u28 28) u31 31),Z334⟩,⟨(R u90 Z1433 90),(R Z5160 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2262 12),(R Z5798 u117 117),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3337,Z6878,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z667 16),(R Z4559 u109 109),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1750,(R Z5286 u109 109),Z1750,Z1750⟩,⟨Z2454,(R Z6116 u74 74),Z2454,Z2454⟩,⟨Z3613,(R Z7037 u74 74),Z3613,Z3613⟩⟩,⟨⟨Z917,Z4924,Z917,Z917⟩,⟨Z1898,Z5591,Z1898,Z1898⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6516 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3787,Z7204,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4122 u84 84),(R Z7591 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1205 u56 56),(R Z5063 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,(R Z5713 u117 117),Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z6806,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4422,(R Z7756 u28 28),(R u1 Z389 1)⟩,⟨(R Z1600 u93 93),Z5209,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2294 u76 76),(R (R Z5833 u109 109) u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3425,(R Z6900 u74 74),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R Z4608 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,(R Z5435 u109 109),Z1787,Z1787⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6216 u104 104),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3656,(R Z7060 u74 74),Z3656,Z3656⟩⟩,⟨⟨Z982,(R Z4958 u109 109),Z982,Z982⟩,⟨Z1936,Z5611,Z1936,Z1936⟩,⟨Z2772,(R Z6592 u31 31),Z2772,Z2772⟩,⟨Z3839,(R Z7257 u31 31),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,Z7340,(R u65 Z21 65)⟩,⟨Z1087,Z4995,Z1087,Z1087⟩,⟨(R u7 Z1993 7),(R Z5639 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2857 120),Z6715,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z289,(R Z4183 u84 84),(R Z7634 u31 31),Z289⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5121 u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2232,(R Z5753 u109 109),Z2232,Z2232⟩,⟨(R u126 Z3197 126),(R Z6841 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4470,Z7802,(R Z541 u76 76)⟩,⟨(R u1 Z1672 1),Z5249,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2368 62),Z5980,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3510,(R Z6962 u31 31),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z814 1),Z4666,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z5466,Z1825,Z1825⟩,⟨(R u116 Z2590 116),Z6380,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3716,(R (R Z7131 u28 28) u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,Z7516,(R u1 Z39 1)⟩,⟨(R Z1127 u94 94),Z5015,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2055 u56 56),Z5667,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2946 57),(R Z6741 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4228,(R Z7698 u31 31),(R u71 Z321 71)⟩,⟨Z1374,(R Z5142 u84 84),Z1374,Z1374⟩,⟨Z2250,(R Z5775 u117 117),Z2250,Z2250⟩,⟨(R u126 Z3306 126),Z6863,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u29 Z615 29),Z4516,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1723,Z5270,Z1723,Z1723⟩,⟨(R u63 Z2415 63),Z6048,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3572,(R Z7001 u31 31),Z3572,Z3572⟩⟩,⟨⟨Z864,(R Z4906 u84 84),Z864,Z864⟩,⟨Z1859,Z5489,Z1859,Z1859⟩,⟨(R u116 Z2646 116),(R Z6460 u31 31),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3760,(R Z7155 u74 74),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4096,Z7563,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5038 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2159,Z5691,Z2159,Z2159⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6760,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4339 u109 109),(R (R Z7738 u28 28) u31 31),(R u7 Z338 7)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z5167 u84 84) u109 109),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩,⟨Z2273,(R Z5807 u117 117),Z2273,Z2273⟩,⟨Z3353,(R Z6887 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),Z4571,(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1755,Z5292,Z1755,Z1755⟩,⟨(R u16 Z2461 16),(R (R Z6136 u31 31) u74 74),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3619,(R (R Z7044 u31 31) u74 74),Z3619,Z3619⟩⟩,⟨⟨Z940,Z4928,Z940,Z940⟩,⟨(R (R Z1921 u109 109) u117 117),Z5596,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6536 u28 28) u31 31),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3803,Z7221,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4138 u84 84),(R Z7596 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5069 u84 84) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2207,(R Z5721 u117 117),Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z6811,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4434,(R Z7769 u31 31),(R u65 Z427 65)⟩,⟨(R Z1604 u127 127),(R Z5214 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2310,(R Z5843 u117 117),Z2310,Z2310⟩,⟨Z3441,(R Z6908 u31 31),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4622 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,Z5441,Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z6244,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3666,(R (R Z7086 u31 31) u74 74),Z3666,Z3666⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z4962 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1950,(R Z5617 u109 109),Z1950,Z1950⟩,⟨(R u62 Z2789 62),Z6632,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3859,(R Z7261 u31 31),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R (R Z7357 u28 28) u104 104),(R u65 Z26 65)⟩,⟨Z1100,Z5000,Z1100,Z1100⟩,⟨(R u71 Z2016 71),Z5653,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6720,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z294,Z4203,(R Z7646 u28 28),Z294⟩,⟨Z1341,(R Z5127 u84 84),Z1341,Z1341⟩,⟨Z2238,(R Z5757 u117 117),Z2238,Z2238⟩,⟨(R u126 Z3207 126),(R Z6845 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4478,(R Z7823 u104 104),(R u16 (R u12 Z547 12) 16)⟩,⟨(R u1 Z1678 1),Z5253,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2390 126),(R Z5996 u31 31),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z6976,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z825 1),Z4675,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1833,Z5471,Z1833,Z1833⟩,⟨(R u116 Z2602 116),Z6404,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3733,(R (R Z7137 u31 31) u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4076,(R (R Z7526 u28 28) u104 104),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R Z5021 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5673,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),(R Z6745 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4246,Z7706,(R u71 Z326 71)⟩,⟨Z1386,(R Z5148 u84 84),Z1386,Z1386⟩,⟨Z2254,(R Z5784 u117 117),Z2254,Z2254⟩,⟨Z3320,Z6868,Z3320,Z3320⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4528,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1734,Z5275,Z1734,Z1734⟩,⟨Z2432,Z6060,Z2432,Z2432⟩,⟨Z3578,(R Z7005 u31 31),Z3578,Z3578⟩⟩,⟨⟨(R u90 Z895 90),(R Z4911 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨Z2658,Z6477,Z2658,Z2658⟩,⟨Z3775,(R Z7160 u74 74),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4105 u117 117),Z7577,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1183,Z5045,Z1183,Z1183⟩,⟨Z2173,(R Z5698 u117 117),Z2173,Z2173⟩,⟨(R u57 Z3021 57),Z6773,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4344,(R (R Z7743 u28 28) u104 104),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z5173 u84 84),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,⟨Z2280,(R Z5818 u109 109),Z2280,Z2280⟩,⟨Z3378,(R (R Z6891 u28 28) u74 74),Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z4590 u109 109),Z705,Z705⟩,⟨Z1759,(R Z5299 u117 117),Z1759,Z1759⟩,⟨(R Z2475 u64 64),Z6184,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3635,(R (R Z7048 u74 74) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R Z964 u84 84),Z4932,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1925,Z5601,Z1925,Z1925⟩,⟨Z2729,(R Z6556 u28 28),Z2729,Z2729⟩,⟨Z3809,Z7232,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4146 u84 84),(R (R Z7600 u31 31) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5092 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2216,(R Z5727 u109 109),Z2216,Z2216⟩,⟨(R (R Z3092 u52 52) u64 64),Z6815,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z436 u74 74),Z4442,(R Z7775 u31 31),(R Z436 u74 74)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5220,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2320 u61 61),(R Z5858 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3469,Z6918,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R Z4631 u109 109),(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1805,(R Z5446 u109 109),Z1805,Z1805⟩,⟨(R u121 Z2547 121),(R Z6256 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z7100 u74 74),Z3675,Z3675⟩⟩,⟨⟨(R u29 Z1041 29),Z4981,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R Z1972 u104 104),(R Z5621 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6652,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3863,Z7268,Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36258 ok36258)
