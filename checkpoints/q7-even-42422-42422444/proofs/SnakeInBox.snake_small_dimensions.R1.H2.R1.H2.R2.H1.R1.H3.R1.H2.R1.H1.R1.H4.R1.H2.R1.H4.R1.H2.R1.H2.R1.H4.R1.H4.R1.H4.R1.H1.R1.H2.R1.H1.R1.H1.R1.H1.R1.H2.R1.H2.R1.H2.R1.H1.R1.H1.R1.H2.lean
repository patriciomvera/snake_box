import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s20502 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 15033204832) (lf 548869) (lf 548869)) (node (lf 33538393350187) (lf 7969786150348663422988) (lf 33538393350187) (lf 33538393350187)) (lf 9076798002144061571270) (lf 1376395)) (node (node (lf 112711552966797) (lf 1130494775867523092) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 1071965570347876384) (lf 99517816152213) (lf 99517816152213)) (lf 61029808136231) (lf 1474728)) (node (node (lf 1237015) (lf 1130522264866586662) (lf 1237015) (lf 1237015)) (lf 5704884293) (lf 2007253) (lf 1491124)) (node (node (lf 12819095703) (lf 5682263782215928414216) (lf 12819095703) (lf 12819095703)) (lf 6376005711) (lf 3522881) (lf 123157785346106))) (node (node (node (lf 1335443) (lf 7114375268) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 882787994900365334) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 136903762043093) (lf 12482723847)) (node (node (lf 1433735) (lf 1130512368188047382) (lf 1433735) (lf 1433735)) (node (lf 11584834534455804051498) (lf 7969849220534656024624) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 7584211051) (lf 2031784)) (node (node (lf 729111) (lf 1130507971886301232) (lf 729111) (lf 729111)) (lf 113263053914246) (lf 2056413) (lf 1008923976355545174)) (node (node (lf 15235113123) (lf 855758700152094728) (lf 15235113123) (lf 15235113123)) (lf 16040714439) (lf 3473761) (lf 954875277900152908))) (node (node (node (lf 13221666949) (lf 1130485978969063432) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 7305793441184017317910) (lf 11745452199) (lf 11745452199)) (lf 123710025162959) (lf 16644104294)) (node (node (lf 5436219409) (lf 1130517866014703642) (lf 5436219409) (lf 5436219409)) (node (lf 105015911309487) (lf 7969930293024530235454) (lf 105015911309487) (lf 105015911309487)) (lf 202317723467824) (lf 7527109346167288709164)) (node (node (lf 102815008792731) (lf 1130512371275055172) (lf 102815008792731) (lf 102815008792731)) (lf 1663051) (lf 3482023) (lf 12483739706)) (node (node (lf 6715398561535624495238) (lf 8781505937789120135176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1080987069898670284) (lf 3211631) (lf 117661971955796))) (node (node (node (lf 92368641532038) (lf 1130488178260787212) (lf 92368641532038) (lf 92368641532038)) (node (lf 797232803100295312) (lf 1071950177184858144) (lf 797232803100295312) (lf 797232803100295312)) (lf 1013431976714764496) (lf 10469818396)) (node (node (lf 14161191059) (lf 138004682096672) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 8781623065464292442182) (lf 5033730115) (lf 5033730115)) (lf 679987) (lf 117659287601196)) (node (node (lf 990878240020267148) (lf 1130534361910591562) (lf 990878240020267148) (lf 990878240020267148)) (lf 114912724082885) (lf 3162407) (lf 16107618416)) (node (node (lf 1044928033423917192) (lf 7305577262904345001996) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 119311307530389) (lf 3391869) (lf 136353669742676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 835684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 675621310113693716) (lf 33538393350181) (lf 33538393350181)) (lf 1777753) (lf 11543085063)) (node (node (lf 7527046286980976582794) (lf 1130511268542185492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134152566636692) (lf 7969759141945038684196) (lf 134152566636692) (lf 134152566636692)) (lf 16644964585) (lf 102265856540730)) (node (node (lf 963857191810515078) (lf 1130500274902138922) (lf 963857191810515078) (lf 963857191810515078)) (lf 55531042021381) (lf 7986798679) (lf 102266661814330)) (node (node (lf 270365) (lf 7969660047360073564168) (lf 270365) (lf 270365)) (lf 7449731147) (lf 3457353) (lf 131953878499386))) (node (node (node (lf 872488965) (lf 131948912394342) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 999881586956828694) (lf 4228259887) (lf 4228259887)) (lf 136354006221012) (lf 102261695397895)) (node (node (lf 1695919) (lf 1130525562327777302) (lf 1695919) (lf 1695919)) (node (lf 1126004372998078618) (lf 1044953872617635888) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7449960495) (lf 131952670539878)) (node (node (lf 729109) (lf 1130517867491098672) (lf 729109) (lf 729109)) (lf 5973270597) (lf 7986733119) (lf 1474660)) (node (node (lf 99517413499043) (lf 972852292208558088) (lf 99517413499043) (lf 99517413499043)) (lf 6510223437) (lf 3391845) (lf 117661435084876))) (node (node (node (lf 581639) (lf 1130496974085505032) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 7674737329858134196246) (lf 16040452263) (lf 16040452263)) (lf 123160269275294) (lf 774711505353801756)) (node (node (lf 11879456905) (lf 1130534358689366042) (lf 11879456905) (lf 11879456905)) (node (lf 105015844126878) (lf 8191327250706466537534) (lf 105015844126878) (lf 105015844126878)) (lf 132507191877809) (lf 837764095402262572)) (node (node (lf 837756402579759242) (lf 1130525565414785092) (lf 837756402579759242) (lf 837756402579759242)) (lf 12175328513094792527882) (lf 3293453) (lf 136351925583930)) (node (node (lf 97318121824421) (lf 7969876220142187741192) (lf 97318121824421) (lf 97318121824421)) (lf 1080987069898653840) (lf 3408241) (lf 8855401042256591503444))) (node (node (node (lf 614411) (lf 1130496974353940492) (lf 614411) (lf 614411)) (node (lf 1080961228892078224) (lf 882809985133166624) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 123709823844560) (lf 85769021341724)) (node (node (lf 12013756563) (lf 1130507971080994852) (lf 12013756563) (lf 12013756563)) (lf 13356277955) (lf 2023651) (lf 11543560236)) (node (node (lf 2214846487) (lf 1130525566756962392) (lf 2214846487) (lf 2214846487)) (lf 114912724033677) (lf 3309863) (lf 12214681700)) (node (node (lf 58827831877675) (lf 6493929530858903093260) (lf 58827831877675) (lf 58827831877675)) (lf 9003002018649834406036) (lf 3506557) (lf 1080980466318524500)))) (node (node (node (node (lf 1335429) (lf 868454) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 7231817312605183361044) (lf 97318390292645) (lf 97318390292645)) (lf 6510288983) (lf 116560447463508)) (node (node (lf 1187975) (lf 1130534358286712852) (lf 1187975) (lf 1187975)) (node (lf 1107989974220161174) (lf 7231979452087373643814) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1630363545429098570) (lf 1008922876038611028)) (node (node (lf 2214780949) (lf 1130512369530224682) (lf 2214780949) (lf 2214780949)) (lf 954875284410613892) (lf 136905775456473) (lf 1008918478797406284)) (node (node (lf 2617548835) (lf 7305586267904576503816) (lf 2617548835) (lf 2617548835)) (lf 14027448523) (lf 3391829) (lf 136351924912186))) (node (node (node (lf 9463472261) (lf 137998776573974) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 6494019608349008805910) (lf 7449468971) (lf 7449468971)) (lf 15101305037) (lf 14362402902)) (node (node (lf 2214731789) (lf 1130493676758532122) (lf 2214731789) (lf 2214731789)) (node (lf 4094124077) (lf 7969876249829001691198) (lf 4094124077) (lf 4094124077)) (lf 131957436039342) (lf 837768498280611884)) (node (node (lf 729097) (lf 1130511271360757822) (lf 729097) (lf 729097)) (lf 5973270537) (lf 210014640521278) (lf 2031796)) (node (node (lf 774711505958748292) (lf 7231916385199915925512) (lf 774711505958748292) (lf 774711505958748292)) (lf 6510223377) (lf 3359079) (lf 13691076684))) (node (node (node (lf 1630343) (lf 1130514566271811592) (lf 1630343) (lf 1630343)) (node (lf 62125695672337) (lf 1044949472826228758) (lf 62125695672337) (lf 62125695672337)) (lf 53332690018385) (lf 837769596718497820)) (node (node (lf 1812111379) (lf 138001460477984) (lf 1812111379) (lf 1812111379)) (node (lf 516145) (lf 1044943978355015748) (lf 516145) (lf 516145)) (lf 132506789224625) (lf 1116994973712465964)) (node (node (lf 18143888236565) (lf 1130522267014070342) (lf 18143888236565) (lf 18143888236565)) (lf 113263389532298) (lf 3260687) (lf 14228570196)) (node (node (lf 128104984289447) (lf 1044943974328483848) (lf 128104984289447) (lf 128104984289447)) (lf 14295916691) (lf 3506545) (lf 14227947604))) (node (node (node (lf 1663115) (lf 1130512367516958732) (lf 1663115) (lf 1663115)) (node (lf 12550840499) (lf 999903577189629984) (lf 12550840499) (lf 12550840499)) (lf 7181492323) (lf 954857690277511212)) (node (node (lf 117110136283283) (lf 1130534359360454692) (lf 117110136283283) (lf 117110136283283)) (lf 13624729795) (lf 2056371) (lf 1008900881645305900)) (node (node (lf 4228112411) (lf 138004683096174) (lf 4228112411) (lf 4228112411)) (lf 8117504253868195217548) (lf 3391789) (lf 136355549462640)) (node (node (lf 90068884532267569981440010) (lf 7010456379322219577356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 52232641372183) (lf 3408255) (lf 14362165334)))) (node (node (node (node (lf 1597575) (lf 2031722) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 891794094777696276) (lf 792728653582860428) (lf 792728653582860428)) (lf 6510288981) (lf 12214919268)) (node (node (lf 1302667) (lf 1130496975025029142) (lf 1302667) (lf 1302667)) (node (lf 1531963) (lf 1044939578563608618) (lf 1531963) (lf 1531963)) (lf 15906480301) (lf 117659019296854)) (node (node (lf 270359) (lf 1130525563669954602) (lf 270359) (lf 270359)) (lf 1630279) (lf 136905574121688) (lf 116560313008212)) (node (node (lf 11208532131) (lf 1044917586049024008) (lf 11208532131) (lf 11208532131)) (lf 13893198023) (lf 3277151) (lf 1080966172667363386))) (node (node (node (lf 10000375941) (lf 138001997799494) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 7674701301061115166742) (lf 11879702699) (lf 11879702699)) (lf 14832738461) (lf 868359)) (node (node (lf 3288473609) (lf 1130507970409906202) (lf 3288473609) (lf 3288473609)) (node (lf 4094009373) (lf 7674737351848366751806) (lf 4094009373) (lf 4094009373)) (lf 62129856716849) (lf 98967590060076)) (node (node (lf 85231410240267290920763402) (lf 1130522266477199422) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 5973352457) (lf 3252619) (lf 16644472934)) (node (node (lf 10847144907794593103878) (lf 7231979435594699227144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 132506252353741) (lf 3359083) (lf 112157300392012))) (node (node (node (lf 756683911430455428) (lf 138004279656456) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 132503030849705) (lf 7231979445490303877146) (lf 132503030849705) (lf 132503030849705)) (lf 1585320401457315872) (lf 7822257242551085383708)) (node (node (lf 5570256915) (lf 138002668584992) (lf 5570256915) (lf 5570256915)) (node (lf 499745) (lf 1071984267817238596) (lf 499745) (lf 499745)) (lf 1085498367650955440) (lf 116559775957036)) (node (node (lf 86322065875085) (lf 1130517869235929162) (lf 86322065875085) (lf 86322065875085)) (lf 44535388921925) (lf 3162395) (lf 1080980471016194132)) (node (node (lf 128104447385737) (lf 1044953869933281288) (lf 128104447385737) (lf 128104447385737)) (lf 12544308436063486623812) (lf 3449251) (lf 1008922871877861460))) (node (node (node (lf 81000833945388945089052676) (lf 1130534357749841932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 936856480001851424) (lf 12282388643) (lf 12282388643)) (lf 1603336999258325028) (lf 1080958479844114476)) (node (node (lf 117110136283269) (lf 1130511269750145062) (lf 117110136283269) (lf 117110136283269)) (lf 15235375299) (lf 9224480056518695862450) (lf 136350985404460)) (node (node (lf 6375858207) (lf 7231754255613330292744) (lf 6375858207) (lf 6375858207)) (lf 8707854109071898083468) (lf 3211569) (lf 954865382295502906)) (node (node (lf 837764100167843978) (lf 882782497342226444) (lf 837764100167843978) (lf 837764100167843978)) (lf 135804250415303) (lf 102263909990407) (lf 1117015867252277334))))) (node (node (node (node (node (lf 286739) (lf 15033253984) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 7231979437793722482700) (lf 26941055131661) (lf 26941055131661)) (lf 9076798002144061571222) (lf 11275124747)) (node (node (lf 6346382602072256233604) (lf 1130496974890811412) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134152566751396) (lf 127557308121120) (lf 134152566751396) (lf 134152566751396)) (lf 13208400242012121219142) (lf 123157383282784)) (node (node (lf 10256777031044682629126) (lf 1130525563401519142) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 6778626117) (lf 2007221) (lf 12215287914)) (node (node (lf 14966579351) (lf 666607513789169672) (lf 14966579351) (lf 14966579351)) (lf 7449747535) (lf 3547567) (lf 12483067962))) (node (node (node (lf 1597587) (lf 16643833956) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 891795194289324054) (lf 1433647) (lf 1433647)) (lf 136904298930391) (lf 12483387450)) (node (node (lf 1695879) (lf 1130514567211335702) (lf 1695879) (lf 1695879)) (node (lf 11584834534455804051482) (lf 7305793455477668479024) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 7584211047) (lf 123156577435744)) (node (node (lf 2214764553) (lf 1130511270421233712) (lf 2214764553) (lf 2214764553)) (lf 117661100425350) (lf 1941725) (lf 117659824603222)) (node (node (lf 1351717) (lf 882780298318970888) (lf 1351717) (lf 1351717)) (lf 16040845519) (lf 3490145) (lf 954875278302806092))) (node (node (node (lf 73735) (lf 1130488177992351752) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 7453367393773962166294) (lf 12819226795) (lf 12819226795)) (lf 123710025162911) (lf 16644104298)) (node (node (lf 9731940489) (lf 1130522264061280282) (lf 9731940489) (lf 9731940489)) (node (lf 105015911309471) (lf 8191291221909447508030) (lf 105015911309471) (lf 105015911309471)) (lf 132507192107241) (lf 7822257251347178405932)) (node (node (lf 102814874558611) (lf 1130514570298343492) (lf 102814874558611) (lf 102814874558611)) (lf 12175202411205714526218) (lf 3383707) (lf 102266796015674)) (node (node (lf 783718705347707014) (lf 7305793433487435923464) (lf 783718705347707014) (lf 783718705347707014)) (lf 1008921229322190992) (lf 3244399) (lf 8265105231896812109908))) (node (node (node (lf 106507) (lf 137998104789004) (lf 106507) (lf 106507)) (node (lf 1080961229026328744) (lf 855780690384781344) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 123709958095064) (lf 10469851164)) (node (node (lf 10403111059) (lf 1130494776941264932) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 1044953874765119568) (lf 5033746499) (lf 5033746499)) (lf 13651122103079349665842) (lf 1117010366875484204)) (node (node (lf 120956816359564) (lf 1130525566220091472) (lf 120956816359564) (lf 120956816359564)) (lf 130306155323595) (lf 3211559) (lf 2031798)) (node (node (lf 1044931881915957384) (lf 1044916486805815308) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 121510599237781) (lf 3416479) (lf 116555346919508)))) (node (node (node (node (lf 1106053) (lf 868452) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 7010438369321756573716) (lf 26941055082509) (lf 26941055082509)) (lf 53332287348821) (lf 11543085067)) (node (node (lf 7527046286980775231620) (lf 1130512368053829652) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642742935) (lf 7969786163542802956324) (lf 105015642742935) (lf 105015642742935)) (lf 16108036264) (lf 963882481718313036)) (node (node (lf 963870385950048390) (lf 855777395541000234) (lf 963870385950048390) (lf 963870385950048390)) (lf 117111747289283) (lf 16712130775) (lf 102266661847098)) (node (node (lf 6509830161) (lf 675614713043927048) (lf 6509830161) (lf 6509830161)) (lf 6375989319) (lf 3490121) (lf 16644522042))) (node (node (node (lf 2483101701) (lf 16643866726) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 127553415413782) (lf 7449485359) (lf 7449485359)) (lf 136354476007638) (lf 102261695397899)) (node (node (lf 7600842271574581133446) (lf 138004279771158) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1126004372998013082) (lf 7305793463174249873470) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 110620845065368920025317422) (lf 16644374630)) (node (node (lf 270345) (lf 1130522265537675312) (lf 270345) (lf 270345)) (lf 4765294601) (lf 7449862207) (lf 1474662)) (node (node (lf 99517413531813) (lf 999873890375434248) (lf 99517413531813) (lf 99517413531813)) (lf 7583965261) (lf 3424613) (lf 8265105227498765598796))) (node (node (node (lf 1122439) (lf 1130500272620437512) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 7969885235038023893014) (lf 16040583343) (lf 16040583343)) (lf 1008928926440472734) (lf 1008898685977493532)) (node (node (lf 14026940553) (lf 137999715434528) (lf 14026940553) (lf 14026940553)) (node (lf 105015575691422) (lf 1071984267414585406) (lf 105015575691422) (lf 105015575691422)) (lf 132507057856721) (lf 837764095536480300)) (node (node (lf 837755303000948874) (lf 1130534361507938372) (lf 837755303000948874) (lf 837755303000948874)) (lf 113813212455107) (lf 3162383) (lf 954875283403079756)) (node (node (lf 92919941079177) (lf 1044942874816839688) (lf 92919941079177) (lf 92919941079177)) (lf 5839167571) (lf 3441009) (lf 1117010369559838804))) (node (node (node (lf 1155211) (lf 1130500272888872972) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 891817184522125344) (lf 1466419) (lf 1466419)) (lf 1859683) (lf 98967590600748)) (node (node (lf 1220629) (lf 1130512369127571492) (lf 1220629) (lf 1220629)) (lf 13624713411) (lf 2023635) (lf 11543593004)) (node (node (lf 4228128799) (lf 1130534362850115672) (lf 4228128799) (lf 4228128799)) (lf 130306155323533) (lf 3195179) (lf 131953610063972)) (node (node (lf 58827831894059) (lf 7231799293808627335180) (lf 58827831894059) (lf 58827831894059)) (lf 9002984002601856041108) (lf 3539325) (lf 136353669791828)))) (node (node (node (node (lf 1597573) (lf 16107044966) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 7305604288900155785236) (lf 97318390292621) (lf 97318390292621)) (lf 6510288983) (lf 117659959091286)) (node (node (lf 1302673) (lf 1130488178931875862) (lf 1302673) (lf 1302673)) (node (lf 1107986125593821334) (lf 7969786166841337839658) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1630363545429098538) (lf 1080980470076670036)) (node (node (lf 1543675913) (lf 1130514568553513002) (lf 1543675913) (lf 1543675913)) (lf 112163408068740) (lf 136905708437736) (lf 14228553812)) (node (node (lf 2885984291) (lf 7674521149379438624776) (lf 2885984291) (lf 2885984291)) (lf 14027448519) (lf 3424597) (lf 102261695758394))) (node (node (node (lf 10000343173) (lf 137999045009434) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 7010555464011580047382) (lf 4228243495) (lf 4228243495)) (lf 15101304989) (lf 136353804247126)) (node (node (lf 3288473613) (lf 1130494776270176282) (lf 3288473613) (lf 3288473613)) (node (lf 4094124061) (lf 8191237178713918963774) (lf 4094124061) (lf 4094124061)) (lf 131957436039342) (lf 954862088592457772)) (node (node (lf 1269787) (lf 1130512370872401982) (lf 1269787) (lf 1269787)) (lf 5973352517) (lf 3187075) (lf 123157382742112)) (node (node (lf 810742502000967812) (lf 7305703361494888349704) (lf 810742502000967812) (lf 810742502000967812)) (lf 123709085573325) (lf 3408231) (lf 131955086458956))) (node (node (node (lf 1122313) (lf 1130517864806744072) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795126800) (lf 855768595756744730) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 53332690018337) (lf 12215091228)) (node (node (lf 3422724115) (lf 138001863180320) (lf 3422724115) (lf 3422724115)) (node (lf 516129) (lf 7969930296323065118788) (lf 516129) (lf 516129)) (lf 1085498367919587536) (lf 7822338316140471222316)) (node (node (lf 18143888236557) (lf 1130525565549002822) (lf 18143888236557) (lf 18143888236557)) (lf 112163810721930) (lf 3293455) (lf 1008922876978135124)) (node (node (lf 128104447402121) (lf 7674755336560062316552) (lf 128104447402121) (lf 128104447402121)) (lf 14430134467) (lf 3359091) (lf 131955623329876))) (node (node (node (lf 1155085) (lf 1130514566540247052) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 127556100014112) (lf 12148170915) (lf 12148170915)) (lf 15235301538) (lf 1008900885806055468)) (node (node (lf 99516339626117) (lf 1130496976098770982) (lf 99516339626117) (lf 99516339626117)) (lf 14161600707) (lf 1859795) (lf 136350985388076)) (node (node (lf 6375596059) (lf 5460866824533992112136) (lf 6375596059) (lf 6375596059)) (lf 8707800064226900869260) (lf 3457325) (lf 7822338323837052616762)) (node (node (lf 6862972516324592599178) (lf 7231817308207136849932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 119311441748167) (lf 3473791) (lf 131955757547606)))) (node (node (node (node (lf 1204363) (lf 16644964464) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907620) (lf 7231979442191768993812) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 729173) (lf 12214919270)) (node (node (lf 1433739) (lf 1130500273559961622) (lf 1433739) (lf 1433739)) (node (lf 33539064422427) (lf 8781505956480817807402) (lf 33539064422427) (lf 33539064422427)) (lf 131957301805228) (lf 1376356)) (node (node (lf 5972959255) (lf 138004279935018) (lf 5972959255) (lf 5972959255)) (lf 6912925767) (lf 2056379) (lf 1080980470881976404)) (node (node (lf 11476967587) (lf 8781325793804024987656) (lf 11476967587) (lf 11476967587)) (lf 14966972619) (lf 3318163) (lf 136351924961338))) (node (node (node (lf 11074117765) (lf 138002668888144) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 8191210135125922136086) (lf 11879702695) (lf 11879702695)) (lf 1826911) (lf 1138794)) (node (node (lf 5435957257) (lf 1130511268944838682) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 1044943977952362558) (lf 1564735) (lf 1564735)) (lf 202317723713616) (lf 1080962878159061036)) (node (node (lf 10404098780955983101962) (lf 1130525565012131902) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1477229061658427460) (lf 3260675) (lf 16644472938)) (node (node (lf 1324114368627269638) (lf 7305766411889671651336) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 123709085556881) (lf 3391851) (lf 136353132871756))) (node (node (node (lf 79174032212100) (lf 1130534357481406472) (lf 79174032212100) (lf 79174032212100)) (node (lf 132503030833321) (lf 792723697592205344) (lf 132503030833321) (lf 132503030833321)) (lf 1585320401054597152) (lf 102265050841116)) (node (node (lf 10134659219) (lf 138003205521440) (lf 10134659219) (lf 10134659219)) (node (lf 401441) (lf 7969930297422576746566) (lf 401441) (lf 401441)) (lf 1085497268139327664) (lf 8265096202707324796972)) (node (node (lf 86321998758028) (lf 1130522267282505802) (lf 86321998758028) (lf 86321998758028)) (lf 44535388921869) (lf 3195163) (lf 14362787926)) (node (node (lf 128104984289417) (lf 666609712812425228) (lf 128104984289417) (lf 128104984289417)) (lf 12544308436063486623764) (lf 3187075) (lf 1117015867118059604))) (node (node (node (lf 81000834017446539126980612) (lf 1130485979774369812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1071964470836232224) (lf 12282388627) (lf 12282388627)) (lf 13134604253569890156580) (lf 102266662355002)) (node (node (lf 954848892909928580) (lf 1130512369261789222) (lf 954848892909928580) (lf 954848892909928580)) (lf 8338874188302428700867) (lf 958565) (lf 1080958476085968940)) (node (node (lf 10671579287) (lf 7453115184498247565320) (lf 10671579287) (lf 10671579287)) (lf 1695823) (lf 3277107) (lf 1117009268303364154)) (node (node (lf 837765199679471754) (lf 891789696731185164) (lf 837765199679471754) (lf 837765199679471754)) (lf 119311441649815) (lf 10470121500) (lf 136353803960406))))) (node (node (node (node (node (lf 548883) (lf 131956428636256) (lf 548883) (lf 548883)) (node (lf 33538124898341) (lf 7453340366678639755276) (lf 33538124898341) (lf 33538124898341)) (lf 9076770979996205891734) (lf 11275395178)) (node (node (lf 7526974222789667537028) (lf 1130500273425743892) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152566751380) (lf 999917870841004064) (lf 134152566751380) (lf 134152566751380)) (lf 13208400238163494748198) (lf 1491112)) (node (node (lf 118209782210711) (lf 138004279902246) (lf 118209782210711) (lf 118209782210711)) (lf 6778691653) (lf 974951) (lf 954865387664212026)) (node (node (lf 14966841503) (lf 7010429355525432049672) (lf 14966841503) (lf 14966841503)) (lf 5302214727) (lf 3227975) (lf 12483084346))) (node (node (node (lf 1597603) (lf 16643866724) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 936831191234117654) (lf 3288719403) (lf 3288719403)) (lf 136904298930389) (lf 1008908577555300359)) (node (node (lf 1433759) (lf 1130517865746268182) (lf 1433759) (lf 1433759)) (node (lf 11584834534455803985946) (lf 7674728336952530599984) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 7449960551) (lf 1080987067146436704)) (node (node (lf 270357) (lf 1130512369932877872) (lf 270357) (lf 270357)) (lf 117661570228358) (lf 137455329968348) (lf 1080981570393604182)) (node (node (lf 1315075282931302404) (lf 891787497707929608) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 8781650092566125297862) (lf 3514795) (lf 8855392030659290234956))) (node (node (node (lf 188423) (lf 137997836353544) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 7674728322658879438870) (lf 16040452267) (lf 16040452267)) (lf 123160269340878) (lf 16644137066)) (node (node (lf 11879456909) (lf 1130525562596212762) (lf 11879456909) (lf 11879456909)) (node (lf 105015844192430) (lf 1044949475510583358) (lf 105015844192430) (lf 105015844192430)) (lf 132507192074449) (lf 102266124582956)) (node (node (lf 6862900449933387776138) (lf 1130517868833275972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 99740291179273090748661770) (lf 3178765) (lf 102266796032058)) (node (node (lf 819750800968704134) (lf 7453367386077380771848) (lf 819750800968704134) (lf 819750800968704134)) (lf 1080978823360118928) (lf 3285391) (lf 963886875335639124))) (node (node (node (lf 221195) (lf 1130493675819008012) (lf 221195) (lf 221195)) (node (lf 1080961229026328720) (lf 972874282441244704) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 123709958095056) (lf 16644276252)) (node (node (lf 12013723795) (lf 1130496975964553252) (lf 12013723795) (lf 12013723795)) (node (lf 5570650179) (lf 1071984269159415896) (lf 5570650179) (lf 5570650179)) (lf 2056437) (lf 123156845821996)) (node (node (lf 1302559) (lf 138004280246352) (lf 1302559) (lf 1302559)) (lf 114912724082829) (lf 3227943) (lf 123157516943456)) (node (node (lf 1044931881915941000) (lf 6051207673089068548108) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 119311307415701) (lf 3441021) (lf 1080980466318491732)))) (node (node (node (node (lf 1138821) (lf 16107044964) (lf 1138821) (lf 1138821)) (node (lf 11068316686594672508964) (lf 7674521155976508391444) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 5973401685) (lf 136350985674796)) (node (node (lf 81605370723245044590002182) (lf 1130514567077117972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 855784546461073558) (lf 7231979450987862016036) (lf 855784546461073558) (lf 855784546461073558)) (lf 61030076604459) (lf 13691584588)) (node (node (lf 963870386419851398) (lf 1130507971483648042) (lf 963870386419851398) (lf 963870386419851398)) (lf 117111747289221) (lf 16712130743) (lf 1080966177230815290)) (node (node (lf 794657) (lf 7010438362724686807048) (lf 794657) (lf 794657)) (lf 7449731143) (lf 3195211) (lf 1008908578226700346))) (node (node (node (lf 4630585349) (lf 136355548889190) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 6272631657866327261206) (lf 3154468903) (lf 3154468903)) (lf 136354476007636) (lf 136351925231674)) (node (node (lf 1187857) (lf 1130534358420930582) (lf 1187857) (lf 1187857)) (node (lf 1126002723126591642) (lf 7453367415764194721854) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16108085454) (lf 131952670539882)) (node (node (lf 5972959241) (lf 1130525564072607792) (lf 5972959241) (lf 5972959241)) (lf 5973352519) (lf 210014640652382) (lf 1474666)) (node (node (lf 99517145063557) (lf 127552475889672) (lf 99517145063557) (lf 99517145063557)) (lf 62128917192781) (lf 3457381) (lf 1117010369022967884))) (node (node (node (lf 1237127) (lf 1130507969201946632) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 1044943975268007958) (lf 1450033) (lf 1450033)) (lf 122609909481630) (lf 6862963500321660567580)) (node (node (lf 14027202705) (lf 138000118136864) (lf 14027202705) (lf 14027202705)) (node (lf 860289795624386718) (lf 7674737355146901635140) (lf 860289795624386718) (lf 860289795624386718)) (lf 132507057856689) (lf 837764095804915756)) (node (node (lf 837756402512576650) (lf 1130514570432561222) (lf 837756402512576650) (lf 837756402512576650)) (lf 927853687049044106) (lf 3211535) (lf 112162400665676)) (node (node (lf 128104447402149) (lf 7674737322161552801800) (lf 128104447402149) (lf 128104447402149)) (lf 14430150867) (lf 3457393) (lf 14227898452))) (node (node (node (lf 1269899) (lf 1130507969470382092) (lf 1269899) (lf 1269899)) (node (lf 1378133375235407890) (lf 936853181466918944) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 6913040483) (lf 837764099965665324)) (node (node (lf 5704491029) (lf 1130514568150859812) (lf 5704491029) (lf 5704491029)) (lf 14161584323) (lf 2023603) (lf 131952938975276)) (node (node (lf 6375612447) (lf 1130534363252768862) (lf 6375612447) (lf 6375612447)) (lf 130305886822541) (lf 3309867) (lf 16644489316)) (node (node (lf 90067113590792198824411146) (lf 7453160222693544607756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9003002017000365523092) (lf 3359103) (lf 1117024663211212884)))) (node (node (node (node (lf 1204359) (lf 2031718) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 855765297221861396) (lf 95119232770189) (lf 95119232770189)) (lf 729175) (lf 1491083)) (node (node (lf 1433745) (lf 137998775877654) (lf 1433745) (lf 1433745)) (node (lf 1107989974220062870) (lf 7231979454286396899370) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16175177933) (lf 14362673238)) (node (node (lf 188437) (lf 1130517867088445482) (lf 188437) (lf 188437)) (lf 116561454579844) (lf 136905708437720) (lf 1008922876843917396)) (node (node (lf 2886000675) (lf 7969669054559328321544) (lf 2886000675) (lf 2886000675)) (lf 14966989007) (lf 3473749) (lf 1080966172667330618))) (node (node (node (lf 11074084997) (lf 138000521404464) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 8781442895090918227990) (lf 7449468967) (lf 7449468967)) (lf 14832804045) (lf 1106022)) (node (node (lf 5435957261) (lf 1130496975293464602) (lf 5435957261) (lf 5435957261)) (node (lf 499757) (lf 1044942878440718398) (lf 499757) (lf 499757)) (lf 16040706222) (lf 12081004588)) (node (node (lf 32437673631771) (lf 1130514569895690302) (lf 32437673631771) (lf 32437673631771)) (lf 5436383241) (lf 3195139) (lf 1080987067951743072)) (node (node (lf 1368103) (lf 7674638242969750470664) (lf 1368103) (lf 1368103)) (lf 132505178595533) (lf 3424615) (lf 16644669516))) (node (node (node (lf 139273) (lf 1130522262853320712) (lf 139273) (lf 139273)) (node (lf 97318524526761) (lf 882790193923620890) (lf 97318524526761) (lf 97318524526761)) (lf 53332689952801) (lf 136351656935452)) (node (node (lf 1812127763) (lf 138001997414432) (lf 1812127763) (lf 1812127763)) (node (lf 4228259873) (lf 1044949475913236548) (lf 4228259873) (lf 4228259873)) (lf 1085498367919587504) (lf 112161729380396)) (node (node (lf 15944730714125) (lf 138004280164422) (lf 15944730714125) (lf 15944730714125)) (lf 113263322349706) (lf 3227927) (lf 116560447176788)) (node (node (lf 97318121808009) (lf 7969930263337716285448) (lf 97318121808009) (lf 97318121808009)) (lf 14430134419) (lf 3391859) (lf 16644735060))) (node (node (node (lf 42334217805837) (lf 1130517865075179532) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 1071961172301299744) (lf 12148170899) (lf 12148170899)) (lf 1603345245797105732) (lf 94569275113516)) (node (node (lf 117108525670533) (lf 1130500274633703462) (lf 117108525670533) (lf 117108525670533)) (lf 15235342531) (lf 1859763) (lf 94565114363948)) (node (node (lf 4228112407) (lf 5682227753418909384712) (lf 4228112407) (lf 4228112407)) (lf 8707854109071898132620) (lf 3522861) (lf 116560715481146)) (node (node (lf 783720904639398026) (lf 7305604284502109274124) (lf 783720904639398026) (lf 783720904639398026)) (lf 122610110881991) (lf 3506559) (lf 16644751446)))) (node (node (node (node (lf 1335435) (lf 123152416686176) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907596) (lf 7674701299961603538964) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 794713) (lf 131953610252400)) (node (node (lf 1695883) (lf 1130507970141470742) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 1071984266072408106) (lf 34638576050203) (lf 34638576050203)) (lf 1957999) (lf 1376358)) (node (node (lf 188425) (lf 1071950177655177258) (lf 188425) (lf 188425)) (lf 98531217821735768159698950) (lf 25502318652) (lf 136353670398036)) (node (node (lf 11476983971) (lf 693629111553441800) (lf 11476983971) (lf 11476983971)) (lf 16040714443) (lf 3375457) (lf 1117024661466382394))) (node (node (node (lf 13221601413) (lf 138004682154094) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 1044939577221431318) (lf 12819243183) (lf 12819243183)) (lf 6510338135) (lf 2031751)) (node (node (lf 3288604689) (lf 1130512368456482842) (lf 3288604689) (lf 3288604689)) (node (lf 516155) (lf 8781541996272953114686) (lf 516155) (lf 516155)) (lf 202317723713584) (lf 837769597792239660)) (node (node (lf 10404224882845128286218) (lf 138004280098878) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1477229060987322376) (lf 3318163) (lf 136355549446256)) (node (node (lf 10847144907794593103878) (lf 7674701293364533772296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 132505178579089) (lf 3441003) (lf 136353132888140))) (node (node (node (lf 756683911430455428) (lf 1130484879725854732) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 132503030833297) (lf 1071946878649925664) (lf 132503030833297) (lf 132503030833297)) (lf 123710025179345) (lf 1116994972638724124)) (node (node (lf 10403094675) (lf 138003608223776) (lf 10403094675) (lf 10403094675)) (node (lf 1441185969645944864) (lf 1044949476047454278) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 974965) (lf 954857685714108460)) (node (node (lf 120956816408724) (lf 1130525565817438282) (lf 120956816408724) (lf 120956816408724)) (lf 42336231399437) (lf 3178789) (lf 1491046)) (node (node (lf 792726454291169416) (lf 6493920523659648335884) (lf 792726454291169416) (lf 792726454291169416)) (lf 102762974708232082422267924) (lf 3219847) (lf 116555346903124))) (node (node (node (lf 112710479126669) (lf 1130488178797658132) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824099) (lf 936857579513495584) (lf 12550824099) (lf 12550824099)) (lf 1603345245796859940) (lf 116560313516116)) (node (node (lf 954862087049461892) (lf 1130514568285077542) (lf 954862087049461892) (lf 954862087049461892)) (lf 1613893) (lf 958549) (lf 136350985437228)) (node (node (lf 12819095707) (lf 7674476113383164837896) (lf 12819095707) (lf 12819095707)) (lf 5436465227) (lf 3359035) (lf 117660227125306)) (node (node (lf 1417261) (lf 7969732107153134878732) (lf 1417261) (lf 1417261)) (lf 135804250415255) (lf 136349911932956) (lf 136353803976790))))) (node (node (node (node (node (lf 548899) (lf 16644833376) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 8781505939988143390732) (lf 24741897609229) (lf 24741897609229)) (lf 9076798001593970114710) (lf 11275427946)) (node (node (lf 7527046280383705464964) (lf 1130507970007253012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098977826827436180) (lf 130857453862944) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 136905372803241) (lf 102265856507962)) (node (node (lf 819742003734659206) (lf 1130534359494672422) (lf 819742003734659206) (lf 819742003734659206)) (lf 55531042086981) (lf 974935) (lf 1008908583192756282)) (node (node (lf 999903581552459926) (lf 7674512142180183867400) (lf 999903581552459926) (lf 999903581552459926)) (lf 6375989323) (lf 3293511) (lf 12483117114))) (node (node (node (lf 7158066364012550996100) (lf 136355548889188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 972859988789952534) (lf 3288719399) (lf 3288719399)) (lf 123159866687700) (lf 102263910350906)) (node (node (lf 1695903) (lf 1130522263792844822) (lf 1695903) (lf 1695903)) (node (lf 1126004372998078634) (lf 7674737344151785357360) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7449960527) (lf 11275157606)) (node (node (lf 172041) (lf 1130514568956166192) (lf 172041) (lf 172041)) (lf 5436399685) (lf 7986864223) (lf 15033860192)) (node (node (lf 99517145063587) (lf 936823494652723208) (lf 99517145063587) (lf 99517145063587)) (lf 1712209) (lf 3375461) (lf 1117009269511323724))) (node (node (node (lf 319495) (lf 1130494775062216712) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 1044942875756363798) (lf 12819226791) (lf 12819226791)) (lf 123160269340830) (lf 136355549077616)) (node (node (lf 14026940557) (lf 138004279803930) (lf 14026940557) (lf 14026940557)) (node (lf 105015844192414) (lf 8781587032269226901566) (lf 105015844192414) (lf 105015844192414)) (lf 132507192074417) (lf 8264979109117012951084)) (node (node (lf 711654513434574986) (lf 1130522266879852612) (lf 711654513434574986) (lf 711654513434574986)) (lf 12175328513094859710474) (lf 3244301) (lf 102266796064826)) (node (node (lf 819750800901554310) (lf 7674728314962298044424) (lf 819750800901554310) (lf 819750800901554310)) (lf 1080987069898670224) (lf 3375473) (lf 963886875604074580))) (node (node (node (lf 352267) (lf 1130494775330652172) (lf 352267) (lf 352267)) (node (lf 1080961229026295952) (lf 1071953475719790624) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 123709958062288) (lf 1008892085149630492)) (node (node (lf 14161207443) (lf 1130500274499485732) (lf 14161207443) (lf 14161207443)) (lf 6644392003) (lf 2056439) (lf 11543543852)) (node (node (lf 2214846491) (lf 1130534362313244752) (lf 2214846491) (lf 2214846491)) (lf 130306155323589) (lf 3260711) (lf 12214648932)) (node (node (lf 1400875) (lf 6272568601973985820684) (lf 1400875) (lf 1400875)) (lf 9003002018649834406084) (lf 3473789) (lf 136353669759060)))) (node (node (node (node (lf 1204357) (lf 2031716) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672459788) (lf 7010456383720266088468) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 5973401685) (lf 16644472967)) (node (node (lf 1187979) (lf 1130517865612050452) (lf 1187979) (lf 1187979)) (node (lf 1107989974220161190) (lf 8781505953182282924068) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 58830516477995) (lf 14228455508)) (node (node (lf 7896026205551422750854) (lf 1130511270018580522) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 116561924366530) (lf 16577650871) (lf 13691682892)) (node (node (lf 1335331) (lf 7231799291609604079624) (lf 1335331) (lf 1335331)) (lf 7449862223) (lf 3293515) (lf 1117015865373229114))) (node (node (node (lf 2483134469) (lf 136355548889194) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 6493992586751244533782) (lf 4228243499) (lf 4228243499)) (lf 15101305045) (lf 13691347020)) (node (node (lf 1140957193) (lf 137999044313114) (lf 1140957193) (lf 1140957193)) (node (lf 499771) (lf 7674728344649111994430) (lf 499771) (lf 499771)) (lf 16108085422) (lf 16644374634)) (node (node (lf 729121) (lf 1130534360165761072) (lf 729121) (lf 729121)) (lf 5436399625) (lf 210014640652350) (lf 16107602032)) (node (node (lf 99517413499013) (lf 1071931485487104008) (lf 99517413499013) (lf 99517413499013)) (lf 7584096337) (lf 3506533) (lf 13691027532))) (node (node (node (lf 1368199) (lf 1130512367248523272) (lf 1368199) (lf 1368199)) (node (lf 7583703085) (lf 7674755344256643710998) (lf 7583703085) (lf 7583703085)) (lf 1843297) (lf 98966516318236)) (node (node (lf 1204243) (lf 138000520839200) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 7969885260326791331908) (lf 516157) (lf 516157)) (lf 132507057660081) (lf 8855274919476792344620)) (node (node (lf 1286173) (lf 1130517868967493702) (lf 1286173) (lf 1286173)) (lf 927853687049044106) (lf 3244303) (lf 136353133543500)) (node (node (lf 97318121824393) (lf 7969885227341442498568) (lf 97318121824393) (lf 97318121824393)) (lf 14295916739) (lf 3482023) (lf 14227914836))) (node (node (node (lf 1400971) (lf 1130511268005314572) (lf 1400971) (lf 1400971)) (node (lf 12282405043) (lf 972881979022753824) (lf 12282405043) (lf 12282405043)) (lf 7181475939) (lf 918828893258481708)) (node (node (lf 99516339626131) (lf 1130517866685792292) (lf 99516339626131) (lf 99516339626131)) (lf 15235326147) (lf 2056403) (lf 16644407340)) (node (node (lf 2080595991) (lf 130857453920366) (lf 2080595991) (lf 2080595991)) (lf 8707854109071898132676) (lf 3375405) (lf 16644489318)) (node (node (lf 90068884478223274941366282) (lf 7674521151578461880332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1761367) (lf 3383707) (lf 14362116182)))) (node (node (node (node (lf 1335431) (lf 16107044970) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 882786895388737556) (lf 97318390243469) (lf 97318390243469)) (lf 6510288981) (lf 123157517230176)) (node (node (lf 1695889) (lf 1130494776001740822) (lf 1695889) (lf 1695889)) (node (lf 9076653868811560468630) (lf 7969849217236121141290) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175177901) (lf 1008923975550238806)) (node (node (lf 2214780937) (lf 1130522265135022122) (lf 2214780937) (lf 2214780937)) (lf 116561924366468) (lf 1121531563521933528) (lf 116560312975444)) (node (node (lf 3422904355) (lf 8191029983444245594120) (lf 3422904355) (lf 3422904355)) (lf 16040730831) (lf 3490133) (lf 136351924928570))) (node (node (node (lf 13221568645) (lf 138001460928574) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 7305766419586253045782) (lf 7449600047) (lf 7449600047)) (lf 14832803997) (lf 1138790)) (node (node (lf 2214731785) (lf 1130500273828397082) (lf 2214731785) (lf 2214731785)) (node (lf 499741) (lf 8781532989073698357310) (lf 499741) (lf 499741)) (lf 1974385) (lf 1008905284121002028)) (node (node (lf 32437539397651) (lf 1130517868430622782) (lf 32437539397651) (lf 32437539397651)) (lf 5973254153) (lf 3219847) (lf 131953475846246)) (node (node (lf 1324083581831888902) (lf 8781442887394336833544) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 132506252353743) (lf 3457383) (lf 1008918473831350348))) (node (node (node (lf 92918464454789) (lf 1130525561388253192) (lf 92918464454789) (lf 92918464454789)) (node (lf 132503030849709) (lf 891797393312579610) (lf 132503030849709) (lf 132503030849709)) (lf 53332287299617) (lf 7527109337371195686940)) (node (node (lf 3422773267) (lf 138002265882656) (lf 3422773267) (lf 3422773267)) (node (lf 499761) (lf 1044953873959813188) (lf 499761) (lf 499761)) (lf 1085498367919390896) (lf 1117004869317263404)) (node (node (lf 18143888187405) (lf 1130534361642156102) (lf 18143888187405) (lf 18143888187405)) (lf 1679437) (lf 3277079) (lf 116560447193172)) (node (node (lf 128104984289445) (lf 8191327221019652587528) (lf 128104984289445) (lf 128104984289445)) (lf 46734814781461) (lf 3252619) (lf 1008922871475208276))) (node (node (node (lf 80999653353768227677749252) (lf 1130525561656688652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 891820483057057824) (lf 12550856883) (lf 12550856883)) (lf 1603345245797105700) (lf 94569275146284)) (node (node (lf 117110136348821) (lf 1130507971215212582) (lf 117110136348821) (lf 117110136348821)) (lf 14161633475) (lf 1728691) (lf 1080958476085936172)) (node (node (lf 6375596055) (lf 630578716770140168) (lf 6375596055) (lf 6375596055)) (lf 8707854107422429315212) (lf 3178801) (lf 8265096210403906191418)) (node (node (lf 837765199746654346) (lf 855760899175350284) (lf 837765199746654346) (lf 837765199746654346)) (lf 122610110881943) (lf 3539327) (lf 1008923971389489238)))) (node (node (node (node (lf 1597579) (lf 1080987063388258400) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 855766396733489174) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123709622509781) (lf 16644489351)) (node (node (lf 1302663) (lf 1130511268676403222) (lf 1302663) (lf 1302663)) (node (lf 32439015923739) (lf 7231979457584931782704) (lf 32439015923739) (lf 32439015923739)) (lf 62129856929895) (lf 1376362)) (node (node (lf 5972877321) (lf 1130534359763107882) (lf 5972877321) (lf 5972877321)) (lf 963883583311200390) (lf 2056429) (lf 14362771542)) (node (node (lf 12013887651) (lf 792708304429383688) (lf 12013887651) (lf 12013887651)) (lf 14966972615) (lf 3408225) (lf 8265096220299510841420))) (node (node (node (lf 11074183301) (lf 1130480481410842632) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 8781505945485701529622) (lf 16040468655) (lf 16040468655)) (lf 12913153249393488019486) (lf 2031755)) (node (node (lf 5436088337) (lf 1130514567479771162) (lf 5436088337) (lf 5436088337)) (node (lf 4228341807) (lf 1044946176975650878) (lf 4228341807) (lf 4228341807)) (lf 1657386792661942320) (lf 12215222316)) (node (node (lf 10404224882845061103626) (lf 1130534361105285182) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 1477229061658427400) (lf 3416479) (lf 963872587053187130)) (node (node (lf 100617059377319) (lf 7969849198544423469064) (lf 100617059377319) (lf 100617059377319)) (lf 132506252353681) (lf 3457387) (lf 136353132920908))) (node (node (node (lf 92368171745412) (lf 1130485979237498892) (lf 92368171745412) (lf 92368171745412)) (node (lf 132503030800529) (lf 127554489204768) (lf 132503030800529) (lf 132503030800529)) (lf 123709890961617) (lf 918820093004709916)) (node (node (lf 12013707411) (lf 16846225440) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 1044953874094030918) (lf 1597507) (lf 1597507)) (lf 811091) (lf 1117009267363840044)) (node (node (lf 120956816408716) (lf 138004280197194) (lf 120956816408716) (lf 120956816408716)) (lf 44535388872717) (lf 3227941) (lf 1491050)) (node (node (lf 1044931881915957412) (lf 7010429357724455305228) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12544308436063486509076) (lf 3375485) (lf 1080980466318475348))) (node (node (node (lf 112711552835717) (lf 137998641659924) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824083) (lf 127556636950560) (lf 12550824083) (lf 12550824083)) (lf 56631493189671) (lf 117659825143894)) (node (node (lf 954862087519248516) (lf 1130517866820010022) (lf 954862087519248516) (lf 954862087519248516)) (lf 55531042021443) (lf 2040053) (lf 1117024660526858284)) (node (node (lf 14966579355) (lf 5534689829625983565832) (lf 14966579355) (lf 14966579355)) (lf 5436465223) (lf 3408193) (lf 1117010367815008314)) (node (node (lf 26941055131685) (lf 7969759128750899150860) (lf 26941055131685) (lf 26941055131685)) (lf 122609976533143) (lf 12215189639) (lf 136353804009558))))))
set_option maxRecDepth 524288 in
private def p20502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158609a80591722060437d8b4f058e08ac5ad85610dee080c37446f780ce219c4308863169202f40b38b528ac30dec1c1838f071a2e54438894f12a601c41a8820308920ee437a84a10ded04d602c81810df604d410a856110d222d4290815f119a054c3304b9b82ce054c04680790cd3152c2ed85448ac3158409a8059042a2124488806b065e0cac48a890f018e0da401e80868ac304d402c8215109224440c086fb0a42147c5ad821b00d600ec19783310656245448b890f018e0da418b808507ca057210ac51b00de090c0fb821516b504d6026851b026a01bc12181f703f62d6c00885338186016a09ac0591722060437d8b4f058e08ac28f8b7d11e622d4488838d1736032c5cf8135102613540ec821b11ca06440dc85610a6615dc12888690166082c129425180d600c404141358456147c48d81d9043623940c881b90aca14e42a78ba1026a12843344135826a023412886e89743146c2508792973f013402d8b9d8a4200c4019816097372d3c163851f09ae245425c881296af0e445ab4b9587120e344a6421580d6146c12181f7042a07725c8c047009223ea5bfc18f03f52d260ca81b8858f0b1c5a480ad16fe01345ac884b016e233a5abc06b16ad2dfe44d8b7f058e2d24056804b16b12e3e0f4879496e3146c5b84b49858e01ac5a78b8300b223d411a8047169205940be88b700ca2e3a5a4c2c700d6016447a8b4f172a2d245c84b9985be0c825cbc48d10212e5628d806500ce22dc4848b3104862e4e01081fa97232e0c11a8047171f02342a785390aca011c28d81b71696063c4848b69848607ea5a4c06b16910b1e1638b689693233c0b38169116e2d2444d4b8987fe1132163c05911ea2d6c5ae8909032a21ac5a78b83046a011c0db85650a72153c163806302ca2e22163c8f516b62d744848195046a011c0db85650a72153c435806317060b1c5c4c08d0162233a5c1c389071a2d8e4938b19124922ae24682e306910b1e16386fb116e059c46746fb80da2d2237bc6f7094a1bea02cc0590a360b141458b6317060b6c45581d317112e3658c895280b3091c027851b16c60b14164828b01262e0c08a811910fe01645c44b8b917a2c6445f45798bba15e202cc03300b12d8e28d88cf058a0a2c5b14b89823a21125c3c199170b013c0e14b8385b62252455c8ab0232237a2aac5550bae153a5c0c24716c12dfe08e884a96fb019403388b496f722dc0b7889a96f3226c08a888496c7046444d46878a3607a425286868cef19dc2528674969f146c1628b630ab32d3c2ac4b77811a2dd62a78b3d8a7215945a545598ab224bc28d8b3d03022dc616382c4967b08f45b0455996e223c448381910ab201ac59e851f0a36093410d824303f600845b388c900ca2dd45b980bd11c12dd628d82430ab201ac0fd801716aa0dec5a080ab030a25b25b9c227008e14f25b8c8e10ab22cf410b82db125d2d8628d82c8969b012c02c4559967a147c2ac806f1699156659e851f0ab22d3610f8b3d16b62384092812b1122216c01f8afc8ab321e459e8b5b11c202c45a6823d00c607f428d821103f623c4010802f16ce23240a980770a8a14cc2ac82c9030222b406a813a96b7147c28d821d044201bc121819b03f52d5628d8b3781262cda59ec8e1167a06045b04b3d96ba247c5b48b550516241c1168195008e23845a68b3d00ce0494097889112d6036c08483f712da2d045b88b5b0a7b023429e855296e3146c59b4b5b91c22cf405880b716b52dbe018805c96db146c5b5c06d02912d165a2815300d621e25b4c51b05892cf627884e7009a013c1498b3c96cf05f45984b6581b6041a5b1c8e105162d8608c88ac96bf17bc2e94b5d8a362d460378b5096b721e442d8b598062016a5abc36506a114f60db853d0ad116ee2f185ba96ab22b408c88e096a715a4046853d0aa52d2628d8b4896a3090c0fb4b4f91c22d360b2851b02ce05a446488ad00da2d225a5c195036d2d26071814c968f02342bb85db0a952d160a7815102a6224443c8b438072020a5a0c38b070e2cfe4ab8b1912c12cf628d809f01420b320e0c19903812cee025805e9673013c1238199038517362f984bd0a8315042e64b37812a0b2259ac03700b92cce061805c9663146c597c06d02990b1e27884e705250b1616380a505892cb628d824b096a029c1644b2b872e12d228ac50108421452593c503164d150e2a18b298bbe1472593c26f05092c962868b1e964711642f0c59f0a7f14fc2f0851c964313fc1e6842101ee0fa258fc4ff0a29164e2ec85928557146c15482ab04fa07d2239c021004611ca1e4c24103e90f061e0809707912c7627e840d07960f6258dc2a9055a01bc0cd824303e92c66038839905e20d5258bc50305052c5612985610bb615da156c51b05592c4e0288320962309c41414b0f813a028c0134b0d89f611f4585c51d0b5617642f24b0980a20e6418f4b078096016a582c0db01f52c0e218837896031264292451989fe146257fc395078d2bf602580c903aa01721a6c07105d60d32223c39300a20ba41904445888e029c2224afb87260f1a57cc04b0196017257bc0cb00b50d361b0839106992bd621c852495e717bc2ef41f3833a07ca2d4c5e30b512bc6218852495df17bc2f64aed879e0f440134aeb849e1302574c19d0482071a573c24f0419) (ReplayFast.packedGroup 6 0xe1c1c588a3163222825b3c17d16ab045c4684b338a3608f45dd456d8b3615b246dc4c7095d229e11f84b490f721ec46442118336084243ec04d03060fdc084487b853a247a109c06b0a36084c0fb48338cd202323ccc909053a24822c8c06f0aa5084628d806f042207e2091c1130245046e08d85908d130a740f641c1809e07022a9c51b0d1115262a98549011a0e041c3838b16be235a1b4cb3101ba1bec5d8887b0247048c44a421780d6031410b83688d13067412081fa8c0f14ac4564605801e00c40b1814a8237046c44a812d1081046e08f811b1089164645388db022e21522bec23f072e132626484b0838308ec0e0414991721bec44e41118a36044434482bd0a3604443038521178215f445786fb172e05f45b38149112a21fc00781630c0a2ccc08988448afb04645e081110c0a049409582a50df621f4421803316a90a964498b9710f50a0e2f1859082230444141857d05491c2e25a893e8afb15f4315c62b11a11c0e1aa89348c570b6c490462983f624322bec6fb09e2139c14885378a360af43a342a5822222dc14182d111710a0e088857d175222da088c1110a360a0c5db8bb902220a0c5db851b115e0a9416681810232224a152c11105062edc27884e70a360b240c082930a362edc164818111260a9445742838a6e0a0c15e88b885071bec29b82bd09e2139c148828303ae24f2141c4e509e20a0c38145378a361b3412d825516f2146c3cc82c9014e12c45a784a30f25044628d8ba7176e2ee45d381fd16ba20cc28d81110c5618a445a870b116608b40ca853703e11c2e27284f10a361c2a5d3c83302222de627284f109ce146c3a3828f0e170724141870a906704445d388330df613c4273851b05221d1a419cba70bbf22e416888b68afb1bec5cb8bb516f1044628d8bcf176e2ee4088857d0bde177c15888330a392f3e15e8bc191721bec5e0889c979b24d41c4893e978304644684bbb82fa0b32152c1cf022e210a088c2bd05620a945e081111776210c5e58861040e080c45881d5116d2f2e01880c3160d044645c884d0df622745e5886d1786221c08888d09797081c10188e903aa24825e0cbc1178f22e45e388d09793053406e8113110d2f1e37d8bc5822e227237dc17b0df52f0e036851b01ba05640a54bc197762ef25dfc893022e22ba5dec12b115d2eee5db851b177305f41644bb7849608f40564bb582fa146c12680ad1767092c1644bb1822e044c43f45438a8615f233bcba9165a19dc5a74baf916a123445f4b5596aa017259dc03516752eb61d084b497570cbc48a4ba9849a2e9e59680ac974b045c4244ba3818609425cbc0dd16cd2d0e0498099168521765cb8ba310ba05444304ba382ae054c43e4b9790fe22bc0aa886282d3235c0b488a2858f0b1c449816711292d1e0b288cd02ce05a445a86fb113104d65a3813510d12e3e08b88a096e7244c58c891096e301bc121851b03f6063c5b94b5f86a215e41ab802900f12d260ca8481037906ee0238b4b037612044884b478416080c4724955891a23f22aac045011a155408148658bde15f237bc48112a915e60388b1906a221c41b2894e8ac302f405c8844858f05a40b788ae842b15ac2bc8252826b07fc43240ad815a01645b840ad80b2146c10a8135169e016405686f70ac223f425282c68ac72d1c12942c780b22d3c48284a300b20b1c28f85630dd6205c5ad8b5709ad158e58c88fb03fe080c471886703b22d5c423832f11fd15865a7805903021bec09a86f7015a2df41638561169e12040ca8047058e08ac4a68b490ac612945a74b49969e1204163851f040621c45ab84d7129e12e4252881695e722cc45f8481163222f22e9c4e30a3a2bcc2e94b158a6217b628e8af30bd9250e57785a691db253c25589628ac707bc29bc56b0a6e158c5a5482189c62d7c2d346f7826a2d3c056848d0a3e128c40b84d5090e20622f2cb0b08ed14e62f2851c815b060437d8b7d026a2d3c163822b00b223cc45a80470902244458c84ab015a244c48c838902e602342a6854f0a6e14e42c68565036e12044888b1912260e2400384a50691170606383698076020a09ac1810df62d3c163822b00b204d458c84ab06d217044798919116a244c1c78069015a011c0c084ab123205cc2e1c5c3011902b602680ad017202cc4248b5910d1170e2a785390aca06ea2e0c51b042b01bc12181f7042a2d6c02680310a650da65a78059058e04d40c083688ac3019c0c084ab16321bec02688bf11fa25740b98195071e2dcc05680b9016621445ac887286d32e5c03384ab16321bec11588bf11fa25740238b49071e05cc2b285390a9e0234060836912b112ae1cf8b8886d32c6437d88bf04560e4c5c4895d071e05cc37b808c826b2d3c163822b00b2147c09a856100d62c540fe81ff0402093c5c784d509ae031c5ab84ab091a2534476803b03b2021c42883690656250a255cb9500ce2e4425588210b82170c29b85390b1a15945a488fb11fa0b8c1a2830316192e3e28d8b8f10512c5628f813500ce01645c88b4f058e08ac58a84d7102612e447f81951692158c29b856b094207ba58ac1350dd21584033805917222d3c163822b16ae2c545cb88fd032a2d242b185370ad607bc2508812962b147c0f3821b045612dc26a81d9172e23f44288b4901722c5237bc0bd11ad)) (q (ReplayFast.packedGroup 6 0x2f9c2a4812303e216445be816500860604486893f046202342a685dd0b1a14d45f0c8ab126914d601680a701320d5419582eb126104de09b853497a708c444c891907e212a43f845358a6a2d9e0c0870382562f8229ac14f005a2f9c2a48bdb024607c42c88b7d02ca010c486893f11a208c40a88153011a221c436854d042e2d0c2ee88e903fa14d42b58702805b00b409c48cb90be247a09cc5490246029c04c8bed17ca0d52016cb67005a048c0f8859116fa2f9c0b280430a920d84046854d0bba15ac2ad8bdb0126029414e8139000607b40fe8bf0913f0f94216488986ae0d42016c12303e216445be8be702ca010c2a48361011a15342ee856b0ab6024c04c814f005a2174437829d065604fc00180d103da22240fe803d010521be4668151110500b60a7802d024607c42c88b7d17ce0594021854906c202342a685dd0ad6156c5ed809301322d9c14e889f027e232c001886f03da07f4041832f10e9237e0c98bd29197054c46688cb0326081c0f6486f808200e4195886e913f07c4052809f033207240e1402d83e216442a4889f0a9200b45f6812303e216445be8be702ca010c1b0808d0a9a17742b5829d11be07b40fe8bf291bf07c45ed80a5013e063c46f81c297e707c45ed8093014a2fc613088df83a204ac46f4bef8656252a5f6c1f10b22048c5e8c111175e23225cdc87310f20d262468348972f14ac4b04b6783e216442a4889f913e247a469c1f10b222f4244fc8cd0a562e5a42fc52b12310d861178b66805b07c42c880a701320d441b08b5706ae00b4195890e805b1524016832b0a56252a016c8d3045e2f9c09181f10b222df4021885f030623144a4802d10ed217e1178be7024607c42c88b7d0086045c44f885f112600b60168b9a97cf15241c6838b12da060c470811711592f8608e889497b72f6c5f3892103022f844674beb8572174a5f4c29d000a04fa5f3cbdb0a9224bc467852b125a060c5f0c11711352f76295892c97b707c4095805905a22342293cb1912b90a7e293829f0ba51c0e0f88591121a048c5be80a70132010c0158193001207bc16f848d0e052f460c18ba5822e22625cacb9512ae0e144b04b9780a624640c18ba511312e365e18229121907c605380a5096a07c25c5cb7d116a065441848f9870e0e2c5c54629853a1e02303c387071624d41c7cb19126507c6303818103e2094e1298235046e23da129c907046624fa0f8c1f1025623820f8cb970c0e06045ee812304a6240c49d88c5071e246414e81f107120e342bbcb8d12b907c61c78919032a048c462806502ca029c04c8043011a15342ee856b03e212344ae8b1906aa254c175832b12910e3e09188c500ca059405380a5013e0264021851b03f600940c7835512ba0e2441884810642254a129cb970c0e06045e888f917c22f6c12981810a5618a2129c38f02ca010c032808d0a96176c2bb8181106214ac05280990a36243449081f703fa128c1294be18c0e0604091852b117123e6303818117a2048c47c85de97a30e3c5cb8123014e02645e8811111662f845d78b1906aa22f45f2c2eb17c70cac45d4be18246059405380a5013e0264021851b03f6084c012818f10c2018c4188481064222f25e8c60703022f4429588d097a30e3c5cb81650086019404688f90a96176c2a28607030214ac03280a50132146c48681f7042607f45e8886c97b714ac47b4b5f8a56243247cc38f172e05940218065011a153c2eb85650a9a17742c6854b0bb615143038181014e02645ed8b1906a20d541ab8be105d60e9c5ab8be311f22f94438815316bd23e603288f910ce00b40a9807897cb010c5a44be391aa234e19588d297c3181c0c0838f02ca010c032808d0a9a17742c68bdb163214ac49b8bdf865e24ca5edc065071e146c2958837126a2f66246878706920a6e14d829f0a4e2f7a5cbc6070302048c052851b016e02e405780bb115e234447088cf10c623641098b57119a235c5bcc29d16a712343c3460797ba04740918165014a0264021851b1126225c454806517b62de4303889903f600942a488ad046a2d4c41880b9015e2e5c44d4b53814e027c2408321114120c65a981b88c0f047405380a517b2047444b822d17ba22a45bc81231126019441881650086146c30388a3091a1e1c293829b053e225405b808d0a9a17742c6834917bf0b9417385d297bb04740c18185113a0b4c44a4bdb814a026428d818f032a07ec44c4bd9896a22b25d4c389071a2ea25ebc48d121917562f184e38baa138a5eac195053a2f4e0fe81ec8c53029404c851b031e06543144bd18052054c03b4bcf923e08444784123823a048a5e1c22f044a24825e0c0a7014a0e2425a896c977312344ae4b67846e247a43fc11711c1048e091813302221bec44b85911132181c451848d0a9222b2303c0a701322c641aa88a105d60cac44f4549814e029425a412382fe05f437d80a7014a048c44e88a9096a181a091c0531772048c05b8561119d048e0bf86fb02ca029c04c80430a362d9c1198123022e21fc46e8bc301ba218c0a58063029e2f042b4859b0a912f0605280990a362d2c0db8b7f11992ee60bf8bb91777045c46e4b41871e2d025dccb67022e029c052852b11c212c45dac8df098e23825d8c51b057a1d025d4c8d7163223525d3c1fd04c12e5e109885e96f3) (ReplayFast.packedGroup 6 0x10c61e837b00ca05c4129808d187e2f04016854d0bba156c19c80a305be001409f829d10de0fbc191486f86f602a4051809d0a362fe429588a9123225a40fd83fb10dd30fe2a685dd0ab605c4032855317d230fa620c9030a56241a61fc54d0bba16342ad817106f6025c04e8065167e154c1a1829d06ae0d641ad813d129621e40a7803d010930f60b8837b01520274032851b073a0e844a688fb046602342a5854d0bb617742a2855b0ad616345ea834300022fa4438c911042607dc43881fd00f52f561198097013a01941ab835906b625044388213007a24445ea80868c530e9c29084650a3625b4470855308aa18a261dc86d04262432437c0210211043e05184f109ce21bc147810e90df05c4054809d00ca146c01080cf01b607ec09f813b053a21ba61cc17100ca0014171813f053a04da096c8d5025a254261bc93f16c3092c0168b60986b0e9c28f84d7124a1aa625c86a8986724cc25583f5113a047c49c4c31844612d2163c1330a36059c16388d105160b32617c59108921134273851b09de2454486845d059a0a2c2024bf1847a2fc25d0c02d08922e8416f82e3182e3036038835497430e34016844d07de1124021831d0662120460646ad896e128c11a46a98d52129435647958256236211ac51b17421e52115c22b046a23d2616c48d0e8d30ae1ca839f129d30a6027823b015522264ac8967091a146c44488fe984f0e0c612cc05167d2516038839b06aa0bac01689450891251e22e83310656251a611c07106aa0bac00c83510a3e08ec5aa80ab018a2c0a610c33912a12516198832b128e11744a2495b805a0dec224838506fe256422e88d7025a256a60dc02d183211344ab8c1b07ea047c4b54c1f847612d260ec8ed1149306e4ab84ab11592fe60b8806517f130661cf83a312ad305e198832f12b611744ac4c1588ba0cc44b54c13805a30442248331096a259c22e896a98230e541d1896697fb0e6c1a08bfd16e52eae2c88bab17fb00b42248331065e2ff25d5c3951755240601688fb09560e7c44b844d07ea047c480489b9256047c44d4c0f87ea11a2606c90108ba23fa2aec06f0a96176c2ae851b03ee07ec0fe818f0336238c01581a4981714841cf844d089202ac1fa80cd08d12fd60218bf4981308dc0328171008602342a785d70b0a00b448988f318162444255839f18122262605c02d00860b8c240831d065e0fbc48a83950899302622680d507de15525e7c39508ba11222a9c54f0bae159448f806f0aa6241c15d825300862f3c603c191036d2ffe1d18bff180b092425a4bff805a0e8c2268bfb18022ffc60284ab07ea07c448bc917023e2262602cc03129a24441be887f129d300e1c2837f122621fc4ac4c01845208cc47a4bff805a0e8c5ff8c0103e22442600c3a3089a0fbc0b88065095607c45fc889897ff00b41d1844906620cbc25a824517fb245422e8916826f244c43f813697f70e8c4534bf981aa155229ac96d005a146c5fc8903048e0b34145853497f308c41c6806500862fde0ca8bf5890220c24a4cb1912a60cac1978949069a258a5f9c90312da146c4a9888989021e4a109c239042500a6101888900512fc646c8b5580e22d525f7c2eb018a0de25aac391019a2d541aa493f969e24fa5f6cbef12ad00a6014807a97b708042e94bbb866a2502443c51b00de07ec00b851f0a3601bc0fb81fb0156066c4434b55803202aa46fc39711a7092c25a4887818e088243fc39703e3091425a4137865e2562016c0550059048e4b683f1115900b609180a7014a00b409b88bd163212d45f64187915a24fc06a829d027d04de09181f10b222df40b280a7014a010c28d8137030a060c3858549110e061c58c88d311be156c2ee854d10fe023246fc13b027a035414e889c910f152409b8183030a00b4053851b110e237c5aa8b1910ff2eec5e6829d0f0e129c43f4b5592ae23545ca838302a615e246fc8870a92029405381f1005a04dc0c2870b03062f6c091859116fa05940498043011a15342ee855b0ad616345a288df16322d9c06a813f053a2d525b3c89d11462fa41a448df92660a7446f488791a604de0f88591014e02942a481370e1606045f941378a9207c45ed802d026e048c2c88b7d02ca010c0468b670a9a17742c6856b0ab62df40b28887027a04ec0028bf1053a24cc49f8b19069224d2443c165012602640a78bf1168a2fd449988d1163205440a98935110e21b42468039068e0d5c0424bf58a360a7446f878716322ee62958bb8968b238449f8b45053a07f409f800303d92fc6465890c97cf14ac4ae4bc192ae14ac4a94bbb915a0e2445141878306061a5c7c591096a2e3a385cbbb045e08c43854bbb8b22243425a836091a707c42c888d311992e3e5b98389123d23ae1b08bf491bf053c46a815102a6222c43882171686237c4754535977622a20c3c02d02732e3c46a4137814e029425a8b4112a62f04293402d827200b42a481f10b22146c09b8787030e0614486893f0a6a123449a4187826e146c3c38bf10a92048c0c38b4f17a712943c24137826e2fc40168be70a92048c0f8859116fa05940218bf9011a2fdc18c84e709de101c0c38bd3169d2fe65f8812303e216445be81650a9a17742ad813b01aa04ac44a4bf7830a2fd64868231127d2fce5a78231174b2e944664bf1805a))) (q (q (ReplayFast.packedGroup 6 0xa2c14d859100ca010c452889916aa08c445182e5811a22ac172854c8647019406a83f10fe212a42aa41eb8632019429084e709de0e8c1cb832308ca101c48a88a508fe03541f887f103d6155215cc29b000208ec2c88065005a010c15c818711d602342a685dd0b1a14d41c786350892308c5d58c171156304a1c7c065008600042c8823b05360ae40c388eb011a013c016851b071e117614e86230a5602ac0668966830f12c40de818685730a6c000859100ca010c15c832311d602342a685dd0b1a0a6c19180010b22019422e8635072a0e6c60888ab12b10c8e1d1839712c50ae614d800104761644032802d00860c8c475808d0a9a17742c682b90a6b243449b893f16aa2f8215cc065008602342a685dd0ad6156c14d851b071e0a743c3832b027e04f429585291296000c06c80d7107a259c1a681ed172e0ae424785d2871f14ac2a9432380ca146c1ce839712b224dc41d832312290a6e000823b005a0a6c163c171058d0a6e14d8001005a08ec28d853485370e3c000823b009e00b4197829b180a1ba449f893b12662c64605870385ce24d2374c23b0b22013c016851b0c5211342248c1b184618dc14e87870c461234605894c8c6f24441ff83f5122d18a628d8953123225b458c829d16a6257214dc06500860e3c000823b065e1c2c046854d0bba16342c8851b0c6e18a441b890d127e24cc58c829b126918de1c78c1f000118d6032896d12322524455895c8c5310ec29586288c5f0d6c317438f800208ec016851b071e14d6166828b0e05149e1d08138899314d448c447f8a361e0421e877c871f0cbc1c78171057e0e7c499438f865e00042c8838f11d60194021851b011a15342ee858d08fe20dc4868933127e2c641cf893512760a6e2468be705361e1a23fc0010b220e3c475806500860234197851b187e14ac23f829d17a61e1a23fc919073e244222ec591175624621c7c0010b220194021851b07460e741d082bf065e24cc41c891112a62534191c29d045e1e1c046848f0a5215342ee855b0ad604f409f800301b2035c5f581ec857f05c40b9893a80eb0e9c290845508ca01d2096c8d1045e233203ac51b0f02200c0f582bf12190006000851b047a00b41644001805a000403a8937019a04b41bd81bd179a095c1c7412d800201d449b80cd005a04b449d88d1072a06f412b893309562f12096c00100ea24dc066883700ca00b4021851b02e604b40de8253127e02342a685dd0b1a095c4998051163224d417380ab04722f6448642e780de2f5c31d4257927e23dc28d84810c6a18dc40887850156128411c8813121a095c0f486e8837b08fc264412d800201d449b88f707260e5c499893f09022044250881309a224f203ac001005a13c4273807506f604b445381bd04ba12ac14b8c1b094e1d7a12ec37b005a11245ca894f069a11744a0833712a106f61bd802d08920c641c68b9512ce06561a68946825b04b45a0896d071a0e242938bc0825b0dec453407580ea00040ca817100ca010c01688a704a602342a785d70b0a06f45d08449089a0fbc21d805317f2307422e812d0956046a0dec02d0892259c60a8c1a832b146c1ca8c11185623fc24082bd0f0901d60de88a7188205c40328043000206f44538253011a146c12e8319163201d40ca829d17721e1a0cac051005a14ac4b18919019a0b9a03ac17100ca010c046854d0bba16342b5855b0a36259c2a98b3f019a0a740ca8be90686188c09e81ed06ae01d40a781fd011221e212ec253005a146c5e08323090218d44088785053a14ac250891904ba204a191c54d0bba15ac2ad817100ca146c4b6883d0aa60a740ca813d027e07b43c2852901b2035c15c847f0ba506f6000832304a606f45e0839310df258c2958966837b31040b88065008602342a785d70aca02a404e851b10de12043c2829d0a5624645bf81bc90df05c40328043011a15342ee856b0ab6146c4b6883d12ce154c1c88b97053a0e060ca8787027a04fc0f6848f0a52036406b8bea864702a40008397095e061e2638964800300040c3802d064611341978c3286470e7c5ef42e58bba1632000c00106f60dfc1c1837d114e2cfa000c187074e00b42908001089a11244538253181e0b92173c06f047202aa172c02d089a0fbc1978bf911420fdc610429f80e20d42000c187073e0e8c1298001065e23ea000c06502e2010c046854d0bba16342b5854b0bb615141cd839f0152027428d832f183225345ea8347068612340008870830f0194021832f053e0acc0c3893b126605cc0288b19126a0b94129893f011a15342ee858d17322f9a172c23f0962131c49e42b387020df42bb4187853e0cbc453825317822c640328171008602342a685dd0b1a0ce415982e512d205c4032854d0bba156c14e813f019e0144016818712d60fec08442e58a9a17742c6806510de154a159c0511731097611c851b00de07dc12e80aa853f0cbc0328043013a02a41bd8323127620dc499817316320e8449a8253127e02342a5854d0bb617742a2855b0b1a2f9c000800505ca0b9c09f813b056630f414f890c987b146c10981f710da07f41ad807a97cf0d241a1890d06b6084c436432386f60cbc032804302e230f4129808d0a9a17742c68bc1163230fc191886f12d30d245f3486f8a56257448c834304260d6c43b4323865e) (ReplayFast.packedGroup 6 0x10c0008187178602342a785d70aca2d2c47f418781ae059c09b81eb027207c4486413989e2139c09c416782e2059c4684137826e061c0008bc300b20194021851b011a15342ee855b0ad608dc47b829d0c4604fc09e8003029e07b40fe820303fe092e43385c111c508de2a785d70aca08a60218b4a830f035c27884e7126e04e61478bb0826f01940218139072e21fc618890d02e202342a6832b0bba246c487855b0b1a13141a68c39096204dc04a817386860d5c1e2413981ae146c47f8915126e08cc037824503f605c406cc18f0951016606b8001005a24a406c8139125e02b402c892516c60e4c0b98909091a1a7a0b9c243110d016602c88f5015a24bc240869c8273036406b800111be24a206cc0d7000224a406c8139124a0e4c490824b125d04e6000892102e2019402180d9125e08dc046854f0bae16142a685dd0b1a035c494802d027216440c383310c6a2f3c4954139925e24a416383951741036600080d712520e5c60280d7000224a41cb892102e220d403280430a36300447a808d0a9a17742ad856b01b224945b181f1045224243cc838112590366000892102e2035c494806510fe1e6409f813d06620cac06780d1029e24ac491888500820f9407d40d7805a13c4273851b01ae0dec1bf838306fa0acc59f8c2711a604e458c84ab126a03645ff413986fe0df41bd894d00e20d541758bba81b30a5c14e874081af0e9c000851f01ae135c06c80590ab202b4354832f0002035c06c80590ab202b461a8139074e147c26b8065026600b402188f5053602340b98b7b095624b214dc0430a3615342a785dd0bae16342b2829b121201bc12181fb063f063c0db429b9632249c032848d068e0eac40b40d9874e000428f80d709ae0cbc016851b01b211fc18f859105360c8c25c852b0f1218a414e863708990c8e06b831f0b2223ac0328043065e0e9c000851f09ae036414d8171011a15342ee858d0ab604cc28d8478863f035c06c83a70002147c26b831f064624fa18fc0d701b20e9c000851f09ae146c18f84b9057a1e2218fc0d704a60cbc1d380010a3e135c06c845d00a211fc19c833512d6252c174831f091f0fbc1fd8bf9115911fe06c83a70002147c06b84d7065e123c2c888eb053605c423f429b927e24cc48684b916320a6a23fc065008602342a685dd0b1a156c2c883a70002147c06b84d7065e04cc28d84e3073e11fa271c51b12ae244425c829d0f11123e06c83a70002147c06b84d7065e11741cf82bf065e035c1d380010a3e135c06c845d1632094c054809d00ca010c28d848f127e24d425c88170ac612340fe81f71219123e19780d7074e000428f84d708ba0e7c054809d0a36123c0fd818f09523102264c52b120512a603280430a79123e0328043011a15342ee858d0ab60e9c000851f01ae135c19781330a3611fe314852b08f32cfc48f887b17d21e241d5834288bb0c8c4ab40d98002035c1978921124a24bc06c824b97ba08a6016844d07fe0fd444d40d980020e7c5ee40d7865e00b428d80d704960b3406c8c050516149a06cc00101b2234c032804307460e8447d8953044e05cc5b8808d16ea244206cc9250742234a06bc32f00020194021851b08ba08a42c88c05171a0e8c1ce83a1057e20e44a6895312662444046829d0a9a1e1c2ee848f0a52156c2b5813f0006036406b8bdb03d908a6197845d005a11fc114817102de0afc4998b89113908a6197845d08fe01940218229126623dc58c81f1044e24d4486808d0a9a177425a84ad0ab6163404d8095096e158c0fe820303fe21b4474803b010e020c1ab814f068e07a409e4229865e117424e80650086146c114808d0a9a17742ad856b09520a743c3813f066a000c0f681ff0f0a11c428284830b6217bc2d384790f0512a6197845d08fe07c44888051066a0c84174890e88ff0194021851b013a02a41d183a1057e23ec4998233011a153c2eb8565095e12dc2b181fd03ee2d2c488445d893a000403280430a362484492883502e22c641d081f1124e3014484879918021e1c046848f0f0a153428285dd0906156c2d9813f0bc6036406b84e2871f12844084323897206f2163c92117ba24ba14dc935091a205a115c4a10f1106f640b84a51025061e490852b125d04e6129822b0ab100060168001009e164411d813906f6061c0de8b8f096a2d04163893f07120a6c06680ab094e18ea163cb41005a146c314829d04ba188c60541bd830e0dec11d8319070a0e2c14d8b55037a2e5214dc96312b2308c224418786f60dfc1c1837d184904e6000823b005a0b1c14d8001047616440278133005a148428d818706460b341458139096a2d3c5d28795019a2d54055806b0c76057c24685fb11ae054c43941398f2a0e4c09c4323830e0a6c000823b0b22013c0168231096a1174374838f0645117649b893f019a2d5438180aa871f146c22e432396be247a118cc2b03d608c415c82e58a5618a215cc937072624ca118c1eb12ce0e4c4ab41eb872e0e844a741878536000411d859100ca00b428d831905720aec166828b03d6061c5a7838f01aa0c8c264844d185e0fbc118855483d70ae4000802d0476146c166828b05361644032804303d62d3c1c7832309920e541cd891512b208c417243238632139c277843b080e0c8a1c7c2b9000200b411d851b059a)) (q (ReplayFast.packedGroup 6 0x2452015c11b005202a4016802b16aa21ba015c001000e046c12980a9013a00b428d802b0df6053401080dd03f607b2015c37b0152027400081110a36232445988bf175e01a410981fb10c2063c0578bf4805302a4051809d02360004016851b065e00a4003822b0b220d8401586fb02cf05340108166846f14ac2bb422b80020cbc01480070236094c11540298152028c04e8001022200b460c8c0b073600a4246894c845702a404e802d0a3600ac37d814d004203740fd81ed1632035e06b88a083db00040888173037a1234044402b81760dec054809d00020444021851b117a232458c8baf117e084410981f700d222c443081fd011a00ac1ad866900f507ae2468898837b22b40ddc1131121022604488a2832b247c24088f282f3148428f806d00d601c443083750c5e22fa0b9c0551131059e27884e70522071a09dc23311e501960368b6d029a005406e80650155046e11f84b500020e8404e857d005a146c08d832f11821bec0a688a501ba04de089888e82370004016851b01b322f437d814d1142037406bc11311150226089888c80cb03140b140598df6226428d806d005a053406e80558226220a014c001005a146c45e891117260532003c17502f222a437d88c4800b23dc49f893309022042000c0550002001c0148007000a0dec4694007800a000428d80070112016406b829d0f0e129c03240d7800a02245a080d7179a24fc49d8b19071a0972044c0d9011209245954089800a0dec0168053011204e4303893b126611341ff83f50235022606c8089000e00141bd802d070a0e2c09b893b126a06542244137800a0e2c1c280d700020a7409b894512b504de0f3851f0a3625745ab821d10ee080c36240d9800e00141bd80d7005a13c4273851b126e301414e80d9129e2c644ac838711da0a5c3a040d9800a035c1c2838b12b225144b14089800a0dec60280011242001401684f109ce02244928b63070e24b425580d1852e2ec2044c00501ae00041c2838b124e25144964007800a035c000800716820164044838d071215dc12e8ba916320b5449a4089927e019616a88e080b32e0c4974007800a001c486805916e60d041c38bff123101661c58c0317fa2462003c37b03e100160008005000e00a65a780ad0d3e129434e400796c2001602c80d700020194016804302ce03642c88b8d011a15342ee855b0ad6163409b81730052034449b893f12662c6449a82e7091a0d241a38005000e0d5c09d81ef029e07f4101886d018e0222068c231171a059c032851b053a1e1c311813f027a06f400180d101aa053c0f681fd040607fc2bc81bb16ce14ac246862909562532014c173026e035c0b380650086016400080d90b222e34046854d0bba16342a585db0a8a07ac49b893f115624d40388b57072200a443641eb82e604dc06b816700ca010c02c800101b216445c6808d0a9e175c2c2854d0bba16342b5855b005a146c14e87870c4604fc09e8005000603440a781ed03fa080c0ff81bd03d606ec29584a50c6a0c741f7844c8377224443c88f1007e06ea0f5c51b053a188c0328097072a0e4431a8b9b0a56020c448803f11e106f628d87870a3e135c115896682e7016406c859105a2243209bc0d702ce01940218059000203642c88b8d011a15342ee856b0ab6092409b8173165624da0b9c24901ae019428d829d0c4604fc09e800301a2053c0f681fd040607fc595888f10ea23bc602803f012e020a09bc2490b222cac48a40d981ae059c02c8065008604dc129808d0a9a153c2ee85d70ab615ac2c6856502e603640de8937126624fc58c893506920b842238930837b035c0f3823104a6059c032851b053a1e1c09f800303da080c2bc822912aa241a06cc17301ae059c0328043026e094c04685510b8a16642a685dd0b1a000401680d9126e24cc15c890d00a22c644438935012a111c49882e106860cdc1ab832512720f0c1f783f5089e10fc49d40d982e604dc06c89071202132206cc17301ae059c0328043026e094c00081bd03d603642e180a1015208dc28d84a5057a1e1a11bc957088e252c19b8325091e25aa0f5c173026e247c5b9834118120b920dec51f09ae259c2e184a303790366037851b01b105ce06b816700ca010c09b8253011a153c2eb85650a9a17742b5855b00b2000418c81eb02e608dc14e88f7169224fa11bc0650a361e1c311813f027a1e1400180d1029e12940f6889117da07f4101804110f206ee063808282e704dc129816700b20194021851b02e623dc486893f00de12044088831031e12840c3c1f903fa158a0b9c0d7026e059c032804304a602342a785d70b0a05cc48388f3030e2e842644187815215720b9c00101ae04dc0f5816700ca010c129808d0a9e175c2b28059005a146c11b81bb00de221c04a8173096e158c0fe831f03f105ce0c3800101ae07ac18c8065008602342a685dd0b1a2fb41a6896105c605ca0ddc3190376247a11bc00101ae04dc0f5816700ca010c129808d0a9a17742c6851b013a02a41ca823701b303640fd4237923e2d7c31a41eb8a3e23fc26b8967030f12041c78812826f035c0b38001026e07ac0c38bc3046e092c25684c51279092e0328043011a15342ee856b0ab6016428d829d0c4604fc09e8003029e07b40fe820303fe092c14dc04316ed08de06b816700ca) (q (ReplayFast.packedGroup 6 0x2e7c02a866302a621b205dc4ab06322f4405d8237053a146c5a940bb853a0324026851b11c2188c0558b9f00aa196c05bc15310f102be03280c9015e095c49940af8192013428d829d015e23f44a68961090208d431380ab04b20182057c29d0a42146c05b8449089a0fdc23480af12e212343c986f7120902de14e80b7091a14ac5f940b78a4225b405b80af08ca03644b340b9808600a4032837b00562df405d84ab072a2e4405c88fd129a02245fb8960817300a45be804300ca02ec2558395087600ac08080b8821f1234002410197220dec04b81010a360a740878787091a238405f808d0a9a17742ad856b168a04f2087c8891839035e1478106817702ec18c839301ae1484232810f0c5224ea087c23101b2234449f8455091a200a06cc51b053a14ac3c0845511c102ee1d280af0176035e49a8b9712b902ee05d893b12da0a742468bf2817702dc05cc005091a24fa05bc52b12e102be0ed84d109150196000851b109a21445bc885a805315f40158065118222bc05f8029114d0196453857d008600ac1d1802900ca0162044c959017e235a032c29d0a42119428d878103160ec446c4059926e02fc4684055806203240268b9f00ba0954128404382722432015c02b045e08b447b402b82762432014c3a117220e8c1bd857d16fa02340158028805b076c49e402b86f60e845c8808d0a9e175c2b284f109ce0a3c5a58bb111ed000e001813e805315442e285990a9a17742ad837b121a22d448a8919119a115421f83ef021d00060148001005a2e02000c02d0a3600ac0388001029a008c1aa839b00c900060148001005a146c02180551169010e02c800100562c6445e8341005204440218b4f015a2bcc343867516b62d5c057404396c200a2015c029005a146c015806d029a00845b4802b0df600a40448b4f008600040888b47091a05a2044c02900ca0e8c46940658df6010c032811702ee2372032c89502da22a2015c029005a146c015805584860b22015c029005a146c5d9802a8087035c016806500520154044804280ab00a401680b701762fc4089404381ae019402c8b190052000402188b3117a22dc1138055169e02b41c684811716180c5b8406580ca0474014802d0a36091c166828b0002049c15240898a36091c166828b00022efa032c02909e2139c03280890df6044c1498b32811302dc00088ae80cb00a401684f109ce146c0328223059a022437d8292811300045de406581ae016401482bb000222dc45f88b300ca0e2461b4065800222fc0348029008602345b8854f167a22d202cc029000200b427884e70a3608f416682930df62ef2014c001178e00a458c8071000200b428d80d900520154038802d0a3601640a6802306aa0cbc1c8839b10dd0166000805917ca303202cc001072202ba02acb19000200b41ce8c0d00460bac59888bb065622f2014c05900521644015851b00da00b40a680dd0df6022402c80290b2200ac28d806d005a053406e86fb000204442c8805480530164129802900ca02e437d80d189e2139c06840b9800200b4464802b116e22fc45e88b300d20e2405c8175000e12ac44940b9817201bc00081110086146c046854f0bae15942e181b7093e063c0c3406580b201942c881670055015608d8055091a06ea08dc1eb11590196014805904a6019406bc02d06d1019618c8b950002232445f88b300ca05ac4574065890201a400088b70172010c2e1405980ca3014032802d0052016408d806d0df6146c0a6801501ba008c19080d682373004000802d117e22f4459811b089a0ffc1fa8893023e230a08dc00103e222d403488b70172001c46288f9053501660328c0500ca046c37d81230052044c28d806d005a053406e84b5048a0164044412382ea05ac44a4113816e02e44674059870a01a4600851b00da00b40a680dd0df6010c046854f0bae159402c8229112e044c440411b80ca000446384ad098a02be19788c080cb00b428d809d0742019437d814d01ba02bc06b40cf97862e3448440af8a3602740168065029a037437d8397065e04dc452406580020e5c1d088c1065e22f2014c001005a146c01488b9029201b45e44029823600b4290851f0052033c2c8823b00ca02bc01583a700e20d441aa8bef1851033e0148001005a146c067812300e22c641aa88bd00460532091c0cf023600a4016812300ca08e40b3c51b00da00b40a680dd0df6059c044851b00da00b40a680dd0df60004088848d02e5059e28d806d005a053406e86fb0379048e000802d117a2324015805100de08e46058166819f00a4000802d024600a401680cf089a0fbc08d825306d20c645ca80010086232445988bf005612041718211063a22c42c381910b3615a40dc40cf8052000401680cf024701c41aa802305d62cc45f140cf82360c641298029000204440168b9503da019411c88cb00ce2ee428d806d005a053406786fb0002001c45681230aaa02dc47041ed800223240b3c52b11890196290851b00c900ae0008bd0805300a401580a90146046c2c880af0df6146c04e802d02cd02be0008111005a23044648b55175d00ae0008029015e02a404e811b005a146c015822b0df6053401080dd03f607b458c8b55129d08ae4608393117902be054809d00020444016851b072a30441cd88c112b20534246802103f6) (ReplayFast.packedGroup 6 0x173c2b940298006146c01482c4805710f43704029800608f427884e70a360a4c0c082c8800b0af435e4003800a18ac00184f109ce1bec1488bb0800b000c0008005109a00b4000802b109900160018005019200a4583402b805203245a64029806601b4290851b0c09001e01a8afc800b04cc088806d0002146c428800510b61234424823903f60084598817f0085001611f8001095e131c42c40038006177c00180050b222f44463823b11b5000e00380030c55001e0018007008e235a003c0050006001c0158029053a0114065804f00b501260cc81b080531644014402b8056001400180070b22013c014829d008a0154299804880ab0df41c48966809300142c8800300520a7428d8621000a1644001800700aa072c0e9802b00520a740b880cf16fa25c4356804880ab001400180070b2200a414e8045009e017a015c0050006001c2c8804f049200ac1cb84b1098a246c14e804515ed01260248055119e02cc4314055817a02c44354049811a152c2ed85450092233c473886b02a600bc1038076809304d42b140458a3600cc0188b9d10ba196a015c0050492000c0038591009e147c6028097005600c425784db03a60172001c005009e000411d8045109a073c0248045126a00142c8890d000624fc2468001109a03240e788d1009e2dbc0684045800a08ec027800100ca21440e780450093070c0088af8808b015403280450002214400281cf000625842c8891302e223ac11d8b7d12b202241c1808d00ea01ea022c0450092228c057894c80f703240e7823b0a9a17742b58ba70d1101d6027807480cb001400180650192073c11d804f00f6070a03ac18f038501962c880010a36216c5bc884880070154002823b074612c4263893d000a08ec02a83a30962131c4af8005047601541d184b1098e02dc2be849d0b222df402c81cf0192098405c829d0176000c5da857d0192073c0278b6f00e9000e14e822f03fa01940b8808d0a9a17742ad856b000502ee05b83a30a36011402485f91142060c61440b98b22246a03ac0bf016221d2032c38506fa253a02cc00110b10156002859116fa013c00082bf00aa213449a890d11a224ec0e780c9070e016449f88eb091a18e405c8933115616342ee854d011a02c45b7886c80b324ec1c38001109a03240e788d10b22013c2be80b7126e0164499807500920b8c046854d0bba16341a1835900c9015602a80bb05a6237205dc52b05a6238202ac2bf000a08ec2c88b7d09ca139c28d857d00aa032405b80bb01ae03640e7826104ce07f426385130206040405f88cd053a1e2a081c2d311b10406046854d0bba15ac2ad891b053a000e001868881b308bc096891900ea245206bc23b06f612d205dc52108ca146c024891112a6253c46a829d08aa189205bc3a1180901560008849053a0152057c1830955001609c80050c55011e16a89268057148428f821d02be00a414e802b0a361b1416a820310c500ae28d88cf10d6054c32d402992120b5446640078002212c16a8844800b146c0038099014a024c0538165000a22e445f88b300d2011c119854917a22324108821303ee07ec1c488b110c207f4008802f005600a405888ae80570004421835706b6230457c825b0789001600380a50132000428d802b109a001448680af03f5001601580bb127e001c49a8005091a02da068c937126a148428f886d06ea057c1ad81530cbd02de000884d012600b405c407b80220172032cb35126100ae00380a50132000427884e70a3602ec015885100ca0a5c05b891303f601ec4af40b792c2146c14e8747094a1d12015c51b000e029404c802b03f6009400280a7013e0c82015c00709e2139c03282970176024c04f802b16b213c427382970a42057c05b829d01a2123429b40d18a36238443c81530ca102de43488cd02a6194a032c0bb000a0c640038093014a026428d818300ca2e7c0688011006207ec05b40d18126027c02d40b78a36232c14e86290a56196c05b88e08177152400340558a421194000851b10ae214c42284550f0100160038139126a23dc05388a7127e24cc240852111a20014246890d1876084c0a9815f0cc100ae0008849053a0152003c51b000e01bc11c81fb000200ac42680af927a01ee0648017002202ba032c00110b6010e29588568057001c03782390a3607ec0688021002e13c427380d6805320cc03d40078052001c5e8817102de0afc49a890d127e2274255810e800f00ac45c8bfb000d00ae5fd82be805313c42738029052e010c5e8802b00ca24d449f848d0ebd02e6000884d00a201740198031173a2174331406589e2139c14b8064815f076c02e40558002146c616885a8057010c5e884f109ce00a414b802b00022124486891311e6226448f804701aa0e2402a885f073e11341f78bf90206155c2e28567119a02c4434803115fa301c4724055922206543ae404389e2139c0148297000208fc2be80551086230402580c900860e840bc80aa8087224c27384ef17f622f420380431189015611f802900aa2eb427884e7052e13bc5fd840700ca24cc49d80431139019614e851b0e81015611f84f109ce0a5c00088490096032402a83a10c2a02aa02ac89909ce13bc5fd8911080e2464021c3f10eb500a6021802917a202e405780650192013405d893511a224fc173848d0156))))) (q (q (q (ReplayFast.packedGroup 6 0x13be236834e89cb0ebc24e44e38b9212ea263c3af0975120e3f484a30fc511f606785190a16109a23dc4a1094a207a23cc4a1094a1f920d9c4a1036511761ea84f88823036c14943f1832a0e721f7c31b09050e961828b1c870b102458f42a982ea17cc297424989460c3a120c2a90371089e20887c682430484263419d833a090409141b3894a1cda0b7c0db03650356282847c80ef032c0f7405f88f211ea02dc5010749005e1248134802b146c05b802316d6029c606817d0005000628d80170142048c00a809f16622df4026804b00b6011c06a805100ee00640518c0d00f60e1422e804f00be089c1f88001089a0fbc0b785610aa9046e120811a89a30e6c14f44cf84ee0a3a265c4f7052507060e481c085c30abc17044c9860e0bba263c3db132a04544c44129885e043a090c3db024204a44bf44af8fce0c1c3de413f833a04fa23ac43308e906660cc8134895b12b405484ae898300f404144ab881e104c3ed4037806e2c1a030c0c900c112a621a80d8894f167c22d449d8bc2116a247c45f0a490a1621b828488ff268c4d38327134910ee193899287e310ec028804d009613bc273805b080e0fc4318447d8946120a23dcad1066e2b7a23cc32b06622b5a23bc9d10652272a23ac4970a49117602580750146013c0258019181a00a403d435d93a60d744be444f94ee0cbc53c44478a062bd221fc4350509108e2118a5702aa27ea211c15702a227d2205c40b130625cc0a989808817102c4bb81551339102e0ab815112e90fd61fa861687ff11b40dd43f5875e18721f6c11913450fae1978a4087d3014402683cd08090f9e090898a87bf04644bf43dd931604544c143db8256049c08e8a0885c70b8c2ce43d98a1a033a1ebc04d00960f5c4c98119134d0f5e095811d144901860ed806085f30f4c17c84f88793140c58043b18a3614921d2c3cd0747143c27c439d860a0e5e23781ba872b10cc232438f860606ea1c6c41705170c14145438b89be0f5c03c438784ea03c409d4383832a172a1c0c4f7162d0dfe1bf89ef06b227aa1bfc35b06ba29121bec42305290d4e218835286f72bbc2974369860e06ea1b0c17903890d4e24a835286ab10bc20f828486a701c403583b906e908be23781b882b701ac00d800d00da08bc0ad4351829a150425d434f829a05b40dd43498bda14ba0d0c2b103410d160d5821e86870d141a18a1502aa27da1a2c34514a50d1e00d8099020d09b6136853885370a6c0e24345941e055c4f8434382a2054c4ef4325848206745c24323807a021a109c4a50a7e17c418741a183d2084a0cfc19f034213e2190c4f903420ab218fc199039a2e1218eca6902a6296218bc35906be2812187c5050a5d092e219841f079a092a177c46f00f1089611280ab00da0ab20fac48d03e9089603782430155019e112819303fe019a173c3f5073e02ca134c4930576079c05e426384d2025413142e583d2128454d42e395de14b2170c2b70cb10b5623681b8859b0f2c20581c6858f05a42d342bf88b205fc2fa40b981ba02e215cc0dd01750ace12182ca855306542de42a789fa0a6c0e742a583462c5a150c30f00260c5a14ec14d0a82130214dc17902c90a562858b1e851b09c4156428b850616a40dd84df03890a2613880d6850f143c1484285879a043a136c593038d099e0d5822a84c3063422d425d81ea036212bc2710179094e0cd811e84a303dc068424b81ee043a11ec29f181a0bac58142398866058a11bc0e904e202e20fac1ff032607d20fcc04103f108d621b852484670bd417984f884630e4c589422f81fa10dc0af422d87422c4a115c26f162d08a60c181068447133c29240ff81f603fc06f8b16843b0324583421583e60c52109c543054108461c983c283fb132c29241fb89fe14920fcc3e5062907de0c0804283eb089410a80668367008407280d7036507ce17782ed09f100d601a8b0683e30a34276829483df00cc58341ed8a362c6a03cc4fb08f5019e03381ee80d301a41a2406380c601e20f5c4fd07b9073e27e83de838f13f41ed41c589fa0f620e1c2b515cd06f627d847c837713ec23a41b989f611da0dbc5d90b6906562ec85aa8323178c2b8418f8bae157a0c5c5830b01061e2c1857482ff16942d141798b4a165a0bbc5a50b1505d62e785be82e7173c2db41718b9e16220b6c5cf0b5905ae2f785b882d317bc2d8414b8b8a052a0b3c5eb0a3905962f4851c829b179c28e414b8af609b2004c53b0011052606180311699051e21b8b20828b142c28a413f80de0f2209ec0cb15f5022e035808a810f01ac043413b8a060a1a09cc071069d04de0388352826b013c0e3412d809e0712091c06f03f5047e03781f4823701bc0f9411380de07e2088c51b0551043e28083e8820f0134083410d809a0432030c04b00c102160358084810701ac041410b809a042a084c04d0211040e28083ea820314041f340d98a020fb206bc503050903462818288819f13fc28940bf89fe145a05ec51b054d02ee0368146817301b40a240b780da052a059c051064900a61a080288163140c58840af85e22c22046c04f15d1000600088568113000442a407b8002214203bc001109d01d6000884a80cb0004424405f8002211a02ec0011089016e000884080ab000441f40478002210a022c0011099010e0268b64805b) (ReplayFast.packedGroup 6 0x61c3fa40fd80121f54069c0fd0fe21bac06987d081fb0eec07e8141028604240e284fb04121f0437085990f5205940bc81c284131d441e583f10daa0a942d541c58a1a15d416080cf162e0c7c149418787960714104859481fb00ac21981ed04862c5c07e40098012061a120c1410309061e40c87d509221fd209fc81b0e621fd428386ef06f6050c0158433030e0aec3b18111017a050409f8582830f1284127852f054a061a0e3c44d076611a20cbc7c904021f120c8c0970899052e1e581908013146c01584330ad20a6420c84570aea0aec00487f10dd6034e1e583f0801313ec23782410c12182c37086ed0942141c1e5852f0be20a0c2dd85d5038a071c2db830905fe034c0cb814b001112461e5855a88af1d7c015851b086615a435f876104021d7220cc02b0866146c2b487d30fa21b6410087ce882705b416a43f1860a0ad414d43bb8b021c4a100c49f04010eb61dd83b301550e5e21b810e86831344299402b805609c41a0420586160362015c02b0e6215ec102437b856a1bba1b0c1a7035a009a102c02b101e08141a0c02b0e6108160158205100d0b8e24a8378840b00ac377802b103200ac102827101ae106405881a30a0603ac15f87b50366095c40d42bf860e1524264425789420802102c02b0fa9070e18382570386073a100c4fb040214fc594853d0b9205ac25e81ff0b6d080610085c90b5216ec11782050b6d09a629a85b684af13ec2a541b3892a155a015c02b03662002107c37b0b8d06ce0d9802b100506ce0d9802b0e4d06ce01581b30b0a16b20d9c2b50dc90646182841b06c1050e0108142830f11bc2f885f30b5206442dd854105de083c2488341097d05fe0d9872c82cf0afc298402d887215a2015c187005600b42d887af0e52051c2cb87cc805b00ac01687ef0a6e1ca4138818d08262c8c27e857b0f9900b62d8802b80561ad40c3802b0e1e13ec2c6402b805600b440b875f0aa21a7a016c18709f600ac016850b02ce16340bf420982da0a94264417f805a061c27d802b028e082435f86d90aa205fa0e1c0eb034604ea0b3c7b3069e1a32016c271005613ec0b3802d0a1a15d41618b1701ae00fc0778109052601240c5c1cd019d00b63ad802d0d7d059e21e82dd0d2a15443ad402d856a115a015c18700561ad427d824f056a00b43d883ad053900b627d82b50a7e172425084c6805713ec0b3802d0055061e28d84390ad2061c40681870e52061c0c581470dce1f3415a818d09fa070a0c3c4390a3615a40c384fb102e1cbc104c6ed056a09c4594816b04d2204a0c3c1870d6a061c0c582090e5a090615a83f084131cb421c871305560bf41048576830f062c0b3c14702ce1b640c386ea84130e0c1cb420188de12f41008209048216da0c3c4a109c5059e27d82b50a7e059c2bf818704ad070e29f81670afe061c0e1418b8a3610e42b482e3101a0b8c29b86e710161fbc15a818d0942141c29685f10bee06440c581c30e510d0603982fd068216d2171c51b087215a42de86ed005700ac37086eb031a104c28384a105c611622dec4fb0a3610e42b482b5005a0b743f98457831a104c59142dd887a1fca016c2b50a7e15fc0a6802d05ba0ad429f857f029a00b40c68b230386104c38f42dd856a06340e1845684af06340e1c24f05ba095c2c281c2834b13ec0d245b9826a0772154c2a90b6f11bc24943218a360c841214553875e154a2dac3a706e1138e1d7838d09c516c615a86e68a97152c29c417f8d1a0c1c1cb85af02fe105c1d482608b1b0ad42c64585834602c2189c1f306251606394871f0e1e160418385848b5b13ec29e45ab89fa0c1c26485af02da05e40a681c507961662201c403080a0e7c224444b812e112a2d2c0a70785095e15d81e704ad168e1e984f88b3b0b4c58a459b81d62c9a2ccc2b50dc1165e27e858c8b2305fc2e8458d8752154a159c2ad056604422c5c24f097903f6008802101f916261808b1c84d3084c252847104d103f607e815c830b02640c2458587960a6a255c585082e12ac3e545858b0a1f6a2c3c06d003a090a2c2c40d0ff1160e08481f08b030ad435a457d84e215ee07b80d688af10f438f4453856a19aa0a1c143048511462288ac308ae29c2228c45308a229b22bcca6f15821154564416180da01ac0b0453396320a7c29984068aef0ebc575453b8a760dda2a9c41d0aa50aae1e684210201061605281850555133e13b84ce8aeb09dc28684ce8ae7093c0c48a5a8ae30c6c06a4527879a149a2b5c107080d15a624a81fa8acf125c1d845278842149a267c4cf0179159601c80c50105158e15a86b88ac30ad435b4243855a0444121811e8abf13fc28d82770a1a13e22aec4a50fcd156e1828361873a0d842d7455987961fd22abc51b15e9059615a81648a9315242d7455588e212941f74553831a127214dc4fd05351546286834e8a9f097c12c80aa899f04fc26743f189fa0fc429c454d8076022a1a7c487019d0696237834e831f063c0d2454b832a13222a4c179039d15161e5826c873310f4591413985e20e6409c45438a0a208a29ec46f0bc914ee606839106f114de21e87ee84bb10d4186825c8a6b16f40ca83968a67029c083452b855e1c1a294c3d3004d149e28584008a3b05e42d74517856e193a279c4f309d2100228ac17b01c602ea289c2f91819)) (q (ReplayFast.packedGroup 6 0x86010850113cd0b2e20280db01e9091e123813482fb05f416541f383e62c5a294c4250a310fde18283030f4904361fb810c89f30ad4157864c87370e6c2ba435580a20d52105c9c706b62712039c37f148500860398501145a082c51840118022008407d42158082085201ec03d042903860708528810b00e404243ad8a0609ec1d684f88af3009408941b18042003c0d844a9892a2bc2186c30d095115de24c82208aeb0bac606456f885e11a22b4c569141a049c4c94569822a04744c342dd85ba20122adc55b145204744d5455b825604644cb4557814a2e122a5c52d066a273a29ec49709320f12248c46d092104c60668afe808f011c09845378a362edc164445785fa115a0d7c1af01f204ea297c4990055031e063808282d7127c238816a81cf2c641b8406181ce278c29780608a6b0f1421883c68a67067c0914531814e024c1e340e792e604ac4ed40e581ca039a030c06113b914be16d89da8a5b14b44e4832f15a514b6193832b13a90fe658b8b27007e03ea1c8c49704b60e421f9c2bd0e850f9e15e874483330fe41f984f8825b06640964131826226a408e8a26826304c41f345018a02081c0ff89e88a0327941018a2e833306640f244af88720dba253c12b023a2882211c4af10450f7e1758314855b0ab40be80bc87bb06340c4864a87b70f6c1ef83dc868b294408c8a8282c303dc21b816080d701ac0378344841b0af41a4416b841a07a40b5856e851b143405f412f884604ba036c06f00da0a321c8c1ab04350e361c684a686cb0d9406383910789138e41081ba82eb09340ba42358a0208d226cc4fb16150836158820c89a300e4045427984f2009a061c433017500c601880c288a30eb4175800281b310dc06c42458ffa103c3f34157848a048a0aac4870a3105460ab815502a227e20abc9f302ae2952097c9e11432054c5094047823204ac0978994802b005402341838126029c1e2410d830604321efc12507b60f7a0bdc4510af1038e071817a89932f2c0ee44c781b6042a258c0f7164d124e0d1822a892312ec1c181ba83cf09244a182d4837302340ef417588de05b40ba81e703710a8e43282a286e7013c02684f509d20a4a0f3c5b70346079c10d437186e6148c1b8446189f614fa22ec1ab162d115e0d181bc8833025404b84b08803029405384b087e301b4035815e863f017c4ec427984f20c7a061c0c3010d09061208aa105b629ba155c2ab100d0f4e1e982fa87df143c2d143eb83421ffa106c1e9041901d615786b080cb01d4032805487d30c2426c43d587aa2a4c500820715150f561ea81ff041627fa1eac9fd04062a221ddc0930b4905ee0bd810880cb2d7433b820300c9066e0cd8112876705ec0718106875b303400143a389ee035a0c0c293051e06040844191812606421cfc24717090e161cf8b1286f709bc1d1436b936a2a941958aa682d705ac249435585d209ea190c2bd0ef5039e07384f8863f143c22e431381de009a13dc27304ea009a13cc27904f503f602780a101f90c2604a8097096909ee13d802685ff12d426c42ab887a1fd2152c41b083a1f6a14cc79b094a1e5a13fc50f07aa09ec27c427d857a1cfa12ec2bd0ee9090616882d314c907ee21e8694838f0af43a44185886607ea06fc0df01c213e209fc2bd049103f6026809f059207c2004c009081200ac21981650012102407e813f030a071c59284150ffd04fe004840901fa06140e38277164a04fa0e3c50104ee161c0158433079a143c19083e902820aac16084ce830b002407e840900562c9413b8587086606140cb850f099e0b0c16082aa832f106c15240fd80121024015843301fa05961dc846881fb03f43988009081200ac219851b03f605941c2843309d60bfc080416582ca002420d86d882cb00ac219851b03f60024204819706fa071c015837d02c9071e27b827d04fe0974080830b06ce2c3c23082410899059627f81c702c9065e015837d01fa002420d8719082a065a07ec0090afa0a64069841b01f90a66204802b05320ecc138850308660594231814108990a9620a87ca853300ac2198468844b1b7c20786e2830f29141f5898e81eb101411484008013061c14c800909da0892004c1870a36002428082a5005606cc184835501ea10cc14c83cd02021cc4285831286130a9414c802b0866118c2348241076e1132155c3ad08d108262198524838f050421981c704110a960c38731053207cc14c8b25005610cc28d81fb09360a6400482a505560bfe1b38468854b00ac00484330a3607ec14c849b0a0205941048141038d0a660c380090056109439842838a0e14143fe4257812a024c16541858c8e190c12b860c82cb00ac219851b056606140b24225963e1cc2104c43308c507ce2768b1e838b0edc1df8224830f15f40044165830e057a004c1650011061e219852506d60e520b2c27704e21c020a1c49f07dd002600480d3103205940a1800901a6061a0e1c49b0a49061e27d837b0f6a14e42c981c30e61059600480d30fa9050e00480d31032050c24a851b088e1cc20a1c0fd0e621bbc0a183a71036093c250839d070612fa0a1c7630a1e140c0a18587005610cc28d863d0d42035c58b81ed06c2056417c81f306e103f63f586df0a36095c3f68495088e1c72069c37d0055002600480d301fa206439887b5060e) (q (ReplayFast.packedGroup 6 0xc340a98a108bbb0cd41978aa2861b285c1958a1882c3058407b830c8ba308840f243658ba21bf20afc53100460d94597815e8bb710dc21c82a0887726ec19389bc87db0dc4039874e830f061c23f83ed023210ec4c843a38746040a1bbc43506ed0c562de874c8083010418a45d985420cc206cc7eb06021efa04fc09f01b1175e1bc829e8bab008c00980fa8ba703fc06844bd893e12f21c9c3930199174636f85bf0de511de4d883271365061e08e8477030d0fb61f6818688ef0cd41958a4880bf017c23b45cf806a2c1c07c80d08b8f0f94186c30b0619105620e84150ff117165728aa909722b8a2e1c4f505f503b607685be8b831de40f486dc8b7f0c142a4839c8b1b07a436f40518db61f5c0288776807f2c5c06b803f160910360f387e2844f089c20b840d0fed089e11387d8872f0e5c06844df89fa05340b683050376137c14d42d188da0c1a07ec49701fa1eaa11bc2d1097902e611b80b889f30abc27c4085812e0212186c30d01ad115e22b82508b130abc15a866c8a9f1f8c26d87a28993153c07d4497875e163212dc2af056a1b0211dc1ab092e096c0464221847604d210dc5030411023610d8221011a13222b8c829049e1bd21e7c46d0ae106260c48588861b13dc18641f18a3607c219cc439067108161e7820487f309bc1fc40fd8a1203f22c4c18d0ccd0e5e02080fe850b03dc14242b7856a0abc361427981ee09e41cb4255856a0abc366421f8b121fba091c2b7055e195a040c3030f4501fe24c81ab0a5a1174139804b01fe01fc1108123043d012e040804b0247095409145bd860a1d2a2ddc30506061dca22bc4570015160604d85808b6f05840be830b001516d626b836101a10c3613984d7061a09ea2d8c2bd03e916ae15a86b28b4b0abc38645a3805616421e8c02b0aed04a608584c707a204a2096c12d03c5166615a82af0d95094e252869e842f0adc15a8648807700ec10b40b98172035a0bec253035a069c0be426984d204ec07980e1059509a627b827501e9094e58b80d101e609ea0bec27b04d2035a03ac2b500e902f613880b1017a05f40f640bd84e202c412980bc83730e440d5825b0371165e15a86ba83230644232435988860d622cac27b09ae035a2c8c2af056a1b3a2bbc2af056a1b222b4c09704c9157e11f81e281bf037c07d42178106085c1f440ab877a0ed4055454f88e6037a19bc51b066d147615a82af0d96099c384427f88e609fa03cc51d00f1151604980970891112e049844a8a2b0abc38244f9856a1b1a26bc0f909ad0dce13b8373022100f61b7803d06e913be15b84f889c709a459344d781e2009a238c2bd087a059a1fac36104550d7e1388b17035a07b4144835d81ba03ea0cec49503390d66217841f08c50c9624a8446852f07a41544175894205d211ac4310791067e0cf8112843b09dc11a80bd02220c9428a829683e308d4015418383061192039c073023a07c41ae835906be25ea0efc1e1043a077a13cc0f7074508e65e582388003000413c43d78002153a070c00101c10eb600083ac84f7000413d41c5800207121b0c00106c102ae00080aa804f000401343b180022bb21d2c1d709ad0dce071829086730ec400443378a0612a2040c4990102087a0bac54102ea12f2158c2b109dd0c4e22d859115d50406185810084d3000407983128417036c08440e581ca04220f8c20b12f1050e1d7856881fb11c40a140d9933204ac51540a38232266a04fc11d023226b2048c32b14f901460f48268809f0c1423683a4809b13dc094404b810215da005c0f707460362000c00b0c3e027c048800b00020144027804d00960cdc1b9833901fa0a243198641063610a407b85fd0312269408e8a22814313f42a2409f8122002c000804f009a027c19b837306720144026804b0c66190420a831b139e0474525409f8016187a048c60f0017027c005401988da0f2c284830509c5002e0f880a3014201442ff84870966187400c861b06fa128c30984150636002c2128ae08033028c04883c707ea0f5a005c61900a20134025801900160c5430883051386047452041f1819e142c30d8051009a012c309831b149a04744e8409f8142027c027804d03e20cdc1b9855f0591163624f84ba89df13ec27745878aea2b2a0facacb157e123454c40c1818207d22c2cad715be0c9c57141cb83962cea2c1c11914cd160604c806d05910fbe27d84fd0fc109e61f7827886ff0b4c16d8a3280e70dfc03989ed06be293a2bfca8714fe120452f457b8346079a1dfc3bf09ad045608e81151309152e5058127131914b60d580d08237046c5a8828e86d31bcc37f81e70df1033606683c6860f0c1c2a4836889830dd4260836e89b711b41c744cb857a19421bdcaef061d06761dc84da81d307440ce8218816f03a405b415b82c2056a087c42f021d081621a820480cb2d6c032416f92662c64001400f801e05ba19cc50306f50cde27584ca86630cdc2968331065a0ca44e343378a960ce419b833313990ce656683391385152e2a58ace846b125c11a45478946083a136c4fd04d9043e212810e874b15ec1d2418f831e151a1d8c499076115ee28e81ba82cb10c40b2454b8a962b6a123c247011a02f22bac575105a129441745758942128c415420f841e12ea248c4a30921140620e841b082a1f0a080c4350201) (ReplayFast.packedGroup 6 0x9cc26b84f1035613dc13884ed043208ec1f280550a5a03e41f283e3002a108422e827104ea042c0c384f1035600cc05983c90109015622e81ab09ee08ec27a83c1019a12640464033858a04741f984fb030e0bc40738073088a048c2ad809f05ba03a40ee83e7049a14fc14e85b30b920ebc07e833a802b117413981ab08d1001e003835f000e0b1400a803301a2035c276827500aa00d40ec8093017e041c15285ce80ab13b4014cb1f005100ce1628055006a00cc03b80c901fe076403d8155054a090203dc41908fa0a942e2877080ab00840aa8029854a0b140e389bf025629ba010c021008d0056003842d002a034406b85d1035a09d40d180b70052070404140298bc20f6c08385310bc2109c1fd81070802156427782c500c2151c17e8b0d031212e43b54015800e10b400a80330ba203fa00ac0070022109c216850b058a00a40d680fb01c2008c00a8083012e11cc1d640158a0610b407d84270a16005423980de8053178421680210022109c2858b17072e03fc27b8013007200a42f1823102620d5457f40298bc2102427783c1030e04e4162811d00e60fcc00284df07ce1e9410087a28043004401f8043050207fa003c07b00420b140148155000e034406b83a3035a13dc276827504f60ba407a810b082a173a003c02901e2001c5d18b4300a9001e07c80f1004200a40038077002a02e40d383610762040404540b980ee03c42818103086a022e1dd8055820e011a003c0f1004200a40458055000e011a045c021005205541628b17011600d406480930a4203c408384ed09ee100a02ac2c5021608a40a281c700a9022e07882c5162e13b41a781c7008e08a402ac17b100d00a627780210172069c0d68595004600a4102808b00aa0eec08383db00bb032c01a405581ae13b41a7800707b610ac01181a3076621f41fd8526805302e40d381ad0b2a008c01083e507c600a45d1808b01062d0c24a83bd020e0c541b7402987c602e40d381ad0b2a0084281802900ee00540fe8223013e008c08380a5025900561628045002a017402a8153099500a605c81a7035a16540108029000f00d400381d907d100a61f282810046140c142818705e20bd401481990856121c04f428587ca0b1408583fb028a11ea05cc2c50042034458b838701f20f941f184ed04f60d3c14280351796032c04982e3020e02e40e3836506fe0bc433287b5062e0c721bfc65506fe0c9c18ec31d14050dfe5358119146d0d9651c811914d90a1658b84ed069e03441f2827309ea13c41f183e101f2140c08182850aca020c1aac39303b90a1621582c505c6071c203811c820707f411181e48043008403dc271051202f407880a50175008603d80350042069c0d6859503b2024c0d18023020e0b1427783550a3d01ee01081a7035a165401183b1050a01ec06b810309da0ba41ed80f5021501ee0d381ad07620b1414080470046140c0858107014a029c2988559168601ec09684890a1608cc16542858042069c0d68285034613bc162811d06ab0fcc1f3846d0bad0a162ca802303460b14281810b020e10841aa83fd014e14c45a1889f05020f8c03d82850a4900860688b1701f213b4139802106ca00d404a813503be2c7c2444365808e010c0ffc0a5012614ca010cb17070e034407c8365006a024c0838bcb09e2140c27b84ed033e03240658273058a106404a813503be1224210844b06fe00141f3876100420464251858314c207fc52e437f86fe0b7451d811914e10d9658b8273070e0d942da440787f604dc17d4393812a04d21b2c0d1162e101c1f2827301f20d940ee8469026a108404a80a9078e02cc0c3436589ee101c1f2827309ea03e4066818708d2108405980a90ad103361e0839306ca0332203c3e5058a131c021842107f614c423d430d861a26fa118c231080d178e1b883159632061a08ec11d025604644c6411d943e04744d042d3858a04bc1f982d308fe113c18183148433140c01a8bcb0192025410c45e1884e10b4285834e8597142c16545df890e11f22ebc4fb0bc917460ec847c8b9f0f6c00382408b73122404f4559814a024c13240bb81760aca0fbc3b303ee04421aac595040a022c1e080d709de008c1d88107076608a404985cf0a4e0d541fd81028a4f0b14293854706870d0c32a454780c20bf458683f280c30b1403084cb025d14ce13285b88a431054120437f897204641bf44b994c629d425c8a6c8a3f28f408c8a7288f7071c0974469891217440ef4451845e0b5441544438ab209b221dc9b7023a28d2205c82f0b5a209a02cc05900050756282854680b312b405681d703aa0162202c4fb09fa1f7a1fbc2d5101d0d961a582fa806b00d4583803301a1086629982188683291c1938a4c867b08cc202433b80e61eda142c2f906e2126a0bbc3050ea5050e0a181bd0b5e05dc0bc833b067a0ebc3ac8127039d050e1fb814305090c7e18183050da50ac63ee83010f71014602886f1103a0ac43c6428586060c143cf405188f616fc02841c18126041c1ed40ed87de0d940d0877b0cba03b43c8407b8a42147c00184510bad00a6001807b00ca07040144089850a0a9404441378682008c09b40c388d2119c22180c2861b2b0419a8ab080bf017c18f412f825e054621d832b066a2ae2097caaf13720cbc5554061825e102c195815100c2)))) (q (q (ReplayFast.packedGroup 6 0x95424f859880830b141e0807b00820204204831907f601442bb876b0eca04942724051878202340a184f8808328744c283351435006e162800b0102034407580410aee1dac3b2814d075e05c400d8053067d01060208aaf1566014422a8a6880830c142dd8303063e06843d1403184ba09f4207805e805b001c1628031000600b428180d8805b00b40188017000e002c06680d701d6036c02080bf09d613a417d404187820b1420480550081036e2ba81c7058a033455b8b1708461dc42bd876c805b0b140188003000e140c01680d98bb60a8407b852d038500b61e08031019a2c5c01681d90661033627b85c2805b001c24485110812002c1e0803100460b14016812f03b20e04027402d805a01541e980eb09ea035a018c00705d6002c17b80250062033422e81ab09e20356276821900ad03361e080cc80630f0400382eb00160bdc018845d035613c4276821901aa109c19840d585ee04da018c3c101aa001c175800b05ee0094162811301b200c409781d9019202ea018c0070016001419881db03b200c406483d481b303541e0800705d6002c17b8023058a144403d804f025d03561758017038e0b141e08575157a2b1c1938ab6819b0b14020807b800a0ad403d40c981a20b2c280405587e609741f383050a920152027c035084e024c2a2856a805b0fcc12e827d009e0f9a00bc2c5000e00b402e8003019200b41168007005a01741d0802505d2005c00584ad019a0d3c24384ed01ae0c2425a81ef0abd033601281570722071c012815705d2004c1d082c500722ab454a8309096a0844043823f155e280c54f835b04061b5a02ec07105e205f2016c2c5000e0174016800301930c9425640b9829a0a9c14d816d071500b602e8007095a02e401684e7069d02e6003805d00e205f4175800b038e12b424a82c5085a0a9449c844680bb001c02e84ad00f305541a784ed01ae03dc2f0405f87e609741f3827d079611b403c81ea80bb001c06682c501aa032413c82a100be017405c40c984f2131415282a1066200d404b80c881ab001c06682790782176420c8034819b001c06681ab04a210b2066c007085a03dc005843706120c8c0b140cb87a20adc12a82bf04b5020627d8080819302ec1e083c3098a032c02f40bb866202e40ed824080832b140208aba8173161405c8ad5065a2b4205cc33306522b7205bc9c1156e0cd456340a7891215d42568ad8813f12242c34039806600e43f04099881a1fa2046c5ad161a175c182846d0fc5022e3c88827027e208a042c4fb0a7216b45868195060a153a040c4fd121617043ee407f8a72164c3aa821f0e9901ce2eb846f161a137c040405783ca08840f040439562010c54b404d8066011e16a82ef1055010e06c80330b8200e618083050f7500ce18183050f4d00a63bf83eb0dc5009e03986de803729b409589bc802b0e94269400f801e042a003c015006a024c02b82570036001c2e981ab03b214640144007800e005401a80cb0ade006e00a803500ae006c2e981ab002a00d40498057003600cc2e981cb03b2032c04b8257012a0324003802700520df406784ed01ae17540fc83e9007101061938ab4807302cc259851f07ce0d142bf8119068100a6014803384e20a241ae82b28053174c01381c70a3d009e00781068037005401a80cb000e107c2178190802b00541388289016206b422e801b01f603740f64021848e078a00dc015051203c4138845d0176029405e4015800e0084006801b0132027400a80fb085e009c212837d089a118a013c021068e011c010800d0036005407d8033000d0086003804d004e008422e81ab0a5a08ec13a804701fe00e42ea8397008608a404980a708ce14f429a853b07890086013802101ae13b458f802101ae13c401380070a0600a4254812101a2153416283b3038e0d0a014c12104ea041c052807e804301342ea8041004e0084023804d0baa00a400383b7004e00fc26380db09ee13b458980f480e71fac0d0877a8043013401380208053009c198804d0baa001c1c28466804f0134013852d01d611742788409058a001c014837d098e08d408e83f307ce01ec23682e1060e048a014c52d03560e5c22e84f104760b140038429046a071c014845f025e01861fd811c8053071c162811d021a060c0214027800e00a406b8275004e0df403940278052035c13a80d1034e06b401384f509da13c427b804d000e140c21483db020e018405282a1095201fe2ac8489025901861d983fb020e0bec049808300c2123c1b181368053001c014837d098e0134162811d09de10241f984df04b901ee1f983e709b2015623681bb09b616f2014c04d058a00a40758409007e09ac0e380ed10310136003805500f6013406b407b800e015403d8129008d01ee02a8007008e0d640214055800e107c02a80d704ea01ce08583da80ab001c2128033883e0b142638029838e0472003c007011e01b42c08035068e047415e8622802b0d1c1ed4007800e11740d584f709e213b41388219002a00a4003852d0356005407f803908ba13c427b827109da086411d807f07820e5c2048033030e0c6458c82c5023a01cc1f983e7024613ec26f846d0a7e1e942d980d48067109c1fd83c105a50056003845d09e206ac27b827109da086411d852d01f2005458f827308d10056003852d08ba) (ReplayFast.packedGroup 6 0x165d18077160e00141ba809706163032002cba300ee0de2001c503000e001421980190006159c05e84330a06159c13880b103da0cdc054829f04b202541448159034e146c0fb857d054200d4010848703fa0fb2001c007000a140c00c8003001e12a427384f1069e035c07b842902c9003e00280070866006400b81ab0346066c001800f003a121c294834f09da035c075801f058a00b408e401d858a071c00e80f7047200ca00dc7eb056e084c3f34003800e0014281801906fa071c162801b092a12a41a983b9000601140be834b179608f200dc00506fa005c00381c7049606ac0cd81a3058a0a8401c8a9500d2006c06b80eb00721db402685af02f2106c0e7401b835a06ac21982750502057400d8162802f0b1400380050a06006458b825109ee13c4276847509520d3c0cf81c7002e00761508429032e010a00bc007000a10cc00c8b1709e20944276834f07de140c0e384a9041211d413584f7058a04dc3b68027162e13dc28184f109da067c1a7827301a203cc12884b705420c145468a95155a005c0fe84c3099a2abc02580c1153d006600c827101620a2400381f7000a117428d84330a0607b405e8141012a02a401a85b906fa0614059844d0936119419c8367095a1d9c3b584a3003a04ac051401d94f62a0419589ae8033001c0028433003a0014017837d00460b140038433021600c406b816309ee09ac5e5810f003200ce08a854a8063001c002802f00620b14219837d005a03ac07b8b170346007c011810b023900c60028007086600bc1be802d01ee008c08582c504d6047400cc25d07e60f9c13e84fd003100be25682c5038e027a016c03500ee064200fc25d07e60c14018401d87e205f200dc08701262cba00bc05703be0e4c01a4005800e0014006c27108ba00aa002c007000a05f4006801707e2148c035843902b601c400e83110c7e006c2ef807b00a5006e003800502fa056c1f884390a4601ac037800d002e18fc04e808f07860c4404d8071003a0b14243807b04ca2c4c09a805f006a0542005c2af0da1001600d80050372001c0028079002e006c0e382c500160bf400f83ef0eda00b4565401f8bb60bf407b80d702ba09ac09980411595002e0128113058a002c2ef81c70eda012c028804e8037001400b82c5000e140c243801b047600bc21c8495003e0bf40b082eb05d20fbc3b6800303fa0dd403e8037006600b6016876e803f00140178495000e10e4012823b002e044c00d8487058a140c005876d0096013c182893103fa12bc1788aab025e007c24081d31521013e2ae87ea80972adc54d830500d100be00380050476005c00d8487058a140c01782fd05d60ba415085db000603dc12881fd01ae05740ec826b026600cc020c0411046129441240418532115c00f85a70546129412a4033957a2b1c19789c0805f0b1400583ef0eda00cc55b801f005b0ffc252816d04aa053200fc599034a20aa00dc487038d00160128017058a001c00d8041003e012c17e816105d20bb4002809f005a00bc02a404b802e006c003801f0096013a02ac05d0ed5013e16280250082002c2bc808100aa15dc3b58765009e14fc1d784170b92127402e82db097d015600582c5005a0184028c305156900b61628aca803f006c0038025008215e41628055003e05840408067002e006c00380250082007c24482ed05d2058417e8055005a00be0288061161a137c0d18409019100b617e802500820b142bc8a9b005e068c0de85a90b9205b40ec89c105d22af4040832f097600b2017c2eb00060d5c0a78a8f0326111c1b68367140e2b1c05a802f00c6081c0c740698fd616343bd401f800e002c02a801b004a01042bc82c50102007c033c5770ed61d940a68541075e12ec02ec4a10ed1013e3bc87dd05ca1b7200fc01f000e017400b801b004a0104244800b00aa15e41ab82df058a013c55b8a95155a0144030848d071201a42c7856d00ce089c26f4067863205bc01185030a1608cc03381d9050226e40938a1a80cf2a340338a9f03b615644dc8107094d013e02a801f002e006c003800b004a0104162830500c201cc0d1804f045e0262039c05d00e604f45e5837080e7008c01281ff1382041c51f811714e9018623c8482803f0b1402a8023003e033458b81d9025e14c4083811c80bf2adc5558a95155a2a7c548848d090215c2027c5a90b920c140bb87590132125c3ab401f800e006c244800b00aa10e416282f702be013c285801f025d013e16280070016109c28080ba803f008c00f8025000e0764027826880ab001c012801b0082012c17e80048097001c00d83f3004a0104005825d060a0012020c1ab009500161f984fb07ce00141ff816d005a13ec0a6820104a900b62d1814c803700b4174801b000e002c162805d00060bcc01280170082014c22e81ab01a9014e1628113156a2b2c0fa82b1060a120a020c07b0a5a03ac020401b800e00b4174800b058a0bcc244801b0a5a03ac020805d000606ac22e84ed0432002c0f98061084d010612e841b00a9006e01682e900360b1400380170912002c03d83c103e6068c0ec8041010a1d943aa84170619010602880b68037001c00b802d00ba0ba40058489004a044c1e082c500060c6428184090a220b9c119826b00f6020400d81a303b20a0405b804100a201cc03f40518b22)) (q (ReplayFast.packedGroup 6 0x1cbc006800b000205fc00a8733002f0b3c16b801a802b000400b817f0e5a0b6416782d70036145c20e80190a5e005200dc5cd061d005e00085a50a5614741d782cf03a9002e00680010b2e002c15d8563000215841d781d48017000403a82770a1a044414880e30016051400b4019883a0ebc0ba85a108b5005600a87330e220eac0ea4015875e116c2d0854102fe12ea009c0e508e60422006c019001a0df42a88001002a00640a2800d803214342a8800109f6004c58f8425003614fc2e485f1001a1cb4391814b0e2d006e39687250e36006c39b4015802a106c26f401589f61c6c2a987148027006400085510e56005400085510e56004c39740158e42005439a401b8a120e741638554803300043984013875e004a00bc3050b5500561e78173036e17cc2e5800c802713ec2518350801b128c006400f8a0e10f42ce8398801b08dc124400b8ac2165c2b183af092100261828692800f0b541bd85a6800b146c10e4003835e2c5c0d4859480030004003837d001200340008007052a000400183d90a060004003850b0012051c015843906fa0fc40be800304de2c9c115800b002600f41a781cd03ae0a4c147810507f62cdc16480a9078e0012005c34f042a0bac02c4009805a000c0048045000100260008145000d001600282db003d001e0008007000609bc593822b01de014a003c0030062002c004800680170004286804a801300040018b25084a013a003c0010a1a109c0288027051900161b585dd08ed000601580010006099c003850f000a12c41f7801d0012133c2ba86f30a860aec15a8348800f00040018b2701d6099c01580050962002437987fb0fc20ad420780a0800b0084000c02b0a06001421c8007002e000c1378b270456143c07981a70016125400783f109c60384216803d011200041198035067a13cc1da81050891003e0158495045609bc10d83b9006e0054596828e8017001c001822b0346099c1f7800b0a72102c0ca8451001d005e003802b000a000c1338b27045603ac1f781a3002e0064255800b0886006a00cc495164e03bc115826f043600dc2738180802f15d400b879d0dfe209c4178283057a0a5a00bc575001e005c00c802310560a0c15e82a880470b542d38aef027d00662ba800f002e0af41b481e703d220aa00bc6d100820e0c2c5400f8f22208c3798825049e05aa003c02b0b6e00160038005001e00b4001826f01ae06b4287802b092a140c264803f00a20a1c596802e801f0014003800304ce00ac01880eb005a06b400b84ab001d005e24a84310031003e27783ef0a72164c01c801b057a09b405084e100510016003800304de099c002850f006203e408d822b001e06fc0e6801700e202742c0862d0c8a12d42d84017800608ac07c800f039206fc0d3850f0056125413782670a0600ec01184d70b8e02ac1da80c706ee041425a82f9015a0a1a007c0030456069c287802b092a09bc1338503051e0a4c59b8581020a020c01d80230b8e14dc1da801706ed0016018802d035a000c1338007005610d424a8005077200cc0078378800b10d40018267082a10ac002844505562a1409589d6806f07240e6819c800f000c13384ef04de12b42ba80430a1e046c003804d005a068c29c8b29032a2bbc228808a800f000c133826f0086143c08d8575095a13bc2448971153a016c003846b006d010e01681a30aea12b4001826709de12244b785750a7206540208283041901063cb82d50f2100e63bd877f059a1e3a015c043007209c4058828908ba03bc015800301a6014a015c043007209c422e857d000600ac00e8046805700e4138845d0162010c14480eb034615f41f7802b044a091415a814d02da0fda015c041056a00aa020c3ef088605343f384130fc100e6021800304de2c9c11580ef0072014c14a800304de010c1158b270072143413384b101de014c1be8551034603ac20480cb00820f6201ec1cb007a2c1a020c1a3039a021414782bb1012010427e84dd080a1f5c3d083a900c2083a020c53f0be2092440640398006099c021822b034612c401c401b8642006a01cc03900160102029c50d019e07340c04047854200e4053404380860086144827108ba02c40d380208087000c133803109a2010c023850f04de140c028822b07f200fc0e581c904fe01941434051800609bc01f8292809b13f4034891c8087011c0a2800304ce13bc407881508da010a023c003008e0134027c0450455013600180470a1a00c4025c26f01e206040c5802c808f00b40018267034613bc020880f09f614fc14185b306061ef43df85550f59010640784fb00810116286826f007e062c149404389f605340b6838f0f69001e003882480832c2c023402b8dae1be436f82d10de5007628784cf058209bc05881a7003a0a240f680dd00da00ac0e280c3072a21f4220829307ae073417f403b964e03c407c84350962143c13783f506160b8c11580830076073401ecb37051d00de24985d6806b0be401e4027839a08aa00cc0330032097c0134033810603140134031964e000a017c1c9039a1352016c22b0005009e18483be80470f3408084d7087d0086121801d0571007e23f844f066a024200ec0a5023e0ab2007c00f03221302005c2b5001500661dc8b0307be130200bc3fd0a25003e1a6839b08c9001e3c881e90de5) (q (ReplayFast.packedGroup 4 0x4628285070d31003e137800f002204ec0d8818116722e1c14880a50211003e137822b164e03cc07780490301002600a800f0012143458f84090016004c351846d05aa169c2d7816902f2006434883050b36073a00cc6a304de14340a286970a120c6c24281b5030203c40d8813a8027143458f84090016004c00c84ff042e162415a8b27036619c433a80eb05a219ba00ccb0d060a1a3a009c00b0962085c1ee81450a1a2c7c204800b161a0c0c17e84fb08c2004c2cf8495086a116c1d38327066a0b8c1b78149015e2692004c019002a002c00486910ce6106c00d400989f6107400e867900121a4c15a80b8803b10740c683af06260ebc1c6867080370ad426f40198016005400784b107ba085c13184fb00321a943258673049e15cc59d899f053a0cd458640198962051410b841d07ba11842cf826108b20ebc16e4015834608ac007c00b0a1a114c3418b1f081213ec0078015028a19fa008c011002f005c1cf84110301005e148828f0aae082a00ac4df0cf9004e1cc868a801b0f64245800b8002002c2a8873080170034000800b0e761cf439c849f002d002e00684ff0a1a002c1be8b1f019e102421280150a3609dc1b982c300260a4c0e881d3000212b40bf82d70875005600085a50a2a0a2c2e482d70a3a12f4396400b8002) (ReplayFast.packedGroup 3 0xa00040018684800b1c04001c0050002000c34d40058e52000e002822b0346000c00586ab0d5e11b425280070bad000e001800b0c01000e2868003163e10941be800b000a09bc0078b27002e06a41154007859e001a001c00b000a2c9c11581a301d6000c2868b1f08121a3c00485bf0d4d002623685d7059e094c003400580161a02001c009001600141378b2700060094137850d028a005a002c009001a002c341850d163e10240a28011002a00140f882bb07ba004a00ac00b028a14340088683163e102433f867b031a11c2009c1fb02cd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20502 : (runProg 6 (evenMask 217) (s20502,get4 s20502 0) p20502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h45 h46 h52 h54 h63 h64 h76 h80 h94 h100 h109 h114 h115 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u32 (R u28 (R u12 Z1400 12) 28) 32)
  have u26 := (R u32 (R u28 (R u12 Z1406 12) 28) 32)
  have u20 := (R u32 (R u28 (R u12 Z1411 12) 28) 32)
  have u60 := (R u32 (R u28 (R u12 Z1413 12) 28) 32)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20502 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5817 u45 45) u109 109) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1078,Z6988,Z1078,Z1078⟩,Z2236,(R (R (R Z4160 u20 20) u45 45) u109 109)⟩,⟨⟨Z293,Z6120,Z293,Z293⟩,⟨Z1322,(R Z7473 u80 80),Z1322,Z1322⟩,Z2632,(R (R (R (R Z5080 u20 20) u26 26) u45 45) u109 109)⟩,⟨⟨Z493,Z6436,Z493,Z493⟩,(R u36 Z1723 36),(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5319 u26 26) u27 27) u45 45) u109 109)⟩,⟨⟨(R u71 Z748 71),Z6732,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1986 7),Z3619,(R (R Z5559 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u94 94),(R Z7194 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2271,(R (R Z4389 u45 45) u109 109)⟩,⟨⟨(R u71 Z328 71),Z6208,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1469 u61 61),Z7701,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u63 Z2827 63),(R (R (R (R Z5170 u20 20) u45 45) u60 60) u109 109)⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z6500,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,(R (R Z1814 u100 100) u115 115),(R u126 Z3198 126),(R Z5383 u26 26)⟩,⟨⟨(R u65 Z856 65),(R Z6784 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2022 71),Z3761,(R Z5711 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5964,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),Z7265,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2432,(R (R Z4702 u60 60) u115 115)⟩,⟨⟨(R u7 Z344 7),Z6276,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1590,Z7787,Z1590,Z1590⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z5224⟩,⟨⟨Z628,Z6604,Z628,Z628⟩,Z1871,Z3335,(R (R (R Z5423 u27 27) u45 45) u109 109)⟩,⟨⟨Z964,Z6855,Z964,Z964⟩,(R Z2077 u100 100),Z3820,(R (R Z5753 u45 45) u109 109)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z6040,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1229 u96 96),(R Z7433 u80 80),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2501 u128 128),(R (R (R Z5031 u45 45) u109 109) u115 115)⟩,⟨⟨(R u65 Z422 65),(R Z6348 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),Z7829,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2947 57),(R (R Z5277 u45 45) u109 109)⟩,⟨⟨(R Z703 u94 94),Z6672,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1951,Z3498,(R (R (R Z5485 u27 27) u45 45) u109 109)⟩,⟨⟨(R Z1020 u92 92),Z6894,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2166,Z3874,(R (R Z5777 u60 60) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5823 u45 45) u109 109) u114 114) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1087,(R Z7038 u80 80),Z1087,Z1087⟩,Z2242,(R (R Z4221 u45 45) u109 109)⟩,⟨⟨Z297,Z6140,Z297,Z297⟩,⟨(R (R Z1340 u92 92) u94 94),Z7508,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R Z5111 u20 20) u117 117)⟩,⟨⟨(R Z541 u76 76),Z6452,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1732,(R u57 Z3032 57),(R (R Z5335 u26 26) u115 115)⟩,⟨⟨(R u32 (R u12 Z770 12) 32),Z6744,(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,(R u7 Z1993 7),Z3656,(R (R Z5563 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5863 u115 115) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),(R Z7199 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2292 u76 76) u100 100),(R Z4405 u117 117)⟩,⟨⟨(R u71 Z332 71),Z6224,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1496 u94 94),(R Z7728 u52 52),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u63 Z2840 63),(R (R Z5184 u20 20) u115 115)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z6516,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,(R u36 Z1820 36),(R u63 Z3230 63),(R (R (R (R Z5391 u26 26) u45 45) u109 109) u114 114)⟩,⟨⟨Z895,(R Z6789 u80 80),Z895,Z895⟩,(R u36 Z2041 36),Z3776,(R (R Z5717 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z7273,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2451 u109 109) u127 127),(R Z4904 u20 20)⟩,⟨⟨(R u71 Z366 71),Z6292,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7791,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2914,(R Z5229 u114 114)⟩,⟨⟨(R Z649 u109 109),Z6620,(R Z649 u109 109),(R Z649 u109 109)⟩,(R Z1897 u45 45),Z3378,(R (R Z5429 u27 27) u60 60)⟩,⟨⟨Z997,Z6859,Z997,Z997⟩,(R Z2082 u100 100),Z3827,Z5758⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6056,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1234 u96 96),(R Z7453 u80 80),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R Z2506 u80 80) u128 128),(R (R Z5047 u115 115) u117 117)⟩,⟨⟨(R u65 Z430 65),Z6368,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1689 65),(R u121 Z2955 121),(R (R (R Z5287 u45 45) u109 109) u115 115)⟩,⟨⟨(R u7 Z710 7),Z6692,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1963,Z3505,(R (R (R Z5495 u27 27) u114 114) u117 117)⟩,⟨⟨Z1032,Z6906,Z1032,Z1032⟩,Z2185,Z3878,(R Z5783 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5828 u45 45) u109 109) u115 115) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,Z7060,Z1103,Z1103⟩,(R u36 Z2247 36),(R Z4330 u27 27)⟩,⟨⟨(R u71 Z319 71),Z6168,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1390 u92 92),Z7597,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2740 u54 54) u61 61),(R Z5150 u20 20)⟩,⟨⟨(R u12 Z547 12),Z6468,(R u12 Z547 12),(R u12 Z547 12)⟩,(R Z1760 u100 100),Z3105,(R Z5366 u26 26)⟩,⟨⟨(R u1 Z814 1),Z6757,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2007 71),Z3708,(R (R Z5575 u60 60) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),Z7227,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2388 126),(R (R Z4590 u45 45) u109 109)⟩,⟨⟨(R u7 Z336 7),Z6240,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1509 62),Z7772,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2875 u117 117) u127 127),(R Z5194 u26 26)⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z6572,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,(R u36 Z1827 36),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R (R Z5395 u26 26) u45 45) u60 60) u109 109)⟩,⟨⟨(R Z913 u114 114),Z6831,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u36 Z2048 36),Z3784,(R (R (R Z5728 u45 45) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6008,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1198,(R Z7285 u52 52),Z1198,Z1198⟩,Z2459,(R Z4952 u27 27)⟩,⟨⟨(R u1 Z392 1),(R Z6316 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z7801 u52 52),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2923,(R Z5233 u60 60)⟩,⟨⟨Z653,Z6640,Z653,Z653⟩,(R (R Z1921 u109 109) u117 117),Z3386,(R (R (R Z5465 u27 27) u45 45) u109 109)⟩,⟨⟨Z1003,(R Z6867 u52 52),Z1003,Z1003⟩,(R u121 Z2119 121),Z3831,(R (R (R Z5764 u45 45) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6076,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1268 121),(R Z7458 u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2518 57),(R Z5063 u20 20)⟩,⟨⟨Z476,Z6400,Z476,Z476⟩,(R u65 Z1698 65),(R u121 Z2960 121),(R Z5294 u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z6712 u52 52),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1972,Z3528,(R (R Z5506 u27 27) u60 60)⟩,⟨⟨Z1049,Z6923,Z1049,Z1049⟩,Z2207,Z3882,(R (R (R Z5792 u45 45) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5833 u45 45) u60 60) u109 109) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1123 u94 94),(R Z7075 u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u12 Z2255 12),(R (R Z4346 u27 27) u114 114)⟩,⟨⟨(R u71 Z324 71),Z6188,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1447,(R Z7658 u52 52),Z1447,Z1447⟩,(R u126 Z2818 126),(R (R Z5160 u20 20) u115 115)⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z6484,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,Z1765,(R (R Z3123 u92 92) u128 128),(R (R Z5378 u26 26) u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z6762 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2016 71),Z3754,(R Z5581 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5926,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),Z7260,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2394 126),(R (R (R Z4633 u45 45) u109 109) u117 117)⟩,⟨⟨(R u7 Z340 7),Z6260,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1520 62),Z7777,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2888,(R (R Z5203 u26 26) u115 115)⟩,⟨⟨Z620,Z6588,Z620,Z620⟩,(R u36 Z1836 36),Z3322,(R (R (R Z5410 u26 26) u60 60) u115 115)⟩,⟨⟨(R Z940 u20 20),Z6848,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2070,Z3801,(R (R Z5739 u114 114) u117 117)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z6024 u52 52),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1215,Z7362,Z1215,Z1215⟩,(R (R Z2477 u46 46) u64 64),Z4969⟩,⟨⟨(R u1 Z405 1),(R Z6332 u80 80),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R Z7817 u52 52),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R Z2929 u128 128),(R (R Z5269 u45 45) u109 109)⟩,⟨⟨Z683,Z6656,Z683,Z683⟩,Z1925,Z3441,(R Z5470 u27 27)⟩,⟨⟨Z1012,(R Z6879 u52 52),Z1012,Z1012⟩,(R Z2157 u46 46),Z3861,(R Z5770 u117 117)⟩⟩,⟨⟨⟨Z269,Z6100,Z269,Z269⟩,⟨(R u121 Z1276 121),(R Z7463 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2583 u52 52) u54 54),(R Z5070 u20 20)⟩,⟨⟨Z486,Z6420,Z486,Z486⟩,(R u65 Z1704 65),(R u121 Z2964 121),(R (R Z5305 u60 60) u115 115)⟩,⟨⟨(R u7 Z725 7),Z6723,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1976,Z3546,(R Z5545 u114 114)⟩,⟨⟨(R Z1074 u117 117),(R Z6938 u80 80),(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2223,Z3918,(R Z5800 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5819 u45 45) u109 109) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z7001,Z1079,Z1079⟩,Z2238,(R (R Z4171 u20 20) u115 115)⟩,⟨⟨Z294,Z6124,Z294,Z294⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z7481 u52 52) u80 80),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2634 u52 52),(R (R Z5081 u20 20) u26 26)⟩,⟨⟨(R Z519 u27 27),Z6440,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u36 Z1724 36),(R u126 (R u121 Z2998 121) 126),(R (R (R Z5323 u26 26) u27 27) u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z6733 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1987 7),Z3620,(R (R (R Z5560 u45 45) u109 109) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5855 u60 60) u114 114) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R Z7195 u80 80),Z1129,Z1129⟩,Z2274,(R (R Z4392 u45 45) u109 109)⟩,⟨⟨(R u71 Z329 71),Z6212,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1470 u61 61),Z7705,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u63 Z2830 63),(R (R Z5173 u20 20) u115 115)⟩,⟨⟨(R u12 Z557 12),Z6504,(R u12 Z557 12),(R u12 Z557 12)⟩,(R (R Z1815 u100 100) u115 115),(R u126 Z3207 126),(R (R Z5385 u26 26) u115 115)⟩,⟨⟨Z864,(R Z6785 u80 80),Z864,Z864⟩,(R u71 Z2023 71),Z3762,(R Z5713 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5968,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z7266,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2434,(R (R Z4714 u60 60) u117 117)⟩,⟨⟨(R u71 Z361 71),Z6280,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1591,Z7788,Z1591,Z1591⟩,Z2905,Z5225⟩,⟨⟨Z631,Z6608,Z631,Z631⟩,(R Z1893 u45 45),Z3341,(R (R Z5425 u27 27) u114 114)⟩,⟨⟨(R Z966 u115 115),Z6856,(R Z966 u115 115),(R Z966 u115 115)⟩,(R Z2078 u100 100),Z3821,Z5754⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6044 u80 80),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1230 u96 96),(R Z7435 u80 80),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R Z2503 u80 80) u128 128),(R (R (R Z5032 u45 45) u109 109) u117 117)⟩,⟨⟨(R u65 Z424 65),Z6352,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),(R Z7844 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u57 Z2948 57) u61 61),(R Z5283 u60 60)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6680,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,Z1953,Z3500,(R (R (R (R Z5486 u27 27) u45 45) u60 60) u109 109)⟩,⟨⟨(R Z1021 u92 92),(R Z6899 u52 52),(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2175,Z3875,(R (R Z5779 u115 115) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5824 u45 45) u109 109) u114 114) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,Z7044,Z1088,Z1088⟩,Z2243,(R (R Z4223 u45 45) u109 109)⟩,⟨⟨Z298,Z6144,Z298,Z298⟩,⟨Z1384,Z7518,Z1384,Z1384⟩,(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z5139 u20 20)⟩,⟨⟨(R Z543 u76 76),Z6457,(R Z543 u76 76),(R Z543 u76 76)⟩,Z1743,(R u121 Z3047 121),(R (R Z5336 u26 26) u117 117)⟩,⟨⟨(R u12 Z776 12),(R Z6749 u80 80),(R u12 Z776 12),(R u12 Z776 12)⟩,(R u7 Z1995 7),Z3658,(R (R (R Z5564 u45 45) u60 60) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5864 u60 60) u115 115) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),(R (R Z7200 u52 52) u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2293 u76 76) u100 100),(R Z4407 u117 117)⟩,⟨⟨(R u71 Z333 71),(R Z6228 u52 52),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1497 u94 94),Z7769,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2848,(R (R (R Z5185 u20 20) u60 60) u115 115)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z6520,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,(R u36 Z1822 36),(R u63 Z3231 63),(R (R (R (R Z5392 u26 26) u45 45) u109 109) u115 115)⟩,⟨⟨Z901,(R Z6790 u80 80),Z901,Z901⟩,(R u36 Z2042 36),Z3778,Z5718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z7274,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2452 u127 127),(R Z4914 u20 20)⟩,⟨⟨(R u71 Z367 71),(R Z6296 u80 80),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7796 u52 52),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2916,(R Z5230 u115 115)⟩,⟨⟨(R Z650 u109 109),Z6628,(R Z650 u109 109),(R Z650 u109 109)⟩,Z1898,Z3382,(R Z5454 u27 27)⟩,⟨⟨Z999,(R Z6861 u52 52),Z999,Z999⟩,(R u57 Z2086 57),Z3828,(R Z5759 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6060,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z7454 u80 80),Z1235,Z1235⟩,Z2507,(R (R Z5057 u20 20) u26 26)⟩,⟨⟨Z440,Z6376,Z440,Z440⟩,(R u65 Z1692 65),(R u121 Z2956 121),(R (R (R Z5288 u45 45) u109 109) u117 117)⟩,⟨⟨(R u7 Z713 7),Z6700,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1966,Z3519,(R (R Z5496 u27 27) u114 114)⟩,⟨⟨Z1038,Z6909,Z1038,Z1038⟩,Z2186,Z3879,(R (R Z5784 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5829 u45 45) u109 109) u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z7061,Z1105,Z1105⟩,(R u12 Z2249 12),(R Z4334 u27 27)⟩,⟨⟨(R u71 Z320 71),Z6172,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1391 u92 92),Z7639,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2741 u54 54) u61 61),(R Z5154 u20 20)⟩,⟨⟨(R u12 Z548 12),Z6472,(R u12 Z548 12),(R u12 Z548 12)⟩,(R (R Z1761 u100 100) u114 114),(R (R Z3119 u92 92) u128 128),(R (R (R Z5374 u26 26) u45 45) u109 109)⟩,⟨⟨(R u1 Z817 1),Z6759,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2010 71),Z3710,(R (R Z5577 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5890,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),Z7239,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2390 126),(R Z4614 u60 60)⟩,⟨⟨(R u7 Z337 7),Z6244,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1510 62),Z7773,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2876 u115 115) u127 127),(R Z5198 u26 26)⟩,⟨⟨Z599,Z6576,Z599,Z599⟩,(R u36 Z1829 36),Z3318,(R (R Z5398 u26 26) u115 115)⟩,⟨⟨(R Z915 u114 114),Z6832,(R Z915 u114 114),(R Z915 u114 114)⟩,Z2058,Z3786,(R (R Z5729 u45 45) u109 109)⟩⟩,⟨⟨⟨Z141,Z6012,Z141,Z141⟩,⟨(R Z1205 u20 20),(R Z7298 u80 80),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2461,(R (R (R Z4958 u27 27) u45 45) u109 109)⟩,⟨⟨(R u1 Z395 1),(R Z6320 u80 80),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7808,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R Z2925 u128 128),Z5258⟩,⟨⟨Z654,Z6644,Z654,Z654⟩,(R (R Z1922 u109 109) u117 117),Z3388,(R Z5466 u27 27)⟩,⟨⟨Z1006,Z6869,Z1006,Z1006⟩,(R u121 Z2123 121),Z3833,(R (R Z5765 u45 45) u109 109)⟩⟩,⟨⟨⟨Z247,Z6080,Z247,Z247⟩,⟨(R u121 Z1270 121),(R (R Z7459 u52 52) u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z5066 u20 20)⟩,⟨⟨Z483,Z6404,Z483,Z483⟩,(R u65 Z1700 65),(R u121 Z2961 121),(R (R Z5301 u60 60) u114 114)⟩,⟨⟨(R u7 Z720 7),Z6713,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1973,Z3531,Z5532⟩,⟨⟨Z1070,Z6924,Z1070,Z1070⟩,Z2217,Z3884,(R (R Z5793 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5835 u45 45) u60 60) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1124 u94 94),Z7137,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u36 (R u12 Z2257 12) 36),(R (R Z4350 u27 27) u115 115)⟩,⟨⟨(R u71 Z325 71),Z6192,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1455,Z7659,Z1455,Z1455⟩,(R (R Z2821 u114 114) u117 117),(R (R (R (R Z5166 u20 20) u45 45) u109 109) u114 114)⟩,⟨⟨(R u12 Z553 12),(R Z6488 u52 52),(R u12 Z553 12),(R u12 Z553 12)⟩,(R u36 Z1773 36),(R u126 (R u121 Z3157 121) 126),(R Z5379 u26 26)⟩,⟨⟨(R u65 Z843 65),Z6763,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2018 71),Z3756,(R (R Z5582 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5934,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z7262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2401,(R (R (R Z4636 u45 45) u109 109) u117 117)⟩,⟨⟨(R u7 Z341 7),Z6264,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,(R Z7780 u52 52),Z1553,Z1553⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5205 u26 26)⟩,⟨⟨(R Z621 u45 45),Z6592,(R Z621 u45 45),(R Z621 u45 45)⟩,(R (R u36 Z1839 36) u52 52),Z3323,(R (R (R Z5413 u26 26) u60 60) u117 117)⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z6849,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,Z2071,Z3803,(R (R Z5741 u60 60) u114 114)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z6028,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1221,(R Z7400 u80 80),Z1221,Z1221⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4971 u45 45) u109 109)⟩,⟨⟨(R u65 Z415 65),(R Z6336 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7823,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2930 u128 128),Z5270⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6660,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1928,Z3443,(R (R (R Z5473 u27 27) u45 45) u109 109)⟩,⟨⟨Z1015,(R Z6886 u80 80),Z1015,Z1015⟩,(R Z2159 u46 46),Z3866,(R Z5772 u60 60)⟩⟩,⟨⟨⟨Z270,Z6104,Z270,Z270⟩,⟨(R u121 Z1277 121),(R Z7467 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2585 u54 54),(R (R Z5074 u20 20) u26 26)⟩,⟨⟨(R Z488 u76 76),Z6424,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1706,(R u62 (R u57 Z2970 57) 62),(R Z5307 u117 117)⟩,⟨⟨(R u71 Z742 71),Z6725,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1977,Z3559,(R Z5549 u60 60)⟩,⟨⟨(R Z1075 u117 117),(R Z6939 u80 80),(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2224,(R (R Z4092 u45 45) u109 109),(R (R Z5805 u60 60) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5820 u45 45) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1081,Z7003,Z1081,Z1081⟩,Z2239,(R (R Z4174 u20 20) u117 117)⟩,⟨⟨Z295,Z6128,Z295,Z295⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z7483 u80 80),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2637 u52 52),(R (R (R (R Z5094 u20 20) u27 27) u45 45) u109 109)⟩,⟨⟨Z538,(R Z6444 u52 52),Z538,Z538⟩,(R u36 Z1726 36),(R u63 (R u57 Z3029 57) 63),(R Z5330 u26 26)⟩,⟨⟨(R u71 Z751 71),Z6739,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1990 7),Z3645,(R (R (R Z5561 u45 45) u109 109) u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5858 u60 60) u114 114) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R Z7197 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2280,Z4393⟩,⟨⟨(R u71 Z330 71),Z6216,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1471 u61 61),Z7707,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u63 Z2836 63),(R Z5175 u20 20)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z6508,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,(R (R Z1816 u100 100) u115 115),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5387 u26 26)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z6786 u80 80),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z2024,Z3763,Z5714⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5972 u80 80),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),Z7267,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2448 u109 109) u127 127),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u71 Z363 71),Z6284,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z7789 u52 52),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2910,(R (R Z5227 u45 45) u109 109)⟩,⟨⟨Z646,Z6612,Z646,Z646⟩,Z1894,Z3372,(R (R Z5426 u27 27) u115 115)⟩,⟨⟨(R Z968 u115 115),Z6857,(R Z968 u115 115),(R Z968 u115 115)⟩,(R Z2079 u100 100),Z3823,(R Z5756 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6048,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1232 u96 96),(R Z7440 u80 80),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2504 u80 80) u128 128),(R (R (R Z5034 u45 45) u60 60) u109 109)⟩,⟨⟨(R u65 Z427 65),Z6356,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1677 1),(R Z7851 u52 52),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2950 121),(R (R Z5285 u45 45) u109 109)⟩,⟨⟨Z705,(R Z6684 u52 52),Z705,Z705⟩,Z1954,Z3501,(R (R Z5488 u27 27) u114 114)⟩,⟨⟨(R Z1022 u92 92),Z6903,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2177,Z3876,(R Z5780 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5825 u45 45) u109 109) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1098 u54 54),Z7048,(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R u36 Z2244 36),(R Z4246 u60 60)⟩,⟨⟨(R u7 Z317 7),Z6148,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1388 u92 92),Z7531,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2735,(R (R (R Z5140 u20 20) u45 45) u109 109)⟩,⟨⟨(R Z544 u76 76),Z6460,(R Z544 u76 76),(R Z544 u76 76)⟩,Z1756,(R u121 Z3048 121),(R Z5337 u26 26)⟩,⟨⟨(R u32 (R u12 Z777 12) 32),Z6755,(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,(R u7 Z1996 7),Z3663,(R Z5568 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5866 u60 60) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z7203,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2294 u76 76) u100 100),(R Z4416 u60 60)⟩,⟨⟨Z334,Z6232,Z334,Z334⟩,⟨(R Z1498 u94 94),Z7770,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R Z5187 u20 20) u117 117)⟩,⟨⟨(R u12 Z564 12),Z6524,(R u12 Z564 12),(R u12 Z564 12)⟩,(R u36 Z1823 36),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R (R Z5393 u26 26) u45 45) u109 109) u117 117)⟩,⟨⟨Z904,(R (R Z6791 u52 52) u80 80),Z904,Z904⟩,Z2044,Z3780,(R Z5723 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5996,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R Z7276 u52 52),Z1182,Z1182⟩,(R (R Z2453 u109 109) u127 127),Z4923⟩,⟨⟨(R u71 Z370 71),(R Z6304 u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1605 u127 127),Z7798,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2917,(R Z5231 u117 117)⟩,⟨⟨(R Z651 u109 109),Z6632,(R Z651 u109 109),(R Z651 u109 109)⟩,(R Z1919 u109 109),Z3384,(R (R Z5458 u27 27) u114 114)⟩,⟨⟨Z1000,Z6864,Z1000,Z1000⟩,(R u121 Z2112 121),Z3829,(R (R (R Z5762 u45 45) u109 109) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6068,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1256 u26 26) u27 27),(R Z7456 u80 80),(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,(R u57 Z2509 57),(R Z5059 u20 20)⟩,⟨⟨(R u12 Z453 12),Z6380,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u65 Z1694 65),(R u121 Z2957 121),(R (R Z5289 u45 45) u109 109)⟩,⟨⟨(R u7 Z714 7),Z6708,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1969,Z3524,(R (R (R Z5497 u27 27) u60 60) u114 114)⟩,⟨⟨Z1044,Z6911,Z1044,Z1044⟩,Z2187,Z3880,(R Z5786 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5830 u45 45) u60 60) u109 109) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z7073 u80 80),Z1108,Z1108⟩,(R u36 (R u12 Z2251 12) 36),(R (R (R Z4340 u27 27) u45 45) u109 109)⟩,⟨⟨(R u71 Z321 71),(R Z6176 u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1392 u92 92),Z7652,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 Z2812 126),(R (R (R Z5157 u20 20) u45 45) u109 109)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z6476,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,(R (R Z1762 u100 100) u114 114),(R (R Z3120 u92 92) u128 128),(R Z5375 u26 26)⟩,⟨⟨(R u1 Z823 1),Z6760,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2012 71),Z3712,(R Z5578 u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5910,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),Z7247,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2391 126),(R (R (R Z4630 u45 45) u109 109) u115 115)⟩,⟨⟨(R u7 Z338 7),Z6248,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z7774 u52 52),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z5200 u26 26) u45 45) u109 109)⟩,⟨⟨Z602,Z6580,Z602,Z602⟩,(R u36 Z1831 36),Z3319,(R Z5400 u26 26)⟩,⟨⟨Z917,Z6834,Z917,Z917⟩,Z2059,Z3787,(R (R (R Z5730 u45 45) u60 60) u109 109)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z6016,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1209,(R Z7299 u80 80),Z1209,Z1209⟩,Z2463,(R (R Z4964 u27 27) u60 60)⟩,⟨⟨(R u1 Z398 1),(R Z6324 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1614 32),(R Z7810 u52 52),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2926 u128 128),(R (R Z5260 u45 45) u109 109)⟩,⟨⟨Z657,(R Z6648 u52 52),Z657,Z657⟩,(R (R Z1923 u109 109) u117 117),Z3425,(R (R Z5467 u27 27) u114 114)⟩,⟨⟨Z1008,Z6874,Z1008,Z1008⟩,(R u121 Z2125 121),Z3835,(R (R (R Z5766 u45 45) u60 60) u109 109)⟩⟩,⟨⟨⟨Z267,Z6084,Z267,Z267⟩,⟨(R u121 Z1271 121),(R Z7460 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2581 u52 52) u54 54),(R (R Z5068 u20 20) u115 115)⟩,⟨⟨Z484,Z6408,Z484,Z484⟩,(R u65 Z1701 65),(R u121 Z2962 121),(R (R Z5303 u115 115) u117 117)⟩,⟨⟨(R u7 Z722 7),Z6715,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1974,Z3534,(R (R Z5543 u45 45) u109 109)⟩,⟨⟨(R Z1072 u117 117),Z6925,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2220,Z3885,(R (R (R Z5794 u45 45) u60 60) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5843 u115 115) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1126 u94 94),Z7140,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u36 (R u12 Z2260 12) 36),(R Z4358 u27 27)⟩,⟨⟨(R u71 Z326 71),Z6200,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,(R Z7687 u52 52),Z1461,Z1461⟩,Z2825,(R (R (R (R Z5167 u20 20) u45 45) u109 109) u115 115)⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z6489,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,Z1791,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z5380 u26 26) u60 60)⟩,⟨⟨(R u65 Z849 65),(R Z6764 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2019 71),Z3758,(R Z5584 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5950,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R Z7263 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u63 Z2407 63),(R (R (R Z4642 u45 45) u60 60) u109 109)⟩,⟨⟨(R u7 Z342 7),Z6268,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7781,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5208 u27 27)⟩,⟨⟨(R Z623 u45 45),(R Z6596 u52 52),(R Z623 u45 45),(R Z623 u45 45)⟩,(R (R u36 Z1842 36) u52 52),Z3326,(R (R Z5415 u26 26) u60 60)⟩,⟨⟨(R Z943 u27 27),Z6851,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2072,Z3805,(R (R Z5745 u60 60) u115 115)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z6032,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1224,(R Z7410 u80 80),Z1224,Z1224⟩,Z2485,(R Z4977 u60 60)⟩,⟨⟨(R u65 Z418 65),(R Z6340 u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7825 u52 52),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u57 Z2933 57),(R Z5271 u114 114)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6664,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z1931,Z3488,(R (R (R (R Z5483 u27 27) u45 45) u109 109) u115 115)⟩,⟨⟨(R Z1017 u92 92),Z6890,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2160,Z3868,(R (R Z5775 u114 114) u117 117)⟩⟩,⟨⟨⟨Z288,Z6108,Z288,Z288⟩,⟨(R u121 Z1279 121),(R Z7469 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2586 u52 52) u54 54),(R (R Z5078 u20 20) u26 26)⟩,⟨⟨(R Z490 u76 76),Z6428,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1712,(R u62 (R u57 Z2971 57) 62),(R (R Z5308 u60 60) u117 117)⟩,⟨⟨(R u71 Z745 71),Z6726,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1981 7),Z3589,(R (R Z5551 u45 45) u109 109)⟩,⟨⟨Z1076,Z6955,Z1076,Z1076⟩,Z2225,(R Z4114 u60 60),(R (R Z5809 u60 60) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5821 u45 45) u60 60) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,Z7008,Z1082,Z1082⟩,Z2241,(R (R Z4176 u20 20) u117 117)⟩,⟨⟨Z296,Z6136,Z296,Z296⟩,⟨(R Z1339 u94 94),(R (R Z7488 u52 52) u80 80),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2710,(R (R Z5110 u20 20) u115 115)⟩,⟨⟨(R Z540 u76 76),Z6448,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1729,(R u63 (R u57 Z3030 57) 63),(R Z5333 u26 26)⟩,⟨⟨(R Z754 u80 80),Z6743,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u7 Z1992 7),Z3649,(R (R (R Z5562 u45 45) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5860 u60 60) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),(R Z7198 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2290 u76 76) u100 100),(R Z4404 u115 115)⟩,⟨⟨(R u71 Z331 71),Z6220,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1495 u94 94),Z7713,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u63 Z2839 63),(R (R (R Z5183 u20 20) u115 115) u117 117)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z6512,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,(R u36 Z1819 36),(R u63 Z3228 63),(R (R (R Z5390 u26 26) u45 45) u109 109)⟩,⟨⟨Z892,(R Z6788 u80 80),Z892,Z892⟩,Z2030,Z3775,(R Z5715 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R Z7270 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2450 u109 109) u127 127),(R Z4722 u60 60)⟩,⟨⟨(R u71 Z364 71),(R Z6288 u52 52),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7790,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2911,Z5228⟩,⟨⟨(R Z647 u109 109),Z6616,(R Z647 u109 109),(R Z647 u109 109)⟩,(R Z1895 u45 45),Z3375,(R (R Z5427 u27 27) u117 117)⟩,⟨⟨(R Z969 u115 115),Z6858,(R Z969 u115 115),(R Z969 u115 115)⟩,(R Z2081 u100 100),Z3826,(R Z5757 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6052,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1233 u96 96),(R Z7443 u80 80),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R (R Z2505 u80 80) u128 128),(R Z5036 u114 114)⟩,⟨⟨(R u65 Z428 65),Z6360,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u1 Z1678 1),(R u121 Z2954 121),(R (R (R Z5286 u45 45) u109 109) u114 114)⟩,⟨⟨(R u7 Z707 7),Z6688,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1962,Z3503,(R (R (R Z5494 u27 27) u114 114) u115 115)⟩,⟨⟨Z1023,Z6905,Z1023,Z1023⟩,Z2183,Z3877,(R (R Z5781 u60 60) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5826 u45 45) u60 60) u109 109) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1102 u54 54),Z7059,(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u12 Z2246 12),(R (R Z4306 u26 26) u60 60)⟩,⟨⟨(R u71 Z318 71),Z6152,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1389 u92 92),Z7538,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2738,(R (R (R Z5149 u20 20) u45 45) u109 109)⟩,⟨⟨Z545,Z6464,Z545,Z545⟩,(R (R Z1759 u100 100) u114 114),(R u121 Z3060 121),(R (R (R Z5365 u26 26) u45 45) u109 109)⟩,⟨⟨Z811,Z6756,Z811,Z811⟩,(R u7 Z1997 7),Z3668,(R Z5570 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5869 u60 60) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),Z7204,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2386 126),(R (R Z4524 u45 45) u109 109)⟩,⟨⟨(R u7 Z335 7),(R Z6236 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z7771,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z5188 u20 20) u60 60) u117 117)⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z6532,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,(R u36 Z1825 36),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5394 u26 26) u45 45) u109 109)⟩,⟨⟨Z907,(R Z6792 u80 80),Z907,Z907⟩,(R u36 Z2047 36),Z3782,(R (R (R Z5726 u45 45) u109 109) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6004,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u32 Z1197 32),Z7278,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2454,(R (R Z4947 u26 26) u115 115)⟩,⟨⟨Z387,(R Z6308 u80 80),Z387,Z387⟩,⟨(R u32 (R u28 Z1607 28) 32),Z7799,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,Z2920,Z5232⟩,⟨⟨Z652,Z6636,Z652,Z652⟩,(R Z1920 u117 117),Z3385,(R (R Z5462 u27 27) u60 60)⟩,⟨⟨Z1002,Z6865,Z1002,Z1002⟩,(R u121 Z2117 121),Z3830,(R (R (R Z5763 u45 45) u109 109) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6072,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1265 121),(R Z7457 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2512 57),(R Z5062 u20 20)⟩,⟨⟨Z472,Z6384,Z472,Z472⟩,(R u65 Z1695 65),(R u121 Z2959 121),(R (R (R Z5290 u45 45) u60 60) u109 109)⟩,⟨⟨(R u7 Z716 7),(R Z6709 u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1971,Z3527,(R (R (R Z5501 u27 27) u60 60) u115 115)⟩,⟨⟨Z1046,Z6912,Z1046,Z1046⟩,Z2189,Z3881,(R (R (R Z5790 u45 45) u109 109) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5832 u45 45) u109 109) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R Z7074 u80 80),Z1114,Z1114⟩,(R u36 Z2253 36),(R Z4342 u27 27)⟩,⟨⟨(R u71 Z322 71),Z6184,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1393,Z7656,Z1393,Z1393⟩,(R u126 Z2813 126),(R Z5158 u20 20)⟩,⟨⟨(R u12 Z551 12),Z6480,(R u12 Z551 12),(R u12 Z551 12)⟩,(R (R Z1764 u100 100) u114 114),(R Z3121 u92 92),(R (R Z5377 u26 26) u115 115)⟩,⟨⟨(R u1 Z828 1),Z6761,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u71 Z2013 71),Z3713,(R (R Z5579 u60 60) u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5918,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),Z7258,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2393 126),(R (R (R Z4632 u45 45) u109 109) u115 115)⟩,⟨⟨(R u7 Z339 7),Z6252,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z7775,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,Z2878,(R Z5201 u26 26)⟩,⟨⟨Z605,Z6584,Z605,Z605⟩,(R u36 Z1833 36),Z3320,(R (R Z5409 u26 26) u115 115)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z6838,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,Z2064,Z3789,(R Z5734 u117 117)⟩⟩,⟨⟨⟨Z179,Z6020,Z179,Z179⟩,⟨Z1212,(R Z7300 u80 80),Z1212,Z1212⟩,Z2472,Z4968⟩,⟨⟨(R u1 Z404 1),(R Z6328 u80 80),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z7813 u52 52),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R Z2928 u128 128),(R Z5266 u60 60)⟩,⟨⟨Z663,Z6652,Z663,Z663⟩,Z1924,Z3427,(R (R Z5468 u27 27) u115 115)⟩,⟨⟨Z1009,Z6878,Z1009,Z1009⟩,Z2145,Z3854,(R Z5768 u114 114)⟩⟩,⟨⟨⟨Z268,Z6092,Z268,Z268⟩,⟨(R u121 Z1274 121),(R Z7461 u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2582 u52 52) u54 54),(R (R Z5069 u20 20) u117 117)⟩,⟨⟨Z485,Z6416,Z485,Z485⟩,(R u65 Z1703 65),(R u121 Z2963 121),(R Z5304 u115 115)⟩,⟨⟨(R u7 Z723 7),(R Z6716 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1975,Z3545,Z5544⟩,⟨⟨(R Z1073 u117 117),(R Z6937 u80 80),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2222,Z3886,(R Z5798 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5844 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u94 94),(R Z7193 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2269,(R (R Z4362 u27 27) u60 60)⟩,⟨⟨(R u71 Z327 71),Z6204,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1464,Z7697,Z1464,Z1464⟩,Z2826,(R (R (R (R Z5168 u20 20) u45 45) u109 109) u117 117)⟩,⟨⟨(R u12 Z555 12),Z6492,(R u12 Z555 12),(R u12 Z555 12)⟩,(R Z1813 u100 100),(R u126 Z3197 126),(R (R (R Z5382 u26 26) u45 45) u109 109)⟩,⟨⟨(R u65 Z854 65),(R Z6782 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2021 71),Z3759,Z5710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5956,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),Z7264,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2423 u45 45),(R (R (R Z4644 u45 45) u60 60) u109 109)⟩,⟨⟨(R u7 Z343 7),Z6272,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u63 Z1568 63),(R Z7785 u52 52),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R (R Z2902 u54 54) u64 64),(R (R (R Z5214 u27 27) u45 45) u109 109)⟩,⟨⟨(R Z625 u45 45),Z6600,(R Z625 u45 45),(R Z625 u45 45)⟩,(R (R u36 Z1843 36) u52 52),Z3331,(R Z5422 u27 27)⟩,⟨⟨Z948,Z6852,Z948,Z948⟩,Z2076,Z3806,(R (R Z5748 u60 60) u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6036,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1227,(R (R Z7421 u52 52) u80 80),Z1227,Z1227⟩,Z2491,(R Z5008 u117 117)⟩,⟨⟨(R u65 Z421 65),(R (R Z6344 u52 52) u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1659,(R Z7828 u52 52),Z1659,Z1659⟩,(R u57 Z2945 57),(R Z5275 u60 60)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z6668 u52 52),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z1937,Z3491,(R (R (R (R Z5484 u27 27) u45 45) u109 109) u117 117)⟩,⟨⟨(R Z1018 u92 92),Z6892,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z2162 u46 46),Z3873,(R Z5776 u114 114)⟩⟩,⟨⟨⟨Z292,(R Z6112 u80 80),Z292,Z292⟩,⟨(R u121 Z1280 121),(R (R Z7472 u52 52) u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2629,(R (R Z5079 u20 20) u26 26)⟩,⟨⟨(R Z492 u76 76),Z6432,(R Z492 u76 76),(R Z492 u76 76)⟩,Z1720,(R u126 (R u121 Z2992 121) 126),(R Z5310 u60 60)⟩,⟨⟨(R u71 Z746 71),Z6731,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1984 7),Z3615,(R Z5557 u60 60)⟩,⟨⟨Z1077,Z6978,Z1077,Z1077⟩,Z2233,(R (R Z4130 u20 20) u27 27),(R (R Z5812 u60 60) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20502 ok20502)
