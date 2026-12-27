import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s16672 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008908577555300404) (lf 155653) (lf 155653)) (node (lf 1432213955031851066) (lf 101165405667354) (lf 1432213955031851066) (lf 1432213955031851066)) (lf 1892527) (lf 112159514984524)) (node (node (lf 10134659219) (lf 864793388674187322) (lf 10134659219) (lf 10134659219)) (node (lf 7047028805) (lf 909828290939273254) (lf 7047028805) (lf 7047028805)) (lf 2007277) (lf 83569595301912)) (node (node (lf 103914386186381) (lf 119853479051350) (lf 103914386186381) (lf 103914386186381)) (lf 5704818709) (lf 3522869) (lf 136350985551916)) (node (node (lf 8707709976289488486540) (lf 1103490773510832196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9371954918371161129118) (lf 3408255) (lf 15435874388))) (node (node (node (lf 7158066364012550996100) (lf 126450682986548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 21475369022) (lf 5682272796012252938260) (lf 21475369022) (lf 21475369022)) (lf 679987) (lf 123154631262304)) (node (node (lf 702645114753925252) (lf 918839883811356736) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1486237360156401730) (lf 13960151216) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 17249067257) (lf 136349911810076)) (node (node (lf 532509) (lf 1117019159478976612) (lf 532509) (lf 532509)) (lf 5839069209) (lf 3260743) (lf 12885426230)) (node (node (lf 105564995961004) (lf 882787999464062998) (lf 105564995961004) (lf 105564995961004)) (lf 1859779) (lf 10470121500) (lf 15435874404))) (node (node (node (lf 1368199) (lf 864793387331960886) (lf 1368199) (lf 1368199)) (node (lf 14161584323) (lf 8560145015501272629268) (lf 14161584323) (lf 14161584323)) (lf 958517) (lf 112160387203096)) (node (node (lf 1253401) (lf 1144024264971288648) (lf 1253401) (lf 1253401)) (node (lf 121510062301325) (lf 7453376422963449479230) (lf 121510062301325) (lf 121510062301325)) (lf 3195157) (lf 1008892084880850972)) (node (node (lf 10773348923200854310916) (lf 675621316220600340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12765696389844703002698) (lf 3424613) (lf 12483067962)) (node (node (lf 11437512784544503578646) (lf 13960151176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 9076843046387410583718) (lf 1138772) (lf 1144008871808253996))) (node (node (node (lf 918820095354028164) (lf 5772050486) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 112163609419908) (lf 7453367395972985421850) (lf 112163609419908) (lf 112163609419908)) (lf 1693419988264583272) (lf 1143997876691959832)) (node (node (lf 1270064574820999186) (lf 1117004865827799116) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 1695943) (lf 3227941) (lf 981870487385358364)) (node (node (lf 11611234467) (lf 1103509463061299236) (lf 11611234467) (lf 11611234467)) (lf 15101304989) (lf 3408249) (lf 119860189937736)) (node (node (lf 855787295844221098) (lf 747678911399510036) (lf 855787295844221098) (lf 855787295844221098)) (lf 15906463915) (lf 1008900883859898412) (lf 1008900880974135340)))) (node (node (node (node (lf 1204357) (lf 105558753935412) (lf 1204357) (lf 1204357)) (node (lf 140200686117051) (lf 114359545200666) (lf 140200686117051) (lf 140200686117051)) (lf 139653413453998) (lf 123154631229524)) (node (node (lf 10403111059) (lf 9150503897146556252218) (lf 10403111059) (lf 10403111059)) (node (lf 114912455614601) (lf 7453340380972290916390) (lf 114912455614601) (lf 114912455614601)) (lf 1941693) (lf 10469408796)) (node (node (lf 990878240020267148) (lf 1144037459110920278) (lf 990878240020267148) (lf 990878240020267148)) (lf 5839052823) (lf 3391803) (lf 12885426228)) (node (node (lf 11879702695) (lf 1103509465343000646) (lf 11879702695) (lf 11879702695)) (lf 794719) (lf 3539327) (lf 819286))) (node (node (node (lf 9463472261) (lf 126450683002932) (lf 9463472261) (lf 9463472261)) (node (lf 141300197744817) (lf 7453178241490100633620) (lf 141300197744817) (lf 141300197744817)) (lf 2007251) (lf 1144050654123114616)) (node (node (lf 85772108734596) (lf 1144019866924777536) (lf 85772108734596) (lf 85772108734596)) (node (lf 14698537163) (lf 114362766721098) (lf 14698537163) (lf 14698537163)) (lf 17249018049) (lf 9371720694350722990108)) (node (node (lf 1335331) (lf 134701181370404) (lf 1335331) (lf 1335331)) (lf 6510256153) (lf 3490133) (lf 704566)) (node (node (lf 3691421747) (lf 101166210940966) (lf 3691421747) (lf 3691421747)) (lf 107598678076773038304280644) (lf 85771235803164) (lf 139653412798566))) (node (node (node (lf 109960357789828) (lf 102261292744758) (lf 109960357789828) (lf 109960357789828)) (node (lf 15235342531) (lf 7453250300183650320406) (lf 15235342531) (lf 15235342531)) (lf 8121147495) (lf 123155503644696)) (node (node (lf 84122774184073) (lf 1117002666804428872) (lf 84122774184073) (lf 84122774184073)) (lf 8707800064226900869260) (lf 3227927) (lf 1144000075715231772)) (node (node (lf 11544076420) (lf 1103490770289606676) (lf 11544076420) (lf 11544076420)) (lf 122610245066907) (lf 3359079) (lf 109964048269376)) (node (node (lf 16644571321) (lf 999906878543347780) (lf 16644571321) (lf 16644571321)) (lf 57731273498697) (lf 15033491552) (lf 9371783753541599313964))) (node (node (node (lf 1302667) (lf 139646433132598) (lf 1302667) (lf 1302667)) (node (lf 1468229559387750471) (lf 7453232293481722200100) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1153058410315284664) (lf 1035911484024471576)) (node (node (lf 120407060603027) (lf 136347495612500) (lf 120407060603027) (lf 120407060603027)) (lf 123709085556937) (lf 3326247) (lf 1144000075715608604)) (node (node (lf 164933992292388) (lf 12349472885) (lf 164933992292388) (lf 164933992292388)) (lf 69825498701915) (lf 3539321) (lf 139651399532616)) (node (node (lf 12953559227) (lf 855765302456598548) (lf 12953559227) (lf 12953559227)) (lf 1941613) (lf 119856096297012) (lf 102258474139700)))) (node (node (node (node (lf 1204359) (lf 109956934729780) (lf 1204359) (lf 1204359)) (node (lf 140200551866527) (lf 111062486712394) (lf 140200551866527) (lf 140200551866527)) (lf 1007735) (lf 119856096297046)) (node (node (lf 1220629) (lf 1144016568389894202) (lf 1220629) (lf 1220629)) (node (lf 128106595131529) (lf 909823893161197610) (lf 128106595131529) (lf 128106595131529)) (lf 1720444884832141406) (lf 109961632350236)) (node (node (lf 990895282651824268) (lf 1144050653250650198) (lf 990895282651824268) (lf 990895282651824268)) (lf 6510272597) (lf 3350935) (lf 704564)) (node (node (lf 12819226795) (lf 81373256810516) (lf 12819226795) (lf 12819226795)) (lf 123709958095056) (lf 83572212269080) (lf 14630551642))) (node (node (node (lf 10000375941) (lf 1144034160575987764) (lf 10000375941) (lf 10000375941)) (node (lf 1153027620231151792) (lf 7453232284685629177876) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2023603) (lf 702645111464624152)) (node (node (lf 1252047977019793426) (lf 1008911876358930496) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 182526178598980) (lf 891820490707484740) (lf 182526178598980) (lf 182526178598980)) (lf 3227907) (lf 1116978477548339228)) (node (node (lf 11208532131) (lf 134702926200894) (lf 11208532131) (lf 11208532131)) (lf 8120967241) (lf 3359067) (lf 15435874358)) (node (node (lf 12550824083) (lf 107763951796292) (lf 12550824083) (lf 12550824083)) (lf 1892455) (lf 1138740) (lf 94564711301164))) (node (node (node (lf 1269899) (lf 105558753935414) (lf 1269899) (lf 1269899)) (node (lf 55531042086981) (lf 828753601236353050) (lf 55531042086981) (lf 55531042086981)) (lf 8523800663) (lf 139648178307096)) (node (node (lf 84122707067016) (lf 1117002666804543560) (lf 84122707067016) (lf 84122707067016)) (lf 14027448523) (lf 3162395) (lf 9371783744745506291740)) (node (node (lf 95668720124038) (lf 1103490770423824406) (lf 95668720124038) (lf 95668720124038)) (lf 999920078253867162) (lf 3375473) (lf 119859653066816)) (node (node (lf 1531963) (lf 1044943974328762438) (lf 1531963) (lf 1531963)) (lf 7047258185) (lf 15436177510) (lf 900814489246040108))) (node (node (node (lf 1695879) (lf 139646433148982) (lf 1695879) (lf 1695879)) (node (lf 927851487757353094) (lf 114361558663204) (lf 927851487757353094) (lf 927851487757353094)) (lf 1007707) (lf 900803494129762328)) (node (node (lf 6862900449933387776138) (lf 123152013983828) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 123159329734856) (lf 3260715) (lf 105564659515436)) (node (node (lf 97318390243469) (lf 16443375792) (lf 97318390243469) (lf 97318390243469)) (lf 123710025195727) (lf 3391869) (lf 13691027532)) (node (node (lf 12953559197) (lf 114359142547476) (lf 12953559197) (lf 12953559197)) (lf 7315693645) (lf 9328820278) (lf 5771804724)))) (node (node (node (node (lf 1597579) (lf 1035940071326974004) (lf 1597579) (lf 1597579)) (node (lf 9371810785588751483038) (lf 127555697999976) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1007715) (lf 1008926172627337306)) (node (node (lf 46732801187861) (lf 9371927876426256826426) (lf 46732801187861) (lf 46732801187861)) (node (lf 1044945627757707400) (lf 7453376411968333201450) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17249067199) (lf 119857237147676)) (node (node (lf 12819095703) (lf 9372063002007264231514) (lf 12819095703) (lf 12819095703)) (lf 6510272585) (lf 3195205) (lf 15435874356)) (node (node (lf 1564847) (lf 101165002981396) (lf 1564847) (lf 1564847)) (lf 140752589652176) (lf 83572212547608) (lf 15033204832))) (node (node (node (lf 13221666949) (lf 136347495727156) (lf 13221666949) (lf 13221666949)) (node (lf 5033730115) (lf 891813891221798932) (lf 5033730115) (lf 5033730115)) (lf 1108019663920054450) (lf 10200973336)) (node (node (lf 711652314142883974) (lf 109956934828104) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 112713566560397) (lf 999910180299456586) (lf 112713566560397) (lf 112713566560397)) (lf 3449251) (lf 900805692213346332)) (node (node (lf 11476983971) (lf 134705744773224) (lf 11476983971) (lf 11476983971)) (lf 12691900407449786056728) (lf 3318163) (lf 109963645616186)) (node (node (lf 11363716796102272647188) (lf 104465953783870) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15638257863) (lf 12886040640) (lf 94563637575724))) (node (node (node (lf 112710479093893) (lf 1144019866924613686) (lf 112710479093893) (lf 112710479093893)) (node (lf 112163609419970) (lf 909828290133966874) (lf 112163609419970) (lf 112163609419970)) (lf 7986667575) (lf 83568521281560)) (node (node (lf 101165338624136) (lf 1035940071327039564) (lf 101165338624136) (lf 101165338624136)) (lf 13893198023) (lf 3440925) (lf 1116978477548601372)) (node (node (lf 1400875) (lf 134701986906148) (lf 1400875) (lf 1400875)) (lf 15101305051) (lf 3482023) (lf 136352327729216)) (node (node (lf 103916399648923) (lf 127557308579944) (lf 103916399648923) (lf 103916399648923)) (lf 16644907238) (lf 17046790270) (lf 1008900880974118956))) (node (node (node (lf 927837191354269830) (lf 139646433263670) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1035941177349128326) (lf 909823892892762150) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2105589) (lf 83569595285528)) (node (node (lf 1286173) (lf 136347495727188) (lf 1286173) (lf 1286173)) (lf 6107619411) (lf 3391797) (lf 119858310889516)) (node (node (lf 130303739076749) (lf 13960151163) (lf 130303739076749) (lf 130303739076749)) (lf 140202833862815) (lf 3506557) (lf 704596)) (node (node (lf 69823350956091) (lf 738675010679635994) (lf 69823350956091) (lf 69823350956091)) (lf 1941677) (lf 102263910203450) (lf 139646432886836))))) (node (node (node (node (node (lf 1161964990027153412) (lf 102261292744756) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1432213955031851062) (lf 855768600991481882) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 2089167) (lf 1117004867103031372)) (node (node (lf 10403094675) (lf 864793388808405050) (lf 10403094675) (lf 10403094675)) (node (lf 128106595147973) (lf 114361558679590) (lf 128106595147973) (lf 128106595147973)) (lf 2007261) (lf 1116976278525362200)) (node (node (lf 103914386137229) (lf 1117012562409111638) (lf 103914386137229) (lf 103914386137229)) (lf 12544308434414017740820) (lf 3359031) (lf 139649520484396)) (node (node (lf 8707709974640019669132) (lf 134704134651972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1144037465621381278) (lf 3441023) (lf 16643981396))) (node (node (node (lf 2483200005) (lf 136347495596084) (lf 2483200005) (lf 2483200005)) (node (lf 106115691421881) (lf 6272568606372032331796) (lf 106115691421881) (lf 106115691421881)) (lf 111830139851395718072385586) (lf 1144037459983581280)) (node (node (lf 85772108734610) (lf 1008911876090396736) (lf 85772108734610) (lf 85772108734610)) (node (lf 120410416455883) (lf 127555698294888) (lf 120410416455883) (lf 120410416455883)) (lf 17249067233) (lf 139648446742556)) (node (node (lf 6510092317) (lf 1144040757645852772) (lf 6510092317) (lf 6510092317)) (lf 8120885273) (lf 3342663) (lf 13422362678)) (node (node (lf 12886352046) (lf 891795198718820374) (lf 12886352046) (lf 12886352046)) (lf 1859747) (lf 774704907143184412) (lf 16643981412))) (node (node (node (lf 1630343) (lf 918836583665713206) (lf 1630343) (lf 1630343)) (node (lf 15235326147) (lf 7453178242589612261398) (lf 15235326147) (lf 15235326147)) (lf 2040053) (lf 10201235480)) (node (node (lf 1677910037) (lf 981894675970048072) (lf 1677910037) (lf 1677910037)) (node (lf 130306155323533) (lf 936859785918758974) (lf 130306155323533) (lf 130306155323533)) (lf 3227925) (lf 85768618295324)) (node (node (lf 94569074278532) (lf 1103472078591655956) (lf 94569074278532) (lf 94569074278532)) (lf 12765696389844703002650) (lf 3457381) (lf 126456320278586)) (node (node (lf 11437512780695877238806) (lf 909831587460890686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1908841) (lf 1106006) (lf 7084387488397454164012))) (node (node (node (lf 918828891447050372) (lf 6711574582) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 56630687899719) (lf 936859783502839834) (lf 56630687899719) (lf 56630687899719)) (lf 141303956185273) (lf 83568521297944)) (node (node (lf 102815008792731) (lf 9372062994310682837068) (lf 102815008792731) (lf 102815008792731)) (lf 1827023) (lf 3211559) (lf 9371927859933582409756)) (node (node (lf 12550774955) (lf 134702523793446) (lf 12550774955) (lf 12550774955)) (lf 14832738461) (lf 3424633) (lf 123158724870216)) (node (node (lf 855787295844221082) (lf 765693309909024788) (lf 855787295844221082) (lf 855787295844221082)) (lf 1859787) (lf 1116987274916986924) (lf 1035922479141011500)))) (node (node (node (node (lf 1335429) (lf 105559827677236) (lf 1335429) (lf 1335429)) (node (lf 140200686117039) (lf 101166210973734) (lf 140200686117039) (lf 140200686117039)) (lf 24696946792) (lf 9328951380)) (node (node (lf 12013723795) (lf 9371864826031473524794) (lf 12013723795) (lf 12013723795)) (node (lf 128106595147913) (lf 7453367402570055188518) (lf 128106595147913) (lf 128106595147913)) (lf 1810621) (lf 10469425180)) (node (node (lf 990895282651873428) (lf 126450683117654) (lf 990895282651873428) (lf 990895282651873428)) (lf 52232641470535) (lf 3522875) (lf 13422362676)) (node (node (lf 12819243183) (lf 134705074274398) (lf 12819243183) (lf 12819243183)) (lf 123710025212113) (lf 702645114081869848) (lf 15435874390))) (node (node (node (lf 10000343173) (lf 139646433148980) (lf 10000343173) (lf 10000343173)) (node (lf 106115557171377) (lf 936833394820726804) (lf 106115557171377) (lf 106115557171377)) (lf 2007219) (lf 85772107743256)) (node (node (lf 1237015) (lf 1008911876090413120) (lf 1237015) (lf 1237015)) (node (lf 14698504387) (lf 909831590682116158) (lf 14698504387) (lf 14698504387)) (lf 17248821441) (lf 85765531271196)) (node (node (lf 2617548835) (lf 134701315588134) (lf 2617548835) (lf 2617548835)) (lf 8120868937) (lf 3359063) (lf 14630469686)) (node (node (lf 3959857203) (lf 909818393321357350) (lf 3959857203) (lf 3959857203)) (lf 107598678076773038304280612) (lf 1116978478823964700) (lf 139654620758136))) (node (node (node (lf 900803497552822404) (lf 1035930175722176566) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1613893) (lf 909828289865531414) (lf 1613893) (lf 1613893)) (lf 8121147479) (lf 10201366552)) (node (node (lf 101715094462613) (lf 1144024264971305032) (lf 101715094462613) (lf 101715094462613)) (lf 8707854109071898132620) (lf 3277079) (lf 7084387479601361141788)) (node (node (lf 161631833481250) (lf 1103509461987557396) (lf 161631833481250) (lf 161631833481250)) (lf 122610245001371) (lf 3408231) (lf 112163071557696)) (node (node (lf 136352328261784) (lf 1044942874817134660) (lf 136352328261784) (lf 136352328261784)) (lf 8121032807) (lf 15033524320) (lf 864785693166534700))) (node (node (node (lf 1433739) (lf 119852807929910) (lf 1433739) (lf 1433739)) (node (lf 113812943986883) (lf 101166882258980) (lf 113812943986883) (lf 113812943986883)) (lf 1121531563521933496) (lf 1143997876691976216)) (node (node (lf 120409073885339) (lf 139646433149012) (lf 120409073885339) (lf 120409073885339)) (lf 114912791199944) (lf 3162411) (lf 9372062967922403770396)) (node (node (lf 97318390292645) (lf 16443179184) (lf 97318390292645) (lf 97318390292645)) (lf 69825498701911) (lf 3187075) (lf 13690896460)) (node (node (lf 12685107373) (lf 882786900220870676) (lf 12685107373) (lf 12685107373)) (lf 893029) (lf 123154631229492) (lf 105557411676212)))) (node (node (node (node (lf 1597575) (lf 112155823800372) (lf 1597575) (lf 1597575)) (node (lf 864796144299262110) (lf 107764488699972) (lf 864796144299262110) (lf 864796144299262110)) (lf 974947) (lf 123154631229526)) (node (node (lf 29139004497941) (lf 102261292974138) (lf 29139004497941) (lf 29139004497941)) (node (lf 128107132035209) (lf 909828291207708714) (lf 128107132035209) (lf 128107132035209)) (lf 1720444884832141374) (lf 112160655638556)) (node (node (lf 10671579287) (lf 1008926170010091610) (lf 10671579287) (lf 10671579287)) (lf 5839167561) (lf 3408193) (lf 14630469684)) (node (node (lf 1433771) (lf 84671791693850) (lf 1433771) (lf 1433771)) (lf 140752589668572) (lf 83572212285464) (lf 126458467762266))) (node (node (node (lf 11074117765) (lf 123152013983796) (lf 11074117765) (lf 11074117765)) (node (lf 1153027620096901296) (lf 7453250299084138692628) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1859795) (lf 9150287705672744402968)) (node (node (lf 1252047979033067543) (lf 9150593972437638709312) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 114912724082885) (lf 114362364133444) (lf 114912724082885) (lf 114912724082885)) (lf 3260675) (lf 1144000075715215388)) (node (node (lf 11476967587) (lf 134703328854084) (lf 11476967587) (lf 11476967587)) (lf 6510157849) (lf 3440987) (lf 16643981366)) (node (node (lf 102266595197074) (lf 108863463424070) (lf 102266595197074) (lf 102266595197074)) (lf 57731273252903) (lf 1105974) (lf 1144008871808237612))) (node (node (node (lf 1400971) (lf 105558888153142) (lf 1400971) (lf 1400971)) (node (lf 97926681079912863791333380) (lf 7453232287984164061210) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8523800631) (lf 774702704428941336)) (node (node (lf 101165338640532) (lf 9150620998433449492552) (lf 101165338640532) (lf 101165338640532)) (lf 14027448519) (lf 3195163) (lf 9150449837458353291292)) (node (node (lf 1035923583015338118) (lf 1103503964563554326) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 999920078253801626) (lf 3408241) (lf 123158187999296)) (node (node (lf 34638576050203) (lf 114362766393418) (lf 34638576050203) (lf 34638576050203)) (lf 8121032777) (lf 16644104312) (lf 918828887621337132))) (node (node (node (lf 1433759) (lf 1144034160575987766) (lf 1433759) (lf 1433759)) (node (lf 8486430125394151096454) (lf 828755801064947750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1007675) (lf 8265042148516679974936)) (node (node (lf 8043492070650799079562) (lf 1117015860944044116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1728595) (lf 3440941) (lf 112161729380396)) (node (node (lf 103915728511117) (lf 134705745100904) (lf 103915728511117) (lf 103915728511117)) (lf 140202833862875) (lf 3416479) (lf 126457528238156)) (node (node (lf 12684992669) (lf 999880490532716564) (lf 12684992669) (lf 12684992669)) (lf 7315693613) (lf 9328836662) (lf 119852807667764)))) (node (node (node (node (lf 1335443) (lf 1144026463994478644) (lf 1335443) (lf 1335443)) (node (lf 1144019871287591070) (lf 882809989965054014) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1007699) (lf 119856096378970)) (node (node (lf 83418980732527781374738436) (lf 1144016568390025274) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1044949476249747592) (lf 936859784576581674) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 141304358756543) (lf 123155772080156)) (node (node (lf 14966579351) (lf 1117015860944076896) (lf 14966579351) (lf 14966579351)) (lf 8120967255) (lf 3162439) (lf 16643981364)) (node (node (lf 106114751783085) (lf 855765302188163092) (lf 106114751783085) (lf 106114751783085)) (lf 1859683) (lf 981868290979348504) (lf 126458870415456))) (node (node (node (lf 13221798021) (lf 139646433263668) (lf 13221798021) (lf 13221798021)) (node (lf 5033746499) (lf 909828289731313684) (lf 5033746499) (lf 5033746499)) (lf 991349) (lf 10200989720)) (node (node (lf 83573018345606) (lf 1008916274136907848) (lf 83573018345606) (lf 83573018345606)) (node (lf 121510062301381) (lf 122059750834270) (lf 121510062301381) (lf 121510062301381)) (lf 3482023) (lf 918820090991263772)) (node (node (lf 8338730055520019054755) (lf 134700107661332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1794139) (lf 3514795) (lf 12482936890)) (node (node (lf 1387172460461588500) (lf 107764488667204) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15638257831) (lf 13422878792) (lf 94563771793452))) (node (node (node (lf 112711552835717) (lf 109956934729782) (lf 112711552835717) (lf 112711552835717)) (node (lf 918844288368394372) (lf 114361558581274) (lf 918844288368394372) (lf 918844288368394372)) (lf 17114800375) (lf 83568655499288)) (node (node (lf 1269787) (lf 112156897624140) (lf 1269787) (lf 1269787)) (lf 14966972619) (lf 3522845) (lf 1144000075715477532)) (node (node (lf 163830185680930) (lf 96768030105636) (lf 163830185680930) (lf 163830185680930)) (lf 14832853197) (lf 3359091) (lf 139650862661696)) (node (node (lf 105015911276699) (lf 675621317361451028) (lf 105015911276699) (lf 105015911276699)) (lf 15638249672) (lf 94567328546860) (lf 94564711563308))) (node (node (node (lf 1543675923) (lf 1144040757645852726) (lf 1543675923) (lf 1543675923)) (node (lf 1646665) (lf 855785095410728998) (lf 1646665) (lf 1646665)) (lf 2105581) (lf 1116976278525345816)) (node (node (lf 1946378261) (lf 139646433263700) (lf 1946378261) (lf 1946378261)) (lf 14698569923) (lf 3424565) (lf 123156845821996)) (node (node (lf 6936768500368374268044) (lf 134705074077790) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 140202699612367) (lf 3539325) (lf 14630469716)) (node (node (lf 69823350956087) (lf 747682209934393370) (lf 69823350956087) (lf 69823350956087)) (lf 15906480301) (lf 112159514853452) (lf 864793387331960884))))) (node (node (node (node (node (lf 1106053) (lf 1144016568389681204) (lf 1106053) (lf 1106053)) (node (lf 106115691405487) (lf 882790198755754010) (lf 106115691405487) (lf 106115691405487)) (lf 2089135) (lf 9328836692)) (node (node (lf 12013707411) (lf 864793389747929146) (lf 12013707411) (lf 12013707411)) (node (lf 110514274869385) (lf 999900283486847014) (lf 110514274869385) (lf 110514274869385)) (lf 2007229) (lf 9150593950447406153752)) (node (node (lf 121506572181645) (lf 123152013983830) (lf 121506572181645) (lf 121506572181645)) (lf 6376054855) (lf 3424567) (lf 442420)) (node (node (lf 8707709976289488437388) (lf 1103509465208782916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1144036915530023070) (lf 3473791) (lf 17046683732))) (node (node (node (lf 4630683653) (lf 139646433132596) (lf 4630683653) (lf 4630683653)) (node (lf 106115691421873) (lf 7453160227091591118868) (lf 106115691421873) (lf 106115691421873)) (lf 2023669) (lf 136348770959460)) (node (node (lf 83572884127876) (lf 105559827841088) (lf 83572884127876) (lf 83572884127876)) (node (lf 13758980291) (lf 909834888680128580) (lf 13758980291) (lf 13758980291)) (lf 17249067201) (lf 774704901438930972)) (node (node (lf 532505) (lf 134700241846294) (lf 532505) (lf 532505)) (lf 6510256201) (lf 3195211) (lf 13690830902)) (node (node (lf 12886352044) (lf 909809597228335126) (lf 12886352044) (lf 12886352044)) (lf 59930430971941) (lf 85771235524636) (lf 17046683748))) (node (node (node (lf 83572078723204) (lf 102260219002934) (lf 83572078723204) (lf 83572078723204)) (node (lf 13624729795) (lf 828753600967917590) (lf 13624729795) (lf 13624729795)) (lf 2023543) (lf 10201251864)) (node (node (lf 204823) (lf 1008916274136924232) (lf 204823) (lf 204823)) (lf 8707854109071898132676) (lf 3277077) (lf 1035913683047727132)) (node (node (lf 11544076450) (lf 134702523645972) (lf 11544076450) (lf 11544076450)) (lf 12765696388194831515674) (lf 3506533) (lf 136351925076026)) (node (node (lf 136902151184537) (lf 891820487486259268) (lf 136902151184537) (lf 136902151184537)) (lf 7047274597) (lf 14630838362) (lf 8043618180232095678508))) (node (node (node (lf 918828892453707914) (lf 126450682986550) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1468220762355195970) (lf 8560199061995336056858) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1153058410315284712) (lf 83568655515672)) (node (node (lf 120407194837147) (lf 123151745466452) (lf 120407194837147) (lf 120407194837147)) (lf 123709085573325) (lf 3260711) (lf 9150593952646429409308)) (node (node (lf 12550758563) (lf 1103509463195516966) (lf 12550758563) (lf 12550758563)) (lf 1826911) (lf 3449251) (lf 13422592072)) (node (node (lf 855787295844155546) (lf 96766956503060) (lf 855787295844155546) (lf 855787295844155546)) (lf 1663147) (lf 9328820276) (lf 9150593961442522431532)))) (node (node (node (node (lf 1597573) (lf 1144019866924613684) (lf 1597573) (lf 1597573)) (node (lf 140200686117023) (lf 909818393589792806) (lf 140200686117023) (lf 140200686117023)) (lf 24696946792) (lf 136348770959444)) (node (node (lf 12013756563) (lf 981886979388637242) (lf 12013756563) (lf 12013756563)) (node (lf 128107132035269) (lf 7453376409769309945894) (lf 128107132035269) (lf 128107132035269)) (lf 1153055660864929980) (lf 102265050841116)) (node (node (lf 990895282651873420) (lf 136347495727190) (lf 990895282651873420) (lf 990895282651873420)) (lf 52232641372183) (lf 3277119) (lf 13690830900)) (node (node (lf 1450159) (lf 134705745363048) (lf 1450159) (lf 1450159)) (lf 141302345490641) (lf 10201653272) (lf 16643981398))) (node (node (node (lf 11074084997) (lf 1008926169741606964) (lf 11074084997) (lf 11074084997)) (node (lf 141300197695665) (lf 828752501322055700) (lf 141300197695665) (lf 141300197695665)) (lf 2023651) (lf 702645110390882328)) (node (node (lf 47832447000599) (lf 105559827857472) (lf 47832447000599) (lf 47832447000599)) (node (lf 8043708269824413548682) (lf 114361961480254) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1157564758855778496) (lf 85767544537116)) (node (node (lf 2885984291) (lf 16443113608) (lf 2885984291) (lf 2885984291)) (lf 5704851481) (lf 3178841) (lf 15033172022)) (node (node (lf 3959873587) (lf 909820592344612906) (lf 3959873587) (lf 3959873587)) (lf 107598678076771388835266596) (lf 1144000076588236828) (lf 94563637559340))) (node (node (node (lf 109961364447366) (lf 1144016568389681206) (lf 109961364447366) (lf 109961364447366)) (node (lf 55530505183301) (lf 114361558548502) (lf 55530505183301) (lf 55530505183301)) (lf 8121147447) (lf 126454038577176)) (node (node (lf 101715094462601) (lf 9150593976835685220424) (lf 101715094462601) (lf 101715094462601)) (lf 8707854107422429315212) (lf 3293463) (lf 837755299309240348)) (node (node (lf 161635054706722) (lf 1103472078725873686) (lf 161635054706722) (lf 161635054706722)) (lf 120410684874907) (lf 3457383) (lf 12885590080)) (node (node (lf 16644513944) (lf 114362497957958) (lf 16644513944) (lf 16644513944)) (lf 7047274569) (lf 1106020) (lf 9371810775139363586092))) (node (node (node (lf 1695883) (lf 6711590966) (lf 1695883) (lf 1695883)) (node (lf 127007083520195) (lf 114361021792292) (lf 127007083520195) (lf 127007083520195)) (lf 1153058410180968632) (lf 7084387477402337886232)) (node (node (lf 120409073901723) (lf 119853479051348) (lf 120409073901723) (lf 120409073901723)) (lf 123159329751244) (lf 3195179) (lf 11543150636)) (node (node (lf 97318390292621) (lf 12349472891) (lf 97318390292621) (lf 97318390292621)) (lf 69825364451415) (lf 3219847) (lf 13690912844)) (node (node (lf 12685107357) (lf 891794099475628052) (lf 12685107357) (lf 12685107357)) (lf 893005) (lf 126453166161972) (lf 112155286749236)))) (node (node (node (node (lf 1204363) (lf 1008918473160097844) (lf 1204363) (lf 1204363)) (node (lf 1144019871287689390) (lf 111063023583306) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 974931) (lf 9328951382)) (node (node (lf 46731190542357) (lf 1144016568389910586) (lf 46731190542357) (lf 46731190542357)) (node (lf 1044949476249747652) (lf 114361558712362) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 14093884496544902398014) (lf 10469670940)) (node (node (lf 12819095707) (lf 9150593986731289870426) (lf 12819095707) (lf 12819095707)) (lf 8120885333) (lf 3522881) (lf 15033172020)) (node (node (lf 12819226791) (lf 111060070760522) (lf 12819226791) (lf 12819226791)) (lf 1153045214564942032) (lf 83572212531224) (lf 136354072559706))) (node (node (node (lf 13221601413) (lf 1144037459110920244) (lf 13221601413) (lf 13221601413)) (node (lf 1597507) (lf 909823891684802580) (lf 1597507) (lf 1597507)) (lf 1859763) (lf 9371648634557661675544)) (node (node (lf 1252047979033059346) (lf 1144019866924908608) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 114912724082829) (lf 114362498351174) (lf 114912724082829) (lf 114912724082829)) (lf 3318163) (lf 837755296490635292)) (node (node (lf 12013838499) (lf 134703463071814) (lf 12013838499) (lf 12013838499)) (lf 8120967193) (lf 3490139) (lf 17046683702)) (node (node (lf 1387172460461703204) (lf 111062486679626) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 56631493189671) (lf 1138742) (lf 837764092583657516))) (node (node (node (lf 1663115) (lf 105559827677238) (lf 1663115) (lf 1663115)) (node (lf 112713432342723) (lf 7453250302382673575962) (lf 112713432342723) (lf 112713432342723)) (lf 7986798679) (lf 774702704563159064)) (node (node (lf 828746454143238280) (lf 981896874993287244) (lf 828746454143238280) (lf 828746454143238280)) (lf 14966989007) (lf 3244315) (lf 9371810766343270563868)) (node (node (lf 126455045701766) (lf 1103509462121775126) (lf 126455045701766) (lf 126455045701766)) (lf 990912328639266970) (lf 3441009) (lf 12885721152)) (node (node (lf 11585104751532957909034) (lf 999910177078231114) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 136904835915977) (lf 16644137080) (lf 918828888695078956))) (node (node (node (lf 1695903) (lf 1117015860944044086) (lf 1695903) (lf 1695903)) (node (lf 1035937878814244998) (lf 7453250308979743342630) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1007725) (lf 83568655761432)) (node (node (lf 8043618172539944263818) (lf 1144037459110920276) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 5839167571) (lf 3522861) (lf 11543412780)) (node (node (lf 130304007577741) (lf 134703731900490) (lf 130304007577741) (lf 130304007577741)) (lf 123710025195679) (lf 3441021) (lf 136353133035596)) (node (node (lf 1564735) (lf 1044916486806503444) (lf 1564735) (lf 1564735)) (lf 7315497005) (lf 119856096297014) (lf 123151745204276)))) (node (node (node (node (lf 1597587) (lf 5772050484) (lf 1597587) (lf 1597587)) (node (lf 1144019321196232862) (lf 909831587729326142) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1007667) (lf 1117012563684425818)) (node (node (lf 86321931657363) (lf 9371981919621785370682) (lf 86321931657363) (lf 86321931657363)) (node (lf 1044949476249731208) (lf 107764488994884) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 17114587327) (lf 10469802012)) (node (node (lf 14966841503) (lf 1144037459110953056) (lf 14966841503) (lf 14966841503)) (lf 6510272537) (lf 3211591) (lf 17046683700)) (node (node (lf 105564995961004) (lf 909808497716707348) (lf 105564995961004) (lf 105564995961004)) (lf 6913040483) (lf 1008889888743620632) (lf 136354475212896))) (node (node (node (lf 1122439) (lf 1117019159478976564) (lf 1122439) (lf 1122439)) (node (lf 13356277955) (lf 114361558532116) (lf 13356277955) (lf 13356277955)) (lf 958565) (lf 102264782405656)) (node (node (lf 86871620378758) (lf 109957874352200) (lf 86871620378758) (lf 86871620378758)) (node (lf 130306155323589) (lf 127557308973160) (lf 130306155323589) (lf 130306155323589)) (lf 3383707) (lf 85767678771228)) (node (node (lf 1351717) (lf 134701181403172) (lf 1351717) (lf 1351717)) (lf 52232909840411) (lf 3375461) (lf 119859250413626)) (node (node (lf 34638307581975) (lf 108864000294982) (lf 34638307581975) (lf 34638307581975)) (lf 15504007367) (lf 13691314252) (lf 981879282806997036))) (node (node (node (lf 112711552966797) (lf 112156897542198) (lf 112711552966797) (lf 112711552966797)) (node (lf 109964384813188) (lf 999900282681540634) (lf 109964384813188) (lf 109964384813188)) (lf 16712130791) (lf 83569595023384)) (node (node (lf 50031738724379) (lf 1008918473428697164) (lf 50031738724379) (lf 50031738724379)) (lf 1695947) (lf 3277089) (lf 85768618557468)) (node (node (lf 163831125205026) (lf 101166076616740) (lf 163831125205026) (lf 163831125205026)) (lf 14832853149) (lf 3252619) (lf 13422461000)) (node (node (lf 105015911211163) (lf 693635715870965780) (lf 105015911211163) (lf 105015911211163)) (lf 136355080093896) (lf 94567328809004) (lf 1035922479140995116))) (node (node (node (lf 1812111379) (lf 1144050653250650166) (lf 1812111379) (lf 1812111379)) (node (lf 4899528773) (lf 882806693175001126) (lf 4899528773) (lf 4899528773)) (lf 2105565) (lf 1143997876692221976)) (node (node (lf 156132597514260) (lf 1117019159478976596) (lf 156132597514260) (lf 156132597514260)) (lf 14698569875) (lf 3473717) (lf 11543543852)) (node (node (lf 8707709976289488486564) (lf 134705745166440) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 140202699612319) (lf 3359103) (lf 15033172052)) (node (node (lf 69823216705591) (lf 765696608443908122) (lf 69823216705591) (lf 69823216705591)) (lf 2089191) (lf 981896878281670732) (lf 102260219002932))))) (node (node (node (node (node (lf 1138821) (lf 918839882200645684) (lf 1138821) (lf 1138821)) (node (lf 106115691405471) (lf 909811796520026138) (lf 106115691405471) (lf 106115691405471)) (lf 17114652879) (lf 119856096297044)) (node (node (lf 14161191059) (lf 8486367067296275890234) (lf 14161191059) (lf 14161191059)) (node (lf 128107132035271) (lf 1044936279760633894) (lf 128107132035271) (lf 128107132035271)) (lf 1941725) (lf 94568469331996)) (node (node (lf 846763051944411276) (lf 1117015860944044118) (lf 846763051944411276) (lf 846763051944411276)) (lf 6376054807) (lf 3359035) (lf 12482723892)) (node (node (lf 11879702699) (lf 1103503967784779846) (lf 11879702699) (lf 11879702699)) (lf 1843297) (lf 3506559) (lf 15033172054))) (node (node (node (lf 4630814725) (lf 119852807929908) (lf 4630814725) (lf 4630814725)) (node (lf 106115691389105) (lf 6125012668180596998164) (lf 106115691389105) (lf 106115691389105)) (lf 2007267) (lf 1117019160754192486)) (node (node (lf 85771907383428) (lf 1116998268757901376) (lf 85771907383428) (lf 85771907383428)) (node (lf 14698520779) (lf 909835988191756358) (lf 14698520779) (lf 14698520779)) (lf 17249018081) (lf 774704904525938716)) (node (node (lf 1297089473536032792) (lf 134700510281754) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 8120967253) (lf 3490125) (lf 688182)) (node (node (lf 1466419) (lf 909811796251590682) (lf 1466419) (lf 1466419)) (lf 57731139018789) (lf 85771235786780) (lf 136354877866086))) (node (node (node (lf 900803497552822404) (lf 102260353220662) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 14161600707) (lf 7453232285785140805654) (lf 14161600707) (lf 14161600707)) (lf 8523817079) (lf 119856968712216)) (node (node (lf 204821) (lf 109957874368584) (lf 204821) (lf 204821)) (lf 8117504253868195217548) (lf 3162391) (lf 1116978477548355612)) (node (node (lf 11074289796) (lf 1103489670777962516) (lf 11074289796) (lf 11074289796)) (lf 122610379350219) (lf 3539301) (lf 139650460008506)) (node (node (lf 12886417560) (lf 114362363740228) (lf 12886417560) (lf 12886417560)) (lf 66527500755045) (lf 14630871130) (lf 9150422824656682041388))) (node (node (node (lf 7527046286980775231620) (lf 136347495596086) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12027736550504451858498) (lf 828753601907441700) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 9445854497302812360888) (lf 1008889885857595416)) (node (node (lf 102814874558611) (lf 6711590996) (lf 102814874558611) (lf 102814874558611)) (lf 123709085573321) (lf 3309863) (lf 1035913683048103964)) (node (node (lf 1417261) (lf 1103509463463952426) (lf 1417261) (lf 1417261)) (lf 53332690034775) (lf 3473785) (lf 136352864600136)) (node (node (lf 846779546229620890) (lf 101165003014164) (lf 846779546229620890) (lf 846779546229620890)) (lf 129757540335786) (lf 9328836660) (lf 1116987273641754668)))) (node (node (node (node (lf 1138823) (lf 109956800512052) (lf 1138823) (lf 1138823)) (node (lf 140200551866543) (lf 909820592613048362) (lf 140200551866543) (lf 140200551866543)) (lf 24696946792) (lf 139647305891924)) (node (node (lf 14161240211) (lf 102261292957754) (lf 14161240211) (lf 14161240211)) (node (lf 114912455598217) (lf 936859784308146214) (lf 114912455598217) (lf 114912455598217)) (lf 2089087) (lf 105563585773596)) (node (node (lf 8117414155484147122316) (lf 139646433263702) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103367511432038389123694614) (lf 3309887) (lf 688180)) (node (node (lf 11745452199) (lf 1103509466953613406) (lf 11745452199) (lf 11745452199)) (lf 1153045214564942032) (lf 10201686040) (lf 17046683734))) (node (node (node (lf 13221568645) (lf 119853479051316) (lf 13221568645) (lf 13221568645)) (node (lf 1153027620231151800) (lf 828753600833699860) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 2023635) (lf 702645110525100056)) (node (node (lf 1252030384833749010) (lf 1144019866924793920) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1679437) (lf 999903583229689918) (lf 1679437) (lf 1679437)) (lf 3195139) (lf 85768618278940)) (node (node (lf 2886000675) (lf 16443179144) (lf 2886000675) (lf 2886000675)) (lf 8120868889) (lf 3277145) (lf 819254)) (node (node (lf 12550824099) (lf 12349472904) (lf 12550824099) (lf 12550824099)) (lf 107598678076773038304034852) (lf 1105972) (lf 1008900880973856812))) (node (node (node (lf 1155211) (lf 918839882200645686) (lf 1155211) (lf 1155211)) (node (lf 55531042054213) (lf 7453223280784909303834) (lf 55531042054213) (lf 55531042054213)) (lf 8523800679) (lf 136349643374616)) (node (node (lf 101715094446217) (lf 1035937872303915080) (lf 101715094446217) (lf 101715094446217)) (lf 8707854109071898083468) (lf 3326231) (lf 9150422815860589019164)) (node (node (lf 1324114369164140578) (lf 1103489670912180246) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 999920078253867210) (lf 3285391) (lf 12885606464)) (node (node (lf 136352328261784) (lf 999907978054975558) (lf 136352328261784) (lf 136352328261784)) (lf 8121032805) (lf 1138788) (lf 900814489111822380))) (node (node (node (lf 1433735) (lf 136347495612470) (lf 1433735) (lf 1433735)) (node (lf 127007486189767) (lf 1044931881579905060) (lf 127007486189767) (lf 127007486189767)) (lf 1040507) (lf 900803493995544600)) (node (node (lf 120409073868947) (lf 1117012562409111636) (lf 120409073868947) (lf 120409073868947)) (lf 123159329751240) (lf 3244331) (lf 11543167020)) (node (node (lf 95119232770189) (lf 134703329181764) (lf 95119232770189) (lf 95119232770189)) (lf 1576312652513886294) (lf 3375485) (lf 119860458373196)) (node (node (lf 12953559213) (lf 909808497985142804) (lf 12953559213) (lf 12953559213)) (lf 892973) (lf 136348770959412) (lf 5637586996)))) (node (node (node (node (lf 1335435) (lf 112156897542196) (lf 1335435) (lf 1335435)) (node (lf 1144019871287689374) (lf 13960151180) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 974899) (lf 139647305891926)) (node (node (lf 46732801155093) (lf 8265123232001670463546) (lf 46732801155093) (lf 46732801155093)) (node (lf 936859236700815496) (lf 7453367404769078444074) (lf 936859236700815496) (lf 936859236700815496)) (lf 1720444884831944766) (lf 10469687324)) (node (node (lf 14966579355) (lf 1144034160576069722) (lf 14966579355) (lf 14966579355)) (lf 5839167513) (lf 3547567) (lf 819252)) (node (node (lf 1433767) (lf 675621317093015572) (lf 1433767) (lf 1433767)) (lf 140752589668560) (lf 83571944112152) (lf 139652607492186))) (node (node (node (lf 11074183301) (lf 126450683117620) (lf 11074183301) (lf 11074183301)) (node (lf 4765294659) (lf 882806691967041556) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 94568200896536)) (node (node (lf 711652314142883974) (lf 9371981922920320254016) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 121509793849541) (lf 114362766786634) (lf 121509793849541) (lf 121509793849541)) (lf 3326211) (lf 864776894657511452)) (node (node (lf 15235063971) (lf 134703731507274) (lf 15235063971) (lf 15235063971)) (lf 12691792315561036808216) (lf 3211615) (lf 105565599039546)) (node (node (lf 1387172460461703188) (lf 122057602957406) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 13208400238713586335814) (lf 12483387450) (lf 864785690750533676))) (node (node (node (lf 95118293049477) (lf 1035933474257109046) (lf 95118293049477) (lf 95118293049477)) (node (lf 112713432342661) (lf 909823892087455770) (lf 112713432342661) (lf 112713432342661)) (lf 7986798647) (lf 8486276976612030644248)) (node (node (lf 101165338640520) (lf 112156897607756) (lf 101165338640520) (lf 101165338640520)) (lf 1712335) (lf 3277083) (lf 85768618541084)) (node (node (lf 126455515504774) (lf 1103509462390210586) (lf 126455515504774) (lf 126455515504774)) (lf 999919527894007962) (lf 3457393) (lf 126456722931776)) (node (node (lf 11585104751532957909018) (lf 122059750441054) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 136355080093896) (lf 17046757502) (lf 94563772039212))) (node (node (node (lf 1695919) (lf 126450683117622) (lf 1695919) (lf 1695919)) (node (lf 1035941177416278150) (lf 101166882275366) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 208915397509228) (lf 1008889885857841176)) (node (node (lf 8043618172539877081226) (lf 126450683117652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 6107603027) (lf 3375413) (lf 11543429164)) (node (node (lf 103915460010125) (lf 13960151157) (lf 103915460010125) (lf 103915460010125)) (lf 140202833862863) (lf 3473789) (lf 139651667968076)) (node (node (lf 35738356244535) (lf 693636815382593558) (lf 35738356244535) (lf 35738356244535)) (lf 1941709) (lf 123154631229494) (lf 6711328820)))) (node (node (node (node (lf 1597603) (lf 6711574580) (lf 1597603) (lf 1597603)) (node (lf 1581121) (lf 114362766426186) (lf 1581121) (lf 1581121)) (lf 811059) (lf 1144034161448697946)) (node (node (lf 86321931657349) (lf 9372062984415078187066) (lf 86321931657349) (lf 86321931657349)) (node (lf 1663051) (lf 111063023878218) (lf 1663051) (lf 1663051)) (lf 1153061708849987774) (lf 126454307012636)) (node (node (lf 4362313753) (lf 9372063005305799114848) (lf 4362313753) (lf 4362313753)) (lf 8120885321) (lf 3227975) (lf 12482723894)) (node (node (lf 11879694508) (lf 101165137199126) (lf 11879694508) (lf 11879694508)) (lf 1892579) (lf 1116976279532273688) (lf 139653010145376))) (node (node (node (lf 1237127) (lf 1144050653250650164) (lf 1237127) (lf 1237127)) (node (lf 13624713411) (lf 7453340371076686266388) (lf 13624713411) (lf 13624713411)) (lf 958549) (lf 109961363914776)) (node (node (lf 86871553228934) (lf 1117002666804412488) (lf 86871553228934) (lf 86871553228934)) (node (lf 114912724033677) (lf 7453367415764194721854) (lf 114912724033677) (lf 114912724033677)) (lf 3178773) (lf 981870486713974812)) (node (node (lf 55528894341157) (lf 13959790715) (lf 55528894341157) (lf 55528894341157)) (lf 50033349713947) (lf 3391845) (lf 123157785346106)) (node (node (lf 11437512784544503578662) (lf 111063023550538) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16577781959) (lf 1106004) (lf 94564711317548))) (node (node (node (lf 774704907278172292) (lf 1144026463994478646) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 112163408068740) (lf 7453340374375221149722) (lf 112163408068740) (lf 112163408068740)) (lf 2039929) (lf 1116976278525083672)) (node (node (lf 1270046982634954770) (lf 1035940071327170636) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 14966972615) (lf 3178789) (lf 1116978477548617756)) (node (node (lf 11745468587) (lf 1103490771363348516) (lf 11745468587) (lf 11745468587)) (lf 15101305037) (lf 3375481) (lf 13422477384)) (node (node (lf 102816351084699) (lf 738671712144752660) (lf 102816351084699) (lf 102816351084699)) (lf 16644907208) (lf 94567328825388) (lf 1144008871808499756))) (node (node (node (lf 1812127763) (lf 7527136375461634375738) (lf 1812127763) (lf 1812127763)) (node (lf 7047028807) (lf 891813892429758502) (lf 7047028807) (lf 7047028807)) (lf 2105533) (lf 1008889885857857560)) (node (node (lf 86322065875085) (lf 1144050653250650196) (lf 86322065875085) (lf 86322065875085)) (lf 119860928987282) (lf 3506485) (lf 126455380754476)) (node (node (lf 8707655931444491223180) (lf 1103509464806129726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1008928926708908190) (lf 3383707) (lf 819284)) (node (node (lf 1432179870104240182) (lf 96767359156250) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 1892559) (lf 1008918476045942860) (lf 981886979388424244))))))
set_option maxRecDepth 524288 in
private def p16672 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66457b4a57893a2dca508c541149512ce2598a10946b06ac0ea49b5818e28ca259c4b313690b0627c8513044105e61dc827882ef05e40bb848c820b04141608060896700a45548a7914ae2a4409781510182033c51a80fb00fa2b7c5738aa50512009418084b3154d026e1478289152e2a6401283010612026c05884c7097d2e0e180802509652dce0cc8408967f0c0404d4b37819e2c32590c11d06fd13160cc8212896708dc04d84c509652c0e169827882ff0b0c031417b82fe12240bd4aef87d6145a574c3f709190eb657e83ac8aff046405e457b87f206022bcc243048210e224cc1990932086a2bbc4a115d1138627084ee8ae700ac586457180fa2d622b6c00d15dd12f623784bc8ad711bc59b421788de085a2b2c04316e515762398b3e8ab311bc590454f807e2c0a1d6c43d075906e622081b8836f11040db41bb888206ea181c43f060506d622081b488c310ec230449188de12420eac47303a90d162388344868711c41a141d788e6075a249c46f0925125e2378496875f10f41d743a9887a0ea21d5c43d0755150601f856a8a0b1594282453b8aca150228bc5730ae112c62ae84b089c3157427044c38aba130a28ac5170a29142e28b850a8a03145c28044f58a2e13d226dc51709b514d629d85348a5314ec29445278a76149a2a6c5590a99150e2ac8542884715fc21145498afe1522297c54f0a5d13762a784dc895f15b425745198ada146223bc57b08ed15d62bc84768ae315c423b455b8aee11da25bc57508ed108e2ad8422800712dc00144b38966000a258c4b1000512be257800282a300a45864041808205425a0c4411681125623784949627110c589446d888611b2235c44308d52bc62218af095b7010c56d42ad80aa0ab2033c04f00cd018e027806282ab01040aa41538082054a232c44308c909ce0218272817f00fc05f404d807a0132030c04f00c1017e027805e80cb013c03240b9807e02e2233c44308cd11a6221846881e7014407940f180a203c213ac04304e909de02182768a47032c2914af9848a2be25c0c19916792dfe0658b4881bf01f407d80de82130e8401040bd807e02f2083c1090916041a5bec0fb13dd2dee07d8a3a96b3074c26bc4d701bd0116014803f00892b3625581ef15992d460de8b588a7301f45124279808609e226bc15d16a2135a287c5390a1d2db60168b0c8ad700ac5b644d18ad61342057c07b018602ba5bcc01d04bd2dde028811716e1065e098819716592dd60c4819e808f00bc0234049807a00b40244045819a01125b9c2d300f12dc616a807896df1ad40fd86ca96db03240224b6b831a068a262c54f09892da60c5821c8a4b14742b6852496cf014c0c3807896cb01dc0cf4b6385aa0e120abc04102ad2d86039819e96bf07e438f41ff83a607fa286c54f0a192d7603f81d3037a037c5ac84c909a92d6e09981808a47020405b40bb807e02ea288c5110a452d6603f80ae96af0d9c48e4b2b80822caa5aac07303452d1e21d8b4696a707e411045098ae614225a8c54f09e12d3e0b8819c9663013c0b88b30969b05c40cf4151831205425a5c46108ee15842b98570969300fc04080ba965706245954b47888e11825a2c4c909dd158e2b28562968711040d581b6892b11441b58494968306ac0da43c7878e2b3a59fc1ad03fa075a2bec57f0afa2c9a59ec2d700f12cee1718380816f00fc08c80b689d715ac27545078afe141a59cc441036a2c942304ad1884611dc568855a897b12f424a4b37887612f45934b35959214f2598c03300bd13b60978b3102b6138c2b684ec9667013c014805e8a3f157428f4b31825e0532597c05505a201e2264c55d0991131e2b584c6965b01040a8451b8a9e135a269c56d09a5139e2b5851a81eb014407a44e5843a062c11944cb8996153c27244c18ada130225ac4b509cd05260148044828b05140058148829704bc0a54b2b82620542025c03d0095155e20684bb8976155a56fc02f15bd2b2e24984bd8afa12f42b7c56f08ed03de02880f6842f111c5654215842e01cc10a4b2980ea0862593c447163d2c962b084f98ae613e2591c13700412c8622984948a0715fc2814b1f88de125258ec57d0afe13da57dc1b709f711dc57d84fa963702b40e045318afe14c225cc4b90a0a0702295c57f0a552c662b284fa962f07c42464b1588de1244205857d0afe1542589c4a108cd2c46004801d04b504d609a813303cd2c3e10481e2961b00f40224ae1848a2b82236c4a708d92c2e13f89cc961307ac0f34b0783de1232138c04304e12c162a784ca9607046c05f4b0180da01c40104aff87d610f41d78afd88ee150457dc5650ae904de09a813708712be602182d904e12bde171807895eb021c17f4af386be0b2a578c4a908d911ae22e846a95df00740534aed807a0a4c0244aeb888611b2574c44308b611a2573c03d00912b9601e829100912b8e0c6840895c3015416c82ac871b0e341c5848c95b30b4c56c4adf807a0a3c0244add807a0b4c1448272808f00f4147804695b70b4c144827095b30a241774ad788ee08842b885730a252b561b181f309192b4e1b1848c86830d0423b853115a315fc2b74acf887611841d585610a7f15cc29f4acd87f60d7c24642e785ce01e2565c4610926157c564c57f0af92b1e1f7840e958b11cc0d681f703a9) (ReplayFast.packedGroup 6 0x141e283858b0b2202642ca458b812a024c2f245078b16169404b85a68143141c00a81c5000e0284503805300a216542fc85e5035a06dc27b85030c0a116405685e70381141e2d085b7002a071400380a100d6005c5968a070b1e16640d6805300a216740db84f70a0e179c05681bd0c22037451345e79446074c510459d80a217a42f380dd015a2882283c1ad0a06141c0eb80dd0c22166e22c8b1a8b3306b402885910b3606dc06e84f71442289c28381bd03ad163e00a81c5000e02840358b0d00d20154028859d06a616641b9821d0b1e0c5c30b81fd133516761ac85998b32167418b86128b330c44194859893f7013c00a800700a2029408349f9809e01444fc49f793f606f44fb4a0780d2005405f49fb809e01444fd4a0383de013c0038053002e27f60a3818293df156c2a183a893bb013c029805113f917d630f81fd0be927560c0806b0345274e0038017028d270e1f683eb0c0126fe23985168ae3013c0288571140512e625c85828afb14042be49b583562bea2b5c36503fa15aa4d6c015000e029a4d5c3690685269e0d6843b08e60c9c57d85e4934b17fc19385fa933b013c02883610219265607d8a0892eb01ac0cf4937891608ca336c53f0a2e10641d5457d8ad211822b8c0fb13d1152601a80628a7b00c429cc16d00c5148e22784928a37061c0cf439187d60e42286c57d0abd13c625d856689c3071c2344025804a2cfa26ec053032201e226bc07b00fe2772264c113011202fa259c36300ba0442258c71b077f0f3c38b43bd846604645b4439784662a9c1cc4391873a0eaa1a2c5490a7902a61b08392814702a400480a284e70fac2b74261887e156a12cc259001a0982124c5570ab5091e11f825a842706a428081b4840314a42ba41ff88de0fb425b41d182c62c220d0c3cf08c106761ad82a7069d05fe0f5848c81fb026407e417582c607820b9c2f7068905761b181f100f2013c086414986b60d52093c03500c1049601b814682430d84088411f80520182082c05106ee0dcc03c801101e502de1cb847d0721026e0178ae4811f03c407a808f069d008e011809b016e26b2065c031014902de54984b51369026e01180c10136269c01e8149140d026e04d8023096604840658105137e02dc0114105825e030425a8125132a00c40a58105134a148c04089c303a60574278850d0402123c05c807300ea2a32082c4b5023e2a7c4e140cb825e041406580c1007a05245be8a9f13dd048601180c1143e05444e9410987460422043c2d50705021600e8085010e09e41de83bf0871047e09781d302ba13c4286807f037a2d6408f81fe820b267450680c3166e15c2065c0c7147502de06085728137026c4d540af8492091c21c409b813612d4540409b804603045b68a69025a294c518807d018603ec5408a4716b202dc5444023804626b40118a0f1536026c25a8a9281372954519807d01f62a4c014804515ce026c524405f85a609ca011c4b10966017c4d38a071712298c0578a5f151e293c514802314b22a3c52780290316089c5768adf033a29945308167074e1382057cb89140e28a452181bd015d017e25884b300be04840658121020a2a7c4df41058a822d3455b8b4d006204140a58173007a013c553818b025e292c55c807f024d05ce112822912ea12320a5c17502fd04860908a9f14290486090899d141a26fc03e812f09ae07440c582270a362694109811d13aa049e09384c9060e02c2093c4ef02950486027818b025e00f454f8ab7154e048455c8a3b02ce068c07d815b043e13c426e8389024d0486014818b1666018c1b1810b044a068202fc4b10a72017c0b98a1d132a12d4090417380be14e42588173137e2dfc5a24173969a2aac090cb5d1421017e29c805f0197265425a8a1480bf12cc258853900be05cc0f280cb137e03e42a08af68197017c0b98175006212d449b89c3168a074c09080cb13a619b4082822d091914e6258812f144a15c44f78539169d28fe0148b3102e2018c1b1810b03e206924f7c9ef00fa2d6450e4539825e01140148ae70a7228fc03e8ac315be0a2455f8b83158114e60978b5d0a722d622b8c9c30ae22672512c12f16fa2e3c0e9815d09de13245a88a25141a01145bd4af7825e2bdc5a2c12f138626940e98b51168a057257bca151666059c0ad84ef15562bdc5254a2581f628925c7c0fb147d2e3601f811900f12e2e1fb83e6971312d452c4b37934a26fc2918b37133a074403e84d68a37148c59b899d03a20574278851b01bd052e0a5819c816f033405b8b8780122c3259bc1190316089c10944b580562cda0a5c16702b502be05784cd096a052a521ca43008a29625c2c0cd16d92e060c6819e969f2aac0978b5900fa28ea5a6c03d019e052257bc4c916a1017e07c8b3300be00c4506c0fb133912c64d584b114192a7e1138a758316068a258c4b314a629d45408a9f09622a22554c20700f12a9e0c5811d16e12a3e0c58b4c89c304b40ad84e102812a362048a8b873e0f9a258c227031606740b3803d029200a45a780cf15ce29a4518812d004601f40ad8a8f09de0a2414784b1151a08dc5454aa5823a29e254fc1d3007a052401480cf146201f407d84d7025204b4534817102852a661fc8182896712cc54f4a97810202fa548c119007e2e0252bc2e314ad0b7e16f827894f3)) (q (ReplayFast.packedGroup 6 0xc5c18e832311e517ee1f883a88bf30d8c08845f787d60eba271c4e3029917d61a580f28be705b40cf45f1861a02c2159c2b304b517be1f584768bd704bc25745e9898613522f3c1fb0a450aee28081ba8087118459281b68027010c009427f84fe0a044e24043808600fc01e82bb13460c1c2e142bb860a170a009c5b7008600f415d89cd008600f4585827b04fa271c00984a3094e175c2e985e1888e2d1c2af8ac9092114362868b4680270e64009800506be096a15dc043007e00f415d89bd133e035c2f042bb84f601c415d82ea8bbf274413e89ca8b5b09f44d942bb8b6e0aec2ef85ad008600f449a827d126516b60378043007a16b41fb838d136608ac0d145ad807e00f413e85ad1341179622d84648bbf09ec2ef42bb84f601bc021803d139e09f44eb89c905760e4c25581a3136d0aee00980050576096a2f1c417036d178606283090b2d177e009800504b908660f68218854308ec15045dd89f206d22edc99101f6264a2e8c13f07e60eba2e7c011000a030405285a88b97116c589458f83da163a2d4c03d0b5117261c885c78b4a06d22dbc5c30b920c442df45ad8612170a2d5c0c5133d16a64cc803f007a030c4cf45a380220014052459583f615642c9c2210a2a1622259c1f30965163e1ae80eb0215162e0f482308ad712144fe4555846e09f413244fb8052012a244c2b908cf08fc156440d83da2b4a05ac07f01690fa61f4840d0c62025c36b440d8126026433c43e98cba1abc04a881e872b07a4246429d89562c1a14cc29916060a720dcc41f03710dfe1b0839486af122423d823085e707cc1fd805d03010b360048b7880cf00d403342cb80aa014c54542238882088a011c023002a07bc02a804f00a60fe41f385cf03060e6c1f5813d081a0eac050c53b0aa9008e01180a107961742050c3c301422bc42ea4023804611740a185d48047008c0a1c3cf0b9d008e05083c30baa12a423340158b6e028401184ab002a11a4036806b08ba116c2044015804616442da8015014216ac0a1815386be0b2a0a1c04f00a2054c0a1861c82a71894301806b00d2013c00c800706b21654306825f043a18a412881fd1435050e06e8a008047005401185e30b6a06b4239860d087e050c0a983ef00aa014c1fb83e707360e7c56884570c4d0ac62f780990b55054e02a805105e60bdc0a4861c828701b417680a1002a008c301860d0032001c312825f04a22aca011c02303e212a4050806b00d211a422d84fa80470d5c2d4802306ae02840a9806d00d20144308837f0599008e05082b10046050a158c35707d20ac2293c39d087a2b421f4c45b0c22184c1b4861686af0d5c0f880a109522e0411943578b6a0284036806b00d201440a9837f0562116c10e835714ba2abc0fe85f501ba16b21abc3570c320dac30f435786ce0db431142cd81ba2972158c0a10285057600b8b2c82a712a4050802308d1050e2548468804701b4034805500a210bc22d838306ad005600a85f1062a17ca00ac015028610ec23980230c420fcc23b8501059a17aa011c015028602840ae81530b42015402780510046182c1f98a0101ba181c2ca83530ad6183a0d0c2e90731008e00a8143014205740a985a1089a10ec23982cb00460fa424485170ac20ac40d08600856312ac050806b00d2013c0288a0101ba0ac42ca84fb843a08ba158c43b08e615d4293861b04a20ac2011c05500a601441f3843306aa008a19fcac909250b2e02a804f0032001c1fb82ca82a700540a180a109f60d7c1ac8487004706b4239844d087601ac02a804f00a6005c02883e707360e7c0a980230b160fd425b8ad1140214ec19f86070c360f3c12883a88b17163c2fd8ad105ee17f227dc487035a113421d847300aa014c30484fb06b6186417b83e70c420e6c1f98ad089f702842ff8609009e0064003862104be0944509415d8b2205742fb42cd827e2d020aec1ad087611cc036806b00d2003c0278051020e0574048858b036e140423b83f50b1d050e193831b0c09005605085dd0286168c0278015000e176c053809913cd050e2c883270bc1028650380a10baa050c2db84fb0b250b2e16682cb05d209722c9c5dd062a177a27dc5b50b8e01ac00b8b2d044e013c0288593020e13ec2d04593812226b4036806b00d2003c028859102ba270c4d385ca89f7164c2b881d309f5171e027805313a605ea2d3c3ab0b4b150c27e459d835206da2ccc04f00a2041a0a1c1430b6d16460f8899c8a0f10ec0fe8216828701ac0b3819f028513ee027805113ee15c20a1c143091611f405085d500d601a4118821d08fa122c2838231090e0154029805107ce127421983570b21088e27d8b40828702842ea85070286088c0b3806b033e1644036806900aa01441a98383094a127411842238456088c027805113fd088e11185a1135a164c0e98570828702842ea85070b42059c00380170b32050c11180a10baa141c4d685930ae2074c4fc85b1027e173a2ccc0a10baa141c255816700d601a40cf8231043a16442cac05500a20dcc1a9459393ba013c02980fb13c516462e385a1009e014406e89fe8b1f0fcc300450783e201b40358069001e013c028899d020e0574048858b168614044d284730876141a2c5c5eb064e1792050c1c513f60282283c3f508ed02860e285070142164c2f883170be5) (ReplayFast.packedGroup 6 0x4e40c78b2c814b00ac05244e38bd6138a0a4c2a70291136e1ac837306a1105e26d8413082d136e26d846089a70b6c156436f86de038426985368b8f0fbc2e345858a9a1612585c523166a0e42490c43b12412c1e253846483c707b40f1842b081b0fdc206423b84760992581c07d01c112e616882b500c20034156449588a212e424a4afd886e078a57dc0990b392bde1f2834e949300fc52441d58a120752578cafd0bf513c6278846082eb07ac0ba42cf86be0b3a03dc0c300f529861af8a6095cb12ac1bf460b823a182a300c1eb0c01234e25380a89133128446940e986ba03a2164c46f11310b1e1648487058d285621e8a148cdb10f43364ad3833601e2469c19911a52b4604c8b42958700e412d4ac1832629640f2808d01e52afe106820b00f10d5e105818d06ad2aae1b48558917f07b4034806b043622fa090c1f10241291e1b28392944700840738a46922b06ac48a489988e211cc44c4a1b80a2014c0f34a11823a078a48ac1f903ad044e0fb87f881d303a455540b987060d4a044c113011202e203dc07b0161240e511890306d62452499c441126523be50d8a1111dd039607283508eb71cd43a381f70eb516ee2dd8b5f0e41211e08d80d68b7707ec0fe87368027004c2dd467183f207ec42343338ce20cca2bcc1b30af12ae644081fd10a12ade1b089ac90df111c43747ed83f61fb233ac6750b0d2abe1f6847695570bf41a84aa983f21c1a54dc3ed04912a5e38883150e1d2a4e3a683150e9d2a3e18a872695171fac0fe87fa951308145544a7987f20d8414e49cb879e1f460fd82168cab072406946538ca60c5419786548ca71f5c19186528f9f1f3c19583150fa11f3e3eb831f0f9d0a6e14d89cb161929a60fd822090df1144229886e94cb11742538a6387aa1192530c4a70341297e2518a5d86c20e6250dc2f714352966107819303c129561728078882f105c1d54a5386360c9c3eb486b889611344354a4b864e1dfa33fc32f062a19fa2d3ca4b09ed15462d385e4867f0cfc2a845f980b217e2462c53b0721105609f8702868710541a148b988a2114c3dd4675963a275a2d3c1b50786169a337c1a90b911386250845b09c1032e08580cb02190cce19988b9063a19ba339c675118a0c5c3394a4f87861792260c4c10a39292e29883428ceb0c4c196867e86670c64199867485ff006c00f82fe93f30c9c4fc44978a2e160424b49ab835228ca466c2f7135523260d4844d037d22fe028800f148d0cc646688c9066222fa524c03d01ad27de51d81e0919b29244fb88cc94932394479831f117523364668313120d22fe4748319117d209e18d88268fe3113422587f0948f078c0f280531475290e028805303c928ee0d781b10041043e028804f021d28ce2208afa94631294104849e8b27164c2494a0787820b8413845dd8b0e07ec2c945c7827e0f3c22385c687cb07a41f284a5140d171e5a384db959e158420f85dc882f105c2e344d98882136426d8b1908ee28a620e81b6936b0da44da4a27827e1bea0dccb190371289609f870094470db41b48906944310d40f042138882084a50fc1fb15ad2876220851694370be44744a1587e6145a509c48b06c203cc0f34a1185ea240a507c13f0de1283621f851694130db44824909862a2422330c0950cc1281e10484f493ff002c020445781da08441a8842f093d0f1e1ce8449078d108e0d48457084527f60fa8220934f269c47849fb8b4a06ea4fcc31b103927de18a832b1189278e18a886c93bb04fc4ebc1a9036918a61ae81ed0c510aee15d847693a30c5419389048427084c23b48ab80660182301c6031155273e12880990aea13fc0db852908420c0a48dc13d036913fe27f85010a5211dc20d8302914f229c181490d921a246a4e5c295005e0a6a27ac4f5093d27260f0811501e5271657e83aa9387016c0c049b780ea086a4dac36b120126ce25088d2935b110c253848c934f0c6c473490d862224322c3c45303f6124a29ac5350b0e12424d2c473088226d24d1c3030a5215124d0cb43164a2d1a4cfcb1d0925248623789208bc7145c25b85611632178c230499b8a520c0a4ccc39d078a0fac4f7420184020c0a2a9c5530815264e22784908c6b026404b86348ce30ca4338433186360cc445c461f801a051a1c7c61f01ad0b3e174838e84af095c1674933887610fc41149218a2e15845a348d388b6127a467c083014d2326192832706222322338c325062219c2459c31b0ce9229e21081b69147111c22687f88b930f142e4456b890215aa318c44f076d041608b8104810b0b84042460b809e182a300c3f90c01085e21d821687770d74318418983120eea2fac1170be90e461e28390903f07ec2ac46d783d22c3a2f2c4a10bc919760148ae68c6303ac1a9462981d60d4421b81e68c4f0b8c0c9807889eb10c40f044f389e62c6427a8441036a107423b46258312055a311c01b0012051a0aac13102a9188621a83c084cf08dc133461f817a2a5c06c461d85c62c8230dc4a3093d184e1e886128c330f441e683d31241185e3b2861387a61e8a308c3c507a20f3c469460f91a20f2c467460b807a29e2304c02915d9181e10e821b03d2079a1dcc3b904e90eee1dd81568c0b1a1c34e813f0d11180e30188a3062a22ca301c3110636229a300c16302f917fe252822e8bfb))) (q (q (ReplayFast.packedGroup 6 0x1c45f41a186be06821bec37d08ad08a601b8b22844b0894114848c8daf273413e89c68a0b06540ab41bf8a0a06fa1a4c437085e28c41a486d683bf0fec0ef89c3147527a61b58b7a8c230fb4205439789560d840f883970c2105fe1fd817e93cf0f5423548e5827e1722177c2d705dd22ee201807906fa2c922c2c39d13261614318467787ce19ce0c98408867f0cfc2054333866619cc45d8677064223924f2c03904b904ee0b2813a872327ec1c849e194e6074c53d44e3825e138a4efc39d0bf51bde22686f588762d2a30ec6f506221bda2a1c4410ab611dc2a18501166e0eaa273c51b0866052210cc199023a12742738219093a04740cc82e3070a03ac10e4219821a119c10c44e786ba0d8430e4337818e0092057c0af04e109961c4830504ca139c19b44c5898a127a4edcae1052e264616882ac930f0434018810a92bf12dc20c83a892a7020c079495180620182429c67110a51866481891e89af186426b494d86ea0392141c425050524ee1fc816303d6060a474c3ed124122ce2208ad68bf709442fd468583e6042a2fec5fd0d0a0cbc19a88e48d0b17f448385fd065223a2341c48b045d19fe33f86850cf60c44341467f916619fc33b48b3864e22ca308c4ab03e208ba307c3fb05d502861f583c5073a102c05083a882df07cc07381e702de041a2acc50107de11da0e0c1c1060e15621c1c11d070517c61fc816307cd146e1538b8a89d307c411844d78c22183a267c40905ba0f9a265c16d0a350c3606881c685070fec14e426782722cac0c1423d805e2c32059c0b313e104c616e8130816702cc4f2422b847a0a0a059c0b3132106f6175835f05dd02ce059803d12a205360c68b3c826306344a640b393e2264413384cf029a276c05989ed0512135a059c0c502622784059822b037905364c889e7061a132c4fa813113c22e1406689df161a04ac00685f102990c3627482678a22135c26589f5132204c44f0827b05120a3c4f689eb0766099c1828309061a27ca2f8c3b107662b744f644d79322012426589f515be2df44f582810ec9132e4c8893b13ca0a4c03a8073033e068c1778acd03ad0c3608d89da837b06f44f4422b8232045408e89db09ae17c44f9413193ce27940398b2d027204c40d18b7504562a62134c30d04d1053e08c80be816b06f40a784cb01692546003800f13ea2b9c14989f0929b00f403c48b5848a2b6a1dcc9ff15cd0a0e14183b8913b28044f3489b83f21cea248c491113a07dc43d487990f222d40fb889a9293252442a81fd110925260fd81f91091212e24881fb03f2212a1c0c1eb070119f6078867c81cb0d7407248af86c60b1244ac94d12be22544a140b3861202ca44ac3090a1d097e01d825e8d6700c40534635806a18d2330c039014d18d611f8b448c5718e432180990c5518be221862f0efa0c543ce462f88860c4418d87828c5b1dfc3d18621862a1e222ecc309060a254a2eac9511292261c287427985c209e22dcc315118d16d622181c912f90e06584811503c103c631a86610d6502e61c080b900f1023604680f08b6318b4189862e8b3321a444881f711510d1e44a887103ee22ba16dc709141e1d5215bc02f15cd050e15b834705b5003e0a1800e8ae30264519400f801e175205cc06d00d2015402880b8801f003c036801904f20f0c22e806d00d6015402985e508ca11ec54642cb87f20b2a0aec3fb15a9008e1f78ad6801f1754007806b00d216e42da815d0b42008c527821b0bb207ec2b8415d8b32008e04885b50b720f0c2d881a9036e13dc2f28ac90b0e1762007c023001e01a4036806b07860574029805116be08243038b79086218825bec9df074e27aa5bdc1fd09792de6036806b08112d7e029805116b12d76029805103d607925acc1e903c906ce00f801d03652bce0f5816d0316079c08a807885470fec0cd8ad314aa0a8c579498382c607ac0308182802b10ac242848100a6013c50d81810029215e04c868a906f0f3c1e588368afb11342be89d68a1f1c442878091130603445ac84c910ad289e513879896b31de404c8696966f107c0da4983966e1de41808983130a2b7c4c649838ef20c0429682910526260a296c44307bd139e273852c969f0c043c14b4d87d6105a59ac3f31669262e1c4898a968b0ae412f4b3f857e049a47ec39d13dd23ce2418479023a0e4a372c6e5013223ca36cc3cf11791ac636c80970d61183647c83c511f90ac61e583cf11ed043e0488483090a110c08782b10c192cde221878d079e1e22340c32f0d01143e22186450ef20cbc3c644cd86021de2101c4cd037a143c101498786120c1c4c3422183ee088259ac13f082d2cce23884b687770a9c1dd4a11822e2842373c3cf0dcd2c561ac836101e522de01480628beb0fe40b181e503c210d404685f507cd221e1e2844f1629215e24284830215124645b888703fa215a03dc30900f509de169827686870da4564853106861242592c4a5157e127a126c24d0bf5281607d8a04964300345734a0181f6280258ecb1b0f460f143d344f18f46289438d440f89e2103a58dc3cf07961e820aec15d00f12c4e03f80b088cf07c4086408f822a077404742db85b6119a587c33b01e5075e03a82ea835b06b40eb40bd823602f22bcc01f003a15e22f5cadf073114de0f983f9156d063e25383988273) (ReplayFast.packedGroup 6 0x17360d485cc9027204c19388148ec723ec18a890e8b47168c195831f10390af615e876294a703ec0d64809941a2022217c42f0c35292659a87b893ef128c52b49eb889627aa046c431011927362558a5c93070fac529495f86c2063a0eec1eb03b9070622881c083bf10f44af41d983b2077a475c04f149101ce03989cc82df06c40b745ff87f2260a211c4410845088e239822289b7290c4fb408d886e023426d4407880e17fa2d9c5b3063e0cac4754b3d88c2159c25d8ac6965f21c437a4b2d86c204840418466964b04745b449d181ae27440a74b23889a1ca2373c3cb0dcd2c5e2558398834312ac0d049f993f21c52581c7f5064e1fba292c45f0a49278e4f1886295ef112c226886c93a3036404080d68c430f3c310877e936b0f3c3404913936a244a484c44d089221da47acb4113ae2122425c8f5064e2422248c84b0921269e4e889a68cd7025c335475b8b761d6a4f9c1a9013209444f948ab915605f22dcc45f0b712bce2b78ac90712207a046c373011a186a0eac1d50b012bc62238492857b0c7c19588e684b30af412c4ad380461bb2504c033006e044248ec36109562c5a42dc22f0726216c1cc46599412196247ac8f5063623aa455c8ab03011a06569868111cd244e48e8912944f034c51380d6869f10cc1a7465b869e120c21c46598ef20c6c3be43238cb61964191881c8cb70c54197865a95bb2e3406b4adb8946295c173c2e707312b561ac839907260dd41734ad386460c5433c4acd87da2cca52fc4a306c2297c52b82e695830dc4154834e957f11bc5654aa7835615c434e4aa5948e12f2460c35f073122f60f9805d06c6043236cc4ab09d1173604c80428b73203c2dc88c1117a1b6454945b98b720f3c2e64a9987d61bda549c3eb1241075e1af81d6872f16441cb80a895130ffc200807894af0de41c9481181c628c2105c37706f2082c03c476183e61d820d9c1a302f90226044810a815f06cc05745d78bae1d721a4c34915ed076e0548a5f06f22042002c00503b517fe00285fe8453001411449f5800a27d21cbc005072d22ee00288ba83bf00140ef4a55800a2cba0a6c005029929260028af28547001415140b9800a02e251dc005164927de00289f6946300145694a21800a2afa4e1c005138526c60028a8891a3001452a48cb800a28ea463c00516cd137600284dc91870014552485b800a2a9a416c00516ed20460028b7080f3001403c42e7800a0b9a010c0050041203e3ae85a90bad1d9e1b9819c8ec716e445e45d78c261d9c2e6c5cd07d6163437b85d68ec30fec02e81828baf0c5442d45d387d61bd22e7c25113311736463831511a1171619e88c28b6f07ac51841dd82c628842f841498b6e07740a445b78a360e7c52b458d8b1a11bc3b443bb833a0eec219808e8b67232c18a88c08b1b16341a085af8ec61d74188875e8b53128422d846507fa0f6a047c35b054e146c047835281430944050434186b20d021f1c35906e610cc1f1834e8213001408445a390220c54407459786b62ba22c6c4710ec10e561ad83f707290d061b989fe807f0fe4246403d88e20d02002c03d000a165c0e285b6807b00fc01e85a2807f00f42c685a9039a00f62e985af0b9a00fc01e85b301a211340d48091079e010a2e1c3cf166916fe23886f48b7b0cec1564005800a16de2c685bf062e170a009c3eb079e1bd2002c005002501be0d4882c802307cc02e83fb0309001600285b30b2e00fc01e81c90b5e06a42db8a6511a62984068806f0b7a02442eb83ed06e628cc23885c4800b00fc01e8011000a01c605380d080df01c4037848f0811167e1f8839d15e1165e2df85cf0b3e292418a85968b3f26c42e7803f007a035c2cf4a7b88ba11a24d8c0130aee29ec1ea806f00e210222d6c5ad136129ee23685b694a70e741e283a8949f05940f34a3187f2058c0e881e50856047424c848c933310f44cc45ff957e17fa3f0c449089a1cc2100c4ff036e107421082008fb3294c3f083150fb1289e0158ae69447289c38a4a1381f602ca30bc47f0215184e30983cf0c2d184e30987668a2314442aa433f87d60cfa507c1eb03c121c622588708cff17f433f4a09862a0c9c3c34a0195261d624ffc4a30725227e16e85f08d6311bc239889e825f04bc0ad462783d6058c2bd41db80a6189a046c11503b6023232fc6b10cbe1b4248eca091239105620a871c93f7027408349f580da0aa4552835293e713fc0db45258e5a1ccc193872685430a84292823a8fff11c423987fe93e310f41f589be905b113402145e38876178a413c8271059265e16e82ac8db703144cb467d809e05ea078c0f10cfa1b6c04988248b4f21ac02140dd81ba169c5a146b58fd21ad404c88449123201436880991121208e364809910d11ac65b7865f93e2197c36a467b9622198232fc1fd0d6d18ce31986b1012a024c41146338cf618cc04c865e8227044c40241ad83ee06b24f8c1f903ee1b224f6c43f08821c3a419c3eb0ee1202e41986af0246202a4a4c44d10bd21e64a488788117022c0a74871889a111c43849eb90de116443e4919920624622c2c3c50b0917d60f585f4910f0fac44340a9895602a2141c35f050504c602a81308aab0c142aa445781f62c0a00cc01908ad0b3e25382ce939b083c56049c383da288a27fc43f09fd22fe1ac8a1288af)) (q (ReplayFast.packedGroup 6 0x276a1a4c32703de0dec252842f06f60d2434983eb06fa1ffc3a386f486fb12940f783fb054e165c5018425084e0f9c0af88ba86f70d2454985fe86931a4c1fd835f02a60a74215842706361a4c5498433011e1ffc1f589b6864f168c1fa85a306921eb419387ae8693168c549869307e6174c2ff8b03089a1bd4238882703d2082452184a506b60df41a4839506f610ac52c80788bff20ac41a45d3887a2c0c22684610dea158423987fd064e20022d1c6930b462cd40d087ce8b9b1f043ef85cd0d51168e34981a10b4510ce451880508e6174a1b8cb350f810d3e21e85170cda1ffc09f87c482930a9c2f881dd0866052218dc17503ef227c4d841e1887a2bba0e0c163080207820b6c01d01e50236046869311b60c5446b408d8d2602340b68315063623c20b6c693011a241419388e6811b1a4c0fb81c10bfe1a9c18a808d0ba20f2c1fe88f6811b07dc2ff869303821a9c1f683150d5e1bdc23888ed0d260fb40fb81c10bfe1a9c18a86af06e21bdc239808d0d262bdc23085670976158427c816d069e2b1c3df46af8d26218a353c693121e1a9c1e583fd12151a9e34983ed0086026447345ff83821a4c57b83ed0fee20ec2ff83fd106d17fe34986f708c211c42398567105e200c25d808d069e2b1c3d841c18d2617fc1f6843b08de15bc35386af151e06a40fd81c08d5f10ec23785170b02161c43646a7887611bc28b85810b0e1fda0fbc6930bfe1abc34986c303521b7457b83ed111e1ba40fb86cd0d4e0ff437346a78d261bdc23084710ace1b8425d808d069e2b1c35341f788e607dc459488f887611bc0fd81c10add17fe01a86931149070656485030381178e2b084f90a1224521b8c92111f6178c41d430384a20c0a1a7c93b0bfe07440ba860111d6002408a80f3162a227c1b882a9069d20b64fe81748d270f3c0ef8725089a1a4c230856109f21c3457d876a83bf0f3c1f881df04a21c9c22684610ace104625d861083bf10ec0ef8413082227ba40cc3f113e5204623784b68ca7264c18286308bc70264021c5e30822107402143238ca61a0459a832282770e8c09d47d587421f523ecc46f15e513fe22889e887770d8408541db8b22076a0ecc473133105260a483ba80a301440ec4035806a246427f454387d6150a3a3c44d160513fe41988c5081d10be10481630bea13d21facb350fb10efe10481e9094a08c20b6c88f062a224a01ac4ff079e269c27f83f508be05b42e883cf006905b61fc83c314f223a42148425084e2c740cd816d07fe210c1f38ae1055a0f0400f8040806b0efc01a883308de1d04553877e806b0fd427f800f08be180449d85ff006a10bc08f800d0c2620644da44ff905a212c4ec882d077e0fd43a38a7907d61ddc3c28251062a143c27f47479022276441683bf07d61d1c23981ab0d4615c43c2481187ea20b41df881113b71cd435185cd0f09276641687a48213180449d804f00ae133c4d8889f086a042407381d0908716441b08ac1108520462c88a790856109c40848f387e22872416c833124120ae18d882a877f0efc38e48118c0224ec44f88eb099d0efe22f84b115260efa267c16303ba2d6416e881082db066c1b081ef02da043458b882d01510e061fc816307022a2426748e994f20fe40f786d90c0205f40c888f3043920660cd84ab01b22b544ed822703b90efe1df88e9102d188640c825110410fd631083f48ba30f3c3d245a5879e1bf21fac3f50f0a1c0c3d287770e6a1c7412889c50b4a17424e3cb3510491efe3ed87b10d4e2bec3df49c58e061e944ee871c8b8f066411845b3857a1f3c2d985c70b4522b64568398937f01dc59445cd889a17324dbc7f10de9268e04c85e289ff178c27f8a288ffb26fc3fe499187da1c324a6c48b030900d62ff803512751bce08b807887eb111c2378b470dea15841fa8a1507e21bca1fac6fd07ea1dc248cc3fd16352436202840300f123761f688dc90670fb441948c588962c8a457c3ef07d61bf244bc19b05cd223648688f88b3f09442cf48838cb21e743c683110f051f1623884730f8921fe14a887385a20bb2429c47108e61cf2427c2e913211f961f782488ecf231425b43458c3a1f92131c26306890eb621e83ac89cf2814059442f8bfe00c449d43e3879621da0d6c1ad09ce2b121b9c47108e622341938896811f0dcc1f18767011e10ba3e5c3ef07d61f2a273c15901b6139a423c5170a2608822fdc251134617ea421c94d00f107860f0821b0fcf078408a81e68ce30fbc1f587e688130e8c204438f908e0e3a1dbc3b703fa07ec43f43b7908607e4427425584aa0fdc15282e9115d0eae03b89b6868b0e741db834507551026084806b08110d1e3388346837f114c24981bf0b0519c642981fd0ce2220a3e9c46f08e221ca33bc91907e20fcc3e9426b848a09ac33b49198fb60fd446b45998b32226e44d8ab891c30fb41f588e0922f10f44e2490396ae245a204c3a1160210223eac2a5171518661f783ed07d61f521b3c9030c3224641b389108bbf276414089c684ff09fc2ef425d803a097253dc4a914f52d2e16b82ea84eb003413a4b4595c6133c1d08b0093a3274411748ad85aa0e4a056c727015a1de2452c8a5062a22b248ac91501f62d0a52ec87108c1077e23085610ac614fc0ef49d580a6013c4ea4a5786ca02da40ac65d0309) (ReplayFast.packedGroup 6 0xc2453f8289135100065228a81150600e413d80c313520a2453f823b0a422c145898a51000203fc5054001818600e413d8a83051229fc11d8521160a2c4c52880b10002021c157811f1415021e01c827b04761484297851d0a32021c53e823901860a84129833b0086254c19c81170865021e5418039051e26a201cc331010e2a1422f803914fa030c1c483c914fe26a456c8a82807300e4227408786662a0c2bb80870236289a227cae7135108764e9821c818703044d4844f148a030c2b98a2e889f11240638a2e889315044d440a78056029a223c07f148910ce1c48a8484e710f4139442f9296123220fc4430942103220dc1fb0b250b0607581630581105e0a281a514dd024e34a870f0126190a160c5b70c510806259809105822d0a0f7c43f040101460f7817502c607742fa87d50862079416e8a3b15c601421f2c1ef07f2058c0ee85f507ca0b7457188aa8827036c466440b88de287a200c5dd0e5d0fd63cc878906221dfa1e4c30504fa1554290852f06710f1e1a584d2858f0b1c41c41cb88be03dc0e542198c1608621d7c14509e225820c3c11d09b9029622887288107044408680830149060e0c18185030e068a05dcb8701750d9e23f847b034a2d54463818284ff0d9c07b83af1226243a02fc5df00be09fa17fc3eb0ecd09c60e884350be102be05782708577110415d416b82d6051209bc2ff026d0ebe48989028753031c36d439b862e0c743be40b5861202d203bc07703450976004825c872b0d8425384430a6e2ba4031437d88fa24da1bdca13132a28aa1b9c443094205720eac1d509250dc6374883b013223ea1a4c18d16890d1e04c878284370fcc10d432586220c943af4323889e0c7e228878a86371904128864283b7076c31b4263827e098a172c43d0b3d098e1e48262858f0f1441e42a588de0922136c39d087a0ea447e85450836266a12bc8e304a223fa12ac47d0d05086e23781b883b704fc31c41b9827e10f40dc403d85d20d7c1fb82c5053e295c01e419595b20b1a0a9c54b0b02194a09dc0530cf904ce07b8043027612cc5b58132827704ec4da83230277196409d82e90b720c7c19587788277196402188c1094604ec12a85b28277010c07b8659016e054c460847f0332128c1b1814502760f3c05b836506e211842af8ac903b504ee136821711962844010821b032a04ea0edc0f704ae0c540ed8599164d095e1a3850d0f1d01661b1805904ad0a8e152802080231d84008815f034503de1e780f6837312dc0dc891684db039c04e810a84d71394117422984da09aa10ec3270451082e267862682670bcc00881330249076e4e387de8333027c2fc40f78cb2076c07b80430b2212ac1b181f115d210940cc8379121906662c88ae505ca28ea07bc04303b6082c1b1805d08ce2cb42c8831b0152045c0cc80f705461b62105c1db0086273417485b90656082c59a8a930fbd082e1f589211049066608e81990439076e01a813d03b62d344fc41db8692010c0d6819b8416066c0ed4349806a04f41a4837306f60fac567844712910dee1f88871159d0dce209841f16710d2601a813d07d6228c23085610a7e0ebc567856709760e6c1e381ad008618841a4861110250d261fc832703e20d844e68a79141210a40a3813308020f9c5a58843109d0c9e00f861e84171644054820b0db1085e1b989c2835b051401a4043879e010c226808f88c2159c25d83eb0815010e0478b35035a1a4c10b832707d6105c09e804302921ef423889a3149105260f581631276016c3ea804f11961f9c48640438d262cd4021809902921ee2193c6930d4a0fac1fe81490d8a1afc22485be842f06b41fe87e108c2158404783eb13e21ad4021408f864e06b434987eb07d6023c3f98471136d023e355808f02461fd20d6c3270d2606b410b8349166a0dec2be813d069e17321bdc21708de2a621a7c1eb02c6180449d87d5009e016c46584db075623aa1a4c44d08c2158c21e8a9307d62cf43d98149166620c210bc1ad0d26085c59a8a930f820fac0a487d3165d0b260d3882c842f228c3fc846108de0fac2b08a0d0fdd06b6193834f0592085c226806f08c2158428481ad0692294c549889086931134230856109f22bec4408507115106b6193844d08c2157c2818ac90ac214240b386930cbe23241bd837d035a2b14276852306910df64e586d086f71b5428386ca842f0b2410b856114b9085e52e84f906f6085c1be85e315a221a21bec84d07d611bc5068844842f0c9c32f82170d910dee193885910821adc4d0809910a10b261938693114611842b085630a120dec1be8395059210f41f584b6872b06b44e5880486fb203428387fa86f7228c230856113e21fa21a7c32706e211842b084f90a120d3c59a837b00de0df41ca8a5315261f221cac9cb0d510df63e685070f850dee3e086a50f6e24543da434f864e0dc423085690a2a1584349837b06fa0fac1a7437d8a120df40d68a6910090df640687cb08de20221bdc7eb0ff22d4c3f4437382ca136a1b8c447089a0dc44514327879e0c9a1a4c6c90dc611341f585be864f0c9c1a481ef06f61294217839506e61134292437387d60e541bd8693087a11842b0837d06e6145a1cac69306f6023c1af83fb053a0fac02188530dea112c287431b87f60d7c0a9829d0856109c18d437b9526)))) (q (q (q (ReplayFast.packedGroup 6 0x12a404d822f01360254048807b01f2024c0558205095211a421880d30466132444e85f303cd02ae2bb84a9077a034a04dc14b012a024403d80f90e1e06a4049848b03d21cec0fe80d303ae02ac24a877c80f701ec04a869480f70254048839700f61df418e8642812b05fc08c8397095202445758689012a032406c80d303ae13241af811f01360c04273411982fe024404c8097072e12a4234842d0aee03242d080d303ae122c12a837d0232062c1358b8d113e067a0bfc17f0e22025c04c817f0d2e0244131417f82fe0b46188871482ff024404c809702fe098e03d80c882ff0c4434d414b8e0a0b6439380990d7a052c18886c0829705fc16c87050e4e026425486bd05a611a4168844502961aec53082830d72098c35242d981220e5c03d82d910c21df418e866285b30e5c048807b0e0a025c33283110ccd0b4e382809114f6219404c80970d8a01ec334417f8aee1fe4411857701221fe403d866b10d101ee0f884a908d210c42bb817f0466034c03d818b0992046400489fb033e22f429c860685a31fdc04c86c280f712a403d822e858f230c11842c196861cfa15cc3cf07c50ac6158860c856b0f3c3d342b38d3a1a340ec869e847f08fc39642af88ee0eb42808b3684c70fcc13142a188ba298a136c1f3007d09961b4849684c3024c04a80970d1109162d580c98c86032432783150c890326150864b0636190c32083f10c72110c12282650c9a0e74172826d08de11c4239841d0c561944323863d0aa20d740f684a1007e0322122c64b054219041f8843d07861794328846f0a2e160432182610a9a15bc15982af04890ace23786390c96117432686450c760e7421183c513260c2c31842a18c960a84099864e855f0f0c5834265848a1914532826500490a861228a61004a1914132c3130c85094e2388248848f0c4c01242458c92190c1888644847f1c84091868a84771d5c091869e809707cc025422d845a225a11cc4ab05cd08d642d823284530e8411441db873e10220ebc4a7037711b40c78393071e0a4c5768a270012153a012c5af004a203c3b44025804a076c31f402583ae175c469872306ca06ec01281f10b2a1d22012c95f11a60b541b08025156d06ee39181bb0e72175c06d84c90aba289c28581c50b12207c3a441bb83ae175c0f6880f0b5e0d8455b895f11a60b540dd417f838a05fa0edc75f062e1d720ebc7230e1606a4348858d0eba15c41f587648377009407580e316c5014602883e483030fac46e417f895208ba0b4c17f07e604fc0b4417f827e0fcc279414f8c66010c1f4414b84a20e741e289830a7e054a0a1c35f02fd049e253845b098a075c1c941038d6a06ea080c09903dd03fe24f808b087103ee103858a81c31c14377813f0e5d037e20a87a48193076c32540c38c0a288c09182da81132d2404440b1887e11043f74025821a261c01240a7814e0fac4f140a787d60af44d382e9014e229446084a30bba1d8a053c3eb010f0af40d089a6810b20dc163407b829e034a025c0570301011e1ae82c08073069401c81c9135d00e601c83df034a0a4c0e48aa0807300e40d281c9154500e601c8933163a07242d281a5079e1d544b683cf0e5e0fbc23b84010a020ff44e24039834a051427881c914d500a620e85508003000454140258586183c0314001810e29f40128a81000228bc014804714a200e40128a81010e29f401489a9000228bc1808239018609ec144826514fd00e64d484c90071011e03e80fb067a0cdc2f484568073000406984fb141500a64d48a85000228bc0618a83141629dc027814d0c12045c08d8a87147e034c56f8a6714fa0e9c1808678804b282c4d480290072009453e82b9050a091a012c04701f200e412282d900f629440008a2f00fa282c0618025097e1344070833b010a0ab2023ca0b135200a40234039941626a40148039008f02140304039808e2a1453f89a9000228bc03d8a5100fa030c07c803914fa012c54140479416011c042c2b51505011e5058047005226a2023c0a714fa282c03080f9000228bc03d8a5100fa030c01284c31506021408d8046814f01ec50580010a92050c342812680f72a0c058834d12c6282c05382b500f60394064407b80f62952064c11f135102c64b18a0b014e2a1415a82d1000228bc061848915c20ab453e8a7f046a0c0413e8264814f0ad402a834b022e0f1c25c800d0202018c1fc838d121a2cea042ca5505a2000451784d501be29dc463818b13c101ee0c68a76809708fc017828f0565011e4d4800101a62914517807d0186011c53e8025097e131c03d88b514fd00e62aa84c10049000601c800114fe258c04240398096029c4d440018096282c0008039148900060648001016229f413e83090ebe0ba454140c980962544505404b950626a450580ff14a2040c01880f90002052c16982890096032452282eb00fe0e1c4b182b505862a041c68a85067a0c1c1b7414b816229f450580ff14a2040c000836112c629fc13e814b056a0ba41618a81071a2a141a983050b89052e0588a7d046e282c07f8a51020600c4000896300c629dc0a581710a720e345338a73150a009c09685550a3a12bc2a0844681632a0c043cadf135100065418001010e0ad45054087950621cc000408182461d3a000c449000100e604086b28003291454180390002) (ReplayFast.packedGroup 6 0x10942158a31021a0e0457183b1078204e402089670252055c0b5897f03a6056c4ab84ef022e132428f898f04d225520b5c22712f9055e2218744821b087c2128479091e28841fe849f12fe055c08b811b040502f632c8b6b0906109c24284790902068411a8393035a00d41168375064e05ac05e408d831a02345aa807700f102362138481031a120c215848508f2110c12a8b1703422b6c0cf856505120e4c56a822907020d940ed811b017a0344265816b0122043404688ef1272037622184b10e8a09ac06e879484c7120c2428479085208bc08e811504c625ea135c4430d41098e1a88238840725544ab896504062d4212ac443110501d603a814c849b109c212842b08520aa432d4239888609fa0fec483090a11e42218481014607f2106c443075d07fe278894283fb053c04d415f82be06342bd41e986c208e20dcc4410815029e0d78a4e810b07b402781b901c62432009c659010e021400981f3133a07a4251836104da0ff422f80a707ae16d20f4c3fd08be135c053c36103d1004e1a0848f002607f419580a6802711c40ff8013089611343f885c30f7507fe0538405010a0c5430a8a5f0579029e0ff844b014e1f6c59e845f07fa0ac2053c34102660f3c21d8461014e15820ffc7d7103a170c47340a78a7e123c33b851708e2106447681fd049a2352042c45f07fa083458e804312120d0422f843b08c2158c053882f159a021440b40a780860d0448481a90afa07fc09e8471011a029c37a420d8086278a042c933010a029c0998461105e158c59941e9880a2b6a0cdc36104d9021e07b8087134d037e3118034810f021c0cd8087035a037c252820d16c213a206fc4a503e2098c2c888d11399021e06f80f7010d037e046813d03d209ac1fe80f7091e09ec0fe847108be10ec4848b1d01be26442be825484d703dc15e4263831a171a130ca3106f228ea12ac3ed10b908f61888710847307b44d6421783da085a119c2e3093a0e0a10dc03107b1081e247820684130de405b420783fa09ec2d48796840b00c4270402988ea00a20ffc8ed0dc202642d341fd83fa07fc1f5886b079e103a0ffc8ed062a24020ebc20916ba014610481d707fa01420fec7970f2a1c4c01281fd043e12842f282a107861dec3c8872b0f260fac0d488e50b921be409e820503fe10140d1420585ca15c43b783730d3107fe23986010e7907f601887508167197450c409784fa009202cc04d006203240a881fd16da08f4586802b09620164059809703fe12cc13040b3945a28dc1d387a3006a0cd419782e90ef9016605980c9012e01640ffc0350f0501661fd805904c107f60a88a18832306440298adc83d30d0432c41e3868e1c6a0edc2d50de503ee0f8820701c603ec085810d03c614f45ac414b81ea03cc004814a83af08240f884a502c613d40f2811712190716164857083870e7c28d414982920d3a0ddc43d0bdd06e60b181e5042224320c5c1db0be1015e02b805d008e038c07381630c022a2406c834882ff117c01c416d85821c520b0c05300aa01ac0368a8c8297136c0b681e482332d6c0c240d9803e036206fc4770dea140415c89d7106d03661fc83a302c202f2069c055054502f64cb83e6815b1d6435081230f39026e4a2848c812b21bc4f58910812709442fb4089827218940be407b8106028a018c07b038a0324049839b00f60714064803104c2028c4f6809306420c5c01280ad0e4e1c3c532859d08b206a43c084f716322b2428181c30b3607d4044878514ca1e044c98365059e07fc3b540898e4e0324056834113661dec17c852b08b20d9405e830f12820ed4211403180f607140648093088607c41908317004a0e6c2e083610152247453283650f020224018810d022e08e43bf888706ae1e12018c0310729022603d81c503e20d84044812102a20ea2041c1510105024e03d81c501921de404d80930ef2298404a409381261e2204dc3290f0d024e03d876d0ef2071406484a901421e2c22e846507aa024a04ac07b038a0324049c32d004901ee03d85770e3a01ec04d86390e221c5c0498095110d02ae38a83110e1d025603d836506d6025438a409b80f61c4403d83170e1d01ee2bb807b0e6a01ec397844107d612a457583c3054901ee04d838700f615dc1fa83eb135611bc3c783110f09026e049807b09522bac1e184690aee026c3cf80ab0f31026e1cb81a9013611bc055869d0efe15c44578283106502ae23783eb1355026e3c787850f4a0bd41ce85fb11ca1ddc1418702812712a4049807b14f62bac2bb809b02ce0514069887b1246037c0d483f30155034e1e1821b0f41026e04d8093088229ec2bb879b0f521e2c39887a101a60fac27f40d3895211a453d85770dfe10b42188743113e2dcc0ba40ab92ba28ca04dca7b095211a404d83ed07de0fac06988df14f612a423482830fc602ac18b865681a7236414187dc813729ec2bb809b0f5102ae1af81d6813711bc049807b14f6026c4d588648137024c03d84a915d60f0c2348a7b01560e5c34f809b03721dcc14186fe8157024c03d8a7b135621da04dc441139d024e0498a7b1041024e53d882905a212a40498095037615dc53d85ed095211a4216843104aa0df40c58b250702067a04ac4a914f62bac1c980b70916274414983da81270c5c31c407b812a1de404a85770f0a)) (q (ReplayFast.packedGroup 6 0x142f284a70b520a8400382870412257c13c801d001a02fc03840078b5200b4002834102360ba4003403b85b61c843aa87090cde1d5a003c6190bca0f0c02689ed04a500162f2800505262bb400384a7007622b44fb840500f100ee16b81bc800b15dc01881c7094e23040c7848b06c202dc1a0803b005a22dc2bb8209019e0dec00280f5029500ee0168031007606943028a6c80770514016c4a700e600c42bb803b005a013c057809a805b01cc31183270682116c0168af501b900b60398577017a0de431180bf005a00c418640bd80760b5c01680730aee00c422d84a70c3622641c98a9f090e122c08c89d5024a2e34186403b807601cc2f28327017900ee016811b00e600ec0a3834108b6037a08dc6d7052e0092016c0730682116c01680df028d0416012818f094e230436b8b110cf62c5405f85db01a20ea42d8407380e6063401881a280e701cc082817b13fe0de400240738aee00c40398487091605f409d80af0412046c1bb80b68237064c03c40af86c20d7c08f845b12a20e2c30d8a91061901ce253800b02760d044ff837906ee01e403980af004a29844a883790aee00c408f80610012043e05f830c80e707ac03940af894e02bc59f8398815f116c13d89ff06ee02bc32e85ac820b121c4a640f5823a0d0407a820f020904360188297059a02fc330830c81ff0d04026400b8016066a078c00b04d9039600580fe81bf002c09b40af801602ba06ec00b043900fe005803e81b3002c48e40cd80161032060c00b044902ee0058578816b002c0ae40a380160a7204dc00b02ed023e005848c811b0d6c0264083801629e203dc031038d013602680310ea21c4c395804d0f22081c3cb806f87d606e202cc3cd0049014e0fc88b2809b1e543c883cf0f2a1e44435808e808b093c01240418016050a00fc501155d006e1d1801b02ca06bc053851b1391005e00b80130ba2007c009806f0086005c1b8401f80861c5a00bc44d083500564cf81b6801f0f2c00784ed037d003e51a850b0b122bc2005c01700a61204242804d028a00b40a38b6d019e002c08c8045002a007c020828b0baa0a4c23c84830726003c221898b0bb2241a020c09b00a6013400f8425002a11e42418393032e003c2138443078602d414483c100821e9a00ac053002e01345b680cf0029013603d801f001e014c221804d00b20a2c1428b4f1309016603d8091001e005c22180590c6619fc029844302a204840e7405980f6143c007810f0122007c00b80530016120c242847908861204066889509e218bc0c2817d07320ba41c9819300b2047a026c08d00f6007c007801700a601341478083019a02ea041c50f0122225404189810612253a026c08d0786007c14a8053090611e4026408d80f6007c0078053050a0234005808312b10236005896e8107110c18083a711f101ee00f805300f60a4c05a407b80a6120c242808300f612040058485011a0614007844303fd0236041815100a5020e007801700a6120c2428479088612040678943085e1e8c1d38947009b17ac12a401f80a6002c2428481009a205400f404d8092014a00fc0530cba24f4007844309e1003e00980c106ca003c04685e1003e020c078401f8182003c048801580a6005c066800b090a11e42218655002a0b1a007c01700a6120c2428479088612040078025003e033c1e983df085d007e0268052801f003c00f8016801f005c06c80a30182014c005848508f2110c06680dd001e230c118865481bb005c06c80a301820d9400980530906121423c8481085e1784149839910950366060801700a6002c2428479088608641188083019a033c32a408380a6120c24280828183030412a40a380a6033c05140c1890611e41c940bd85c205e205ac00b12e102361e7808c8137002c4b9408d888618b203ac3c50569016616a81db07760bb2020c3c50081014e005892c803f072c340401792d6002e00f800b08860f7c0058017077224e200bc00b084e109400b8053140e2c8449c4017802e002c212844307ba26340a682d705de2d545b0826115c5014e005852c803f002c22186128017002c00bc00700a6005c027856b12e9002e0058189003e2dac10d800a803f2dac0058483090a016400f8293162e101c2428479045e08cc2138425085610a4131897b0262196c11c401f803e01642428b6b08f2274202cc00b076206345b5801f090611e41138255162e06841c9819f05ce2b54149828703b6046c06880d9024a24a4495893512622494493812b016901064d3888c803f120c242801f0106110c0e6892e803f028c241848508f2110c240801f039a026a00fc443029d002e02c801f001625f40c6807900822c6a005c00b00e9016600f844300162d540e680130906121423c822f023a04540fe826306fe032c17480de803f002c00f8b55170201d402c892e80eb110c0e64041801609bc16b829a803f002c0c680790886193c2418479115a17f2005c18d033e01d42138481031a2dac05e808d084a10ac242844308522c741ff83fd078228c41c08267165604e402083e70016007c31a80c1038603941ba887e8183110c258878311de0ab4060876104d6026406e40e581ca067403040c1890608e44278b1680eb2dac05e808d018209ec241810d05c601d44c7824d162e100c11c410d841a059c4c48427031a) (ReplayFast.packedGroup 6 0x18b40b48043038a021a021c0bb008604ca00ac01508e203fc0b280fd0246036c39f82710071010e00a80430071011e0238a0100ce1104016808708e6211c02f405188a62afa027c3f702ca0e7c1f3815903a901360828081009d010e00584a3008100b61f5862c801f003c0b64015802a0e1c441401581ea0ff40338015025203fc08d81ab08e601cc22a82f90a4e18b200ac015010e046c01683bf16ca011c032806700be014423880ff05da24fa016c047034a046c0e4896d12d211dc2808067009a017a00ac01508e20ff408d862d00ce11042ad80750aad006e181862c802b03fc1fc8087005a075c056400b812a0184005816307f2058431681eb00861804455813d0066006c3ea88cb004207440a180ef002a04a2021c06100b607d4005862d087a2cc403381490236010c55f80dd01be2064073406180b629d4313405b801607ac02d862702be068a02dc163141e06bc0d881dd05ba07ac0f2806301da018402d80d280c3018400685bc80c7058c50781b103ba0b740f581e507f2052c5878ae302ca22aa02ac08d02ca0b12021c07b008606e40574051926611dc280804d80c61672023c883001600e4023804d00a20d84247847b01f601a41c9404d809a002c01c800787fa001a026c0b70c5a013409f804707ee0fcc0288471023e05fa023c0d9008d01461b081ed01d600b404180a700a2286c0f383e102d605441dd8021013e032a028c1ed01d6029c1b08083086e06c40b5805500a101a64568176809b002c038402f84a205fa016c0eb005e053c016805500d201ac0368019009a036405c4051930e0082016c02d02ba0b8c026402d829e020c0f680a7130e270c465802103ce061c016402f83da0144075814f014e023c041808500aa261c0174085829e03ac0f6804d02d6126c57e408382ae056c0b540518016043c238800b07fa04a4316839d163a049a023c00b007100be10b8021093600b200ac471028d002e00583fd003a021458e83d913a601440e48a18801700bc041801501c6011c24c800a808f05d4017801501d6036c04180a90a66160c1fc8047053e05cc06e874d0b0e03da054cb19005e019c0d380150106246c1fc801900ae24ea00ac1ed002a01e60b181e4802b22f401783610d0a02440fa8095023618b40e881a700ce005406e811f03dd00be017814f01d607b40b1827101e2079402a815d136212b2017c0f30c5a0fac017846f087a07b41fc816303a205840f2843503ea07dc033826500f100be07a806701e6036c23780a902360d0c01740a982c60fe402e8363019a0bcc25680c102750136075814f009901e60728603037203a2003c079000e04a4316800900ce04741c840798c5a046c58e8129073a002403c80a901fe00d417b85fa815310f415280f28013002401880638262040a004c0a9012204844e68361006207c408581170106061417488b700c6002405f83a901a204aa0c2c121139a12ac1b088ad05d60b0c06c417f887a0aba0bec731078a1cba0bdc59d03f6267a012c281004905e618c802482ef0cec1c2404d86a601320b5c35500990596153804c82bb0aa402640ed81da01320adc2ab009903be077804c81d703ac026415785f601320a8c2fd0099053e1ae804c829b0d64026414387fa050a0a5c2cb1511051e21e82fe828707ac0e0413b96be082a051c3d10049014e02980a282731c9c188872c826f07ec39440138532004a093c127122d003e00786e4815b003c0564133801e0d12098c00f03c504ae007864e812b003c04a4129801e1e9a093c00f09e1047e0078256823b003c512411b801e2382087c00f0ce1043600786b0820b003c4834103801e1a8207bc00f10cd03d6007879c81e7003c3d540e9801e21d2073c00f11c50396007891e81bf003c43e40dd801e23fa05ec00f111102ee00787c6816f003c41f40af801e1b4a051c00f0d9d021e007874480f7003c3754079801e1dd2039c00f0f1901c6007870080cf003c38d405f801e1cca027c00f0dbd010e00786c6806b003c3c1402d81d2013200fc9d71682040a00bc9d716821ed2009c05f0049003e00780131495003e00b800f00261e640038a97006a04f4043801308761cbc3d2877113ae11bc00f4017801e004c3cc8013057a06840d6400f8026117c38b87990e5e00e40d480130eaa005c226816703e6002c25187a50fa207ec4cf800f036a1d0409e816307f22dac0be4013879e077c09980f70e960fac0ef8043009e004c1fc816102662a4c42f844d08c215a428a802d0442222a016c85f089a00b42df804c809f03dc0bf404b8b1e0132023c0e702c6062c5b5804a805f11042b7402d81d60d740b1804716b227d44d8401d810a24ea003c3fb06be028a002c45b094e00c42bb8005000e00741208243005a2b7c017836107161984072830c805f1794002802d040a2b7c003845b017600744fb80bf01a20a34330825903d100b6003801d000a08241a0895f01e600b40268471094e2304330806706f617941e189ed0fca1a1a003c007000a00b4253804f00e2257c10488c104b6019c017810480e3013c002807106f201cc12e80be80e700141028adf009e27940684071800a2b7c02785770062116c253861b024e0e4c108835f16222b0c087404f8aee17940028007051a0824148895f14c20432003c00504561792002c57700f6))) (q (q (ReplayFast.packedGroup 6 0x2402080b500e201dc0068a410ada016402189e50025003604c830105650026001800706be110406c8445010e01744578aa4800f000c06c88330882111455f805c8007001c0068441001201742298003013e011c55f81f5002a0322023c00900060044419400d8012000c00680111321003600689ed00ba0144003400d8012000c04f81f5002a0032004c05d000e2e04004846f008e07ec0444047816e29ba004c8af0882001c02e881103722c6405b89d6800f001c5c080e114dd001e02e80b1000611bc00880350491000e001805d0e5a1a6c3be8715013211bc4d583eb0011000e00e800300ba001c023868b037201e61f583f4808f01cc003c1230622011a001c00300ba11bc54d80790116001c0664079813e0174237807b132201e456b408b80ba027c001846f018e003405e83eb15ae009a02ec09f0071014e016832707f612cc02e8199024a085c0298118811327b4569802680f31fb440d4077815e0072036c36b008d018e1b6878a800312d40004059819e000202ac089000101260a780f0807707440ba81630c46045445f402d80aa0002015c47d0c2d009642b8704803704dc0234001804a00ac04a800113da006c174861907860a94061402b805a006c06189ed00760fd400583eb03721f6438a401b8056012400d80ad019226e2015c049005613240f58078809300ac264801b015a0314045857f00e20644584402b8156006e012802b018602541fa83eb0016003c0dc801a80570a4c0004025805a0124015802507b60252015c02b07b60232024c02d07b6025402c402d810a023c0358063010e0bbc000402b80ee0122012c0d1135e1974036802d00560092016caf9032900ae04b8a9c804b26bc0368ab1004a00040598aed005628e401684cc80db2b7c0004059800209dc178806d057e00b43c5805907b62862068c2f100010126024865d01a1030e056803880db26f404b89ba801b0034089806c805b091c0164003887e110400140ab81ae091200dc0ab0e21003e00d800e8013006c00440078036030a002c005000d00ee00d803a805300a400340df8542001a06ec01b047d0366583800681ab006c11d40d3883e001a068c01b06cd033600d841680ef006c03b40cb86e6001a064c01b0eb5031e00d81488023006c00840c580360eaa060c01b076d02fe00d85ba817b006c40540bb803621e205cc01b092102de00d82da815f14dc00340ad8aee001a00cc01b003102a600d889a814f2994003409f8bca001a04ac46d000d023e2358006811b2bac003408988c6001a043c4a7000d021622e80068107006c390408180361d5203fc01b0e9901f600d874a80f7006c403407580362282039c01b0d1d01c600d821480df006c458406d80362032035c3d5000d01a600d885480cf006c3a9406580361d5a031c469000d018600d86f080bf006c420405b80361cda02bc01b1109015600d81c680a7006c53a404d88a605ea00ec01d0d29011e00d874e807b1c140fd802780361c22006c01b15522a2a001c01d0d59000602380c9000e01342bb803900060f541e1800109922934013803d12be014c183830915762ad416f828b001a233c06a405380360c8c3a7878903f60cfa01ec0070036013400183d50aee00e400084c9149a009c1fa83eb007a2ad4184874f03721c4201ec04d00021324001828b01ad009e39787290e620c1c18485848007001c02a8a71009a25dc4bc85cb157a11b44f380268003001c00d804d13ce15dc0018abd007a04f41938155000200e413c8ab507661c643ab86750e6100f6003804d000611b455e857713ce25dc4bc8a71004f05f400d803907ea0e941e28a1f0ead000e00d8053000e006c026857713ce000c54a867302c626fc0134003800e05640b38055009a279c0018001007a11a423d847f011100f6003801b009a15dc4f384310a0a2c24013c75b1559000e003804d0aee00e402a8a71025a296c02b84df13820a44145803d15662ad401382370282138c0018511110d015e275812e80ab051450b8171154100f603f807d00790136003801b009a1174234847b08fe270432e80490306006c029c1a5154101364e0804d04ea2b9a026cab51382025c15b8ab2808f270406280c7007b29342a08a3c80731e143c7803906221e7a01cc0070f4a00f43bb878504a2011c53287a9009a11c40a689830a8e140420e84a70e3a06d401c80f108290136003803d0eee1e940238a650f52173c3c240478f0a091c3c7404394c2001a01ec0070f0a1e3c530824680731a8c3c283f104a2040201ac3ed07d6217200ec01d0efa006c091874c8063006c0f5816307f210140d9402d82f21df200ec007000a1e14387877f00361d340378726803700c4003401583da290c1fc801d02c624ec084805703c9003e3a6874f06221d4a005c1390e51002634e875502461e62003c067006a01cc003831101e9001e004800700150026079846f0016002401689ab00bd002e5008039002a019c023802d00160434007805300f5003e033802d002a002c0868035001e026422085750a5211dc280857115a2108400d80bc801f019c220802d002a002c08684770a0200d404c85750a520fe42b888a7001e1084125862d008a00f41748054801f14040058047001e0c440264015802a011c081401580ce00d4016809909b2269400a8a0d0a26) (ReplayFast.packedGroup 5 0x8400e800300020094188876c804b0f0c091868913ae104427e402382461a22010c011000600040108011000600043868833003d00864f6805507860fb400f870f003212dc29d80930e2d007e1098055003311c40244011800a27b40008b810022187437d401187861f940a2895a80070044001401380e602d403e401188de106401c870500521cba001c0030e09001e57f871900d60112001c0010786150c397400180ba11bc001813d0022000400b83eb0e5e01742378003027a0044000801707d619d4040400180260004008805d000604f4237802d013e006433a801b064e001a00dc44100c215644eb4019800605140088727002607b404f801900ba000c09e846f00a61cbc419802f0e49001e09e84530cea01fc0038066802f00742208477057614044eb8024800f07ac00380eb01b60da429a88cc80270044220805d000604f4237801308ee088c28089d70e3d004e00f800100220174001813d07d60fb447a801709ee004c22981a90cea2b2403a806f00ae2aac027401787d6005c00f801b002200d403482011091005e00f801100ba000c09e846f00420fbc00b84f7159222e42494021888211dc111850113ae005c011805e803f02fc02e401b80ba02fc001813d0022007c02e800109ee2b24249845301b9004e27b8ac900ba148c18f84928003004402e8003027a027c06c8085088a006c0008361029a004c010801f09ee2b2458f852300c5004e000801b01b210c401d80028003006c043801100ba000c09e809f0002004c0f5803e8027036422280210055000606c80870136021405a81f3064e044412f8001002500ae043801f09ee2b245238b1e804311bc010801f0a0206ec05d402181b2021405c80a9010e02d405d80a10181006e0a2800280230174006c03d004e27b42378ad707d617743fb400987d60922003c135000e00dc0198106800f0064010809d02dd000e02e846f000e002421e83eb00061c142298aca8007001c004800300ba10f405183c507d6003423781e1037216040528492801b020c0328453014e019c03684bc8013020402e800708de27b401189ed00ba11bc39787170efe1bf40268a1f013220cc008869c800f017400680090006001c02e807f08de028c1e283eb017e020c03281a901be029c2b8806700e609cc4d58531012200ac209804a8013000c02e81fb02fa021406c800a800f00f402e4003800e000c06c808500ba1c3c38280270e32179c2c0853f0e2e260c4ef804500861c32003c00301b2021402e8441000e006c004800d073a0fac237851702a5003604081fb0e5d002639881fb00c9001e003802d000603640428087013e)) (q (ReplayFast.packedGroup 4 0x34128870d0196008a006c0050e2a1c3c192806b0e32076401887068017001c0064009800e009c4f683ef001200e4205870480131c3c002823d0e29001e003800500f227b400380090016001400780050006187409f83f4801f288c001400b800604f4000805500161c9c0078031108e1cea007c0190039002e0008003027a002c018800100aa003c238847300921a32007c00107860922005c3c3000a002c57d855709f900260038005001d001e4f68003000e02dc01c808308a606a403f846f000604f404083eb0ae22afc0088072800f0004003803908de27b41e180090e5d00460fa8015017d001e2ee80388007000c0088039002619d400180110072004c0fd846f00020f0c38787171616001a009c02700fe004401c846f000606a400980210ae1004e008803908de000c00d800100aa0f0c012802900250046001800100aa0044013801700e6009400f80270446016c069807d078600a604088f30aa50096013847507da004c00d40178022005c010c3eb0101005e01380f9002e007e20c802901010046002800300020044010801f004a1a6a00fc0050e2a032c0c0801e804b0014010802507d61e62012c0050e2a03e400b841900521e62010c0110042032c01180110042032c00e8003000206a4091832500d603542e4869c8043) (ReplayFast.packedGroup 0 0x604f4000800700121bb400580390e2e001438a870f004e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16672 : (runProg 6 (evenMask 217) (s16672,get4 s16672 0) p16672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  intro h8 h16 h20 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h119 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u16 (R u8 (R u7 Z336 7) 8) 16)
  have u4 := (R u16 (R u8 (R u7 Z339 7) 8) 16)
  have u24 := (R u16 (R u8 (R u7 Z342 7) 8) 16)
  have u40 := (R u16 (R u8 (R u7 Z343 7) 8) 16)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s16672 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5333 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1577 u15 15) u23 23),(R (R Z6922 u6 6) u28 28),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,(R u119 (R u117 Z2864 117) 119),(R Z4532 u114 114)⟩,⟨⟨(R u65 Z415 65),(R Z5511 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u44 Z1832 44),(R Z7591 u28 28),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u126 Z3204 126),(R (R Z4870 u107 107) u114 114)⟩,⟨⟨Z686,(R (R Z5790 u107 107) u114 114),Z686,Z686⟩,(R u44 Z2151 44),Z3570,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z1126,Z6602,Z1126,Z1126⟩,Z2451,Z3882,(R (R (R Z5152 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5377 u90 90) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z7037,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u57 Z2947 57),(R Z4652 u114 114)⟩,⟨⟨(R Z487 u90 90),(R Z5602 u114 114),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R (R Z7692 u24 24) u28 28) u40 40),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u126 Z3291 126),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u16 (R u8 Z772 8) 16),(R Z5855 u114 114),(R u16 (R u8 Z772 8) 16),(R u16 (R u8 Z772 8) 16)⟩,(R u44 Z2251 44),Z3647,(R (R (R Z5089 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z1232 u72 72) u120 120),(R Z6756 u4 4),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,(R u121 (R u117 Z2550 117) 121),(R (R Z4052 u20 20) u84 84),(R (R (R Z5178 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5418 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1694 65),Z7143,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4757 u20 20) u84 84)⟩,⟨⟨Z546,(R Z5671 u106 106),Z546,Z546⟩,⟨Z1965,Z7776,Z1965,Z1965⟩,Z3413,(R Z4959 u91 91)⟩,⟨⟨(R Z887 u20 20),Z6103,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z2316 u46 46),Z3778,(R (R (R Z5109 u20 20) u84 84) u114 114)⟩,⟨⟨(R Z1364 u28 28),(R (R (R Z6843 u4 4) u28 28) u40 40),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2663,(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z5221 u91 91)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R (R Z5464 u91 91) u106 106) u107 107),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1764 u106 106) u114 114),Z7371,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,(R (R Z3093 u28 28) u64 64),(R Z4798 u90 90)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5741 u114 114),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,(R u119 (R u71 Z2022 71) 119),Z3491,(R Z5030 u114 114)⟩,⟨⟨(R u117 Z1056 117),Z6394,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u126 Z2390 126),Z3859,(R (R Z5130 u20 20) u84 84)⟩,⟨⟨(R Z1495 u125 125),(R Z6888 u6 6),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u117 Z2755 117),Z4228,(R Z5278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5342 u90 90) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1583,(R (R Z6927 u6 6) u40 40),Z1583,Z1583⟩,(R (R u119 Z2876 119) u120 120),(R Z4564 u106 106)⟩,⟨⟨(R u65 Z424 65),Z5540,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1851,Z7599,Z1851,Z1851⟩,(R u126 Z3208 126),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z700 u80 80),(R Z5801 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,(R u44 Z2198 44),Z3591,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z1161 71),Z6646,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u44 (R u16 Z2461 16) 44),Z3886,(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5385 u90 90) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1641,Z7062,Z1641,Z1641⟩,(R u121 Z2952 121),Z4732⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z5616 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u117 Z1911 117),(R (R Z7718 u24 24) u40 40),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z3303 126),Z4936⟩,⟨⟨Z811,(R Z5974 u4 4),Z811,Z811⟩,(R u44 Z2255 44),Z3713,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107)⟩,⟨⟨(R u57 Z1239 57),(R (R Z6808 u4 4) u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2581,(R Z4088 u107 107),(R (R Z5186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5425 u91 91) u114 114),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u65 Z1701 65),Z7232,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3020 57),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨Z574,(R Z5678 u107 107),Z574,Z574⟩,Z1973,Z3425,(R Z4965 u91 91)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6142,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,Z2334,Z3784,(R (R Z5115 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6860 u4 4),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2669,(R (R Z4162 u20 20) u84 84),Z5234⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5472 u91 91) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1790 u3 3) u39 39),Z7495,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,(R Z3120 u108 108),(R Z4808 u91 91)⟩,⟨⟨Z632,(R (R Z5759 u106 106) u107 107),Z632,Z632⟩,Z2067,Z3506,(R Z5046 u114 114)⟩,⟨⟨(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R Z6493 u24 24) u28 28),(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z1102 u6 6) u24 24) u30 30)⟩,Z2404,Z3864,(R (R Z5137 u20 20) u84 84)⟩,⟨⟨(R u126 Z1530 126),(R Z6892 u6 6),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2772,(R Z4284 u90 90),(R (R Z5313 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5354 u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1595,(R (R Z6986 u6 6) u24 24),Z1595,Z1595⟩,(R u57 Z2938 57),(R Z4592 u107 107)⟩,⟨⟨Z440,(R Z5550 u106 106),Z440,Z440⟩,⟨Z1860,(R Z7637 u24 24),Z1860,Z1860⟩,(R (R Z3232 u55 55) u64 64),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R Z704 u80 80),(R Z5816 u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u44 Z2243 44),Z3613,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107)⟩,⟨⟨(R u71 Z1169 71),(R (R Z6713 u4 4) u6 6),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2502 u80 80) u108 108),(R Z3988 u90 90),(R (R (R Z5166 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5396 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1656 u80 80),Z7101,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u121 Z2957 121),(R Z4745 u114 114)⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5632 u114 114),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R (R Z1950 u6 6) u40 40) u46 46),(R Z7741 u28 28),(R (R (R Z1950 u6 6) u40 40) u46 46),(R (R (R Z1950 u6 6) u40 40) u46 46)⟩,Z3321,(R Z4950 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5994 u4 4),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u44 Z2259 44),Z3733,(R (R (R Z5097 u20 20) u84 84) u91 91)⟩,⟨⟨(R u121 Z1280 121),(R (R Z6831 u4 4) u24 24),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2613,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R Z5202 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5433 u91 91) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1729,(R Z7322 u28 28),Z1729,Z1729⟩,(R u57 Z3030 57),(R (R Z4767 u20 20) u84 84)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5696 u114 114),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,(R u71 Z2007 71),Z3441,Z4978⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z6206,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R Z2344 u125 125),Z3826,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z1447,(R Z6867 u4 4),Z1447,Z1447⟩,(R u56 Z2678 56),(R (R Z4172 u20 20) u84 84),(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5480 u91 91) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1813 u107 107),(R (R Z7526 u28 28) u40 40),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4840 u107 107)⟩,⟨⟨Z646,(R (R Z5768 u106 106) u114 114),Z646,Z646⟩,(R (R Z2082 u72 72) u120 120),Z3522,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z1114,(R (R Z6514 u24 24) u40 40),Z1114,Z1114⟩,Z2429,Z3874,(R (R (R Z5142 u20 20) u84 84) u114 114)⟩,⟨⟨(R u126 Z1542 126),(R (R Z6896 u6 6) u40 40),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u62 Z2789 62),(R (R Z4332 u91 91) u106 106),(R (R (R Z5318 u90 90) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5368 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1603,(R (R Z6999 u6 6) u28 28),Z1603,Z1603⟩,(R u57 Z2942 57),Z4624⟩,⟨⟨Z459,Z5565,Z459,Z459⟩,⟨(R Z1868 u108 108),Z7667,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u119 Z3246 119),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),Z5837,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u44 Z2247 44),Z3633,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨⟨(R u119 (R u71 Z1175 71) 119),(R (R Z6738 u4 4) u28 28),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R (R Z2506 u80 80) u108 108),(R Z4016 u107 107),(R (R (R Z5172 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5406 u90 90) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z1666 1),(R Z7130 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u121 Z2964 121) u125 125),(R (R (R Z4752 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z541 u107 107),(R (R Z5663 u106 106) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1957,(R Z7756 u28 28),Z1957,Z1957⟩,Z3333,(R Z4954 u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z6022 u4 4),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u44 Z2267 44),Z3756,(R (R Z5103 u20 20) u84 84)⟩,⟨⟨(R Z1312 u28 28),(R (R Z6839 u4 4) u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u119 Z2645 119),(R (R Z4140 u20 20) u84 84),(R (R Z5212 u91 91) u106 106)⟩⟩,⟨⟨⟨Z291,(R Z5442 u91 91),Z291,Z291⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z7356 u28 28),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,(R u57 Z3034 57),(R (R Z4789 u90 90) u106 106)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5712 u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,(R u71 Z2016 71),Z3454,(R Z5019 u106 106)⟩,⟨⟨Z1023,(R Z6358 u24 24),Z1023,Z1023⟩,(R u126 Z2377 126),Z3830,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z1479,(R (R Z6876 u4 4) u40 40),Z1479,Z1479⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z4188 u20 20) u84 84),(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z5498 u91 91) u114 114),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1817 u107 107),(R Z7582 u24 24),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z3200 126),(R (R Z4862 u106 106) u114 114)⟩,⟨⟨Z652,(R (R Z5777 u106 106) u114 114),Z652,Z652⟩,(R u57 Z2095 57),Z3564,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨Z1121,(R (R Z6551 u28 28) u40 40),Z1121,Z1121⟩,Z2437,Z3878,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107)⟩,⟨⟨Z1557,(R Z6918 u6 6),Z1557,Z1557⟩,(R u126 (R u117 Z2807 117) 126),(R Z4384 u106 106),(R (R Z5326 u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5334 u90 90) u114 114),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z6923 u6 6),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,(R u119 (R u117 Z2865 117) 119),Z4548⟩,⟨⟨(R u65 Z418 65),(R Z5512 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1847,(R (R Z7592 u28 28) u40 40),Z1847,Z1847⟩,(R u126 Z3205 126),(R Z4874 u107 107)⟩,⟨⟨Z695,(R Z5794 u107 107),Z695,Z695⟩,(R Z2161 u46 46),Z3572,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z1127,(R Z6610 u40 40),Z1127,Z1127⟩,(R Z2452 u107 107),Z3883,(R (R (R Z5155 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5380 u90 90) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1633,Z7041,Z1633,Z1633⟩,(R u57 Z2948 57),Z4672⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z5610 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1899,(R (R Z7695 u24 24) u28 28),Z1899,Z1899⟩,(R u126 Z3293 126),(R (R Z4920 u20 20) u84 84)⟩,⟨⟨(R u16 Z774 16),(R Z5856 u114 114),(R u16 Z774 16),(R u16 Z774 16)⟩,(R u44 Z2252 44),Z3651,(R (R (R Z5090 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z6757 u4 4),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,(R u121 (R u117 Z2551 117) 121),Z4056,(R (R (R Z5181 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5420 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1695 65),Z7182,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4758 u20 20) u84 84) u106 106)⟩,⟨⟨(R u16 Z547 16),(R Z5672 u107 107),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1966,(R Z7782 u40 40),Z1966,Z1966⟩,Z3415,(R (R Z4960 u91 91) u114 114)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6114,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2318 u46 46),Z3780,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R Z1365 u28 28),(R Z6850 u4 4),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2666,(R (R (R Z4154 u20 20) u84 84) u107 107),Z5222⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z5467 u91 91) u106 106) u114 114),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1773,(R Z7383 u40 40),Z1773,Z1773⟩,Z3115,(R (R Z4803 u91 91) u106 106)⟩,⟨⟨Z628,Z5752,Z628,Z628⟩,(R u119 (R u71 Z2023 71) 119),Z3500,Z5035⟩,⟨⟨(R u117 Z1058 117),(R Z6410 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u126 Z2394 126),Z3860,(R (R Z5131 u20 20) u84 84)⟩,⟨⟨(R Z1496 u125 125),(R Z6889 u6 6),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u119 (R u117 Z2757 117) 119),Z4248,(R Z5280 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5346 u90 90) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1588,(R (R Z6961 u6 6) u28 28),Z1588,Z1588⟩,(R (R u56 (R (R Z2899 u40 40) u55 55) 56) u64 64),(R (R Z4568 u106 106) u114 114)⟩,⟨⟨(R u65 Z427 65),Z5541,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1854,Z7606,Z1854,Z1854⟩,(R u126 Z3209 126),(R (R (R Z4906 u20 20) u84 84) u91 91)⟩,⟨⟨(R Z701 u80 80),(R (R Z5802 u107 107) u114 114),(R Z701 u80 80),(R Z701 u80 80)⟩,Z2200,Z3596,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z1163 71),(R Z6678 u40 40),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2482,Z3976,(R (R (R Z5160 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5389 u90 90) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1643,(R Z7063 u40 40),Z1643,Z1643⟩,(R u121 Z2953 121),(R (R Z4733 u20 20) u84 84)⟩,⟨⟨Z493,(R Z5618 u107 107),Z493,Z493⟩,⟨(R u117 Z1914 117),(R Z7735 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3306 126),(R (R Z4937 u90 90) u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z5978 u4 4),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u44 Z2256 44),Z3716,(R (R (R Z5094 u20 20) u84 84) u91 91)⟩,⟨⟨(R u57 Z1242 57),(R Z6812 u4 4),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2582,Z4116,(R (R Z5192 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5426 u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1712,(R Z7251 u28 28),Z1712,Z1712⟩,(R u57 Z3021 57),(R (R (R Z4762 u20 20) u84 84) u114 114)⟩,⟨⟨Z575,(R Z5679 u107 107),Z575,Z575⟩,Z1974,Z3427,Z4966⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z6162,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,Z2336,Z3786,(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R (R Z1443 u90 90) u91 91),(R Z6861 u4 4),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,(R u56 Z2671 56),(R (R Z4164 u20 20) u84 84),(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5473 u91 91) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1792,(R (R Z7512 u24 24) u28 28),Z1792,Z1792⟩,(R Z3121 u108 108),(R Z4812 u91 91)⟩,⟨⟨Z635,(R (R Z5760 u106 106) u107 107),Z635,Z635⟩,(R (R Z2079 u72 72) u120 120),Z3517,Z5056⟩,⟨⟨Z1103,(R (R Z6494 u24 24) u28 28),Z1103,Z1103⟩,Z2407,Z3866,(R (R (R Z5138 u20 20) u84 84) u106 106)⟩,⟨⟨(R u126 Z1535 126),(R Z6893 u6 6),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u62 (R u56 Z2783 56) 62),(R Z4288 u90 90),(R (R Z5314 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5363 u90 90) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1600 u91 91),(R (R Z6993 u6 6) u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u57 Z2939 57),(R Z4596 u107 107)⟩,⟨⟨Z452,(R (R Z5553 u107 107) u114 114),Z452,Z452⟩,⟨Z1863,(R Z7646 u28 28),Z1863,Z1863⟩,(R (R Z3233 u55 55) u64 64),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5817 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u44 Z2244 44),Z3615,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨⟨(R u119 (R u71 Z1171 71) 119),(R (R Z6715 u4 4) u6 6),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R (R Z2503 u80 80) u108 108),(R Z3992 u91 91),(R (R Z5167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5397 u90 90) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1658 u80 80),Z7112,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u121 Z2961 121),Z4749⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5636,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1951,(R (R Z7743 u28 28) u40 40),Z1951,Z1951⟩,Z3323,(R Z4951 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5998 u4 4),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u44 Z2260 44),Z3737,(R (R (R Z5100 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R (R Z6832 u4 4) u24 24),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2623,(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5434 u91 91) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1735,Z7326,Z1735,Z1735⟩,(R u57 Z3031 57),(R Z4774 u106 106)⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5700,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,(R u71 Z2010 71),Z3443,Z4989⟩,⟨⟨(R Z966 u84 84),Z6222,(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2345 u125 125),Z3827,(R (R Z5120 u20 20) u84 84)⟩,⟨⟨Z1461,(R (R Z6869 u4 4) u40 40),Z1461,Z1461⟩,(R u56 Z2683 56),(R (R Z4182 u20 20) u84 84),(R Z5258 u106 106)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5487 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1814,(R Z7568 u28 28),Z1814,Z1814⟩,(R u62 (R u57 Z3131 57) 62),Z4842⟩,⟨⟨Z647,(R Z5772 u106 106),Z647,Z647⟩,Z2083,Z3530,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z1116,(R Z6526 u24 24),Z1116,Z1116⟩,Z2430,Z3875,(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R u126 Z1546 126),(R Z6898 u6 6),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u62 Z2790 62),(R (R Z4336 u91 91) u107 107),(R (R Z5319 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5372 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1604 u91 91),(R Z7001 u6 6),(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R u57 Z2943 57),(R Z4628 u114 114)⟩,⟨⟨Z462,(R Z5576 u114 114),Z462,Z462⟩,⟨(R Z1869 u108 108),(R Z7673 u40 40),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3247,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5841 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u44 Z2248 44),Z3642,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨Z1210,(R Z6739 u4 4),Z1210,Z1210⟩,Z2507,Z4020,(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5407 u90 90) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z1672 1),(R Z7131 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4753 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z5665 u106 106),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1961,(R (R Z7760 u28 28) u40 40),Z1961,Z1961⟩,Z3335,(R Z4955 u91 91)⟩,⟨⟨Z859,(R Z6030 u6 6),Z859,Z859⟩,Z2295,Z3763,(R (R (R Z5105 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R (R Z6840 u4 4) u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u119 Z2646 119),(R (R Z4142 u20 20) u84 84),(R (R Z5213 u91 91) u107 107)⟩⟩,⟨⟨⟨Z292,(R (R Z5445 u91 91) u107 107),Z292,Z292⟩,⟨(R Z1760 u106 106),(R (R Z7357 u28 28) u40 40),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u121 Z3045 121),(R (R Z4790 u90 90) u107 107)⟩,⟨⟨Z599,(R (R Z5719 u107 107) u114 114),Z599,Z599⟩,(R u71 Z2018 71),Z3458,(R Z5020 u106 106)⟩,⟨⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R Z6359 u24 24),(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,(R u126 Z2382 126),Z3833,(R (R Z5126 u20 20) u84 84)⟩,⟨⟨Z1485,(R Z6884 u6 6),Z1485,Z1485⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z4192 u90 90),(R (R Z5271 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5502 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1818,(R Z7588 u28 28),Z1818,Z1818⟩,(R u126 Z3201 126),(R Z4866 u106 106)⟩,⟨⟨(R u16 Z653 16),(R (R Z5778 u106 106) u114 114),(R u16 Z653 16),(R u16 Z653 16)⟩,(R u121 Z2126 121),Z3566,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨Z1123,(R Z6558 u28 28),Z1123,Z1123⟩,Z2441,Z3879,(R (R (R Z5149 u20 20) u84 84) u106 106)⟩,⟨⟨Z1560,(R Z6919 u6 6),Z1560,Z1560⟩,(R u126 Z2818 126),(R Z4516 u106 106),(R Z5327 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5339 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1581,(R Z6924 u6 6),Z1581,Z1581⟩,(R u119 (R u117 Z2866 117) 119),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R u65 Z421 65),(R Z5515 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1848,(R Z7594 u28 28),Z1848,Z1848⟩,(R u126 Z3206 126),Z4887⟩,⟨⟨Z696,(R (R Z5796 u107 107) u114 114),Z696,Z696⟩,(R u44 Z2194 44),Z3575,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91)⟩,⟨⟨Z1128,Z6622,Z1128,Z1128⟩,(R Z2453 u107 107),Z3884,(R (R (R Z5156 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5381 u90 90) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1634,Z7047,Z1634,Z1634⟩,(R u121 Z2949 121),(R Z4688 u114 114)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5611 u106 106) u114 114),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u117 Z1903 117),(R Z7706 u24 24),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 Z3294 126),(R Z4922 u91 91)⟩,⟨⟨(R u16 (R u8 Z775 8) 16),(R Z5962 u4 4),(R u16 (R u8 Z775 8) 16),(R u16 (R u8 Z775 8) 16)⟩,(R u44 Z2253 44),Z3663,(R (R (R Z5091 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z6758 u4 4),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,Z2573,(R Z4060 u90 90),(R (R (R Z5182 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5421 u91 91) u106 106),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u65 Z1698 65),(R Z7217 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3018,(R (R (R Z4759 u20 20) u84 84) u107 107)⟩,⟨⟨(R u44 (R u16 Z553 16) 44),(R Z5673 u107 107),(R u44 (R u16 Z553 16) 44),(R u44 (R u16 Z553 16) 44)⟩,Z1971,Z3417,(R Z4961 u91 91)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6130 u28 28),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R Z2320 u46 46),Z3782,(R (R Z5113 u20 20) u84 84)⟩,⟨⟨Z1439,(R Z6856 u4 4),Z1439,Z1439⟩,(R u56 Z2667 56),(R (R Z4158 u20 20) u84 84),Z5227⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z5468 u91 91) u106 106),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1787 u3 3) u39 39),Z7386,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R Z3118 u108 108),(R (R Z4804 u91 91) u107 107)⟩,⟨⟨Z629,(R (R Z5754 u106 106) u107 107),Z629,Z629⟩,Z2058,Z3503,Z5040⟩,⟨⟨(R u117 Z1067 117),Z6442,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2401,Z3861,(R (R (R Z5132 u20 20) u84 84) u114 114)⟩,⟨⟨(R Z1497 u125 125),(R (R Z6890 u6 6) u24 24),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u119 (R u117 Z2761 117) 119),(R (R Z4276 u90 90) u106 106),Z5296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5351 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1589,(R Z6965 u6 6),Z1589,Z1589⟩,(R (R u56 (R (R Z2900 u24 24) u55 55) 56) u64 64),(R Z4584 u106 106)⟩,⟨⟨(R u65 Z430 65),(R Z5543 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1856,Z7612,Z1856,Z1856⟩,(R u126 (R Z3210 u125 125) 126),(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R Z702 u80 80),(R (R Z5805 u107 107) u114 114),(R Z702 u80 80),(R Z702 u80 80)⟩,Z2207,Z3610,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩,⟨⟨(R u119 (R u71 Z1165 71) 119),(R Z6682 u40 40),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,Z2488,(R (R Z3978 u20 20) u84 84),(R (R (R Z5163 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5390 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1650,(R Z7085 u28 28),Z1650,Z1650⟩,(R u121 Z2955 121),(R Z4741 u106 106)⟩,⟨⟨Z503,(R (R Z5619 u107 107) u114 114),Z503,Z503⟩,⟨Z1919,(R (R Z7736 u28 28) u40 40),Z1919,Z1919⟩,(R Z3315 u120 120),(R (R Z4942 u90 90) u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R Z5986 u4 4) u24 24),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u44 Z2257 44),Z3725,(R (R (R Z5095 u20 20) u84 84) u91 91)⟩,⟨⟨(R u57 Z1248 57),(R Z6823 u4 4),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2585,Z4120,(R (R Z5198 u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z5430 u91 91),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1724,(R (R Z7252 u28 28) u40 40),Z1724,Z1724⟩,(R u57 Z3022 57),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨Z580,Z5691,Z580,Z580⟩,Z1975,Z3428,(R Z4973 u114 114)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z6178,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,Z2339,Z3789,(R (R (R Z5117 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z6864 u4 4) u40 40),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,(R u56 Z2672 56),(R (R (R Z4166 u20 20) u84 84) u114 114),Z5246⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1794,(R (R Z7517 u24 24) u40 40),Z1794,Z1794⟩,(R Z3123 u108 108),Z4813⟩,⟨⟨Z641,(R (R Z5762 u106 106) u114 114),Z641,Z641⟩,(R (R Z2080 u72 72) u120 120),Z3519,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨Z1105,(R (R Z6495 u24 24) u28 28),Z1105,Z1105⟩,Z2413,Z3868,(R (R (R Z5139 u20 20) u84 84) u107 107)⟩,⟨⟨(R u126 Z1536 126),(R Z6894 u6 6),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u62 (R u56 Z2786 56) 62),(R Z4296 u90 90),(R (R Z5316 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5366 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1601 u91 91),(R (R Z6995 u6 6) u28 28),(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R u57 Z2940 57),(R (R Z4600 u107 107) u114 114)⟩,⟨⟨Z453,(R Z5558 u107 107),Z453,Z453⟩,⟨(R Z1865 u108 108),(R (R Z7647 u28 28) u40 40),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z3234 u64 64),(R (R (R Z4911 u20 20) u84 84) u106 106)⟩,⟨⟨(R u71 Z745 71),Z5821,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u44 Z2245 44),Z3619,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z1172 71),(R (R Z6725 u4 4) u6 6),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2504 u80 80),(R Z4012 u106 106),(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5402 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1659,(R Z7122 u24 24),Z1659,Z1659⟩,(R u121 Z2962 121),Z4750⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5642 u114 114),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1954,(R (R Z7749 u28 28) u40 40),Z1954,Z1954⟩,Z3326,(R Z4952 u91 91)⟩,⟨⟨(R u65 Z845 65),(R Z6002 u4 4),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u44 Z2261 44),Z3739,(R (R (R Z5101 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z6833 u4 4) u24 24),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2629,(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z5208 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5437 u91 91) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1739,Z7337,Z1739,Z1739⟩,(R u57 Z3032 57),(R Z4775 u107 107)⟩,⟨⟨(R Z596 u108 108),(R Z5709 u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,(R u71 Z2012 71),Z3445,Z4990⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z6226,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R Z2346 u125 125),Z3828,(R (R (R Z5121 u20 20) u84 84) u114 114)⟩,⟨⟨(R Z1469 u30 30),(R Z6871 u4 4),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2700,(R (R Z4184 u20 20) u84 84),(R Z5262 u114 114)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5492 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1815 u107 107),Z7572,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u62 Z3181 62),(R (R Z4859 u106 106) u107 107)⟩,⟨⟨Z649,(R Z5773 u106 106),Z649,Z649⟩,(R u57 Z2086 57),Z3534,(R (R (R Z5063 u20 20) u84 84) u106 106)⟩,⟨⟨Z1118,(R Z6546 u28 28),Z1118,Z1118⟩,Z2431,Z3876,(R (R Z5146 u20 20) u84 84)⟩,⟨⟨Z1553,(R Z6899 u6 6),Z1553,Z1553⟩,(R u62 Z2792 62),(R Z4340 u91 91),(R (R Z5320 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1605 u91 91),(R Z7003 u6 6),(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R u57 Z2944 57),Z4644⟩,⟨⟨Z467,Z5580,Z467,Z467⟩,⟨(R Z1870 u108 108),(R (R Z7689 u24 24) u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u119 Z3257 119),(R (R (R Z4915 u20 20) u84 84) u114 114)⟩,⟨⟨(R u71 Z751 71),(R Z5842 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u44 Z2249 44),Z3644,(R (R (R Z5087 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),(R Z6742 u4 4),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R u57 Z2509 57),Z4024,(R (R Z5176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5410 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z1689 65),(R (R Z7132 u28 28) u40 40),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4754 u20 20) u84 84)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z5666 u106 106) u114 114),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1962,(R (R Z7761 u28 28) u40 40),Z1962,Z1962⟩,Z3341,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨Z864,(R Z6046 u6 6),Z864,Z864⟩,Z2310,Z3775,(R (R Z5107 u20 20) u84 84)⟩,⟨⟨Z1358,(R (R Z6841 u4 4) u28 28),Z1358,Z1358⟩,(R u119 Z2651 119),(R (R Z4146 u20 20) u84 84),(R Z5214 u91 91)⟩⟩,⟨⟨⟨Z293,(R (R Z5458 u91 91) u114 114),Z293,Z293⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z7359 u28 28),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R u121 Z3046 121),(R (R Z4793 u90 90) u114 114)⟩,⟨⟨Z609,(R Z5732 u114 114),Z609,Z609⟩,(R u119 (R u71 Z2019 71) 119),Z3472,(R (R Z5023 u107 107) u114 114)⟩,⟨⟨(R (R (R Z1049 u5 5) u23 23) u53 53),(R Z6363 u28 28),(R (R (R Z1049 u5 5) u23 23) u53 53),(R (R (R Z1049 u5 5) u23 23) u53 53)⟩,(R u126 Z2384 126),Z3854,(R (R (R Z5128 u20 20) u84 84) u106 106)⟩,⟨⟨Z1487,(R Z6885 u6 6),Z1487,Z1487⟩,(R (R Z2716 u84 84) u114 114),(R Z4216 u106 106),(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5508 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u44 Z1820 44),(R Z7589 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u126 Z3202 126),(R Z4867 u106 106)⟩,⟨⟨(R (R (R Z677 u6 6) u30 30) u46 46),(R Z5781 u106 106),(R (R (R Z677 u6 6) u30 30) u46 46),(R (R (R Z677 u6 6) u30 30) u46 46)⟩,(R u121 Z2128 121),Z3568,(R (R (R Z5067 u20 20) u84 84) u114 114)⟩,⟨⟨Z1124,(R Z6562 u28 28),Z1124,Z1124⟩,Z2443,Z3880,(R (R (R Z5150 u20 20) u84 84) u106 106)⟩,⟨⟨Z1566,(R Z6920 u6 6),Z1566,Z1566⟩,(R u119 (R u117 Z2862 117) 119),Z4524,(R (R Z5330 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5341 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1582,(R Z6926 u6 6),Z1582,Z1582⟩,(R u119 Z2868 119),(R Z4560 u106 106)⟩,⟨⟨(R u65 Z422 65),Z5516,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1850,(R Z7595 u28 28),Z1850,Z1850⟩,(R u126 Z3207 126),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R Z699 u80 80),(R Z5800 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,(R u44 Z2196 44),Z3589,(R (R (R Z5074 u20 20) u84 84) u90 90)⟩,⟨⟨(R u71 Z1158 71),Z6642,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2454,Z3885,(R (R (R Z5158 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5382 u90 90) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1637,Z7055,Z1637,Z1637⟩,(R u121 Z2951 121),Z4704⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5615 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u117 Z1905 117),(R Z7712 u24 24),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z3302 126),(R Z4931 u114 114)⟩,⟨⟨(R u16 (R Z781 u15 15) 16),(R Z5966 u4 4),(R u16 (R Z781 u15 15) 16),(R u16 (R Z781 u15 15) 16)⟩,(R u44 Z2254 44),Z3677,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106)⟩,⟨⟨Z1235,(R Z6773 u4 4),Z1235,Z1235⟩,Z2576,(R Z4084 u106 106),(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5422 u91 91) u107 107),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u65 Z1700 65),Z7221,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3019 57),(R (R Z4760 u20 20) u84 84)⟩,⟨⟨(R u44 (R u16 Z559 16) 44),(R (R Z5674 u107 107) u114 114),(R u44 (R u16 Z559 16) 44),(R u44 (R u16 Z559 16) 44)⟩,Z1972,Z3422,(R Z4964 u91 91)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6138,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,Z2323,Z3783,(R (R Z5114 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z6858 u4 4) u40 40),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,Z2668,(R (R Z4160 u20 20) u84 84),Z5233⟩⟩,⟨⟨⟨Z298,(R (R Z5471 u91 91) u106 106),Z298,Z298⟩,⟨(R Z1789 u3 3),(R Z7491 u28 28),(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z3119,(R Z4806 u91 91)⟩,⟨⟨Z631,(R (R (R Z5755 u106 106) u107 107) u114 114),Z631,Z631⟩,Z2061,Z3505,(R Z5042 u114 114)⟩,⟨⟨Z1076,Z6486,Z1076,Z1076⟩,Z2402,Z3862,(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R Z1498 u125 125),(R (R Z6891 u6 6) u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4280 u90 90) u107 107),(R Z5301 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5353 u90 90) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1594,(R Z6976 u6 6),Z1594,Z1594⟩,(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),(R Z4588 u106 106)⟩,⟨⟨(R u65 Z431 65),(R (R Z5545 u106 106) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1857,(R Z7618 u40 40),Z1857,Z1857⟩,Z3211,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z703,(R (R Z5806 u107 107) u114 114),Z703,Z703⟩,Z2215,Z3611,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106)⟩,⟨⟨(R u71 Z1167 71),Z6702,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2501 u108 108),(R (R Z3980 u20 20) u84 84),(R (R (R Z5164 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5391 u90 90) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1655 u80 80),(R Z7097 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u121 Z2956 121),(R Z4742 u107 107)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5624 u107 107),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1924,(R Z7738 u28 28),Z1924,Z1924⟩,Z3319,(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R u1 Z823 1),(R (R Z5990 u4 4) u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u44 Z2258 44),Z3729,(R (R (R (R Z5096 u20 20) u84 84) u91 91) u114 114)⟩,⟨⟨(R u121 Z1279 121),(R (R (R Z6829 u4 4) u24 24) u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2586,(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5432 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1726,Z7314,Z1726,Z1726⟩,(R u57 Z3029 57),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨Z586,(R Z5693 u114 114),Z586,Z586⟩,Z1976,Z3430,Z4977⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z6202,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,(R Z2342 u125 125),Z3823,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R Z1446 u84 84) u90 90),(R Z6866 u4 4),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u56 Z2677 56),(R (R (R Z4168 u20 20) u84 84) u114 114),(R Z5248 u106 106)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5479 u91 91) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1797,(R Z7520 u24 24),Z1797,Z1797⟩,(R u62 (R u57 Z3125 57) 62),(R Z4839 u106 106)⟩,⟨⟨Z644,(R Z5766 u106 106),Z644,Z644⟩,(R (R Z2081 u72 72) u120 120),Z3521,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩,⟨⟨Z1108,(R Z6502 u24 24),Z1108,Z1108⟩,(R (R Z2423 u15 15) u39 39),Z3873,(R (R Z5140 u20 20) u84 84)⟩,⟨⟨(R u126 Z1541 126),(R Z6895 u6 6),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 (R u56 Z2787 56) 62),(R Z4308 u90 90),(R (R (R Z5317 u90 90) u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5367 u90 90) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1602 u91 91),(R (R (R Z6996 u6 6) u28 28) u40 40),(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R u57 Z2941 57),(R Z4620 u107 107)⟩,⟨⟨Z456,Z5559,Z456,Z456⟩,⟨(R Z1866 u108 108),Z7661,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z3235 u55 55) u64 64),(R (R (R Z4912 u20 20) u84 84) u107 107)⟩,⟨⟨(R u71 Z746 71),(R Z5827 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u44 Z2246 44),Z3620,(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114)⟩,⟨⟨(R u119 (R u71 Z1174 71) 119),(R Z6731 u4 4),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R (R Z2505 u80 80) u108 108),(R Z4014 u107 107),(R (R Z5171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5403 u90 90) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z1663 1),(R Z7129 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2963 121),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R Z540 u91 91),Z5646,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1955,(R (R Z7754 u28 28) u40 40),Z1955,Z1955⟩,Z3327,(R Z4953 u91 91)⟩,⟨⟨(R u65 Z847 65),(R Z6006 u4 4),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u44 Z2264 44),Z3752,(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R (R Z6836 u4 4) u24 24),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R Z2634 u55 55),(R (R Z4136 u20 20) u84 84),(R Z5209 u91 91)⟩⟩,⟨⟨⟨Z290,(R Z5438 u91 91),Z290,Z290⟩,⟨Z1751,(R Z7347 u24 24),Z1751,Z1751⟩,(R u57 Z3033 57),Z4779⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5711 u106 106) u114 114),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,(R u119 (R u71 Z2013 71) 119),Z3446,(R (R Z5015 u106 106) u114 114)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z6286,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R Z2347 u125 125),Z3829,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R Z1470 u30 30),(R (R Z6875 u4 4) u40 40),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2713 u114 114) u120 120),(R (R Z4186 u20 20) u84 84),(R (R Z5268 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5494 u91 91) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1816 u107 107),(R (R Z7578 u24 24) u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4861 u106 106)⟩,⟨⟨Z651,(R (R Z5774 u106 106) u114 114),Z651,Z651⟩,(R u57 Z2089 57),Z3563,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩,⟨⟨Z1119,(R (R Z6549 u28 28) u40 40),Z1119,Z1119⟩,Z2435,Z3877,(R (R Z5147 u20 20) u84 84)⟩,⟨⟨Z1554,(R Z6901 u6 6),Z1554,Z1554⟩,(R u126 (R u117 Z2806 117) 126),(R Z4344 u91 91),(R (R (R Z5321 u90 90) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1606,(R (R Z7022 u6 6) u40 40),Z1606,Z1606⟩,(R u57 Z2946 57),Z4648⟩,⟨⟨Z477,Z5586,Z477,Z477⟩,⟨Z1871,(R (R Z7691 u24 24) u28 28),Z1871,Z1871⟩,(R Z3260 u125 125),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u16 Z770 16),Z5852,(R u16 Z770 16),(R u16 Z770 16)⟩,(R u44 Z2250 44),Z3645,(R (R (R Z5088 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z6754 u4 4) u28 28),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,(R u121 (R u117 Z2544 117) 121),Z4042,(R (R Z5177 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5417 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1692 65),Z7139,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4756 u20 20) u84 84)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5670 u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1963,Z7770,Z1963,Z1963⟩,Z3412,(R Z4958 u91 91)⟩,⟨⟨Z882,(R (R Z6083 u6 6) u40 40),Z882,Z882⟩,Z2313,Z3776,(R (R Z5108 u20 20) u84 84)⟩,⟨⟨(R Z1363 u28 28),(R (R Z6842 u4 4) u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u119 Z2656 119),(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z5216 u91 91) u114 114)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5463 u91 91),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1763 u106 106) u114 114),Z7364,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,Z3071,(R Z4797 u90 90)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5738 u114 114),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,(R u71 Z2021 71),Z3488,(R Z5027 u107 107)⟩,⟨⟨(R u117 Z1053 117),Z6374,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u126 Z2388 126),Z3858,(R (R (R Z5129 u20 20) u84 84) u107 107)⟩,⟨⟨Z1490,(R Z6887 u6 6),Z1490,Z1490⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z4220 u107 107),(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5510,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u44 Z1826 44),(R Z7590 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u126 Z3203 126),(R Z4869 u107 107)⟩,⟨⟨Z683,(R Z5788 u106 106),Z683,Z683⟩,(R (R Z2131 u106 106) u107 107),Z3569,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z1125,Z6594,Z1125,Z1125⟩,(R Z2449 u107 107),Z3881,(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114)⟩,⟨⟨(R (R Z1574 u15 15) u23 23),(R (R Z6921 u6 6) u24 24),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,(R u119 (R u117 Z2863 117) 119),Z4528,(R Z5332 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16672 ok16672)
