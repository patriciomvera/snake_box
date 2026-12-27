import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37760 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178833) (lf 909828290805055524) (lf 155653)) (node (lf 11544076420) (lf 1117019160754192486) (lf 11544076420) (lf 11544076420)) (node (lf 58829979623499) (lf 123152013983796) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 138001058676774) (lf 7315742821) (lf 7315742821))) (node (node (lf 900799099506311300) (lf 3391869) (lf 130854232637510) (lf 900799099506311300)) (node (lf 16040468655) (lf 1117012562409111576) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 9150503900445091135552) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 1130525565012131902) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 12483387450) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 14227767348) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 137999850315814) (lf 52232909905995) (lf 52232909905995)) (node (lf 3187075) (lf 7674728314962298044424) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 918836583665713163) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 8043600165833586163756) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1130507970007253012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244331) (lf 882806691967041556) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597573) (lf 3211615) (lf 999900283486847014) (lf 1597573)) (node (lf 58827026571307) (lf 12885426200) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043708269824413548682) (lf 9150449851752004452406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960527) (lf 16443179050) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217674757) (lf 1105944) (lf 1044949469739221062) (lf 42334217674757)) (node (lf 105564995944592) (lf 9150359765465805717532) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 8265123239698251857992) (lf 123709085556881) (lf 123709085556881)) (node (lf 974903) (lf 134705744511046) (lf 974903) (lf 974903))) (node (node (lf 12013707411) (lf 16644104312) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 123157785346106) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1103478674856214536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 828743704692031500) (lf 3211529) (lf 3211529))) (node (node (lf 156132597465100) (lf 981890277923356683) (lf 156132597465100) (lf 156132597465100)) (node (lf 97926090784102505085681668) (lf 8265060173910305767468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 1130507970141470742) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473717) (lf 828747003898052630) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 909831583300042794) (lf 1409392645)) (node (lf 59926672416781) (lf 105557411659800) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 9150566945342316298294) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976913) (lf 1130511270421233712) (lf 7449976913) (lf 7449976913))) (node (node (lf 7527046286980976582794) (lf 6711083019) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387172460461703188) (lf 7822320292945868685340) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728707) (lf 9150566957436944203852) (lf 1728707) (lf 1728707)) (node (lf 9445854497302812360888) (lf 1103512766159634536) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 83417800140907063963435012) (lf 1116987273641295883) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691372719) (lf 123158724870216) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 1130531058946473992) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178773) (lf 828752500785184780) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 1008918476045942860) (lf 4228112407) (lf 4228112407)) (node (lf 12027628456416746422278) (lf 1053936877919043628) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121032805) (lf 1130507970409906202) (lf 8121032805) (lf 8121032805)) (node (lf 3350935) (lf 1044917583901933590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3391859) (lf 8560199074089963962416) (lf 73735)) (node (lf 1062952877965025420) (lf 1053947873035026456) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854107422429315212) (lf 8043699252721969889338) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 134703731900490) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 981870490002604060) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 11543150636) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728663) (lf 1008926170010091610) (lf 1728663) (lf 1728663)) (node (lf 1941725) (lf 828753600028393480) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 136348770959412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197744825) (lf 14630551642) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305041) (lf 137998105100300) (lf 15101305041) (lf 15101305041)) (node (lf 3391773) (lf 7453340366678639755276) (lf 3391773) (lf 3391773))) (node (node (lf 3422904355) (lf 1008926169741606923) (lf 3422904355) (lf 3422904355)) (node (lf 12101532530700077023300) (lf 954873077803057204) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 61030076801067) (lf 138001058660388) (lf 61030076801067) (lf 61030076801067)) (node (lf 3293511) (lf 909828290133966874) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3375445) (lf 909817289648947236) (lf 548871)) (node (lf 10847144912192639614982) (lf 837755296490422296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 136347495727156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893005) (lf 134701315047462) (lf 893005) (lf 893005))) (node (node (lf 1138699) (lf 3506557) (lf 1044949475108126800) (lf 1138699)) (node (lf 1071961176731410598) (lf 1117021358502264856) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1712209) (lf 981890278594658368) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 134703328313412) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 13690830859) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629418) (lf 15435874356) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275530) (lf 138002668888144) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3252619) (lf 7674755336560062316552) (lf 3252619) (lf 3252619))) (node (node (lf 837755303000948874) (lf 981886982408585274) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14161584323) (lf 7527109346167288709164) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 1130514567077117972) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391789) (lf 7453340371076686266388) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3408225) (lf 7453367402570055188518) (lf 1204363)) (node (lf 58827831861283) (lf 14630469656) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478159274122) (lf 8265060179407863906358) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 909359) (lf 16844898346) (lf 909359) (lf 909359))) (node (node (lf 81000834017446539126980612) (lf 100064886702104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 981870486713958428) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322190992) (lf 9150593976835685220424) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130743) (lf 1103496271471706186) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 94567328546860) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 136351925076026) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 1130507969201946632) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 7453151215494289850380) (lf 3326217) (lf 3326217))) (node (node (lf 14832345243) (lf 1053947873035026443) (lf 14832345243) (lf 14832345243)) (node (lf 112713432342661) (lf 8043735273822407524396) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726941351) (lf 1103496267982045206) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424567) (lf 828753600967917590) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 111055641034794) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 136347495333912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 1053942375477182518) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449747505) (lf 1103492971191943216) (lf 7449747505) (lf 7449747505))) (node (node (lf 385041) (lf 85765396856843) (lf 385041) (lf 385041)) (node (lf 34638307581975) (lf 8043735265026314502172) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1053954470105088076) (lf 1744981) (lf 1744981)) (node (lf 25502318700) (lf 7453115184498247565320) (lf 25502318700) (lf 25502318700))) (node (node (lf 117108525670533) (lf 102258474123275) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935583406) (lf 136352864600136) (lf 105565935583406) (lf 105565935583406)) (node (lf 123160269373646) (lf 1130484879725854732) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227927) (lf 7453232280287582666764) (lf 3227927) (lf 3227927))) (node (node (lf 15101075613) (lf 1053954472319729740) (lf 15101075613) (lf 15101075613)) (node (lf 12027736546106338197510) (lf 1116992771199516724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 1103492969715548186) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506497) (lf 8560226081394077073430) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3539315) (lf 104465953243198) (lf 1122439)) (node (lf 3288719403) (lf 1008916274136809496) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 9150539925943575281722) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 134705074077790) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 85771235917852) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 109962706092076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104726) (lf 8634112174264247173210) (lf 135254830104726) (lf 135254830104726)) (node (lf 7986864191) (lf 828759097586614280) (lf 7986864191) (lf 7986864191))) (node (node (lf 153933305790484) (lf 918834388870463542) (lf 153933305790484) (lf 153933305790484)) (node (lf 106115557171377) (lf 128657893703776) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 1130517865075179532) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 8560226075896518934540) (lf 3522845) (lf 3522845))) (node (node (lf 15235063971) (lf 1053962166686400523) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 1008918473160097844) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355938164705535475754) (lf 909817292534661156) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3457353) (lf 7674755346455666966554) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 909818389160345638) (lf 286739)) (node (lf 127005875298467) (lf 1008892084880637976) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 8043618185729653817398) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315497005) (lf 1130514568285077542) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 3408255) (lf 7674755366246876266558) (lf 614411)) (node (lf 11215908654132681342992) (lf 116558702215196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 8634085138372831739968) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 1130525565414785092) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 14630871130) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 119858981978166) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 1130484879457419272) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 8560226073697495678984) (lf 3318163) (lf 3318163))) (node (node (lf 981886983751221386) (lf 1053944574500093959) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1017928978064244931) (lf 9150422824656682041388) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029942616103) (lf 1130531059751780372) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522861) (lf 909808493555925012) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3514795) (lf 8191264187117543702566) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 16643981336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 8265096208204882935862) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994799) (lf 138002668585002) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112711552868493) (lf 112159514787864) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840787) (lf 819740900799725596) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 9150639012831959007304) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 1103512764146368586) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 837764092583575563) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 119859653066816) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 137997836664840) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 8781316788803793485836) (lf 3293453) (lf 3293453))) (node (node (lf 14832345237) (lf 109957874253835) (lf 14832345237) (lf 14832345237)) (node (lf 918844288368394372) (lf 9150539918246993887276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1108016365787996326) (lf 1130534358420930582) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440955) (lf 7453277321781414592534) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3539307) (lf 1071967769371164714) (lf 11074084997)) (node (lf 130304007577765) (lf 1116992771199516696) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 7822284280641524072506) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479568) (lf 1130525564072607792) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 253959) (lf 837755296490422283) (lf 253959) (lf 253959)) (node (lf 101717107957911) (lf 8265123215508996046876) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308434414017740820) (lf 8265123246295321624660) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056381) (lf 7674512142180183867400) (lf 2056381) (lf 2056381))) (node (node (lf 116558232961156) (lf 116553870114827) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028272) (lf 13691027532) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 1130493675819008012) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490073) (lf 1044912086343565324) (lf 3490073) (lf 3490073))) (node (node (lf 123158188490896) (lf 981901276328181844) (lf 123158188490896) (lf 123158188490896)) (node (lf 40136939708425) (lf 1053944574500094004) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 1130534358689366042) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457347) (lf 828753601236353050) (lf 3457347) (lf 3457347)))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 909834889216999492) (lf 40133852209157)) (node (lf 3154468903) (lf 1008918473160097816) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 9150566947541339553850) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 138004682702958) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 11543085063) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 11543543852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843401) (lf 9150639026026098540640) (lf 1843401) (lf 1843401)) (node (lf 210014640652350) (lf 101164197134344) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 50031738724379) (lf 981884783653765174) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695665) (lf 16643981412) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 1130485979774369812) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 7453223277486374420500) (lf 3162407) (lf 3162407))) (node (node (lf 55528894341157) (lf 123154631262304) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 981901273039798324) (lf 15638077641) (lf 15638077641)) (node (lf 131407411962059) (lf 1103509463061299236) (lf 131407411962059) (lf 131407411962059)) (node (lf 3260747) (lf 828753601907441700) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 882806693175001126) (lf 1106053)) (node (lf 1035927981061849222) (lf 11543085080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439491) (lf 9150422830154240180278) (lf 120410416439491) (lf 120410416439491)) (node (lf 130307833036972) (lf 1103509463195516966) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1155085) (lf 3539327) (lf 1044942872669372484) (lf 1155085)) (node (lf 105564995961004) (lf 128653330300956) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750363153) (lf 918844281857867848) (lf 53331750363153) (lf 53331750363153)) (node (lf 991351) (lf 138002265882694) (lf 991351) (lf 991351))) (node (node (lf 3422773267) (lf 1138788) (lf 3422773267) (lf 3422773267)) (node (lf 1126004373065261210) (lf 136351656640566) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675210) (lf 1130493675550572552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 1116994970222805003) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 9150449846254446313516) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 137998775959574) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309873) (lf 8191264177221939052564) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3424613) (lf 909823886718533674) (lf 872488965)) (node (lf 24741897609229) (lf 94564711235608) (lf 24741897609229) (lf 24741897609229)) (node (lf 12248998395249496195084) (lf 8265123229802647207990) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407344681134) (lf 138004682096682) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 112711552966797) (lf 119856096296984) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 9150422815860589019164) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 8634031101774372962380) (lf 1745107) (lf 1745107)) (node (lf 16712130793) (lf 1103512764549021776) (lf 16712130793) (lf 16712130793))) (node (node (lf 46731190542357) (lf 1008900880973791243) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341791) (lf 136352327729216) (lf 4228341791) (lf 4228341791)) (node (lf 6510338139) (lf 1103496267042521096) (lf 6510338139) (lf 6510338139)) (node (lf 3244303) (lf 693631311247785996) (lf 3244303) (lf 3244303))) (node (node (lf 8117414155484147122316) (lf 954875280517398604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 43435608825923) (lf 9150566939844758159404) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500755045) (lf 137999044395034) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211583) (lf 936849887629803542) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 7453367408067613327408) (lf 13221601413)) (node (lf 130303739076749) (lf 1116994970222805016) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 8043681238323460374586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 138001461477438) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590002182) (lf 918820095219302428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 9150593952646429409308) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803989) (lf 9150593983432754987092) (lf 14832803989) (lf 14832803989)) (node (lf 2105533) (lf 828747002958528520) (lf 2105533) (lf 2105533))) (node (node (lf 30238650343447) (lf 123154631229492) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691421873) (lf 14227898452) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843423) (lf 1103478675124649996) (lf 1843423) (lf 1843423)) (node (lf 3244315) (lf 882806691430170636) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 1053958868151468043) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 105559827677236) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030211084363) (lf 137999715483684) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162439) (lf 936833390257455130) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 111063023042630) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 1053958868151468056) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 900825485301841984) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 1103492972131467326) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 425995) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 12214255668) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711852233) (lf 9150639029324633423974) (lf 16711852233) (lf 16711852233)) (node (lf 17249018049) (lf 1044936277747367944) (lf 17249018049) (lf 17249018049))) (node (node (lf 85231410240267290920763402) (lf 1053942375476805643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 864785690750517292) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1103478675661520916) (lf 15504007331) (lf 15504007331)) (node (lf 3309863) (lf 909808493555695636) (lf 3309863) (lf 3309863))) (node (node (lf 11544076450) (lf 1117015862219309152) (lf 11544076450) (lf 11544076450)) (node (lf 1044949476249731208) (lf 1008926169741606964) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1126029664987136202) (lf 137999849701414) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3391821) (lf 1044925280483098660) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 936849888569327652) (lf 286725)) (node (lf 1368103) (lf 1117021358502264843) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1053965465221333044) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 1130507971215212582) (lf 7315742797) (lf 7315742797))) (node (node (lf 900799099506311300) (lf 3416479) (lf 936859785516154954) (lf 900799099506311300)) (node (lf 12819226791) (lf 123152013983768) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 8043735284817523802176) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 1103509464806129726) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 12885426187) (lf 14026940557) (lf 14026940557)) (node (lf 34638576115739) (lf 14630469684) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 16845283370) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 8560172030501967134728) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 918836587893719098) (lf 120407060603027) (lf 120407060603027)) (node (lf 5570617411) (lf 819749696892747820) (lf 5570617411) (lf 5570617411)) (node (lf 59930162274341) (lf 134700107087892) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260715) (lf 101165002440724) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138823) (lf 3277151) (lf 1044936279760633894) (lf 1138823)) (node (lf 32438613270563) (lf 13422362648) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634004080183119200394) (lf 8265042165009354391606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960495) (lf 16845832234) (lf 7449960495) (lf 7449960495))) (node (node (lf 42334217805837) (lf 1138712) (lf 1071984262045827142) (lf 42334217805837)) (node (lf 1466419) (lf 837755296490618908) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 981894676641169480) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986798647) (lf 134706147213382) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 16643981323) (lf 14161191059) (lf 14161191059)) (node (lf 12685107357) (lf 12483067962) (lf 12685107357) (lf 12685107357)) (node (lf 15101305051) (lf 1130500272620437512) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 7010429357724455305228) (lf 3227913) (lf 3227913))) (node (node (lf 10537361557) (lf 981890281211904064) (lf 10537361557) (lf 10537361557)) (node (lf 97926681079912863791333380) (lf 918828888695078956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 137998776188950) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506485) (lf 7453178242589612261398) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 1071961172301299754) (lf 2483134469)) (node (lf 59926403915789) (lf 109955995041816) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 1008906378800791606) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976881) (lf 134701986136112) (lf 7449976881) (lf 7449976881))) (node (node (lf 7527046286980775231620) (lf 10469212171) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11363716796102272647188) (lf 900805694092541980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728659) (lf 1008918473428697164) (lf 1728659) (lf 1728659)) (node (lf 2056427) (lf 1130534363923857512) (lf 2056427) (lf 2056427))) (node (node (lf 83418980732527781374738436) (lf 1116987274916986924) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911309487) (lf 13422592072) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321435) (lf 1103512759717183496) (lf 15101321435) (lf 15101321435)) (node (lf 3195157) (lf 7453223273088327909388) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 112156897542155) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 1116987273641754668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258185) (lf 1130511268944838682) (lf 7047258185) (lf 7047258185)) (node (lf 3375425) (lf 7674755344256643710998) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3424627) (lf 8781560002974881234992) (lf 188423)) (node (lf 1062952877763625100) (lf 1116998268757737496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898083468) (lf 918836585276473402) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 138002266783818) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 1008892084880637963) (lf 1433739) (lf 1433739)) (node (lf 105015642742935) (lf 100067101294636) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 9150593986731289870426) (lf 2023647) (lf 2023647)) (node (lf 1941693) (lf 7453232278088559411208) (lf 1941693) (lf 1941693))) (node (node (lf 12282159251) (lf 837769595577647158) (lf 12282159251) (lf 12282159251)) (node (lf 12953575601) (lf 128657491050586) (lf 12953575601) (lf 12953575601)) (node (lf 1843409) (lf 909804098395127820) (lf 1843409) (lf 1843409)) (node (lf 3440925) (lf 909804095509413900) (lf 3440925) (lf 3440925))) (node (node (lf 6644129827) (lf 1008926172627337306) (lf 6644129827) (lf 6644129827)) (node (lf 12101532530700077006856) (lf 1008916274136809524) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 61030076604459) (lf 1130507971080994852) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342663) (lf 936849887898239002) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 7674755351953225105444) (lf 155659)) (node (lf 10847144912193109417990) (lf 864776894657298456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385855918090) (lf 1117021358502264884) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 892973) (lf 137999849930790) (lf 892973) (lf 892973))) (node (node (lf 106507) (lf 3539325) (lf 1071984267011932264) (lf 106507)) (node (lf 1450033) (lf 94568469331996) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 8486484164185122619456) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056518695862450) (lf 138001863196740) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1450129) (lf 14228185172) (lf 1450129) (lf 1450129)) (node (lf 1414164371814629402) (lf 15704342580) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275482) (lf 138003608412254) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260675) (lf 8191264170624869285896) (lf 3260675) (lf 3260675))) (node (node (lf 981870491076804746) (lf 981886979388424203) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235326147) (lf 8043618180232095678508) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304034852) (lf 1130517865612050452) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440941) (lf 8560145015501272629268) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3440993) (lf 909818389160575014) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 15033171992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 918834386253217846) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 111058526748714) (lf 7449960551) (lf 7449960551))) (node (node (lf 95117487743109) (lf 102263909990424) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557187603) (lf 85768618278940) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322158224) (lf 1117002666804543560) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 1130517869235929162) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 819749693805658123) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1103489669972656136) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 7674512144379207122956) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 918844280247222283) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 8265096202707324796972) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787996386) (lf 1130517865746268182) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3522871) (lf 7453232285785140805654) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3391851) (lf 936859778536783914) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 981884780365135896) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886871693) (lf 1116992771199893558) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726385) (lf 1130514568956166192) (lf 7315726385) (lf 7315726385))) (node (node (lf 90119) (lf 85771235524636) (lf 90119) (lf 90119)) (node (lf 11437512784544503578662) (lf 954848889621086236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 46734814781461) (lf 1117004865827799116) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105595) (lf 828743704423596040) (lf 2105595) (lf 2105595))) (node (node (lf 85771907383428) (lf 105557411659787) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935550638) (lf 116561923440716) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843297) (lf 1130485979237498892) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 792710503452721164) (lf 3277079) (lf 3277079))) (node (node (lf 12886179984) (lf 1117004865827602443) (lf 12886179984) (lf 12886179984)) (node (lf 1646665) (lf 954865381221548084) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 1130514567479771162) (lf 136355080093896) (lf 136355080093896)) (node (lf 3522881) (lf 828752501724708890) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3252619) (lf 909831590682116158) (lf 1237127)) (node (lf 3288719399) (lf 109957874253848) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 981886980059775034) (lf 6376005711) (lf 6376005711)) (node (lf 13651122103079349665842) (lf 138003608961118) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695919) (lf 1053928081825431563) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 116559775957036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 9150639022727563657306) (lf 1843413) (lf 1843413)) (node (lf 7986733119) (lf 7453277314084833198088) (lf 7986733119) (lf 7986733119))) (node (node (lf 153933305774088) (lf 954863182198259723) (lf 153933305774088) (lf 153933305774088)) (node (lf 12953559225) (lf 136354475212896) (lf 12953559225) (lf 12953559225)) (node (lf 6913040483) (lf 1130525561656688652) (lf 6913040483) (lf 6913040483)) (node (lf 3195173) (lf 7453160227091591118868) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 1053962168901124186) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 112156897542196) (lf 15638012101) (lf 15638012101)) (node (lf 13355938164705535279146) (lf 1130514568150859812) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3162443) (lf 8191264180520473935898) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 828759099599880230) (lf 548883)) (node (lf 127005875364007) (lf 85768618082328) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 837769592960401462) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 1103496269055787046) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155211) (lf 3441023) (lf 8191264200311683235902) (lf 1155211)) (node (lf 106114751783085) (lf 119857237147676) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436448841) (lf 9150593972437638709312) (lf 5436448841) (lf 5436448841)) (node (lf 958517) (lf 1103509465208782916) (lf 958517) (lf 958517))) (node (node (lf 1543675923) (lf 15033171979) (lf 1543675923) (lf 1543675923)) (node (lf 855787295844221082) (lf 123157516910646) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 1130485978969063432) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 8781695088973470040072) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1053944574500093963) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1130534358286712852) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 936830091722801172) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3539297) (lf 8781559997477323096102) (lf 1597603)) (node (lf 1417261) (lf 864785690750451736) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 954863183272247350) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877774) (lf 138003608223786) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 95118293049477) (lf 116553869885451) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856883) (lf 9150404801462079504412) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 8043735291414593568844) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583272) (lf 1130534361910591562) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15944596496403) (lf 864785690750451723) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362592303) (lf 123158187999296) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 909801899371872264) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 675616912738271244) (lf 3326221) (lf 3326221))) (node (node (lf 12684861581) (lf 1053952271081603083) (lf 12684861581) (lf 12684861581)) (node (lf 954873085387358340) (lf 8265123224305089069100) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108016365720846502) (lf 1130493676758532122) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473723) (lf 855785094336987158) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 909828291610361904) (lf 13221568645)) (node (lf 103915728511117) (lf 864793387331960856) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 8043645209526441345082) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479536) (lf 1103509463866605616) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 385055) (lf 864776894657298443) (lf 385055) (lf 385055)) (node (lf 105015777091751) (lf 981870487385358364) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531287650685190164) (lf 981901273710936148) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105589) (lf 8559955857719852957704) (lf 2105589) (lf 2105589))) (node (node (lf 954848892909928580) (lf 116557561364532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 21475369022) (lf 136353133035596) (lf 21475369022) (lf 21475369022)) (node (lf 23623114832) (lf 1130494775330652172) (lf 23623114832) (lf 23623114832)) (node (lf 3522841) (lf 828759097855049740) (lf 3522841) (lf 3522841))) (node (node (lf 15033958544) (lf 1008922871206674443) (lf 15033958544) (lf 15033958544)) (node (lf 57729796874311) (lf 1116994970222805044) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093896) (lf 1103473179177041956) (lf 136355080093896) (lf 136355080093896)) (node (lf 3178821) (lf 7453232287984164061210) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 936856486981271620) (lf 40133852274697)) (node (lf 4228243499) (lf 112156897542168) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1053944574500438074) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 1130511271360757822) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 11543830572) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 126455380754476) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040033) (lf 1053968763756265572) (lf 2040033) (lf 2040033)) (node (lf 210014640521278) (lf 909828288926007304) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 32437673615379) (lf 1008906378532012043) (lf 32437673615379) (lf 32437673615379)) (node (lf 17248559289) (lf 128658296356966) (lf 17248559289) (lf 17248559289)) (node (lf 6913024067) (lf 1103473178103300116) (lf 6913024067) (lf 6913024067)) (node (lf 3211559) (lf 828753600833699860) (lf 3211559) (lf 3211559))) (node (node (lf 10773132750418740527108) (lf 1053965465221333003) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027399305) (lf 1008922871206674484) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234498250) (lf 1103512761596231716) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3293515) (lf 7453232293481722200100) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 101166210400294) (lf 1138821)) (node (lf 1035927981531652230) (lf 426008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314800843) (lf 7527136373262611120182) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 100064886702087) (lf 8560199085085080240196) (lf 24740957921293)) (node (lf 97318457409680) (lf 136349911810076) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553310987325458780586000) (lf 9150503904843137646664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 134704133701702) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 15435874315) (lf 5570256915) (lf 5570256915)) (node (lf 1126003273486450842) (lf 109963645616186) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029675162) (lf 1103473177297993736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 6124985642184786214924) (lf 3547567) (lf 3547567))) (node (node (lf 156132597514260) (lf 1116994971498381370) (lf 156132597514260) (lf 156132597514260)) (node (lf 55530505183301) (lf 900814490185564204) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427854647335) (lf 1130500273559961622) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375413) (lf 8781559987581718446100) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1044931877552914474) (lf 1409359877)) (node (lf 59926403964965) (lf 1053936877918584856) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124497688531386380) (lf 981884781036519478) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407076245678) (lf 138001058758704) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 123154362794008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 7822284264148849655836) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 17249018089) (lf 1130534362313244752) (lf 17249018089) (lf 17249018089))) (node (node (lf 46732801155093) (lf 94564711235595) (lf 46732801155093) (lf 46732801155093)) (node (lf 96111964126363120197550110) (lf 112163608428616) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338079) (lf 1130517864806744072) (lf 6510338079) (lf 6510338079)) (node (lf 3260687) (lf 828747003226963980) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 981896874993221643) (lf 2080595991) (lf 2080595991)) (node (lf 56629748359235) (lf 1008900881242652716) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273498697) (lf 1130500273828397082) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244351) (lf 7453340372176197894166) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 909823886718713904) (lf 11074183301)) (node (lf 846773498580074636) (lf 954868679756480536) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8117504253868195217548) (lf 900822186766958650) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 16443179078) (lf 958563) (lf 958563))) (node (node (lf 1187979) (lf 954848888546885643) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 1053928081826021404) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295802005) (lf 1053958868151599188) (lf 14295802005) (lf 14295802005)) (node (lf 2007277) (lf 7453178234893030866952) (lf 2007277) (lf 2007277))) (node (node (lf 84022336846697872777953286) (lf 6711312395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575613) (lf 128657088397396) (lf 12953575613) (lf 12953575613)) (node (lf 15101321425) (lf 1130500272888872972) (lf 15101321425) (lf 15101321425)) (node (lf 3277083) (lf 909828289194442764) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 1117009263874179079) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 1035933474257109044) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030211084331) (lf 1103478676735262756) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211591) (lf 7453277323980437848090) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 114361557975110) (lf 9740205143286557491204)) (node (lf 7449600047) (lf 1117009263874179096) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 9150485886046581620800) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 1130514569895690302) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 1138740) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 12482723892) (lf 16644513974) (lf 16644513974)) (node (lf 16711950537) (lf 137997837049864) (lf 16711950537) (lf 16711950537)) (node (lf 17248821441) (lf 1071957875511640072) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590831888008332066826) (lf 1053942377691824182) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 94564711301164) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 1130500273425743892) (lf 15772442819) (lf 15772442819)) (node (lf 3326247) (lf 828759098391920660) (lf 3326247) (lf 3326247))) (node (node (lf 94569074278532) (lf 128649974808587) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 119853479051316) (lf 1663051) (lf 1663051)) (node (lf 1126030764498763978) (lf 1103478676869480486) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3440973) (lf 828759099465662500) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 1044936279626416164) (lf 548869)) (node (lf 10846928735012479320070) (lf 1117021359777448042) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 1117015860944044084) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742765) (lf 1103489671985922086) (lf 7315742765) (lf 7315742765))) (node (node (lf 109960827576454) (lf 3441021) (lf 999910180299456586) (lf 109960827576454)) (node (lf 16040452263) (lf 1053965465221333016) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 954868680830386240) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 1130531062570352702) (lf 1859795) (lf 1859795))) (node (node (lf 1187977) (lf 13422878792) (lf 1187977) (lf 1187977)) (node (lf 34638576050203) (lf 15033172020) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 16845283398) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 936823494653034504) (lf 3219847) (lf 3219847))) (node (node (lf 120409073885339) (lf 954865381221548043) (lf 120409073885339) (lf 120409073885339)) (node (lf 97322144410151951708749891) (lf 8633895976193365557292) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 137998641971220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309867) (lf 909828289731313684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3318163) (lf 1071957877524906022) (lf 1204359)) (node (lf 58827831877675) (lf 13690830872) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 900819987743703094) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 909415) (lf 138001460477994) (lf 909415) (lf 909415))) (node (node (lf 80999653353768227677749252) (lf 94567328481304) (lf 8560226109981379395658) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 864776894657495068) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 9150566955237920948296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130791) (lf 138004682096710) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 16644137080) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 126456320278586) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 134702523547656) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 7231790286609372577804) (lf 3260681) (lf 3260681))) (node (node (lf 10537361549) (lf 1008911876090232843) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289283) (lf 8633995055385167888428) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 1103492969447112726) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 828752501456273430) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 909834881834975274) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 119852807651352) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724082829) (lf 8634085132875273601078) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944145) (lf 138000521019440) (lf 7449944145) (lf 7449944145))) (node (node (lf 139275) (lf 10470121500) (lf 139275) (lf 139275)) (node (lf 1387172460461588500) (lf 9150485866255372320796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698569923) (lf 8634085144969901506636) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 5460866824533992112136) (lf 2056411) (lf 2056411))) (node (node (lf 83418980840616371454885892) (lf 100059182432267) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 864796144299327662) (lf 126457259802696) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321423) (lf 1130534357481406472) (lf 15101321423) (lf 15101321423)) (node (lf 3162391) (lf 8560027917512914272268) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 112159514984524) (lf 6375858207) (lf 6375858207)) (node (lf 12027736542807803314182) (lf 9150638997438796218412) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738633) (lf 137999044624410) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 8191264178321450680342) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3473779) (lf 8560226095687728234544) (lf 319495)) (node (lf 8707709976289488437388) (lf 918844280247222296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 9150503897146556252218) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 134704134553680) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 1008892087766876188) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 102266124582956) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826967) (lf 1053962166686482522) (lf 1826967) (lf 1826967)) (node (lf 1810621) (lf 909801896485928968) (lf 1810621) (lf 1810621))) (node (node (lf 100065692762246) (lf 900819990360948790) (lf 100065692762246) (lf 100065692762246)) (node (lf 141300197744817) (lf 136354072559706) (lf 141300197744817) (lf 141300197744817)) (node (lf 2105569) (lf 1130514566540247052) (lf 2105569) (lf 2105569)) (node (lf 3473693) (lf 7674755338759085572108) (lf 3473693) (lf 3473693))) (node (node (lf 11208532131) (lf 119853479051275) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 109957874253876) (lf 14027399365) (lf 14027399365)) (node (lf 58830516477995) (lf 1103489671851704356) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408201) (lf 7453340374375221149722) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 8560226089090658467876) (lf 286731)) (node (lf 88859811120685952352403462) (lf 900805692213133336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 7379535399074901999670) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 909818392046288934) (lf 7315693645) (lf 7315693645))) (node (node (lf 221195) (lf 3359103) (lf 7453367415764194721854) (lf 221195)) (node (lf 4362477613) (lf 10469408796) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 8634058116775067467840) (lf 5436465229) (lf 5436465229)) (node (lf 991349) (lf 1103496271069052996) (lf 991349) (lf 991349))) (node (node (lf 1712273) (lf 14228217940) (lf 1712273) (lf 1712273)) (node (lf 1414164371814563866) (lf 16643981364) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224209946) (lf 138004682154094) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3285391) (lf 8560199052099731406856) (lf 3285391) (lf 3285391))) (node (node (lf 981886983818403978) (lf 981886982677020730) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 14161633475) (lf 837764095402262572) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1130525562193559572) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 7453367392674450538516) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3473761) (lf 1044926379994955814) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 819224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 9150503894947532996662) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927759) (lf 134703730999338) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293082253) (lf 105557411430411) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 1116978477548339228) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229187940496) (lf 8634112164368642523208) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577781943) (lf 1130525565817438282) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 819749699509993516) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 112163071557696) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 1130511267736879112) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 8191020978444014092300) (lf 3195149) (lf 3195149))) (node (node (lf 10537312397) (lf 954873077803057163) (lf 10537312397) (lf 10537312397)) (node (lf 954875284611965122) (lf 954857685714108460) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1071984270166999206) (lf 1130525562327777302) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359035) (lf 909809593067323414) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3457387) (lf 999910174259494954) (lf 9463472261)) (node (lf 103915728511141) (lf 100062269456408) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 8634112154473037873206) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315529777) (lf 1103496269726875696) (lf 7315529777) (lf 7315529777))) (node (node (lf 253963) (lf 819740897712504843) (lf 253963) (lf 253963)) (node (lf 11437512784544503578646) (lf 8634031075386093895708) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531287650685304900) (lf 9150621000632472748108) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056429) (lf 666607516339306504) (lf 2056429) (lf 2056429))) (node (node (lf 954848892909928580) (lf 109955995041803) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015844192430) (lf 119860458373196) (lf 105015844192430) (lf 105015844192430)) (node (lf 193520556818512) (lf 1130488178260787212) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293463) (lf 101164465340428) (lf 3293463) (lf 3293463))) (node (node (lf 15033663632) (lf 1117004867103031372) (lf 15033663632) (lf 15033663632)) (node (lf 44535120453701) (lf 981886979388424244) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644907238) (lf 1130517866014703642) (lf 16644907238) (lf 16644907238)) (node (lf 3547567) (lf 7453223280784909303834) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3375481) (lf 936853188446388286) (lf 1368199)) (node (lf 4228259887) (lf 1117002666804314136) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 8486484160886587736122) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 134705745166440) (lf 2023669) (lf 2023669))) (node (node (lf 927837190414745734) (lf 1053928084040663068) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 9076626847213796245654) (lf 119858310889516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745097) (lf 1053965465221365856) (lf 1745097) (lf 1745097)) (node (lf 7449862207) (lf 855785093397463048) (lf 7449862207) (lf 7449862207))) (node (node (lf 1269787) (lf 954863185889493046) (lf 1269787) (lf 1269787)) (node (lf 12953559217) (lf 15435874404) (lf 12953559217) (lf 12953559217)) (node (lf 7181475939) (lf 1103509461450686476) (lf 7181475939) (lf 7181475939)) (node (lf 3227941) (lf 7453178241490100633620) (lf 3227941) (lf 3227941))) (node (node (lf 15235080355) (lf 1117012563684425818) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1053954470104891444) (lf 13490495625) (lf 13490495625)) (node (lf 13355929156955920744490) (lf 1103496268921569316) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3195211) (lf 8560199061995336056858) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 7453277330577507614758) (lf 548899)) (node (lf 819750800901554310) (lf 1053928081825431576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243971) (lf 8486340043499488362550) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 1130517866820010022) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269899) (lf 3473791) (lf 8781560010671462629438) (lf 1269899)) (node (lf 106114751766673) (lf 123155772080156) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223437) (lf 1053947873035321408) (lf 6510223437) (lf 6510223437)) (node (lf 2040053) (lf 1103512763743715396) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 1106020) (lf 1812111379) (lf 1812111379)) (node (lf 1126004373065261234) (lf 12214632502) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245001371) (lf 1130488177992351752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 5534689831825006821388) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 1053944576715079738) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 8043645201829859950636) (lf 46734412128323) (lf 46734412128323)) (node (lf 56631493189671) (lf 1130488178931875862) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211569) (lf 1044916484390305812) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 8560226090190170095654) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 981879282806915096) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 8634031089679745056822) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 134705744511018) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112710479093893) (lf 116557561364504) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 7822257242551085383708) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 8265096220299510841420) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583272) (lf 1130525566220091472) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465171) (lf 918828887084204043) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362592287) (lf 12885721152) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 1103492968507588616) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 7453160222693544607756) (lf 3162383) (lf 3162383))) (node (node (lf 14832345229) (lf 1117002668079775816) (lf 14832345229) (lf 14832345229)) (node (lf 954875284410613892) (lf 981879283478380588) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 1130494776270176282) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 101165136658454) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 936849889374634032) (lf 10000375941)) (node (lf 130304007577741) (lf 954865381221548056) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 8633941019886220738618) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260282928) (lf 1130534360165761072) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 647199) (lf 900805692213133323) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 9150566931048665137180) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916741) (lf 8634058127770183745620) (lf 14295916741) (lf 14295916741)) (node (lf 2105581) (lf 828744803935240200) (lf 2105581) (lf 2105581))) (node (node (lf 116558702747780) (lf 119852807651339) (lf 116558702747780) (lf 116558702747780)) (node (lf 21475369008) (lf 119860995244116) (lf 21475369008) (lf 21475369008)) (node (lf 15101321437) (lf 134699569987596) (lf 15101321437) (lf 15101321437)) (node (lf 3162395) (lf 7453277316283856453644) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 1008922874092453972) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 954868679756480564) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644907208) (lf 1130494776941264932) (lf 16644907208) (lf 16644907208)) (node (lf 3195205) (lf 101165404864538) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 999906881764573252) (lf 9739988966106397196292)) (node (lf 7449468971) (lf 981901273039798296) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 8634112156672061128762) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 138001460543550) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 11543085067) (lf 5435957261) (lf 5435957261)) (node (lf 12886417590) (lf 128654404042796) (lf 12886417590) (lf 12886417590)) (node (lf 2040009) (lf 1117019159478976612) (lf 2040009) (lf 2040009)) (node (lf 210014103650366) (lf 936849886690279432) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 50031738740763) (lf 1008906381418037302) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559281) (lf 136354877866086) (lf 17248559281) (lf 17248559281)) (node (lf 15772475619) (lf 1130494775867523092) (lf 15772475619) (lf 15772475619)) (node (lf 3227943) (lf 7453232284685629177876) (lf 3227943) (lf 3227943))) (node (node (lf 10773348923200854310916) (lf 1053965467436007520) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035209) (lf 116554944118836) (lf 128107132035209) (lf 128107132035209)) (node (lf 1126030764565946594) (lf 1130534359360454692) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3342667) (lf 101166075953188) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 909828290939273254) (lf 1204357)) (node (lf 8486322024707295297670) (lf 12214255640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768067) (lf 8043645207327418089526) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960551) (lf 134701985955882) (lf 7449960551) (lf 7449960551))) (node (node (lf 42334217707533) (lf 136348770959367) (lf 8560226106682844512324) (lf 42334217707533)) (node (lf 864788446912544912) (lf 6862963500321660567580) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 954873078876897352) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 138002668585030) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 15436177510) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 116560715481146) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029609626) (lf 1130494775062216712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 666609713483513868) (lf 3383707) (lf 3383707))) (node (node (lf 156132597514252) (lf 918839882200645643) (lf 156132597514252) (lf 156132597514252)) (node (lf 55531042054213) (lf 7822338316140471222316) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 134702523662358) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391797) (lf 8560226080294565445652) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 111063023042602) (lf 2483101701)) (node (lf 59926403964941) (lf 1116987273641295896) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124496039062568972) (lf 8486484158687564480566) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1076488969238724782) (lf 1130507971886301232) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7526974222789667537028) (lf 123151744958475) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837769598262853778) (lf 8043645193033766928412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916739) (lf 8265123241897275113548) (lf 14295916739) (lf 14295916739)) (node (lf 17249018041) (lf 1103509466953613406) (lf 17249018041) (lf 17249018041))) (node (node (lf 29139004465157) (lf 1053936880133685292) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115691405495) (lf 116561655005256) (lf 106115691405495) (lf 106115691405495)) (node (lf 6376087631) (lf 1130525561388253192) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 7453178237092054122508) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 981896878281670732) (lf 4228112411) (lf 4228112411)) (node (lf 56630151028807) (lf 8634085127377715462188) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032807) (lf 134702523695130) (lf 8121032807) (lf 8121032807)) (node (lf 3277119) (lf 7453367393773962166294) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 7674755358550294872112) (lf 13221666949)) (node (lf 1062952877965025444) (lf 981890277923356696) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8707800064226900869260) (lf 9150485882748046737466) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 16845832262) (lf 958547) (lf 958547))) (node (node (lf 1187975) (lf 954848892238331932) (lf 1187975) (lf 1187975)) (node (lf 105015642841255) (lf 8634112140179386712092) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1117009263874310228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 828752500516749320) (lf 2007261) (lf 2007261))) (node (node (lf 10256524826167014998022) (lf 136348502523956) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691389105) (lf 136353669906516) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821471) (lf 138001058463756) (lf 17248821471) (lf 17248821471)) (node (lf 3293467) (lf 936849886958714892) (lf 3293467) (lf 3293467))) (node (node (lf 3422871587) (lf 1117009263874179083) (lf 3422871587) (lf 3422871587)) (node (lf 57729259970569) (lf 1053947873035026484) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 1130500274499485732) (lf 59930564976683) (lf 59930564976683)) (node (lf 3227975) (lf 882806692369694746) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205143287027277830) (lf 3219847) (lf 122058139484230) (lf 9740205143287027277830)) (node (lf 11879702695) (lf 1008926169741606936) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 918839883811356736) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 1103496270666399806) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 12214919222) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 12885426228) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354475966664) (lf 137998105485324) (lf 136354475966664) (lf 136354475966664)) (node (lf 141303889002688) (lf 7453340364479616499720) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85232590957989897477251082) (lf 1116992772475125814) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 1116987273641361452) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 134702523645972) (lf 15772442787) (lf 15772442787)) (node (lf 3162411) (lf 7453277320681902964756) (lf 3162411) (lf 3162411))) (node (node (lf 11074289796) (lf 136347495727115) (lf 11074289796) (lf 11074289796)) (node (lf 50033081294923) (lf 1053962166686400564) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 1130500274633703462) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 7453277329477995986980) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286727) (lf 3342673) (lf 7453340379872779288612) (lf 286727)) (node (lf 10847144907794593103878) (lf 10469212184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 128649974808628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893029) (lf 1130511269750145062) (lf 893029) (lf 893029))) (node (node (lf 109960827576452) (lf 3473789) (lf 999913478834339920) (lf 109960827576452)) (node (lf 16040583343) (lf 128649974808600) (lf 16040583343) (lf 16040583343)) (node (lf 1071978771065200842) (lf 9150539929242110165056) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1859763) (lf 1130534361105285182) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 13422911560) (lf 11879456905) (lf 11879456905)) (node (lf 32439015923739) (lf 819252) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 138002266234954) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 1044909887320539144) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 954865384912748602) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 9150404810258172526636) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1103492969312894996) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 936849887495585812) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3375457) (lf 7453340380972290916390) (lf 1597575)) (node (lf 58827831894059) (lf 14227767320) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058123378647646346) (lf 9150485880549023481910) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449927727) (lf 138001863180330) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000833945388945089052676) (lf 9328558104) (lf 8781695128555888640080) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 900805692213329948) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 1008916274405441608) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040055) (lf 936859781019861066) (lf 2040055) (lf 2040055))) (node (node (lf 12013723795) (lf 94561490010123) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 128655343566906) (lf 12953559197) (lf 12953559197)) (node (lf 14832853197) (lf 138001058430984) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 666609715362562060) (lf 3293449) (lf 3293449))) (node (node (lf 12684861595) (lf 105559827677195) (lf 12684861595) (lf 12684861595)) (node (lf 117111747322053) (lf 9150503889449974857772) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526567) (lf 1130514567211335702) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359031) (lf 7453223278585886048278) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3539303) (lf 1044942872669356074) (lf 2483200005)) (node (lf 11068532859376786292748) (lf 6711312408) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130305886871749) (lf 9150593966940080570422) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944113) (lf 909823889604427824) (lf 7449944113) (lf 7449944113))) (node (node (lf 253969) (lf 774704900767711243) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 9150503880653881835548) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 630578717441228808) (lf 2056379) (lf 2056379))) (node (node (lf 117108525670547) (lf 100064886702132) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935583414) (lf 128656283091016) (lf 105565935583414) (lf 105565935583414)) (node (lf 14967070927) (lf 1103463281961631756) (lf 14967070927) (lf 14967070927)) (node (lf 3211543) (lf 828753600296828940) (lf 3211543) (lf 3211543))) (node (node (lf 12953297041) (lf 1053954470104891403) (lf 12953297041) (lf 12953297041)) (node (lf 12027736546106405347334) (lf 100062269456436) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032777) (lf 909811794976522266) (lf 8121032777) (lf 8121032777)) (node (lf 3440961) (lf 8781559988681230073878) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3506547) (lf 882809992917844030) (lf 581639)) (node (lf 1433647) (lf 954873077803057176) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 8043735281518988918842) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 138002669437008) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 85768618082315) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 1117012562409193562) (lf 2023575) (lf 2023575)) (node (lf 9445858999802391134396) (lf 1044909887320309768) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 13745439023113) (lf 918834384642424843) (lf 13745439023113) (lf 13745439023113)) (node (lf 17248559295) (lf 15033204832) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 1103496267310956556) (lf 17248821457) (lf 17248821457)) (node (lf 3490077) (lf 8191264172823892541452) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 119856096378970) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 1117002666804314164) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355938164705535475786) (lf 134701180829732) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424585) (lf 909811792090808346) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548875) (lf 3473749) (lf 101166210170918) (lf 548875)) (node (lf 127005338427555) (lf 981870486713761816) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410416455883) (lf 7527109351664846848054) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693613) (lf 1103492970520854566) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 3383707) (lf 909831583300108350) (lf 352267)) (node (lf 4362477585) (lf 109961632350236) (lf 4362477585) (lf 4362477585)) (node (lf 5436465225) (lf 9150566950839874437184) (lf 5436465225) (lf 5436465225)) (node (lf 958565) (lf 1130517868833275972) (lf 958565) (lf 958565))) (node (node (lf 14027202705) (lf 14630469643) (lf 14027202705) (lf 14027202705)) (node (lf 1414162721943142426) (lf 109963377180726) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 1130480481410842632) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293443) (lf 8781559980984648679432) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 102261292744715) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235375299) (lf 8633913990591875072044) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 1103509461987557396) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506477) (lf 7674728321559367811092) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3490145) (lf 7674755353052736733222) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 15704342552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 8043735279319965663286) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994831) (lf 138002265882666) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112710479126669) (lf 109960223064088) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959840803) (lf 8043600157037493141532) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 9150620998433449492552) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 1103509465611436106) (lf 2023607) (lf 2023607))) (node (node (lf 7748434236364146507923) (lf 837764092583575559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592315) (lf 116561118134336) (lf 4362592315) (lf 4362592315)) (node (lf 15101304989) (lf 134699301781512) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 8559955859918876213260) (lf 3244301) (lf 3244301))) (node (node (lf 12684861589) (lf 981894675969933323) (lf 12684861589) (lf 12684861589)) (node (lf 7822338331541218279556) (lf 8634031084182186917932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108013067185963174) (lf 1103509462121775126) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391803) (lf 828759098526138390) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3506539) (lf 1044946171204288554) (lf 10000343173)) (node (lf 97318390243469) (lf 1053942375476805656) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 9150639002936354357302) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047094321) (lf 1130517867491098672) (lf 7047094321) (lf 7047094321))) (node (node (lf 385035) (lf 819740903416971292) (lf 385035) (lf 385035)) (node (lf 101717107957927) (lf 9150539909450900865052) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531287650685304852) (lf 9150639015030982262860) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056413) (lf 7453151213295266594824) (lf 2056413) (lf 2056413))) (node (node (lf 116558702747794) (lf 112155286732811) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581121) (lf 123158993305676) (lf 1581121) (lf 1581121)) (node (lf 23623114846) (lf 1103472078054785036) (lf 23623114846) (lf 23623114846)) (node (lf 3408153) (lf 909804095509184524) (lf 3408153) (lf 3408153))) (node (node (lf 15033958556) (lf 981901273039798283) (lf 15033958556) (lf 15033958556)) (node (lf 57729259987013) (lf 102261292744756) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638249672) (lf 1130525562596212762) (lf 15638249672) (lf 15638249672)) (node (lf 3391811) (lf 8560027925209495666714) (lf 3391811) (lf 3391811)))) (node (node (node (lf 1122313) (lf 3408249) (lf 107764488126532) (lf 1122313)) (node (lf 7449485359) (lf 954875276826345496) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 8634058113476532584506) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 134706147819630) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 1116978478823964700) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 123156845821996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040021) (lf 1117015860944076896) (lf 2040021) (lf 2040021)) (node (lf 210014640652382) (lf 882806691161735176) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 32437673631771) (lf 981884780365135883) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526449) (lf 15704342628) (lf 12953526449) (lf 12953526449)) (node (lf 6778806339) (lf 1130534357749841932) (lf 6778806339) (lf 6778806339)) (node (lf 3309861) (lf 828752501322055700) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 123152013983755) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 1117004865827602484) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407546245347) (lf 1130517866685792292) (lf 131407546245347) (lf 131407546245347)) (node (lf 3244363) (lf 8781559990880253329434) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 855785095410728998) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1116978477548142616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 8633913996089433210934) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906480301) (lf 1130525563401519142) (lf 15906480301) (lf 15906480301))) (node (node (lf 1663115) (lf 3506559) (lf 936856480001867844) (lf 1663115)) (node (lf 864788446912544912) (lf 10469802012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 9150639008433912496192) (lf 6510223433) (lf 6510223433)) (node (lf 2007253) (lf 1130534361507938372) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 819211) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029082) (lf 128655075131446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 1103472077786349576) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 5682263784414951669772) (lf 3482023) (lf 3482023))) (node (node (lf 1279038238836817932) (lf 1116994970222804999) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55530505150531) (lf 8633941012189639344172) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 1130494776001740822) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244337) (lf 7674755343157132083220) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3391845) (lf 101166881308714) (lf 1089541)) (node (lf 26941055131661) (lf 1008900880973791256) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386436) (lf 9150539923744552026166) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1076488969238724782) (lf 138004279394346) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112711552835717) (lf 119852807421963) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 837755299309240348) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 8486457149184428113996) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161204) (lf 1103509466014089296) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 29139004497941) (lf 954857688331354156) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341815) (lf 128655746220096) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 1130514566271811592) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 6051225687487578062860) (lf 3211535) (lf 3211535))) (node (node (lf 103914386137229) (lf 954875276826345483) (lf 103914386137229) (lf 103914386137229)) (node (lf 954875284611965060) (lf 8634058105779951190060) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047274597) (lf 84670247419930) (lf 7047274597) (lf 7047274597)) (node (lf 3522875) (lf 909828289865531414) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 7453340386469849055280) (lf 11074117765)) (node (lf 103915460010125) (lf 1053944574500093976) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 9150449853951027707962) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657384043480219696) (lf 134702926594110) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 647215) (lf 918820090991050763) (lf 647215) (lf 647215)) (node (lf 135802505339063) (lf 1008892085149630492) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 9150566961834990714964) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 7453160220494521352200) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 119856096297012) (lf 1237015) (lf 1237015)) (node (lf 106115691421881) (lf 123159530176596) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321425) (lf 137998104870924) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 8560081960708442816524) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 116554944118795) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 981890277923356724) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 134701180600356) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 909811792090578970) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 1044942878038360132) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 116554944118808) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 8043681241621995257920) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 909831586185822270) (lf 2056439) (lf 2056439))) (node (node (lf 3288473609) (lf 1105972) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 136350985551916) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950549) (lf 1117021358502264932) (lf 16711950549) (lf 16711950549)) (node (lf 17249018081) (lf 999900281473581064) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738707987) (lf 100064887078966) (lf 50031738707987) (lf 50031738707987)) (node (lf 9445602264933595545776) (lf 136355146301546) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 137998641741844) (lf 15504007363) (lf 15504007363)) (node (lf 3260711) (lf 101165002211348) (lf 3260711) (lf 3260711))) (node (node (lf 94569074278532) (lf 1117015860944044043) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012041) (lf 1117009263874179124) (lf 15638012041) (lf 15638012041)) (node (lf 1126030764565946570) (lf 134701314818086) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3375437) (lf 909817289648717860) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 936849888703545382) (lf 1335429)) (node (lf 32438747504683) (lf 12482723864) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226456770) (lf 8633941017687197483062) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 909419) (lf 138000520839210) (lf 909419) (lf 909419))) (node (node (lf 24740957888517) (lf 85771235328024) (lf 8781695121958818873412) (lf 24740957888517)) (node (lf 105564995960976) (lf 7527046286976412385308) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556937) (lf 9150539933640156676168) (lf 123709085556937) (lf 123709085556937)) (node (lf 974951) (lf 138003608223814) (lf 974951) (lf 974951))) (node (node (lf 10403094675) (lf 15704612970) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 119859250413626) (lf 12953559227) (lf 12953559227)) (node (lf 9224362949183415074970) (lf 137997836435464) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 6493920523659648335884) (lf 3178761) (lf 3178761))) (node (node (lf 1279038238836817932) (lf 954868679756480523) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 8043699245025388494892) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 138001058545686) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 693636808805924886) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 114361557975082) (lf 4630585349)) (node (lf 26941055082509) (lf 102258474123288) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531337228) (lf 8634058111277509328950) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449976937) (lf 1103489672657010736) (lf 7449976937) (lf 7449976937))) (node (node (lf 7527046280383705464964) (lf 123154631229464) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387172460461703204) (lf 9150449837458353291292) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794259) (lf 981896875664425036) (lf 1794259) (lf 1794259)) (node (lf 16712016057) (lf 1130534363252768862) (lf 16712016057) (lf 16712016057))) (node (node (lf 46732801187861) (lf 1116987274648551468) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405487) (lf 119860189937736) (lf 106115691405487) (lf 106115691405487)) (node (lf 6376087583) (lf 1103509461182251016) (lf 6376087583) (lf 6376087583)) (node (lf 3326223) (lf 738667307521572876) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1008918473160097803) (lf 6375596059) (lf 6375596059)) (node (lf 56630151012419) (lf 9150593961442522431532) (lf 56630151012419) (lf 56630151012419)) (node (lf 7047274569) (lf 138001058578458) (lf 7047274569) (lf 7047274569)) (node (lf 3309887) (lf 909809593067552790) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 3359091) (lf 8191264192615101841456) (lf 13221798021)) (node (lf 1062946280693858444) (lf 105559827677208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132620) (lf 7822338323837052616762) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 111063023394890) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 981870486713761803) (lf 1433745) (lf 1433745)) (node (lf 105015642841239) (lf 9150638988642703196188) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827027) (lf 9150639019429028773972) (lf 1827027) (lf 1827027)) (node (lf 2007229) (lf 7453223270889304653832) (lf 2007229) (lf 2007229))) (node (node (lf 10256632912558071889926) (lf 136347495333899) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953575609) (lf 123159932829786) (lf 12953575609) (lf 12953575609)) (node (lf 1843421) (lf 1130507969470382092) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 7231979437793722482700) (lf 3375389) (lf 3375389))) (node (node (lf 6644097059) (lf 1117009265149542484) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874249) (lf 1116998268757737524) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076801099) (lf 134702523777060) (lf 61030076801099) (lf 61030076801099)) (node (lf 3260743) (lf 101165405093914) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79174032212100) (lf 3375485) (lf 127555697705030) (lf 79174032212100)) (node (lf 12819243183) (lf 119853479051288) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 8633995066380284166208) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1130517868430622782) (lf 2056419) (lf 2056419))) (node (node (lf 1187981) (lf 12482723847) (lf 1187981) (lf 1187981)) (node (lf 16644571321) (lf 13422362676) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 137999716098084) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 882780298453483528) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 864793387331960843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 7084369473998944649260) (lf 5570601027) (lf 5570601027)) (node (lf 1053968771877191842) (lf 138001058529300) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3195179) (lf 855785094202769428) (lf 3195179) (lf 3195179))) (node (node (lf 94569074278532) (lf 136348770959460) (lf 94569074278532) (lf 94569074278532)) (node (lf 50032947060803) (lf 1117012562409111604) (lf 50032947060803) (lf 50032947060803)) (node (lf 893035) (lf 134702523793446) (lf 893035) (lf 893035)) (node (lf 3490125) (lf 8560081973902582349860) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p37760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24f42f18e629bc30d3c6df915d23320074017819303ee37840798043014a0a4439691df90fa1e5271dd1d91c754776027807ea3b7025c23d80eca3b30a0c8cb51d1a3a203628ebc86b0e9147563a491d390d61ce28e8c73b239f44240ad51aba36646aa8e6c0d90e72472e384874902c147263248d3a8f331c443cc51c78c9237328e2d1c31b9e070c6ca51c3837606fc6d651c1800a0f0a8dfc08d011e36e28d5c283012601b410086d10d9a1b1c341868104ba46ac1a4834d069e0b4c17180ff01da46e48b6812f237e388c6cf8e3b1b7e09d40dd808d08ca024c340867f00c645c407d80f71cce349c026847b017e441c2288390a37f38ec8df8de0a2db024c0d6916ca37f08d471151bd90f61d128ddc07501b245be8b7871ea36f0a0c03682d3042946d6429875aa3571b44366825d040246ac1698211236a46dc5928e22a36f1b0c3128b72964b1b1c112862b164946d63618af50c562bca8d5c2830d8e0d32738c6c706ba0b4c1a342018402466c72a42019ce2080436886cd051609728d2c2c7068d461e8c38770a30706ec0ad4e71a36e0b1c8d58201049e39548da8d4501ee018471c8269234a1b1c8c1834903960a0c0d68e1b1b2645e401d87710e021c7c03a8e7102ce0b546d851b9834a46628dbc6c723060d1a8dad1ab00ae43ca8d9c057236307940fe51af8e021d140ae51ad90f61dc28d5c2012336469a8d4c87d0ead469e36886cd04c1469610086d10d9a1b1c06f8349052a468e07f8260a34321ec3ec519f88d2019c0df919d81b21ce43f8c7090fba0f02386c7570e0b21f439b400982f61d5c3ad87050e1a1cdc3f880d90012101a8cdc6c704fe0d8c1a44201840239c2114c2290e79466636386c5012a06328b4c6830cee01ac03682ed22d1080610091978d8e0d7c1a4519581b21ce48c9c7090e9205728bec0fd00fd0806363820122f9463e08e81648403037c0718e39040209fc72a82351bea08dc6b7805701760a0c70d82c705aa36c402b81f7005e45740d6918ea3231d2c4298776a31f374408b81bb00ca364c8798d4502ce00ec07b918d82b601d48c5c745230f21ec38f474390fa1d0a479c445084908a610282278e221de2100c6c315ea1b1c5728e39044e08a457886010ada23c447988f50d8a2bb4100832b23060d1c1a482c701be0a0c13f8e1b1caa08143ba87090e72461c06c80f301ee35bc6a29189809a01fa8c3d16b08061bd42f391859122220c425518386be39c28c0c2d502c945d63bc80d90e221cf28b9c6c70d8a45ca100d1751ba206ec6d8917f1ce107e60fc801f040145fe36382d522fb0d7c1a35175819a031c36386c5012a06340d18193034a364c6b78041014a1cb4382879501a6031c363917506920d3c1b182911ca945ee04a917281a3034c068917983b608128bac6c501c603ac8ba8ebf22ef15642a451758d8e1b140e181bf1b6237448b9c125032145c614880d90f2645be43d8734a2db015405d516b88ea3a928b4c6c701ce0d328b3c0df0699216e0f282148e2f1c5c42d51658d321bc48b1d0b90d65458613f90e087d3014c1f4488d8de21c76446871d10ff21fc364515f820a01fa8aec6c70d8a448604a8190a17b1a6485e47ab892e171c890471b8e361eaa89bd1370f5907ae0f581ed0d151c6626788110d6e1c6443b40af815e118a8adc17103354566436871d111a1a64379515790de4556441879ca2a70a2c1a851518692453e06f81d2a2731b242a891391101453633086f2a29720bc38c91498f920d4a8a3c32b06a545168808034a287015c0fd51418e3a223489fc6a10de51e9e3e1888f0f4d44f62a6913b901644e644188288f3f19a416647158f3e0d4c38a87c6a26f223c3cd51358582440e36491030f3d44ce34686b690c7218c33551318ec62036439880c8ea31c643a8512f80b607ea896c81d10621ed2895c809102b223c40a51298d8e0c62893c763224b21cc3cf4841864e1b9a25bc6c910fe221438e8715102a210441c85090b0a161c330837f0096167c0eb84b1096e0e8400b87d310f61bfa891c6130a4e105c22c51218d66447e2a684ad90e221cc41544a389460384256511d80d2041c03f511b8242052a88cc11d0295445e0a5802f03f9445643d879286371b1c190831aa2271b1c18d5111864a1b9a887c0e10399443603481050101442e3ef910990a61d2a883c0e501d200d2882c6c91072440e4398884a203079c0f4868aa1ff01a408683f3010143f608281caa1f7121407650f98a5a117a87bc5390aa143d608281cca1e70414878c06900fd43be082806907da0202876c11d029943ae296846297332e641908c56a1d3156c873c47d0955439603483ef87de020a871c36d02160a72870c10b21bf0dbc14f50dd89361f6443d8800a1b70a0431d50d98ace158437350d79a6e141469e45558396073437d85550dcd434e04b838721a543562ad847d0a910fa6034810907d20202869c44108f61082868c6c906a2220444187c4a19f14d419486e6a19b14d437350cb8a1243263648815218f223c43f50c58d1a1ad42c3886f106f220c41b50c38d921e3442e8886a18314b437350bf8802143a85ec6b521771bc485cc86d216f223c44650b5825a062a859c68d21631a7435b50af855a0cb418450ad8c1210da855c28d0c160912359c68d0d6542a62498497198d) (ReplayFast.packedGroup 6 0xd7414f52db850218e296cc1ad22314b5e19d817925ab1efc969c8250eb9480e90180d8a5a31cdc06c470d860a03643868178a59f387c1828e3ca59b29e41aa51b783ca46da964c06101e24b22965c1671afd4b260528077258f48c439752c5822e056a961c30504554afe08592bea5831b1c960485b80da216a960c27f06914afe8b986830cee466c95182f0a57b023c11552258d1a489295dc36f25454ae619783508f5f220c3d752b790a61e0a95ac05b03f946c602d91b0a51301a494452b386de0baa958c36f05d14abe35f82fea55b042c14f52ab900e1f0439952a9845a0294953c785104a1cc2952c101049e0a5a951c27d053d4a860498101049e483a94fd19b1b752b3602890f294f321c43e34a15942a04dc09d8acc942b29e409f8a14a53b0f446e1529b904a1c3a94cc27d04291ad635a92978d9221bc4418880a2df03648b78076a52b01a4939c04f22bd463e035918e8e331a34258871890b709f442d44ad895a153a912c6990d69464e8cd915d237200bc00e91a703ed4536017801d03f92da611691930f01205e9128dfc8f5b22443cec883102d1ade8eb8780831b1b1c3618b27031a2cdc197835324e61f120c6c6b7031a37041af8dbe831b1adc36286c316c6247c363818d03922da429c854f0a7220a441788831062205c44b914d0a151ade3d681570d861b1c59386c516c6247c341867706560cdc58b82eb05e60dbc5bb8b0b0d1a1a643ce818d03922da429c854f095a1ada438c87310e11e7636186c7164e0a9c34c868d0da21b346dd86b710de220c3ce87af057e0c3c0f7823504ba2bd28bfc73d01b11eb636187ad1615352e6e091731b411eb636186c7164e1b145b18693054e1eb46cf82c11a9645cc8bf8a2f1b8204dc1978a99166e07245b4853909ca373a6a5c6c30d8e2c9c15386930f5a367c16082bf03de1b443668d952372352c517813b16b64a541b78d9b04ca08fc57a529589de0bfa3d6cd9f0d861b1c59382a70f36223c3d6830b065e2cdc93b8b170f4a1f3443c869305e62ddc34c86b69b3f367c949d1731b7d202e441880aa4e7220c3d79272a5231a4c15382c0a513041c8ee52738d861b1c9398b26a50f0d3c36186c725124a1a88ac77d222a0a42947c1db2417482c8bc528d9ba21bb46e7528b86ba36fa944c3370d860cbc60f52878662305a942c2310f0221ac3ba9283a3ce4a062c68632a4ff0a9c15f527d8b72431293cc0950d8a1b1c93c527b812a1b1436380390076357c6c09279823e06ac0c75277855a0cdc185527581fe45b2939c30b054e2c2a938c6c3050e493e23f863891e31b0c478924ea4db1a34153830b0f5a223c43686b4a4a336e42f18dcaa1af435c68a48f18cee1a0c14386c7069a494493682ed22e646fc9328349069e1b143618ae515da23c431c8465090611fc242926f22e203ec75a8eab0a0a3732937c1750a7e373a936c6c7050e0d3417186770d0213a4935c6c324d3121431c526788fe03b2932c26904d637e2931c4850a9137860318e331bc2070c0b0526188ea382a92fc6c705aa0d3292ec0fd2401496e14392598d8618e292bc11f22b948b6349922ca30301ac8c05251a4a20a1c8cb5255803a457a929c35f21f948b6153922ca4a31b0c927caf50c3e08028e7d1cf00ca1cec3bb80d90c5a0832926c22d24970364382877e9bb321ec3be4d519bb235446ab52498c923aaa384c06504de036439c87090eea18948f34b738c3e2dca923c5e316c549160ed85990419490e0329179041616647145241a3a645e291fc86b0ee948f66cc8d771a3e48ee0b3815aa46703dc0798d0e9bb308fc11b8dd8a46321ac391521f80ca487a912d17f1aba48cc91882010d8a365c91281c31c2e435491cc6491c2948ce0478df8a46303bc07b8d1d00d248c2912cd5d1b2e4894100923304de1b1c1af8347058e473291bc06302b948d62f18e10a46711dc70551cd80c64732918c0f701e634748c48d52a44b044408b9224a45f03ec06c522d857e44dc185522b911e1eb2914c10d244f158c0e95225a2ba36d2911c6c50d86025c2128d61088a3a726a8c2351aa14886027910ca43f00ec03a521d8d8e1a0c33b919705da0d3290dce110b323a6290cc87d0e59485e1639178a42b36d42cc8dc4a18f19ac36490c710bd484e38e86f2906b42dc41a52118206483e02b80baa41b023c03281db23ce482e11692098ee6481e43e877ea3a7474c3ba520580ca479a901c73510f61caa900c093009a02ea8ffc6c70d86187c63a408180d602048fec6d10d9e4706026804f037123ce23d88f28e2711cc23b8e988e231f8c06c87130e7d1c063b887790e021c4438f87e1238147ee38491f98e7203628fbc6491c6147d606c87350e721c04384871f0fba47068e08078a3e703641e1873923e321ac3ee51ef8ef220943f051ed80ca019c70551eb84de192470a8e9d23ce11dc3bc87110fc20f1a8f4d17f1cd5479e0ed820691e7024c36286c311e547960d681caa3c70e041e451d980ca45e470f51ab88ee39128b9c09522e535768ec8d5d1c4538ee3a4815a9bc3044408b915d1b71357671d8201235647648d382830d8e0d241a682c705c637846ae51e180ea00040ad4de19b3e08dc13a808f00da37840dd811700c603cc11b8275011e47848f180ed08ca47328f1c10d0c92399a8f0c6c3012e)) (q (ReplayFast.packedGroup 6 0x4e469188780a71b120c92c5349811a018407c846924b2099c1438e81037a4d8a942d19f0046023403086c31d5a4d2423f938d04ce0a0414282871ca2385c7408e3301ee076c0de939108064a129c8c47f271f0184361936ea71b4df49a4538b81ee11bc9925349a33e3ab404680610d863ad407c8467269203ac1338285050e385c7408e3303b606f49b7537b88ce01841c0937aa70b01849bdc3d507854d268cf8ead1d6a3a7c9c28e811c664d249bd91c2a6f345e498b8700a6930f548cf8ead0702119c03086c326f24d229c4c35d1cd54de6756846701f2023403087dd10d61ce406c826926f14e168cf8e9f07aa0e0423380f9011a018436181bd1c6609cc06c873910d61f749a4c3c3262f163431a519fa33e12249a482850502099c07580e30a0a06fc04686c50d864e1421288f3088210a41bc9383270e018436186330b1a381c98b8e0a9c0f018423a91fb1c0d4e1e07b80f11ab5381e03087dd0eea0f0c1e891e71c0d4e0e0df808d00c24d647148e2701e200e423a9382a70b0a14140826701d601847178e4b1c2203dc98b537781ee11d42c99324a62f076c36186330b1a14f48ba519fa6920a1c13380eb01c6141436286c3233e39d473d8e7f08520de49b3519fa6920a14140826701d6038c28281bf011a1b14361919f26ee10a41bc838725024c5a9c1c3d126c74d8c06c5317837e023498b8e4f1d3a3a3c07b847507a247d298bc1bf011a018407c846b26ce4c5c705537780c21b0c7558e1101f211ac0ed936fa50245d28cfd34901ce467a9a4c6c30c724d2428286770d02120c9b784e8a6cb466c72553498d86493c3619375270a09cc9bb8505037e008c04680610d864d24755811701f211ac06c87350e6e1ce443d887d10d620043ab877f0fba05e49c18eab08d603e407280e901c23a641ea92f526ca08aa9c2c5050d8a1b0c717919f012e120c0138428a6ef1b0c927806b00461b0c8cf827326ea14140df808d00c21b0c75580f908d6036439c886b0fba4ddc9c1c63d0b1a3a649c0c46b26ff01841ea83c6a6ef02342828eab01f206fc030846b01b21ce443587dd0e6e21f43bf87570e6a21ec400806b01ca038474c83d525ea08ac9b2817926d7004c1e052f580c2075400a81db07864bd4708536583261b3c366823326ca02ec060805908b14d96755846b1aca028c29c849aa33f4d9471440238046467c14393771d01467e9bb8e81232e39aa011c17102ea02340308023233e12249b5826705020a1c98e8e25262638f40788039046e480c052537d88fe4962997c02701d9467e011808d0d9e1b1436686c3265e025c241842508520de41c3846301324dac1338287263a467c73a536b8d864dd4997c0230a0a39ec14391971cc5008e28286c50d860c149b58023004e03a4997537ba4be39aa9bcd19b1ca14dde1828e32a6eb120c31c536f9cf60a1c9b74229845203629b9c2870c714dc607f80eca6df497c731536b860a4dac714536d8b1a45d29b5c3050a0a05c40ba808d00c21b14361847526ca1224086847f1c5e4d6404b842501e200e4076842b014e099c90153658a0a1b3c36286cd0d8638bc04b8483084a10a41bc838708c64d949b38e30a6d3099c31c5367811a467e07c83d5233d4d96133826d01da040470f53638e7248c403c53618dda38ca9afc56309554d766b588f31d694d6e6b788f31d754c767408e7f1abe141498e53599c66355c718850511e638ba9abc24f22854d366d8934d1d0d4d5671293539c664d463768e38a69f368c7148e75269b045c9a5c30502fd1cfe39f80d8a6531bb47564d0b860a178c2828507264e08bc11884091a161ba499453499b5a14146d353479d4a4d163768e9ea6874be471282751d0d4cce2149333070e39ca9a0c42b08494cfe0b3815ca67b086c14b82c7069e0cea977c06101b21cec42987bd0e7221ac3ee873710fa1dfc1e8837b0786163410b821b03aa0b1c11592ef06754cee6d68d8d1ad6045c0ca8178a67306349288dd0a66f178c20652f984e64be299ac53725f94cce39c886b0fba0de4019806107a24bd41e15331858e0852997c4291c5d4cb67388e6aa65748c4402532983c6078430890c6a64f09cc1828013002a05fc2028230a64b0f5c8fac06123e94c8e38883c6a6430f041e88e96a53b0de41c3929d078138ee4358e3a8e271c4c752846f1d654c7e39a80d8a63b23cc73d531ba5f609b47125319a37e36e498bc1db22e94c5623a8dc4a62711d473a5311a62209e413d8e02a623386c13b8e86a61f1bb471252f78b324bda8bad175040d4c260eb9308a61b178c712530b8d7e0be2430c88310c219aa984c2050ef220943a68160a60f076c182823304554bce19892f298a71b143638c1d066e314a982c05b02954c0e030803d00e94c06182833aa5ff48c43cb51afa35e1c7a97ec6770d0213a297dc27304d238f293cc0390076354c93c8d74a5f309ec71c52f787a20f0a97ac58d042d463603091e1104a1de41028011000646328f0c0610e4e1d348f0516b88f245aa8e9d1d304154bce36286c7065e3042978c8530f794bbe1a792ed84660a5a975c24f05414ba6363827f06994b9e08b81bb011e0c141648179258a475c3ac4705802e03643828702a5cb1cf411592e3904a1e12970cdd1060a38e296bc1bd011a4b5a96fc11d23011f8e3e087e2a5bb) (q (ReplayFast.packedGroup 6 0x76c118822b23ce18142b885e70b36212e425888311221bba144d34104e602340de806101b21ce443587dd0e6e21f43bf87570656008c361932726924e749d8828925020f229d9d34104e602340de806101b21ce443587dd0e6e21f43bf875700464c9c9a493b0a5b7008c36193b31d66121496d53b3a68209cc04681bd00c2036439c886b0fba1cdc43e877f0eae008c362932726924e749d8854905024eaa9d8c0610d8a1b0c9ce85490792163431e93ab8aae3aea9cec47d090a3aea9a4c06127394d060de8023011a4d249a093a38d8a38a4234938da1aa38c29a0c6c50902025c361842906f2018471493410fba21ac39c80d904ce4e3497c534980461b149a493a308da11cc9d2d0d51d554e8e9a4827b037a008c046806101b21ce443587dd1c5e38a49cfc06107024e7c9a0c0610d8a4d042a4539f88fa38c49cec3d507814e5686a8e9ca713155c70a5383821603b29a4c023269238e29c0d0d51d754d26361848526924d761428638a6934c749ad935d26914d9e164918ca6bb38a42378e2ea6b709b413b8dfca69306f4046806101b21ce443587dd1c521b14242854900c238bc1c0934187820f54996c5571c614c7624291e98d864b6a6f0c1171a170b248e64023804637846858e9f263a4cb47488e8125ee47a48e152f79d7e4bdc13a8477011a01840ed859922e93a46996808d037a0c14748532d81e203e49ae4e919d7e09d436186c51d3e11dc04b806101b21cd443d872b1d2239443248eb511e611ec9908d6a9d233a4475f8e9f08ee09d403080d90e7221ac3ee932d00da1cdc43e877f04fa4cbc75a9341270a163410b81d50c5608c29a0c275002a187c118532d9d7e3a7c23b80611c2e16641e3531d9bc238ca748c6c51d3e0f441ea8e9121a63ad2685c0231bc23afc0468ead1a1603dc728919b1d0238cc2f18305263a09f48708e6aa63b38cc0648ebf1c2e076c118878110d61dd431280c900c2479a937c59918e9342e0118de11d7e3ab42398d0b1d0238cc2f1926f25ef385c9968d5ca4df008c6f08ebf1c6602340b686c30d8e4bdc728870924de2c9a97bc6c704fe4e241a44d0b8046378475f8473011a01840de827b01b21cdc43e87570efe1fb46858e329c0f177c8634de180464d246f08e0725ee4d0407880f9272a4c729a0cde100464d2470392f71d0e09d404b916b037e023403086c50d86036439a887b0e564d6c6ae8e3d0c9239fc9a0931ca64308dc990535b804645ac04681bf1bc24d2470392f71d0e09d403080d90e6a21ec400873910d61f7413e932f27624d668cd8e7ea5ef06fc04692f704fa4e9497b827d26b14bde9c0827325ee4d66376916b04e6018406c873910d61f7439a887b10021cac7528e5526b2025c36286c326b63aec9a0c23708f64c869a09396a5ef1bb4997916b00c2036439c886b0fba1cd443d88011d4a4d6475d4e07a692008c9b393211c0e03dc07880f9263a09fc9d14e0780464d246f0936726423a1c04b86c50d8603ac214838706f2099c8b581bf011a018406c873910d61f7497b827f2756381c2cc8816a5ef008c74380611cea380c97b8e72a643025c36286c301d610a41c3837904ce45ac0df808d00c24c8406c938181e203e4376935aa6431bb439c886b0fba45ac03093211d494d9e9a49367270203dc07880f9263a466c9d153819bc2008c9b38e8704ea1b0c3629349012e45ac0df808d00c2036439c886b0eea4e0c9d59381273e11ec214802727394e068b5808d037e3a1c13a806101b21ce443587dd276616649c053b39c06205e40b8e00a7573a1c70587091c894e0e011916b011a06fc6f093671d0e09d403080d90e7221ac3ba9349265e4eac04681bf04ea018406c938327594ec63639359275f39d41a4835d1cb94eae9cf8e9ca7074eac9c153ad8d8e47ee70191fb06914eae39c886b0fba16649bf53a9858e0d32997c0970d8a1b0c997539f84ea01843638e151cfe076c2cc834d058e08329c1d19b1ce94d9e01193491bc206fc04683050dda4d9c07880f926b54d9e70d81db04e61b0c362809722d6018406c87350e6e1ce443d887d10d61c7c400877f0fba08ac9b38e55274208dc1c38d6f0892109a9b3c6c30d8a3a9404b916b26b23aec997c47b021e4cbc214535980c20f5404b86c50d8614e41e0849b06f210ac2134de18cee1b1c340939f1bc23894141925f869a0b8c27451fb86ba3802743c2011d0d37869cf802322d606fc04680611c7237e4712827924be4d648fd8de0a4bf008c71c8df904f238a49a480970d8a1b0c075842906f20e1c9b393829bc31d24363834d058e37846cc925f1c454e9e0fd8d50a74b03dc07c93a3a70e23cc72753a180c23a9474b803f07a201e29acc0f101f24d629cfc02326a14e5e01c80a8a6cb16648fa53498a0a008c8b581bf011a3acc9a48e2f273e39ec141827f26ca4e5a9cfc5050046467a9a4c0230a0a3acc8b581bf011a018471782750dda39ec9b280d90e7221ac3ba939526914d9607b9364a73b0434076539b86de398a9ccc0e1053d4e5e70887091c954e568cd8d5ca7271924725534984ea1b1c70886ed1cf60d34163928580c245e28cfc6ed1d65008e04680610d8a1b0c011919f250a025c24184291d3e38cc1c38e91007e0f449a48eb511e635ac078938d04ce0a041428e511c2e08dc0ed822b00f2) (ReplayFast.packedGroup 6 0x1fc41448b73083e47fc97a8d5d26b94e3600283c0a3ff107c5b987f10512008c04680610d8a4e34743847727124e043ee886b0e7203640ba90d50cee19fc2d98e150b3247fa9aec6c526b94da63619368a71b107c3f8828900461b1492c828726bb435473f441f96e61fc4144841f25ea4d74743441f87aa11a45b986c500461fc42a4854b0512023403093b71d0e4e049c6817501b239c420f538d8cee19fc2d9938ca76f0f54234806124b2099c1438e251c06076c9db83c106f20e049d68e7aa76f1b0c3f088250ef24a041034b7380460a245b99358a76b0b8c1a6532d8d8a4cb42a44b7396e61b1401187f10a9243ac14493b7051201843f880230d8a15242a58b7304fa0f5492c8e8708d2023436186c707020f043ec87dd10f621ac40087390936100431480d902ea26549d7c10b1d1d2dce144802316e64d6636290d526b14e2623b86c50a9201849c4837907024eb490d85db078d4eb636286c3274b025c2145169a2d203b29c4c4770d8a152403083c90b324e225b9c2890fe247a47438b730b32466c7014b7380c21fc401186c50a92152c14491e91d0e0f549d2841f08ee19dc33f85b3011a2dcc8ff441f88ee1b1436187350e7221ec43588010fba126c1e083c708560de420f921aa74b0f5414487f123d23a1c23b86770cfe16cc046806107020f043ee886b0e7247ec5b9c17501b2099c13c93ac8fe30a2401184851d0e1fc48658b7323d719247224b7381d61b1c14493af0fe30a2401184851d0e11f433f86770d861fc473f91eb1aba38542d9859916e547ae07586c70512008c23e87f11cfe0d241ae8e668fe30a2401184851d0e1fc48f5935d9aba192471e51eb8046121423e87f105123a1c9ae827507aa1204232808d00c219fc33b85b323d639c406c817523f718948ff51eb80c2392c90d91ea9ce31ce443587dd1cc70f5403093a48fe30a24011848123f61fc473d8e711cc51fc69da91fb0512008c2428e8726ba09d41ea846501c203ac074808d00c20e042f193b9042e075411887f10f014ee62c6937b0fb60a6c43e82330efe08ba9dac02309020a249da93b7a33639ea9dac465011a0a2401184851d0e4d7413a806102ea4ea606c873910d61f741ea93a587020f028fdc28900464d7424080eb0d8e4e948fd8e7b06920d7473151fb8046121433b867f0b660a2474380eb0d861b1c2f18c750b3247ea9d2c28900461214743935d04ea120423280eb011a0184363817501b21ce443587dd0eea4eb40ed859926f608349d48e7aa6bb008c242847d26ba0a248fb8e86a71b47fc2cc86491bf94e0613782791bf947de8fb8e1ea6bb0a248cd8e24a69300e41c0842f014e1cbc43587dd26914d0616485e3182d432e23e8e9c8513008c362828922ed3a3e036827d01d90a26011848105111df636290d51c9d12de362938c85130a2407c802308fa4e747558e31060a178c36186c7164d078e3ab877f0fda078a144c023268209cc18282890902432c74784b726da1b0c236935d1d4912de04b86c50d86008c2408429070e3a2c6828379084a10ac1fd8537011a382c9c0861b272a076c01f806107b601e438f872110f621f43b8877d0faa081c118822b074615c430285b7096d4e063628ea508da4e52747d0cb00460a2424093410d8611dc234938126ba025c36286c3090210a41c383790062009c86a8273011a018470a8e8f03b600fc1e880790e3e21ec37f8771002e45e408b82c702ca36aa9c0c6c52702008a865c6c500460a2424085490a96025c3618429070e0de4212842b268209cc0de808d00c2036439a873910f621ac39588010fba432c745803f274a382c8758e452766488c11b80a8a7670f6c24d50eb812e1b143618429070e009c21286cd04fa4cbc076810121d54e9614480970d8a1b0c011848108520e1c2a48379268209cc04681bd00c2036439c886b0fba432c9c9c59709ca368a865c06126920f041e885571d1d0a26011828921963a6401182892196119c9b6c6c52729432e362846f08d24e92144d34104e606f4046806101b21cdc43e87570efe1fb414490cb03c63a62865c28900460e0c75290cb25eb1b0c9ae52db84fa4962865c02307064d04139808d037a1b0c70581db1d4a37863198d0780c24db22cbc1bd011a37821c1c4851d490a269a08273011a06f403080d90e7221ac3ee873710fa1fb43bf8757060a008c29b86c50512078c68385970a92176c1c183c08bb70f542ab8eaa87071dfc0468015070608c42ed90ca8b2f4d04139808d037a018406c873710fa1d5c3bf87ed0512078c2cb806d0e7221ac3ee8305004603ac23e8eab07aa4bd41158233272633fe07080eb0535078e1828273037a023436186c70a0e4c9c2f1840904622654117842b0c2200440ec81e303c208cc37481790326028c8638cfd19fe015c06145978512186c9a08273011a06f403080d90e6e21f43f6877f0eae0c1433f86770b66165c680d21b23fd165e30d86770cfe16cc1828273037a023436186c70a0e4c9c2f18409046231d4117861103b6078c0f085971a02431a144c0230d860a2496d8eb3090a4d7296dd34104e602340de806101b21ce443587dd0e6e21f43bf875700461b1499393b301d60a142a483c107aa4eaa144d2db268209cc04681bd00c2036439c886b0eea1cdc43e877f060a008c29b82891c22)))) (q (q (ReplayFast.packedGroup 6 0x46c08c8d0d1d76434c115919f0c0a17948634d09811a1b1436186c7090611fc7558e7f1a123a2c71845dd860a1772243c40b04fa01b4011808d0d8a1b1c24392db037a466c08580ed0126025c4c68e751abe39ec0b79348a5b7466c243840b25b64ccc97a93ab1ce94c369868e7aa757008c36286c30d8e3a7c2a48ea521d638a41828c6f273f178c74c5333a5b64e7c9d58e74a5b7121c2058023011a018436283d526664b6c9a180d90e6e21f43f6934b1c4a3a1c740933d0a9243ac73d534b8e7221ac3ee873710fa1fb43ab840b0046023403086c51d22152487583c11cb2004c9a54e918046023475f8e331d224cf47565333890e102c13e806d0046023403086c50d864e7c9a180d90e6e21f43f693ab1c4a3a1c99e8e7b012e4cca9d5c487081609f4036802302da1b14363810b01da263437692e0a73f121c96dd2db0815121e8cd8486a67b0e0499b52f7a5ee38ca711c48509d136860de8e74890f121c73a8e23090e008c36286c30d8e3a94714830518b3187c63744879c46102c011808d00c20f5424381bd03764aec7438da1090239ec1c093bd0fde21ac3ee8c58890f388c9a18023011a018406c84870e6e21f43f6933d1d023a1c2408e7b07024ef299ec40b1c464d0c046806101b21cec42987bd0e7221ac3ee873710fa1dfc3ab848701c209f4036802327260c140bf801300224e14115858d04664cf29c9ce330902396639c886b0fba4e7c717448787aa388c205808d00c2036439c886b0fba121c99a8c59a7263962243c08d00c2036439b887d0eae122429b848707aa0384072840b04fa01b401186c50d861b1c9a8830525de31640be817f0dda3a5c0c98111022a0e1c6c9842700ba0e9c0a6539384fa01b416c821b0b1a0f1a711c023011a018436286c30d8e121424192bb1c4639d46828e291d3e3a64745c30504e6177663780d90bba1794375873710fa1d5c745817ea57706f40df8e809c470234030939301b24aec71182731cb1388e95d8e22a7274aec24183d5083e396295dc0e12576102a9c4d3170e7221ac3ee873710fa1d5c9bd9385051239ea8e9d1d301b1102e8cd840aa68f09c48bc4595a6ba3a02205c5950046102c8f493471ce94c3636286c3261a27aa9a3ce87272a380a205c40b0b2a39fc70180230d8a19fc33b86c308fe39d42d98d61a6d63a1a2cac40b0b2a11946b091e926da1b14232854908ee4eaa6b0cd6122d63afc23b93469ac311948f445958b2a102c6b081bd011a01848f4931101b21ce443587dd27264e249b653938d8a4eac2a44d6180461b1433f86770d8611f4242939d21964e4c70a45959ac247a49dd81bd011a01846b091e92622036498880230d8a19fc33b86c30b664d1c2ca936b8b324daa2cac73710fa1dfc3ab81bd0046023436286c30d8e3afc6868e39060a076c637817f045631b4375811b023218142ca90c69ac3102c6b09311268e19fc33b85b32776008c36286c7278a1664636830526c14f160de808d00c2036439b887d0eae008c36286c30d8e3afc6868ebb1c7211ec8cf830518de4c8e0bf85dd0bca1bac745c11b0232431a6b0c0eb037a102c0468061090611fc7558e151d3a0e0413b80d90e7221ac3ee83c90d864c5a205cd610816380c7458023264647a47438e75272b1b1433f86770d864e4e2cc85b326d7187c67453238046023424284811cea3a1c73d859907024dec9de91eb8fb6398e43e87ec8817102c6b0c46508d211b48f48ea488173a2c20591e9262247a404681bd00c2036439c886b0fba35849c98e0a884b025c2124d6180c20f54991440b837a3a2c0468061090a120498880d90e7221ac3ee840b1c16398c708440b811a06f403080d90e6e21f43f6877f0902008c8f583d507063a646b0840b0bc638a28f5c08d037a018406c873710fa1fb43bf873510f61c7c2428481004647ac74c8d61272a101a8f5c08d037a018406c873910d61f7439b887d0eae008c8f5830526cb4dac0bf51eb811a06f49b28e389d1747ac7458e74a78711ac74f4e8b9d1647ac8f49346a783018406c873510f61c7c03c800322e94efe08581cc9d1747ac7458e74a77b4cdc7124e8ba3d601840118e8b268d4eee70b93b98dda386a983c36f03953a2e0de8465011a120c74c8e0b04ee036439b887d0eae1dfc3f68d61080e4c9c7144d6184ee0384072808d085610b42178e8b1ac201647149307017d4e56030800500f147ae046806108d20f548f591e926224ee474081bf27294ee68f591e926220f54234808d00c206f49cac0d90e7221ac3ee932387820f1c1bc8381275a486c75951eb87aa11a4046806123d63a0470181bf272a3a1c988859926454e560758469011a018436184831cf64e5498b937aa72b1f74435873901b209c471251eb88d212240468061037a47ac988848701b21ce443587dd0e6e21f43ab873510f620040de80e101ca0f542348023011a018436286c307820de4009842702f610ac0c9849b23ff152c0e651eb890606f41ea8469011a018420f80d90fe309cc3bec2771bf1107e03087370e7221f443587570fba0f04144c1bd00460234009838102fe0c14717402380460a2420f80f701f24d748cd877c883f1fc420f86c5272a008a5b9d25b1d0d1fc620f82890fe23a1c5b9919b23d52dce20f82891ce91fc614487f1083e496c73a441f8046) (ReplayFast.packedGroup 6 0x4540c9862b0456364c9d08233046e01746b78d05820602ea680c677051219fc2d980230d8a1b0c6808d611c0534066fc8023083e0a2433b867f0b66205c04680612622036439c886b0eea1b143638e392486166419b8c6c8bb719dc33f85b30d8a1b0c70a936b1d750a2620f88170816023436182891c46340497d8d531a0a176c7014d05811a018406c873710fa1dfc3ab841f1c46177401186c50d8e0c144c6817f02fa00440c9822b046608dc11a938f1a09354e20f8817011a102c68092fb0512388c36185db1c29340620f8817051238a240bc1bd26ba4aea144c289102e102c97d85dd0046023403086c50d8e036439b887d0eae1dfc6808e03060a26340bf817d0022064c1158233046e08d4682cd5324223752680c73910d61dd423f80610d864a0a40bc41f00461b1436384871cfd0a26011808d00c21b14361881708fe4da471281bd01b2340439b83cb07a221f471387570fda434c14486391c5e037c203842b094d205e20f8e308bbb102c01185dd102e31667228d5d1bfa4e5472a48178bba0cac20f840b1c9e186c23f8b728bbb102c722840b1c7a06f404680610bba395413d80d90e6e21f43f6841f1c9e1b1487590d51d211776205841f1c9e11fc97a840b1c7a06f4046806126b6036439b887d0eae39142058e3d037a008c0468e1f259e3a5c0bf817d07a2044408a81931c8235ec02e84db0299107e20f846508d211b4752925b08d24f0c01186c50d8e39d424393a2883f205c2ee841f0c923a9240bc40b083e39122eec41f0d8e1774143834d102e0b4c72e48178816391492d86c7050e0d34163808d00c212147058e9f04d606fc06c92411c51177620f840b0046023403086c50d861b1c40b8c5925ea4c6c24284832576341474c8e9f1cea17747144c59883e368420f881718b202343618de11c0609ac2ed8e249bc30234030841f102e09b406c873710fa1d5c62c80230d8618cc6f0830502fe00446838e0a9bc3107c7144c59811a018436180eb090a4aec7058e7504ee036439c886b0eea4c5c705806123ce38a240bc40b1c89176e0ed8de0883f102c01186c50cfe19dc361841f0bb6357410085b30c924dac6fe45db8816107c0118c591ce2107c011840b102d107e20f86c326e6107c97a85db037a4eda2edc3d50816023403085db25f63a7606c87350e7221ec435871f0fba4e3403c4e97811a018420592fb01b21ce443587dd0e6e21f43ab8023259e4d922edc40b0bb63a5c9ad826b1c053a5e20f83d51a0302343618df925024f022edc40b1c3d107e20580230bb6107c6ae8c591a0239c60de8e709a03008c20585db083e357440bcc5926860f54046806101b21cd439b887b10fa1c7c3ab88171a020c14738c6491d0d3406011808d00c205fc000807898b31b1436186c7259e316472a48179c3e192471c441f8bb603ac3638485083e4aec9da91c2883f12142ed80eb0cee1b1c340925f083d176e1ea840b0bb6432c40b81bd1d0e192471e80611bfa3a5c2cc8700902f102c2ed90cb01d6023403086c701b23a7439c886b0eea34041a68201058e491440b4d018816176c8658e9d011a018406c86770cfe16cc1ea919f22d6385c7018e1b09020c147388d00a33f102c865916b2772380a8b5c08d00c2036439b887d0eae1cd443d871f004605b49e080790b32000474392e102fd43ae71e86ed1ca9432e988938104013a7620584890bb647dc71c45db81d60f5403086c30d8e12142ed80d3037e4aec70b834d058e4de471945db8816176c74e926504e237f274ec5db01d61b1c20f834d058e120c046806101b21ce443587751d3a4a147084e9d811a01849d445db81d60f54205808d0bb51f6638f887b0fb20f0274bc0eb0d8e0d3416391d91bf9176e3618e1f1bf209ac98b93c0890f0c1458f441f87aa107c24180eb0816023403086c325f64e2406c441f8906102c04680611c3e3894136841f01b1102e205827d090e11942ed8e9724b245ac9b68e9e9d2f176c232827d08de11d4745932f23d21c4a745c6c51d6a3aac87585488bb71194362846908ce4f0c2a490eb1d31121e24385db037a466c9ac92ba8bb7466c2ed8487081609f403680231cb2496474e93ab1d2e3a2a74ece7f1d0e043c997930d01d93a5e36286c71d2d3a2e9878e389cb3432c72c93451ce939667528e2388fe3a722edc487081609f404686c70bb60d3416382e31c4647a41008e59022e4cd497b932d04ea4732711c5db081609f4363834d05c6121c011808d00c23424100933525ee11f42408e311d5609d47114e598bb6102c13e86c7069a0b8c2438023011a01846d58d99265e09d46d38e2381b24cf473187369a1319dc3408e228bb7121c205827d0046023403086c51a1249649a180d90e6e1ce443e886b0fda1f74745919f26963a442a490eb1cb2176c1c0933d2761467e205827d090e342492c806d00461b1436393511d2f0c144c686ed01da043c75d4d09890e02340308d091a1a4d0c06c8e971cfe11f47404e978e6e21f43f684871a1a008c04693931d2211f4240939d267a3aaa686c48508fe3ad2684c487081609f4011808d00c234249a180d90e6e21f43f68d0d1d17389473f8e87265e4cf473d4d0d811a018406c873710fa1dfc3ab80e1090e102c13e806d00461b1436186c726a20c1463792ef02fe1bb43758e970022)) (q (ReplayFast.packedGroup 6 0x1be144806f0046063423e939d09023aac2f18e3080df19dc14480eb00461a04037932f18b101be0118487083e4c44072818d0d8a1b1c1c191730322044408f806f01e24d4c6ea85e3237235921c1c02326710a2623280e901ca107c01180610d8a1b1c07c82890706121c6b092f91a1a45cc0c8802f0222047c7148da31b0a023c0b380d925321ce41638e3a9ac3008c1448383090e107c9888d608707008c0c6838309024e7c7144d6181f2119407280610d8a1b1c68691730322044408f8e291c16368c6c2808f0592059c8e8406f88ca008c0c6806100de023c06c873910d61d246b085e31c22369c7118d889ac301846d88d931c46386a037c46500c201bc7178df91b32024416480d923aa48f2686c0231b890a2607580e901ca107c011818d0d8a1b1c6869173032200bc08f92f91ac2085c2c68e41090238dc1ea80f908ca01841448e2f1b4e3624047803b02ce45ba720c41f1bc234326b0c6c701ca1b140c8811f022245cc011818d1bc212046b08e37838236c46d38da18bc636626b0d2f901f21194011818d00c236846a9808f01b21ce443587491ac201842cc8db11b26388e164923a9b4303e4232806105123acc7088e2f1b4e36240ed808f1b4137868b992fc9bab46e46b74da18592059c8e74d539c7216646fc4d0d804637440c692511a0b1204629c02325191f6606c873910d61f749bf441f80461b1436382810bb633a420f8dc11cfe02540c880252706008c6a58dc10d8a1b1c04a8191023e36040b3927b00c211942418e7b1cea0e043ec441f8d860a0431c85db004619dc340848518a6107c62cc7f11b99314e0118485090e119407480e50bb633a403086c50d8e38a46e2808f04e645cc0c880d91b46044408f87391b0a21ac0b3874902b631641648e0a883f008c24284830cee1a0420f8dcb0fe345cc274441f8fe2008c242848708ca03a407285db19d20a0403086c50d8e107c8b98191005e044408f82170b1a4dec14487df04e6214c6cc8d770e964cfa20fc023090a121c23285db19d20a046dc8273083d1fc60118485090e120c23280e50bb633a436286c70fe238447178dcb04ee023c62947f18046121424384650fe20e0404883d50bb633a4030919c99d3008c07880f91ad246e46e64c6da67e362a62cc02300c21b143638dc522e606446d1802f0222047c6c2816702b60b1c94c4c53a2e606446d381111a1526360118db922e6366436286c7012a064408f8d7702ce00ec0c68061090638bc71484050fb30f543ec80768e23468438f45db88fe47a2243c1c1038a36b48b98dce883f1b0c98b828980c20244388937a8047008c14480ef01ee03e420f8487270e393c0498c59096f0a1c23f919722d1121e8cd841f896e008c14480f701e203e420f85db0d8a1b0c2438d5f1d0e23cc9238e7a9313380c74386c50cfe19dc36185b31cea166467444878d8e1b140118487096f0a2407c841f1c7212dc9b08e248bb71b1433f86770d861b1c7278e7f1d7638c418286ed18de3ad42f1862b1d5631b42408e8b0b65107e20f847f23d20a2407b86c70d8a008c70f84871c7916568d487da883f0a2407c80230d8a1b1c73f84871c61102e14090e11ccd0a26011840b0bb6102c144846524b5102e144841f08164c4c2ca48178326072a205c40b060a1b1c01186c5163d1cf611b8b8a8c7b4bcc62945dda3563952205c2891c5211d49d18e328513008c144840b0bb7080436286c30c3e2d8a205c6c305120a1c20f86c7069a177420582690bb6493c163808d1c2a0b8c6d58117037647322edc5dd081609a414486c7050e0d34163841f011a018436191790ef2209439e80d9037e343431c440b883e0a249388e308513177420f840b0046023403088172636036439b887d0eae1dfc14485db1a0a39d472c931b102e023436286c30d8e0c14637898d02fe05f431e8011022a064c1158233046e08d4911939f131134162ed8289083e205c04680610bba102c98d80d90e6e21f43f6873510f61cac01186c50d86341473f8e87267a39ec04b88f308f64c846af4d058bb60a2420f8817011a01842ee840b2636036439c886b0fba1cdc43e877f0eae008c36286c30d8e0c14637898d02fe05f40098011022a064c1158233046e08d431e89890c560f224c4cd931ade37d402d8d048c7b1b1c36286c318de187c75d45db9c52107c7188e25051238e440b808d00c21774205931b01b21cdc43e87ed0d8a43543768e908513107c40b808d00c2177420582892636036439b887d0efe1d5c36182850bb6262473f847f0c7a16342d28e75264a3a124c4c285083e008c04686c50d8e0c144c6817f02fa004408a8193045608cc11b823526fa362c6b48def25ea016c07080ba8bb70a143618e3108fe18f42c685a51c524c9471b4289883e205c2ee808d00c20a2498880d90e6e1ce443e886b0eae1dfc3ba85db1aa639d4011841f1cb24c4440b808d0d8a1b0c363830518de05fc008822b046e488c4c48d61a46a386a4c4c41f102e0234011830502fe044436386c5131201848bc91e7058e18940b2934c9aa7176c7144d0184660a422edc41f102e023403082892622036439c886b0eea1cdc43e877f0eae1cd443d871f0bba008c2ed8d011aa60c147018e870b32479a6a9c6770cfe16cc011808d0d8a1b0c3638c6f131a05fc0be8c6d0022) (q (ReplayFast.packedGroup 6 0x1c0447983d51b99107e03786c3050e4dd2068c6c50d8e034404a8191003a00bc0ae806f0046063420f874b2372469c9d388f0883f01bc8b98287243903460118db50046372c110806f0d861b1c1c18db9050e0d3416380d10ef218e431a882508fe16343f08dcd26f63712110c06f0442107c25b87f10c4334346ae441f883e01ba25bc221012e1b1436186c7096e0644018842901d61d1225bc22102ba01bc01180611b6a37146dd826b0e26080423b8599263108860378221083f18848cd8d70844301bc20f86c705060d34171834900da1b1438480d70e9202548cc925703261fc46ae91b9038e03b425b8771044209a46bb8e31131a059c5144221819e008c0c68d7b1c3e356c7228e4f0076059c11083d525911dc66cd82691b311d2636183831a1218e2384c06f083e1b1c141834900da01843628771012a46640c892570222071c07684650e921c2406c474980de1b1c141834d05a60b1c030873910d61d245b992cb02b52dce03786c705060d3416980231b3d1fc68cd806e8ee301bc20f86c705060d3416980231b7d107e03786830cee107c31091731ae24b04974835d05d9188607b806f00464a7a20fc06f083e099c310917324391886363806f04ce0d240118db504d64a2c6dd441f883e01bc011818d0ee218841004771883e119492d806e883f107c384c08f012238ba20fc023031a0574037841f0e8a0a1c3a5820100c2036439a887b0e3e1fc42f187091c211d168b9921d00dd107e037832b0046372c6da841f08ca11cc5b9441f8046372c048806f00c21b1c06c8739070636e443582870eea485c1a6415d80de008c34186770d8e09fc1a4834d06ba4a4c176406f8046018436286c30d8e01bc20f8dc11c7a352c04a9173032235c40188111023e057473d842908ca120c23d84811c4a4d0c7438e81011e070c63680d882bb008c20f8d4b1b821b1436380950322047c6c0816702220094017806f1ae20634048815d1c06389462c85e31d0e0a143b8874503863a04629c48525e91d16030874501b11dc62378e748e8b018439c886b0e924cc40ad415d8122008c20f8d4b1b821b1436380950322047c6c081672332064c0378d7124f6487c390887d0e5a05740e18e8126ba46e46af842f014d0576037841f0046352c6e086c50d8e02540c8811f1b02059c6b8921f0e3e21ec3a2811100c2057220fc06f0046107c3b88c591a1a341c36186c5012e008c33b86c70d02314c6828dc498a71b0c36280970cee1b1c3408d8518a635d2636c0610e7221ac3a4864918da36aa6bac02300c235d26c2c02300c245cc6bacdbb237e374407b847701b21ce443587dd1aea4a749d64d75804637446dd847b238d343624192f48ee3107c01187711a0f121c2408d8a8ee301bc9ad86c5083e025c01186c70ee239146e28e0b01ee45cc0c8811f1b091dc6037841f0d861b1404b86770d8e1a043b88d05a2e6314e0c88031085212042744771a6b61c4c01180611ba236ec6da921508ee03dc68293ad070e370c1e893c10e02003410347138d86008c0308483275a00c41c3915d1b8636ec6e28db51b7200fc1e880f700f21c7c43d87712505107e20f806f004606341c191731ae238dc97c83830d8a1b1c04a8191023e04448b98713004606340308c530122036439c886b0e9233a468385e3267e364a683c061267e35da674cda11b61314e0308e2f1b4e3624047816723291d2e7258e1f0bc6395220fc41f25ea107c6c5806f19d2343404a91731ae21b143638191023e04449ad80611b1a341c6fc8d971aea3844047816702ba1d143a5887b10a61c7c39d8c5301b1341e20f86c31a0e18ca6b0cae7065e2b92683c6c51b1a01bc6748d0d012a45cc6b886c70322047c088935b00c216346b091e7011e076c3bc8d07104a1c9c3a68c531b4e0b240b04c538d8a119c86a8c529b1b01bc6748d0d012a45cc6b886c50d8e064408f935b00c236346fc92791b2e35d470b808f02ce49848dd4d8d80de107c6748d0d012a45cc6b886c50d8e064408f935b1ac236b46c68e149b5b1b0c3194d859b4637846c24d8d83b6023c030858d1a0e479c23887791b5a363441282c902ce47826b0cd771bc23662674c41f25ea107c67491731b1601bc6b886c50d8e02540c8811f26b635847088e159b4e36246f0c2c902ce46326c5c0230d8a45dc2434d71a3724e1a6b0c38108de02449ad86c50d8e02540c8811f022245cc03080d90e6a1cdc39c887b10fa21ac38f87030e921dd43f88d611b2e4cfc6ba4d618d8a1b1c04a8191023e04448b9806103b6005c01d8d71059245e23f8c6c50d8e02540c8811f22e635dc6cc87f11bf133a620f80231b964bd403780231b761b148bb80231b6a36e40ed846f012209b407b80610d86121c9b74c59a5f64c6c70f4c5399d238546d58d8b0fe3059c90f441f80de12146f08023090a121c23f8ce908ca01846dd8dcb1b9a3714136809127510a261c0919c80df008c0c680610d8a1b0c363841f00de37046a58e87012a064493d8031023e36040b38289011e09d42f18e7b085239d4232847b090233a473f8e8107aa070c8b742899c4a01be03786c522ee19dc20f86810fe2314a037c28900de03ac074841f18b245cc36286c701ca064401786830cee4a646b082ea9bab023c8e64d6181d6438262cc023031a37346e8932f24a1) (ReplayFast.packedGroup 6 0x102e86a871284570cbc205408180de1264181841f0bba1b1486a822b0e260414034808084574d6c0de808d1caa386c75d806508ce03ec06c873710fa1d5c3bf80231a8a04140de808d1c724b840ed822b046608dc6b7920124ea064c2f28d92883f02340de935b083e1b1486a85d924721b1486a8713159a01a4239834f037a023411080650c9235a42018dee8e27008c8e445d98cfe19dc96785b323f5107e1a786c521aa008c6a28e551d762b3423380fb1bea1cec11a8e388607126418193291d65100e11f80f322e108060118200860701bc0118713060634746fc85d90e12100a181c06f09321c4c39e8473083e177c181441f80ca01bc389849926b606f404684031aae03cc20f80d88e7b008c36886c50d9a1b1c6a28e3925c23afc566850504ba37d411a8b8a8e27008c6918e1f0e26176239dce1b00ca45c239cc305011a1dfc0f1822b046e35ba2eed35b0d8a1b0c363874b1bfa387c96785dd1caa26446378c550662078c43e8773248a391224cc06f26b606f40468023093234dc7088e2f00ca076c18285df096d150607d846b01b112de7178e4b0da21b1436686c704c2359411b80f3171608ac3bf887d0e6e036429e8ead21aa3aac2348e98893301bc362849921aa150438984030bbe1b1486a802321ae0c1436286c7163d100e182806f26b606f404686d10d8a1b3436186c704c21ce425b823701e62e2c4978b8f0a0a100c70b80d903b64b9239cc0230d8a1b1c86b873d1a1d1c4e18286c521aa008c36886cd0d8e348c7288505159a09746ee8b8b0472356c384c04d21fd150636290d526b606f40118d1f1c3e37e4719806508e214142ef80231a3e1b1486a8e33021a02346ab80f301b21cec42988230e1207342a585408e1347f487946e98e76036224cc06f093218842ec468188ce48ba310c4850d8a45da2ecc5df0bb1179608a81788bbf0134034917c8bb31b4436786c50d9a1b1c130845f0bb20c1425b85df1c9e3ad411b8505171512de36886cd04c21b143638d5b1ad6141425b8b8a8bbf1b14363842f1712318411b85051ca1176636886cd04c21b1470f8d571c6638c4282842f173e12de5668d5089334d6c0de808d0046347469d8d1f1a46019407d8467060a076c06c873710fa1d5c3bf822b046608dc11a8d0f1a32024c02b927501fe344405d8115032605e2214c06525cd102e36286c30d8e305c6088401181d0fbe087838388fa03b2181c0231a8a08063768d3c82bb480c054406f8cfe19dc36186c700de057499c81bd1cf6380c7128e870bc616cc73a89890b3205d463a415d82ba370498e848682bb4c7495d40818706072a037c15d01024ce433b80230cfe1b0c36385b300de34a473d8e031cea3a1c03481070b32178c205898880df19dc040867f0b66057499c868300de0bc43638305040238446d38eb324360b2460a420182ba020499c83050d0619dc03782f125fa08041f7847d06050fbe08380690d8a1524278808486070c1410086c50d8e0fbc1818c1087df19dc33f85b30d861b1c1f78e1b0bc64a1c700836f18a90fbe36186c70592368c6d88ce924dd0c0e07080e90cee19fc2d986cf0d9a1b0c3638c17182a178c2008e1b1d4a303c2c9845f08b23b0c02683ee8403008c36186c71a3a344c9a08d4482bb020499c86830cee01bc1788e251c5e37e46cc82c91c72340c362867f0cee1b0c3638e290b66354c60a8c3d189a0c0c28386e90bbe1764863408180de19dc340931d09d101be100806f26720204035815d0237046c87e415d80d61a0c33b815c881731d40b88add070747f403f4081804619fc33b86c30d8e34746948d371a8a0c142f185b324de34c2037d1e9021601ac01186830cee01bc68a808102bb0dbc1748119a4aa0592037c4850216008c08c806f1a7a02041b78e6a8233042c0118d37273602060e990fd09e20202037d1ed08ca0804035815d237e1414037887d0e6e1f6c41080d9023215042a590f5023747f48af41198a0a47b423285db004634ec698838107061502037c50508ca176c03587ed085201bc73f8e750702101c21782211abd01be232848508521fb43bf87570a0a042c2ed86c50d861b1c1829327081601bc637817f02fa101c11986050dd6179408d8119032610bc9008cfd218d10a63bf87570a0a008c68e8d2919f6076c182932304610e0e24c83c0840301ac0ae91bf00461b1468f8e2f1bf201941008e3908e6107c06c838326a9107e7178e3908e637e4032873910d61f7420f4383a1aa0e0c718441f9c520e046a983c8810f014c043420180d647a471785db1c62119c6fc80650046347c0ae91bf090a080406c838381ea355c110c04d22f908067178e29070236e4719850508ce008c68f91bf0e6e21f43f68407085a10bc7138d5700a645f20aec15d04e609c4701415d8efa3892068c281053d01be115801103b605fc70885051c2d008e037919b01a2008c310806e81a301bc06887f12372469c0ae88f1232635420aec02300de1fc46ae80d1012a0a0c03691990d8e0d241a681c701da121417182211b36070c72840d180de008c3638283069a0b8c11091c518a60e0a011c06f0d8a1b0c36380d1012e008c8b98191006210a4075921c8047008c6dc815d004636d40688dc50442035406380d300de0634030867f0cee107c10085b3242a2c9457991e7234e))))) (q (q (q (ReplayFast.packedGroup 6 0x46343ba816710d63db43c09275046608b22aac27700ca02343bc85548d030d3c17a4555837a09dc04990391f5a3b9407b918d01fe40f40b38f79035a015493a80bd0c2e12343a58555039e157c2b1845909b60552246c55903990c4e39e831309fe1a04396901520223b8c7e98f4904da023c182806101ee06f411b822f0efe1e1443e88250e6e1cc406c93970eaa40c424690d5205d1d5607b806104da14f406c472d85921cb47d146818e7a1a0439e8313011a06f43aa901520223b8c7d58f4904da0c140308117046e1df411747bf8ab2073a3aac1bd011a019413b875520723ec418281db0f7b045c3ddc2310efb472c3c0475584ee019404687550ef30c140ed82310f0221ac3ba91788eab09dc0de8fad1dca03dc8c6903d02ce3de42aa87790ab21d540e94779a09a03dc3bc455584ee06f4046836b0ef21554826477984ee14f42cb477183621d1626c81548e7b409c82b8fe520823bf47dd8f6100ca09ac04681db01ee06ec08b8039046e08b43c0877f10d621f438387230e6e005c03c80d90e770ee484743138e7a0c4c340cfd31fb63cf47eb806504ee022c11b928e86271cf4340808d037a1cec0de808d04ee0c4c81c8fb1060a076c08b817f0c7b1ce4118431384ee06f40468313069e18f407b83190e8a46340b3836b1ef21d2c2aac7710ab215543a4477180ca119424291d32092166482845559c5a09dc37081b10aaa1d56086904b0b2e11a4824474b9ef22c44290851d098e12ec0d8814e8c7b06f40468ee51dae0c14980811725aa05fa189c31304ee01940de808d0e8a045c31e8ee51e9e03dc01c8559039e074c0c9810d02f6412c3ac87570eaa21ac43e887b0e461cdc395807901b2122c05347498a9212fc28f463d84ee01940de808d060a18f23a2c27700ca02347d68f35060a45e411b9209045d1cf639e8fd305923e8a39ec08d037a1cb439dd01520223eac7a4826d060a045c11b817f045e1ce695b875a8e5b06f4046806504ee0b247d88ed71f5a3cd407b830503b600e411b82310f021dfc3c2886b10fa209439187370e6201e406c80a907961194247842b1f861c4e08684a68d033f8483585db0d02407218cc27700ca06f4980831922f11a0613b8065037a023481e8fb7060a045c31ed17902fe4b4c3bc46218dae1b941bb43198eea21ac3dd43138626188428e8c1d065e304418c831d0dc61a1c2fc46218dc21b942fc83190d0a1484608832f1839176e2ec901c862730fc60f85210a3a0cbc34486e50626305a2ecc2c91f6d12de8cd807e88171f043fa440390f61d52115c08b01e608fc02180a4832321ac3b6877503ea16dc1034081802e4a6c3bc407f80fe020404a80230d8a1b1c0c88025003a457c69b8d29012246640d18193237245cc01186c51a46344c9198d0f1a2209b403181c100820804052872d10fa1cdc34080d91a7611c486a8d3c8403008c11b8d1e80ff01fc036808122e6025436286830cee1b1c0c8802f25320bac1b792be83c7098c0c6c101053d046e01883b480ff1b143638081012a064400e8025021645cc341867705e2008c08d807f1a51046e36286c7012a064400e8025021646e40b6818d22e6046c03f815d8046349a08dc10b06de01fc31e80230d9e1b3468e8d371a26347c16484010bc6046c6a285db08bd046e1158c1a8103020408d8dcb1b8a019c23786211b7637046df80231a2a04146dc8273237e01b4566807f1b66007401b804d00a608d424c8d4d1b86365407984310382057208dc11b0102078c71e80231a5204147128e7b00da1b4436786cd159a01fc6f1825d009e01348fe8053046a36046af87131ce5078e0118d29020a01b436886cd0805046e040806d0402046c10081050e760c14040862118b206f48df806d0da21b2c36686c7069e0ddc566808500fe097400f801d009e01348fe840b09321cf416393010f7e1ef43dc882510a621f43ae87f30f06078c7258d891aca35440ca8a9c83c706f436284b7264e43542ec81e3266e4d320f1c1e31caa37d40ec87388e7b01b433f867705f608642e485aa896f0c140de933b0a0a1bb49a6449980da0b640b2440b8402020403681050d961884368837700fe0134027801f010a0f2c566834f0e760c1462c81bd237e0a1410b82150932163416382d924d64c043dd87bf0f7a21ac41288530fba1d743c1933b081637ac0ec84b6881706f499384710a0a0f0c9a742018e760c1431080810d8a1b1c1008b1f0046314c86b42018046348c3628d450816080239dc0810c4201b40118d1f020a38bc70f86d10d9e1b34566807f04ba013c02691fd00a635dc6ab8d511c4e1c4e230819508622a7a310c08100da1b44366810b0c42100e2f28403021609f414d4621821609f42ee829e8bcb01b4028915e8bbb008c1b78d268bb3119c2398eba89331b1c47f4487a49608c2201d18904c50886028911c810302041108621267108860408dcb012201bc6e08db526b608846dd80231a2a1b4436686c7159a36cc6dc825d046a3582110cdc1090e36ec0328dcf262a008c68a8069069e2b346d9840304423532040c06f010239ec71e85d91d0e1264324935c8bb31b1424c848522ed12667408505004634a45668e3d1bc61b4436286cd1c4a097411a8aec883f1a84863430380d20144041408180de1b1424c830321aa020472592491d65) (ReplayFast.packedGroup 6 0x5e38780168e171c2c00b47078e0e005a381c703002d1bfe37f8016983b0c140de82730675306e0329346982f045c0319182982b01b494c4c118d2649fa607c05b22352f4608690e88843025c21040c38126030a05fc093017d085603682148847025c2114427812e109a2fac6c30be90876036821c843301b410c421780da085a10dc06d04350c5e36383168a371b1428d45f98d8617e228ec6c50a39147e362851e8a331b1428c408580d2021205ec093017902ee04980ba8183024c06044dd8d2e13722fbc6c30bed17ee36185fa8be71b0c2f9408380d2020a360c6950d810c76363831c862b1b1c18a4b9f812a42d20c5c0950315062604a8188831f02540c745218d8a14825c5c3fb096d2e2602990ee96d3008c6a2492f804634ea410c0231a6d1e160118d308eff008c69647578046348a39bc0231a311cd60118d108e47008c687417d8046350208cc28724cd03660be80d90232409a0fdd1150459046682081db1fca023482b826b231e3e2408c8f6101e608dc0208195255104668c78f891fca1eec77e9057208204640b2c1bf09ca424a08cc03b01ee04540ed808d04d60194272908f0e46424a06cc17d02321d5c06c8fdb202a40e47aa808d037a09dc18281db04621e14412875d104104ce88081fe81b304cc7eb90111dca03dc03281bd011a463c7bc826d00d60594017801d0e6e075c7fb903d09ca4124826937708ea413c06c86bf0e6a0bf40fd887b069e08cc3c982908eeb08cc0fb473781ee01940de808d0076045413684e520924134391c47501b245d439a873710f621f438f870300f20eec00b4133a31e09b404787751eda3f4c76d8f3d0076076c07b8237045a1e043c2886b104a1c8c3988a15014a04cc4974775a31e09b403581bd060a2da40b2826d011e0c140ed82310efe21f439b878110d61dd43838065037a044431e8b7301ee03648f38b89032a00ec00b83bf1ec52e267948039002e0efc7c84b739d9e06547644b69811e3d247ba8237022a0654117873902f11d5e0be87571fb6405481c827703b62a7e0358165003a0444093811d063a23ca3abc11902fa1d5c7eb8a9f1dc92c962bd8034953f03fc8088a9f069e40f456ec1d309e60bf254fc06b02ca04747bc803b003a03fc03281bd011a09b454ec0f701261394824904d08ea03648b88735046621ec05f871f00f20f541e8904b08a241124c6c7a10f1b21743c64757823205f44c68756942b03dc90f498d83b609b40358165005e00740888127023a0c74479898d1ed926460e284e51fd5263676d803b01ee076c047826d125e08b4119823503f63f324c4c45321b124be0ed8065011e1e0443587070e461dd400b807923ce0eec7f348ff81fe024c05e80bb0396214c30b832504b923ce07f8093060a18f40c980bd017607340e586170df614b419286e70d2e19c46c385f9142a2f423abc11902fa3b8c7e98305037a03fc0358165022204747ba87570f2b00ec07b8061011e0d3c0e581d3032605e43ac886b0e4601e42b1902b07aa40ba3abc03b0222007418281bd01ee018470780ff011e09b43ca81d91fe6214c0c981790eb21d5c435887d0e461cdc03c80d907961194247935f205d214e07f8093017a02ec0e681cb0c2e095c37d90c08f2b044400e8305011e09b404982310c7a1dfc0c9887d01761e5468048219042208e035816490430234088811d02f206547be4119823205f23fac61704b9064603281910f011fce047830504621e1441287310c7a0004052411980d604623f8c22d0efe1e1443e88250f2a1cc414880a5069e205a3f6c237046a3d0a31ec08f037a0c1431e81788f770134035917c8d03477c3bf417d82fa1a0481390571fca41047dd81db022e06ec046826b00ca177c7b080f3046e08b43bf887d0e6e03643dd87dd959a401a3ddc26b011a076c11b822d0f0221ac38380650086483400b8755877e423a340c6811fb6405481c8fb1011a06f4182811700ca09dc0ed82c90f751a0613685df0eaa1a047eb8fad037a045c164877d8efa1ef65668ff68efb0194984468184da023c0ed877d1f463cd418282310efe21f43ca8fb7046e03cc34082908efb0b240ed808f00ca09b43be8f3d046e482a3bec2c90382076c047806504da0c143de475584da01a48088fd31f563d2404781bd060a045c11b822f0f0a20943ae8179032a49cc7ba45418c2e1162189c1bd00ca0b24962417d862605f481390571fca410477e8fbb00ca09ac04681db01ee06ec3aa81671f1203fc2a04755822e06ec0ed808d04d601943aa8f8901fe45b41198b688eab045c0dd873d81ee01948d7921e8a8306b48b6848d0466424c116877f10fa1cdc3ca8541052242441a78563039d05f6189817d202a40447718fd31f56023c18281bd022e1cf40bf81790326023c13680ff0eb61d543bcc48d20611d563bf887d0e6e1d523adc08f012608c411781d90466483c7f9473d860a023c136875b10a61e0c118822f03aa076411991431fe5155629e91cc82fb0c4c03282770aaa0b247d18fb11dae3eb404681bd01ee0c140ed82310efe1e1443e88250e6e1d7406c846502fa13fc39e91771f891d2e0468193035a05e408a8f6a8e7b03dc06c84751f7d05f6046817f02fa044408a81931ed61cb602a814a8aab09dc03285551db63f6c7eb8fa301ee023c0ed81c122f2)) (q (ReplayFast.packedGroup 6 0x2fa54ec05704b202fc3098a3b051a29824c8c2c71c22383c16a87b91f563dd42ef8ee301ee059c01d87bd80ea462c60b472d8e5a40723c9c28706951cb62ef8ee301ee03647088e0f0e5a1ee47ba472d86be03fc0e581b30e5a3eac3bed181024e444c1a3472d807604540dd816700ea08be38f8145a37a48da06cc07f01b208bc0a28c528b371c743774437858e2a721dcc05b181e44641784165832a0bba0a2c07f01b208bc1dc8fd702ca3d3c3be9041058e1e4c0a28ee483bf04342524145807203cc0de808d1c5609ac03281450ee6089c90c872722fe01e423283cb03be3fdc3de80a70856122c389904a83bf00e407982270e4e01e43b9876b2432075c11f81f510e618341cd8493086e07763ff8880828b00e407981bd011a09ac03282c7040a082c0ea801103be07740eb8ff70f7a05147bc805b0b364b4490c872d0149166e3ba803901e6029439792311321051601c80f3011a38ac13580650b364b448fc92190e8646a491880a5014e05e40bd807904822194892880d1822051425883990999166e01c80f31c56264438f8721080648643a1817902f60294120886510fe449460881450962166a4c8c99100f11ef60c9819518de3de23c9c7bd01e609ac02181d7047e08143b991ad24321e4c052829103260d3c87e477da0820b9c7d682c7037a045c135877d0eee082a3bec2c701e609ac0de81170efa3b948c681671ef233a40eb8ff700b607543ba803901e633ec1a788630326029463a872e90c7073c275886299f703cc163829118c21e5a674c2050eef1ddc88481608efb09ac3be4c6f823a4c121dcc22f03b609ac0b2807f01b20b1c1dc8f3d046e08b43c0923f18350ee60ed826b077208c41168305046e3d820b2c22f00fe03640b28c53858e40e40ed905704e63f6c1828a9d84620ee63c0923f040905962ef822f00fe03640b28fd707723b92396c233225d0ee613580f70e5a03fc82081bd011a38b403282c700fe1ee47bc811500760ee40ea81d71fee015c81e8c6f18a631b40e9834f153931be02b80ff01ee31bc8fc8c75a46201e41e5858d0b7e413c35f85d298df03dc4c880790e4e1e6463681d3069e1dd41484c6d8ab2158c826846b209526461de90488b371f3c2cd904891ff12ac4c484a6877338b43dc8f79007603dc1358065040a1dcc113872722fe01e438183b920911ee602a81ad11fd1cb682081bd058e3eb48c681671ef206b439682b70d5e0bc20b2c22f0bbe01fc0b280d88f2b08c490387b88e771abc174416583b6023c1358065058e1e5477e8fe501ee306c3b98227247e481c393822d046649d47c4811500762854381807902ce3eec39d816523f11e56163879503b6023c135806518361dcc113923f240e1c9c118822d060a08cc76d927501ee3db401d807918da26448fc4c6d81fe11941e5848f26be3fa2630d1d702c11e560ed826b18361dcc1139207046208b418282331db63e8c93a80f7038247840b38f6c85df045431e42e785ce19f4177475ba3de0f0a117c07f01b20b1c7e990272022405418282730eb63d2411b80f3045e1e043c192e324624bc43988c1d069e1e54771803910e602940c981cb021a40bc249807898b3045c0b047959e9203cc80882371fa62b3487e8ff3032607643f9475ba04e404480a807f01b20b1c2ef8ee31fa606f4182875b0f2a06b47ba47959fa60c140de87950eb703fc13981cb0eb60d3c3c192f106751e567e9811501fe06f4139830503261e5496b4555838a1552004c091001107ee13481fa8fe709cc3f94c5580ca45d2629c06523a5313634e926c987b02449c54c1f84d64dda380c0670e0118f6139863c911f023c961488b81f24eca444c0912679165e13b8596910f11c48f1488580b6445a441c10b03a121f6083918890f711a49c2487381164e5a435c271241921a601190d690c7016c0aa407980c201e203ac06100e901ee030807a80ef018403b407d80c201f22c4c68f0b1105e60468178840b019410240a9811602a2116c08f045905ee046817a82ff02340bf43c580ce0f121e1c0670785029604580a48813024420443c180ce0f021e4c06707910f1e03383c684130194104420d80ca0832103c065040d082e032820a82c3018c0b0415f80c6057a0adc06302b5101e0488406814f022c053485d892a42b2161c69305850b0634982c0858b1a4c16244d38d22134a268c69109a1133e34884ce857f1a4c15f4231811e08c2206c0910819133634884cc845f023c117458b8d1e162a2c2c68f0b09161e3478586909b01ac8ee484990e6218a3f3c8730fcd1ea643987a8907321cc41c4831910621a2387c8830e1d1fe644187f88f13220c3c4476191061d82383c86b0e0d1db6435876c8fd721ec98f46ff90f61bfa3e6c87b0fd51f2e3e687ca8f6f1f343db47a58f9a1e923c8c7cd0f211da63e687688ea71f343a9482f906220ba40ec8311039204641888108fff20c43ff476790621d9a1c2c85d0709211642e884c9077217442247fd90ba1ff23f4c85d0fd1209642e883a8f9f223c3e74807911e21223e0c7c1100d1f5e3e087d68edf20943b7470390fa1c0a3eac87d0fa91dae43e876a8d93222c364488191121b22434c8810d91219e44386c890cb2214364466b90d219aa42fc8670cd51f46432866a8f9f217c33543858fa20e12387c7cf0709) (q (ReplayFast.packedGroup 6 0xb1c688822f00f534461af8e49079634440c981b306fe34b447f4d1181fe072a47fc0ff11fd214e1af80ff0126214c82e49898d7e1752429c0f904e2019403a871f108e1fac07388528e7b177c41080d9131240447168ee50e7a1ee47bc4d05845e4c0a39ecfd7022a09647d681bb02ce1cf212cc35f01fe072c0d9877c84af096412b86e6931303fc4c4436186c21b9a680d22b10fd318626d8d0502a12a7601983b0942b00141e041e98c2607a24c4c98903b609a42ef882101b20cac0c88dc91db60d7c0e587b9032606cc7b6877d00763e8c0b38113153a285438f87211bb21d0c118922d028126260038fd290a7119423680ed050e418a3f6c59320b51efe143863a84bf34041bf41fb8376045c63041918322097c00380d90fda037c08680f703b609a40fd90831eb608dc01c822d0f024b8c918873100f2124c43941fb90a603dc0ed8269011e0cac1af92df108e1cac38f87bf046e00e443981fb00f2182424983531d4e347a3dfc1db00ca3d9479a81bb022e1efc18083488f7f023c1188783240e46d4968817908d6064c3df8f6690a7076c13489891eb608dc4298dd90459262607b826906be211c38f88531e523d9401d807907aa3d8a429c71f0e5603dc11b803910e6029403c819509263e5a423c1db235a37641028231058e210e18083448fdb064412f800701b21fb407b81db04d21e7c7ad87f183b60194047835f25be074c79a81bb0ac615647b28f6708d645fc11392e31a211fb606c819104be001c0ed879f1e521fb41638c1b044e1c9c50a8f5b02ce0b5479a47ed800e076c12f80d90f3e06446988f5a8f3f03dc134808f046e00e43f8473989b60eda1bfc1790e7208c20c8c25f01ee001c0ed808f01b203fc3f6837f1a3a03fc07b802303b60194134808f06563e1408a81671f6e397c73081912002015c68a8853036a210c0e9854b0ac615642b29083210a1b9c0df846b04b2314c3f580bf0f3e41c2421c057011e0d3c0fd82331a8a0b9427081328f3f2004215888a8b3b01e48c38c1a86ff03fc07b806504d2023c1af81d3039614bc0d681b30b3a1df43cf805706fd1e7e07f80230076059c6d285630ab215947e18fc50dce06fc2358c531f7a47e41ed870fa46201e21bfc0ff0046361c7b585630aca3e5c373837f0856361c2a58023037615642b28f990dce11ac22b87eb1f1a2004445459d86be076c1348d3d01fe0d7c0e581ad03a6158c07b832b1312045401d816700f235041ed859d07aa08d4804459d83b60194134808f10d608b43c085bf247e1c1c102857307761a8c324859d1086211c387871b0f3d350675381912015262607b8f711f2e00f403c83d51f211f3e0a087cf02851fb63f689891a81351668288229313015c54e802303b60194134808f1cbe39843dc88531f0a064c4c44d418fda400454ec0f704d208d468147ed81fe076c134835f0396064c0d687ed153a34f638f91ad1bb234461028d11046134ee34a82f8953b03fc54e81cb036606b40e9852f004628546c38d338aca1b9a3f6c1db00ca09a404787ed046a3dc46f48989822a285401d871f0e4246b46ec86ff0e86081490282310ae605040a186a3060e1f3e60884b30f9e1e6a3f6c0f703b609a4681822d1ee21e049188a1484bf001c06c898904be03cc7648f5b03b609a41af8acd0fda08b43c0838ba47e34f212fc1db04d2023c12f8ec9046e0e2a12fc32b020a34cc12f8c6f80a243c212fc1db04d2097c3f68e5f1eb631bc8004d33820a076c134832b159a494c3f68193045a4b8c39890f1006e013c0528f291ac63d0c08a8190931303644c480fb0bbe3c2477980ff06be489a4c4c0ff01b2001c19585df104234d469987b91d9e04540c88edf00ae34ec11980bf1de6345469a882101fe0d7c0e989891e12350476b877d85aa1df26a0c35f03b60194134808f03761564785846b22fe089c69ec205058e0bd269dc1db04d2023c1c5c22d03f61e041a7923f040a0b1c17a8ef286ff096405f419183b60194134808f046a0e2c023886b045a06443c0876d247e1c1c0fa81f3040a15cc30382a50d460d4c3e2883710c20dfc2c24d3786f60f0a698c35f05e934b618080eb068934a622980be9a4f185412e4d238376045c91b4c6f845a1e043b6804318dd347e3e586c884bf023c1c581fb046e3d0a12dc25f0dc6096a68ed275035a08cc0fd834f039507a60fb81e90bf1346630388309a2b015c07f8257036602ea689c6130dcd344618091a49a1f44142c44d0d9836464460b4d09822a06ec91b4d0787aa40aa682c02f03fd340e0ec803d045a4e4403a4d0186020d1a67ec61504c133ee02181d918eb0294953822c90c70b5417a438b811e08d40ec81fa800f03641c58006891f475c91b40079e9203cc11b8269011e0cac63a8ff3091e3dd40ca8041014a1cbc39592311bb208b40038acd1dc601d40b38fab09ca40c481581bf08ea1faa247d01d06563d2463a8ff301e608dc134808f06be4b7c5668fab1dc6018c0dd803919f60434817886303260294397872b24621fac247807899f700e403180f3046e09a404781cb03a6064c052872f0e5648c43f58079091e158c8174c7581e608dc7068269011e010c0ec822d03f61e043b68c6f83ea181c4c8c6c90e5b1f2c1a9438b8e5a03644c8901c87130e2c1c4868a98a7015c12c8c0f88ae) (ReplayFast.packedGroup 6 0x1c18c8157000206f41278f61007201d438f8721235a376490c8743183608c411682c702de05cc11c918f014e1bfc8038f8908560de40a184c9072a423402f83b4849f06f473b827103b6023c032824f24ea3e2408a803b00ea1c7c39091ad1bb21bfc3a18c1b240a08c42b986a3060e05bc0a184b30cd61c6c1664001800e07dc214831904e2076c047806500020efc1188305060e39dc7b0803900ea1c7c39091ad0fd648643a18c1b240a0b1c351825f231e3e2212fc40304bd0efe138808f00ca1e049039231247e4b4403a807d240a00e41de8f628003001c0fb8429000209c412783be896b184c2fc43bf84e2076c047806524ea3e2408a803b00ea1c7c8d687eb0dfe1d54902400184e2076c0478065060a000411881930f02481c9509231247e4b44981807d240a0ef4804425f822a065437f817b014e050c2b983bf096a0e5412f4d0382ca3e1218cc27103b60c647dd8305000208c40c9878124624c0c03a8fa70072358a18cc2711a5a4634164906b058e0bd41a78d031f760c641b785d89ac74a8479a4d0384e24634164836f20d5093e119824f1a06401a214c007110610a26b0ced71de6357e1ae8c1d03961df6191877c9abb0d746adc81706fd1fce3f992d08fbb1f7414b4d57803a43c260ec27f06ba0b541a24c1786920d2c1918c1e86ff0d8c13f827103b606ec08b837f06020d141638c170e8e1fce14b92070fbb08cc1164429800e042c0fb800708523b6c13887dd0326177c79e873104423f323eed0fd0c5b0dbc7f0442983ee001c60e827103b6023c0328d4d0fba3bf418281bd02ca1fcc21482311d9e08cc76b87810f06481c8c7923f25e24b44163820d10c618b47878d5185020a5a3eec2710e6235443ee4d5385020a6a6a8c1db02ca088494a8f709a9b026413881db032606546a58efd16e60c14118878325e235326a5cd4b252a3e226a5c27103b60c14118878325e243f41b788631f09307660e81f704e2076c0038d4b1dfa3b24182863d046204543c18ecf25e206b46a6c8630395352e60e81f703b6177c7b0863d0852045479a884d1e51351683581db1a7b18f408a8f84983b30740c981f704e2076c04780651a7a3bf47648305037a024c1188781240e475c968831308ca3b5c6a0c06b01d934f60fb827103b6023c032800700d2177c7b08305037a08c490392d108ca43f407688ab06da44a2696c1bd03763eea60ec1931839341e8eb8312983b001c0e5829306de3d6c92e8ef283ef001c0fb888386c61fb613f92ac8ef30d8c0e541f78fda3b8c808902704e61de47a480f111061cc47f980391fa633ec38f80770e56029c052823303ee3dd4683902f079610ac0de8061011a001c085874101d6119414b86e925e2218a3a0c10b094d07de67d8741022a05940a181d5073207dc02f90289107001c0c9810b260e4072431c34f06de3074163918f0bb51de64318007020240447e98779035a3dd44418d1fa04e31d613f8363053d220e08a8c750c79218e0c987798fda3b8c003901d20223f4c7088e0f06de159c81780f90ef245848134779a5423fcc0ec808d04e60c140de82310f02481c91887788acf040444182a10ace158412982550dcd1de69508ff3007a040403092d100ee218c817846b0ef1347629886e6800333ec38f80750002000c31e4cfb860a09cc2018dd911fe00441184c7583aa07649ab8ff291ff0c140de817890c70f2c0808e111c1e0dbc14f82a101d6094c47f47ed9fa6001c3f6886298c30d2c60fc2b32225218e80e92951eea3d24083901106de2b347f981d902ca409c423c27f053d1fb606c80068fa309fc1f747cf8c7618e43dfc5750bf11cf61bd83c081b301a443e4007800e0364829411980d6046206cc00701b240f21c2c4850f7d097e1c287d0845f0a1c87d41918aea16ba06cc00703223f82003c0d9045e001c12f90148e6308e467d425fa072076c7ed808d04e23d541af87311dd603c401c825f1efa4b7c7d881bb022e1cf40c9879f046608e47fe805b18c241643e792af20c11f3e13883dd00f21c7c8d687ed24091cf60ed827100ca073c0e585630ab2037c82e905f108e11ac38f91f918aa01e438383bb20b5097e1af81db04e204540ca873d02ce3ec416a84e520be06fc12f473d9c8e1cf23cfc03901e231d239ec195022a00e407881db011a09c403280750e3e1c848d68dd90dfe1d0c60d9205045a08c4351857304720c1c3e7473186be40e41388f55020a2b3492981d31ffa064c11c8cfb01ea158c82e438b886a029a003c00704d608bc06c838b1fae3cf40ed823701e608b43c092e324621cc439e8edb007201e443984930f3e04347f4473d959a494c7e6819319f50e2e003826b00ca08bc06c808d03223d3c079835f07163b9439e88631f5a0b54272904d209206fc60f930b209d218e1af808d0376059c7bc92291e9e00e41af904b10c61fac38f807907aa412268ac4db0765218e717846518da11ac0e7904d03621d2239ec38b1dca0d7c079873d10c63eb239ec03900ea1c7c8de8d2287170d7c079826b159a494c7fb819303ae08fc02180a507161cba003cfd3000e4042117c0d90bbe208439e9015045e3baa688c2bf22aa1f141a847b9a20207f2117cfdb2072392412c87b91f623df40b3803b045d214e91b91090e1508be04681bb10a6045c13881db1a1a)))) (q (q (ReplayFast.packedGroup 6 0x3bca243c2710442121c7e684d703261cc42ef8f3c89af15cc7f04487844209c40ed84d70326121a37fc1b90d6f0ca487144878216177c63a848689af042c2b984d6877f177c1df4297800e042c037827103b60a5c2b3d29510423b6c69a85670396074c0c981ad036206bc76487311dbe3bcc2edc10b05fe1bdc37382510541159e1b18efd091f0c143ca8862852f001c037848f1de6001c037848f1fc2001c037848f0216159c2ef83bf04fe0d8c14b45678216135e2ef8779077d123e138848f1db608842ef85731f9a3cf40c98730891f0dbc0b2810b04e2076c032808f091e072c0e9819306d209fc6af8ed703761564785846b0fe5123e08582210bbe31d42b98193090f050c189cf610e62401a0a1c63d028604543988f2882cb076c7848fe91f2e042c2ef8c751eca0594848406f80de3b8c003831301f240bc085901d07730dbc9134313862640721cac7e307810c4e003810b06de0c4c913902e862701bc771800700023f4c1898f7506f23d2401c916106f23d241b7810b1c22383c81383951fe6016c17a82ff0d520ee40c98cfb0e5602940538233086a44bc814802f2202135c0a8439584e6205c398437986de042c8f24313821601847e9811502ce40747d5836f260e074c0c985630ab240bc81881bf08d6032481381f78efa3072064c08f04e61c32037c007251201ba03ac08f04e60c14243406f800e08847f98f751fa6076408385df1e92059468f4001800e0004077806f00ea3b9407c80f120963d3c21b903d208238bc716836f260e074c0d9855b21b2413412a829d05021bb4828407580de177c00080ef000e0de41b7903c80df0004077800700de03e407880751fd2032479e40d98ac6128a064c0231fc237241b7930703a606cc1ca4075800201bc07880f9019203bc0fb800700ea3d9406c83131ec23d6c1b192df1ab63cd2189c1db060a08c43c091d7247e0c4c79a848ba31e0b1c60d40d99e52045406c8f61086f0d8c13f833881b3076c31e8193260e055a03ac00101de001c03a80d906c6479206cc075000201bc07c802303ee032400381db24ea06b4119825504a608b43c091d7247e306c163918f01b210dc2ed906a886f0dbc0e78d3b21b1036684883131f8501d6000800700ea03bc63a4075800201bc06280c903ee001c03a8f85022a00ec06c906a87770dd41b686e681b3076c032830504621e04918923f0e0e01ec90283bb20f101d607780c901f20364011836f00ea4c1c0d981d306fe39e41cad0d904aa0a821bfc1db060a10dc54f407581de032407c80d9018a01d408a803b072a39e41b7802301de0dfc2b380b305410dfe73c80ef06fe159c0d990d9053e0a8407580b909510e560ed8065060a08c43c0923123ae48fc383807b062648141dd8fbe80eb3e2403a8f6a81b3076c8488f97022a18f40c99307210501be00081f7000e01bc76d80ef01b2050679e80f51fd22b340428fcd07ea08e47f38fed0b2621aa037c00101de07dc003806f02824a2477992df1aba3b5a1bfc2551a5105060778141072a2dcc1bf8d60872b09fc077836321fa0a5e0e9852f02f306e419482968283177c7678ef301de031c08a81db04fe0d746af8ed7091e032407787810fb901be0a0800700de07dc00080ef02f20e54214d2951de50e56077928906de34d477e8ec9060a03d49838f09035e074c89490d9072a295a0bcc131035a352c9838ef2828307dc003800101de03240a081791a890efe83581db02ad05e60fb81db000e000407780c902820da41b785df02f2074c29781b906520a821b4cefd05de3b3a0bcc0ef260d05060c98d4d260e05047ad87bb1de505060ed814103b63bf476b830506261adc11841419eb64974119822d0f0241ac6838fb680eb0b246864001800e00041df8141207a0d7413f8fd706d23de496f8fad0376045c2148f4f007201d43de871f058e100c245884302f1122e1ae81930216072a214cf7925be3eb408b81bb06ba09fc9528d051fed0da67eb842906d23eb2214c35d04fe0b541a54369807601d438f91bd1a110506000903d000207dc1df8141000d06de21583cb09161d0482541419fae41040de827726ce3eb40db8f4f007201d438f8721235a486433580a5014e08cc30881411ef2463c16386ff040a3fdc0ea912e828301d439087430e3e100c13b81bd051604541b4814102f20cb437f84288cd7064c2b9c10b260d06de82082771fae04042b9836f0cd63de45038a21036e44a450f832d0dfe4bac7fb46ff83ae4c0c8c382048cd709dc0de8573022a00ec03a871f080646b40bc8369065a08140ea81d726ae3fda2b9c10103264c1a259c195252a3de2214cc11131a09121dfc001000e3b9481e810701b20dbc1bcc29f2512041c1408378872b185415043798396074c517852f0bee1b8c0dc4001800e220c0004339821e0a7a183c27f0319000621481f704e2076c00380011fca0c1c1bc83950e3e376419c8230872b3cf401c807486f310a4000800703ee0c1c7f28f3d007209c40ed83bf00ea08c438f91ad18360cb47f0836986de288218cc3690dcd0c1e7f081011fca09c40ed9307035a3db401d80750e3e46b46ec8c1b066e08c212fc03907b610d403b824fa58e029a0b9c1950f3e08cc150416f8372093415041579a063d6a0a1cf4302ca3dc2000c42903ee09c40ed808f00ca) (q (ReplayFast.packedGroup 6 0x218e16186670b110ede3498866875b0eb401083b6902f0a943d282be8fe7204444047f18a72153a1b6c60106d91f7633385848f7b181c34688308bd717fc2f5479f89761372186c32f06191e5630488648f0718241c1477d8d5e13a23bcc6af05d50b36152833105991dc643388450bd91d563d8912525211d2e2e086b28bd7187c2f547438a4e105c28c47318a521cc23a0c8070fed1cc60c2851a8e3714e4286470d811a02441b484b10dff206435bc80d099d19ae34c91328c7b1254304843a8bb7176c160462d829213722edc663226517660c28567897e146a2b0c3210dcd12ce53c8352891f0a34123448b827e067a243c84510cd10a640e850e87eb1da436443e990fe0a9c915830e877f0a9c18743838122022c1c1436d8122023c1b643b9a52e44ca1c1c49508750dfe046808b03390de6438913286db15b42f643698962143a189c7fd0ec90c1e03287e123e2089c8fc800d040d0bbe0499370853b149c28f425980b202f2129d2190fb509461c083d7049b0f0c114c71100f106de08683828363018c443910b02c105ce02680bc82cb049441141578a8e12fc28c4143824a06220a0c5750c71020602990e480eb0704164815a80df12fc29185430a31001e07a8045086a02a2000c007000201bc808903d00ea3b941b78081028238bc71680f901e2412c7a79275035a095412990d9039d0506040836f021601d47728fd71c5e38b41bc8f4f0072050c7d692df260e463c33581d3208206c40d782c704ee176c7fb81d7040a05043b9822708ca486439380a7036e01e20a1cfd7010206ec08b815702864584820414384ee050a0abc36f1c5e38b40ea81d71fee016c89782ff0ee2094412686bd0dcd050e1648ce8810301d47728f7902ce3eb47eb810b06de074c2ac904d037e158c82580f90aca4c1c2978c6d1ef200ec0468065010206e41918c1d208209dc3f5871f00f20f7c957904e810303e408593071fae02340328e2f1c5a09640d990410dce09dc12a87eb0e3e01e41ed904500b2303a03ac0690102412c03a80f510fa3d3a040cfd704423fdc1f490450096041c0eb808d00ca4a2463a8f79010a410408a83f504ee413c824859306f6020410340759fae01d48254141811a019413b81bd045101d60838069011a01942ef90f31e9e31d400d803700a612cc820904504ee06f421a80a70e561fac232846d02864142037c001000e01bc03a80ef028203e4078816507723f841dc802302ae3d6c0b7c17324ea06b402a825504a6073c0aa869721b1055e1dc802302de41ac0ab922682df09fc1b1816e82cb3d948418ea900460dbc0b28fc302ce3e5c93a81ad04aa094c0e7855f1a6505967f4827104b20dfc848414182ca0504214416582823f840a0807501de01bc003829d06c6072c0e9852f05de05940dc42ef84fe1ada14ec3bf1de505962ef8ef2828301d4037816501de3b6c2ef814082cb059403a80ef0772001a14bc3f3010905960b28075052e001a0b2c07500de001c0b28ef30bbe0a720b2c0ef18ea059214bc29708510a7684180f51eb50a5e077928906de3c2407a91e51d91059607781db02ca03d41b781cb03260da42ef8f2905de3d820fbc03d00f105e62be8b2482870a040764075852e008c03782710002001c03a81431eda18b47f08dc90216072c0e98193035a06c40d785db1e7a1cc47e641438216059c7f08fa306de4c1c0e985630ab23fa47f5814303ee3f920a1c46b04e2076c032808f038a45fc971822d04661bb46a88fee80eb001c000806f052e050c14e817900e90a7613881db06c60a7203ac007000201bc14b8143021609c40ed807506c6072c0d68313060d0cee2bf868a860f042c1b181cb032609fc1838f5a8627050c1b1827f04e2042c0e58193035a076c3f88307a5da1e7a03ac30700ea41ac0ed8065037a121a03ac10b004609c40e581d3032606b40d881af00ea39e42ed831280eb042c13881db00ca0c140de80750c7a08c408b8781247e03442458fc308da3f1a183c27103b60a761b7848f20d505ce0859275035a015412a80bd02aa14c434b83ba8287042c0a1817304fe0d8c0e581d30ac20c1c37f4173853a050c011906b02f2055e0ed817302ad0a760a1836f02f3042c91341438216050c13f83630396074c297830702f1050e0a181db20d6055c011814320d605cc0ed810b0396064c69e417383b609c418282310f064bc40de834f06da0cec89482c70bb23e144118115003a23ca0a1c10b06de050c13f816f982e072a0a1c36f021609c40ed829d02863e240b98f6082870dbc085930703a6064c297816f02850a761b7810b053a007401b80590ace42447c4908d02ce0f6c7dd807910461c7c16391ad1835159e011827103b60c140de82310f021e0c0e5923f236a1c341bf874a853b0dbc085802304e2076c03285670e3639e498381d3036a06cc2b286e704aa0a7238dc27103b6019418281bd00ea08c423287810f0648fc8da870d0126072c076806b0e951c361648c1a8acf042c011808f0502072c0e981b50366152c8948567212239e484a846d0aca1564373909304aa06fc05f87eb0856115c400888b2119159e0de807511e604547cb846d1f35135e29986e6890f41ac841907908d201d214bc06f04e2076c003810b052e159c08581db090e3b6c26b819306d20d8c91344d78ae6) (ReplayFast.packedGroup 6 0x226c0498089012a14b4455897b044a101479c8f9f061e026c04f81c30cce0ac415785e90e06188c968423d914e25c40b881e9812e024c00d80951faa3cec11280a3047225ec4b481e91f9500066dc87a3114a08ec42f8001048e08f430588a712ae1a3436487a507fe4a4211ec68d01c6024c015809502e20ab47ea8f3b1f4208f436487b706160b2410a8fd0848f232c382868d0d921e9449488e88003229411d87a310be231400082250c0a0ab4049802900360c3c7a68195029a3dda000c8a504761a3400089f10c1e1b243d2892912b10006000869d0d1a24f41dc4001914a08ec3d1885f048e231434e868d115600042fe883110de23743a589c491bb1a3436487690f46024c04a80a31e7605c41ff81a08003025c04a85f90d0a147c00048d9a16e1bc2455c097012600b400d86131c19141e19b8d0c848f1e8c452823b10be025c47285230a5a141c112824711c2387c46c4247855a1a3411286051b421b24187832b0f22091c4c34507914a08ec3d1885f11ca14b429186e1055a1a743468001012e1c1446e88e111da12c42fc8569218d00061568093012a00044e488fb1c21000634e868d01c6025c049802b012a17e42b48575043a00044558611014621948638f3b1072141c4e889e70b820e7c2c248ab915626e486384b11379239637082ad0d3a1a3404b88e513aa270429389e3096205c46fe89f50bf227c42b4860f218d37f61568605122127063d188e51382028c4ea8093005a006c4f883b5073e3d6242fc1c912ea37f40e489d512ea0ab434e868d012e385c37085350a5227044f184b110be27d41128e1f880240f242fc0970bf227c42b4839f10be386e40884cc9c2f0c9c70ac0930052006c04a81510371380e408885e9bfb1a740e483270126025429981b902622564310ce03252108ee4528621047524a60f88c108e0b183c47443a788c20e9c22f423b8e0a08ec3468097012624a44178553091242cc43788310bfa184445582438a6a117a11dc7a30e0a1a743468093119644cc437915510623044121823b1e991c1646783270e0918860c9854b1bf9091e31080a30516091a708c0a31e7524a63468877110242cc4bb48a5925a229449689290a6614ac6fe4929925213ac6fe49298d1a024c04a8327037204c48588929126f21bc8aa9290914b24a445282ad0d1a24dc09d82c10f4a21e48584e0d88c2117c24f83b2874f0e9c2554e0b8582380e3d288792265251e049801b0056377245cc8250f4122d61528137058122a615282c0913f04c40dc47058d1a25dc4a388a9116a370a1ffc89f114e22e409b895687fb0ff41ff87049bf31a3419b90bc90fb21f43644de9a20630424f5c7cf0bed261e46c81711379254e437915518211e8e3d182fa92230894187490d8ada161a47dc9eb11d922ae30789c48f471be46fc832706be254c47d8097064e0d7c03f836f0df21a5404980950f4614cc37381b902620a9416091250bfa1a4c43247a3812600a400d809502a206e437085350a52098448882a50f4622ac4c388b182760b04451cdeb12c51e8e3d19291121a04ec45147a38d261e943d188b1027626e46f4893691631e9445888a51bd3184436447a38f46204448689638962133a4a9c0930052006c04a89631152251c34982a7116a0b043d187a51022254c0a8896d037214a426784b112e1254e04b807f0d2a14cc37385fd0d9122d60498095026204ec0dc853312d9229e04b80950a4a37a2037c06f12e1227e44f8953114e04fc45a4953827204dc4a9489f913e232c09d88dc9bfb036c0e64df981b613cc0e64df5899e37be1608deb8f4a204a6f4c4bb0a3d378e34989609ba31be46e84de190ce1c5c328430f812a0c3c6db8d009bbb07f41314dd1866e25f26e7c867104a1612128c46f04a1373600d802b03f9372e24385e88cab219c38b865493d705c44f5493d8bfe182c49e4dc98c1222026d5c7a51b5525de30789769b8b12ac22f4dc3854e44d26e0c5390a1536fe04b80951b7712fc28f4db98052208a6dac849112536ce14586549b6312c435bc6b710c936b63f984cc9b5721e43594da784fa366a6d2cb5916960e6c59e4da38d264554418824305893686302822510fe48ac1844d9f811e09a48bf4d9b83ca085a206c46f07020f248f5840c9b3311cc1c085990791365e2cc83c69b2b1a7c3784cfb8c0e33ea6c9c4b10a1536362b685889b1702548894d89851a43426c3c6531b0b1c5c43a4d818bf6184c2104d7b89e6074a6bbc10d01fe3caa6bac46907aa35c611483c69adf00e421780a69ad7016c0a84d698e5602926b2c82f1101358e13f834a9ac304ac8904d5f8e061c826aec05f03f9356e02f80349aa3076411c92bc9a9b15dc356868a9a97038406f86389a8b0a54192861701620982340c26905221a0495e4d3d84d2076411a822c9a7711dc2c783c29a670cac18a4d2d903a225c40d88450c3e179c32f86ee86930d241888c169a5313ac27883ae8543095408080be85330a8406f82989a3f44943e34d0d844a187c8214d09867a0acc18a4d07961a17045834d05890a436a681d0b70ddd33ee2b5858699d3153c417889698eb1be43734c6d8d321c6260ec11f0311053e0aa801d029d303e30f86f096e71d844144b258c0e21fa54fc8450bd5295e3488866931b040c25448f3892e154a43ec769033d))) (q (ReplayFast.packedGroup 6 0x1612496c599125938b6397876d03e938ae29884dc9c53069405e4e2789621332712c6ef217244ca4b2c1d712c9388e18c82fe9acb35942a94e1f8a2a062a70bc6730cda13a26cfd2bd25c6367a708c113246d38360e192369b7314cc6dc4dfd851a0d526facdf507b60f748504df5a12e0f7c84c4de987ba3a226f1c6070d91377604781db0e0537462988db9897213726d0c6ab0b5d27fe1e989fe9b0b361432843718d5613a2054c23f01510c661b883189a230c8c0c54d0d8f4a0b12684c6890cfa13a2681c6b318b3455c1604b8b83b6315245cc60f03e20b142c5c8b90b152b2e138920495574564912482197162082523c18505660c5a509c86f1403455445449ff879e3c024fcc5150a9116c68aa82c48b5b16c433c85ac93eb0f4483949f18d321bba49bc4170be5242e30b80b908c524161af81d2880f0e0420348bb926e4892457c9e71de103a638a92908033006406e81d280d70054001824c804f0e8c3ea87208033006407484f5117622ba00cc4ef00d627c427a802700320ecc35f890500d2242c48a839d1ddd27c6074806b0d7e009c00c84f5076624144f3c3d507b641ba4f1c71f23420f024c3c253014d23f6303809e80d713d403548f78d520bcc04e406b8df203a40348025003224144dc806b07aa0f4c47b84ef02a2261c485406b80d601a4012801911ee13bc0a8890b02763b32035c06d00d60f7c81688fd1f8126e635386c09177125c45d49b5854a3442450c8b9057d05062d781410b6103a645084f501d11dde3bb820c81d313bc012801901d226d44dc81511f0d26e603580691dea059c7dc49b58d7e26d44dc890493ab1a7c4ea49df9a06209a4eac54d104e42dc4e8c6250ddd27261a889c58f9622624e0d155058126f6892882a937323dc45080250032242c0a8813b1f260f5c7ce49b5920a01a401380191e0a3c441e78f0109de0eca4c3c13b1da523f617988fd11421afc012801902ce0b24277815106be3e2a4bdc5290dcd25de6f5929092eb00541e440e981d2037425549718dbe37724b6c3f7010925a6878801f04291c9639287df07aa0f04002807692cb09ac62a47018e02081a4acc2b312af0c8418b493d83ae24b613c82068e1f126c3878804913b013444e49298aea17ea48ec0e103a5244631785750b55240614193b491f70e1c21048ed84de03cc8fc48e983d60852472c32321992386282817e91bb06ec62c48cf80c6070c8bf48cb89820e3c34548c584e20832455c05d09b60ed20d5c1ab183922960e08160913b03f4041489b890617c41c7842290c7219c42285e690bf211440d4859900e1e6a3eec31f1a111efe3df87dd142604ec56547dd826e04fc53b47bf948e2aac09c8bf48e9701b410b802b01d91c16363831f0dcd1a8e25c86378d5e1a2a311c5c1244915c637d91108a0f0e7428384d10cca19a42c488b90581141e4078813104a1e9443144cb8ada1612202c6610cc637d21ffc5ff0a720ffc33286611096179a1ffc5390bfe34b41d343fd8cca132c2c443afa24a20e43ee82c0874f14e4284430f8c3a15c42f342b18652185c05c82608237007408d42af86620d4a123c0970f7d08ee3498de884473b8480c83d1203505d63d1817504461a9c0ba4223813a13d42e741758b9a05d210fd00f203a178c812417582ea000419287a3012e024c10f86150bf2246413082630bee15a4303828b03de186c32981ff0b0d087e48e80e501c6247c31b861d211507fe41c885882eb1e8c2da817503fe027410f892483ff05d40ff821f8b7a24720ffc6a7124905d60ba86a502ee24920bac17502ef170448c41758f4616d404e892481431a9404ec6f90d81026e432806fa24a0afa000c901013613cc04d81c900de00043d180e501c6250c477809d0a5a02844f688a711560d3431c8507140902864a1860b039223bc15681710142244450240a19286025c049801b0056025430989ff21f217e424f8575136a28042e585bb12c207fc0f88fce813b024c04a89cd0146027415789ec813b27fc4e680e3012600b400d88a713be0ed41a6839f066e3d7a04dc00101361e8c03782ad0476091c4e688a713da250c44e80970126022400d802b012a27fc4b081ff03e23f2c7a090011fea05d40bb80a1013a087c11183fc855f05c479d424781ca036c04b80930a62091c5028613074d091e4a18de30c0a089445389ed10ce3684187878d065637440b888ef064e0ddc145896113fe07c4122423b8002026c4a1806f055a277c348823b055e182c158824714090ac604b86130bf215a42ba90c70d462802157c097012a12bc258829d13d9091e34882ad066e368211dc0e501b612a411d423d847e3d3211dc7a30002026c4fc89cd13be00b400d849513fe0ed41cf90728137036c04d81cc83d3025c2fb80e501c6025c3e7409b864e1be43d180e301b60d3414d837680df00043d1897d00de026c4b880db1b7e14a40e6409b89de026a04fcd650a9d026e04d88cf125a25b4193897501ca036c016801b09ea259404f853512d212941d78491073241ca04fc69112ee024c04a81b9026236c204dc0db03260732037c7a300de0724467817103d224b2037c09700dd00063d18db9012e229411d885f0002233c4ba823d00de25b44bb868d02e212c4364887f0ed2205440383690a16026c4b480a30339026e238817112ee) (q (ReplayFast.packedGroup 6 0x42dc18a832b20613fb66c392249393370c19889c8874f21fc40a85390e360e9c0b686611fda484a818c61f0bce197c378502f851a0c8c3e38f790629227e349902c84931a4c4328867224a1e3416182490132227a7b8c69d1ee140b6418902b8f8a0d52814c60b1789409e11f82c4a02b182c3038bc0936b0a340f889b4a02320743068880a01714e490943f58d260fd2804c1f115dd401e09b8f08a0032ee47d08c409ffb31041988c8e9fef07c440b4ff383e22bda753c68d1d4d0ee634683b89fdf07c457649c1826227027f6c32b22513fae3438314895b12b48994623854a04dc311819e9fd301741d84fe78d1a3a02753cf7110ca198c7534fe58ece45227f0c2b306860c527edc52509763f5e02f805b09b9205e34988169b2b0cc4868430f8c560c3c8c28d949fab1a5436382b30d521a2a7e9d1251d093f3e14583549c37183c418483d8996386c41e4ae783e22b9a057c535015d3f3688284ca9f9704ec26748e58d8e23927e3c05f07653f162588dac87fb0ff48634fc382763cd27e0c16d22513efe0f88f6c9f7b03fc05d4fbb8cda19c42d54c61831631848944969820e25a26f7cdef09a53ede35482f305d13ec62b5869b24f93eb619591529f57145c3454dad8d2236b2506c13b14193e9e68f82c48b731a6c2dc4fa380ae030a7d0c1f11d0b0a9415f443d873e180c348888110ca3a143ff8839087a08e472f4d0d9a1a1b227cfc31f18e93e6e0f882c49f1b18047c64817902e1b227ccc48301d93e5e18f82b3067a0c5a664ccc90c1e18345d24cc9978218446644f9183e2397a7c6c6050c062e8a7c5c13f1e693e2602b80bc9f0b0cc44c84f35880a3cd2784c3311e113df6301860119953de619583509eef07bc15f4f75813209922dcc5b90d653a1e74384d09ee31a4c1dc47f38fe6134a396c72d113131860c58c609edb15b430091050b0d218e2b6860110c53dae355868a8ac31b1c2b04f6788f612aa561c171158516c62d891328c831bbc320854c8f634e9423d84628c5b14c41d5862c86f31ec434c83789ecb0c9463a4f638d1a1a3c6044eab86623aaa74cc6071d313d86018802102a13d7e15282c29eb704ec16047198d321c627acc6950dee1b9a7aac6850b553d2696691328e3304ec38c4dc38d420cc437848c18d5616ca3b8c6931b85143e3b8865b0cba17b442f850e8ee321fc3b8881511813d0e1758f3b824a062a79ad1331d1321bc8aa880b1d113c3e33484ce9e1704342554f098e2a22a277ec7f309a1274634f89d09dd744941624ee5871a00c434a86c70d4e13a446582b310453b8e41184e88b6316c44374edf89861a2a266c4b106d244ac2664edb824a13a276bc4c302c61df2767c1631d93130c0974ec3a16e277275fc815104d3aee01081fc9d6b0a541324c758d2a31d21dfc3bf226e3042759c5530c9a0d52509ca1321653166152813f18b242ca756c5eb0c3e211444a86f09d5712cc8594ea7a24a0b02752c68d0d222fda74fc6251b293a662e08e78942304ec09f8a10890f17ac2ff84869d2f1a648624deb89a637ac1624e918d1e3a12745c11f02a53a163008e849d13133c743c66905813a162b6877090fb1a4409f887c9d031a641dc4e7f8c0e33da73cd29724491c3e07c870e819306f406449718db625c2392c0f90e4939de082808491db022c4764d7581f235d20d8c1c30361397e3008e5e9cb3122472c40a9808602a26eec0651bb925a613e896893ff0f5c4ff43ff8c3e0ffa470c1bf11c11a8e34b86a29a5b17fc6964d9788ee365a1c5c0f5071538ee13f938284bf03d412f488f84e6223a444c46f1111221e03388868ff714a43fd490b8a6a242a6c6c28121c133ee3008d8c93df16dc67d49dd866244fa2ecc5290bb121ce078887293a7168c71d49b1884a108c25d838709b926b62cc87009183199428747fb830a14723c3c08d011e0efa311d1270581030607f80c089ef1da40ce443b91f239dc34985fd0122022c3fd88671cf21a4c2fe8867135a1e1c2758e77092617f4048808b0ffa10f427b843b0d262194438862288770e7c21d462393ae188c4ee47fb9cee17f41c1c3830ffa0eda3c5c1f1049110ee048808b09e226c4249839908761fec40684d3027623023c3ce770dc217f4048808b011e27cc30a893913de07c4124878b0f0e1e3c89288150ffe10f41c9839f13a639fc26e8131058939fe0468091095e12ec28789e0935b024404789ad0bd539ee0f28214935b17f4349848689ef13ec27b89b1073e26b273cc7fd087539de73b86930bfa270c30989fb090e024404785ea9cef39dc47a8617121139de2fe808f011607c412487910d261b2273ac2b305d1086e13e821a9ce7079410c4e718d0e16ba6c0cd810be939ae07b870095bb0d7c56e4e6186f60f12380c06b0e0123160ed88c49cbf0e7c6c64e5d8bfe18243038cc899eb182c5d74b3b8b862cea2dfc5c30b7e171c67a4e5987aa37d2656c6250c3e32b25a2cb490b7a2d1272acb431677171c5b84173873e0e7459d40fd81fa05ca728c4bb0a35393e34583891c9715e401a4e498d32458c3774e47869a0d2c18f91129c8b04b428b91209c8304144b649f9890227e271ec125230118d635585aa8c6718cc07586349c7719e4338867f0d0a07ac71cc27d042d38de02c80ba9c6747c41e04e31839a15c40e54e2f8c1a) (ReplayFast.packedGroup 6 0x2de629c914110111c160378cdf0e0a33641918b791906335a5bcc06f17ee0c8c0c28bb103e21c1440b8c1f186d2d8e955849a94fb1a1c31a4a4f98163e8462748d98c1e1a3c5ff9103200121565f78fa1185920f6307868f106221fc7b68857100e194c11a911e8f37076c1348d9e8e0b183c3008bae8cab33c46718bbf087a331a283d0e30f3502fe0e380ec8137236442a406f817e2d9c05f806f1806141c3ee8c45177a07c430782a50d1e026a283c0bf00de32445de8c03064607c4307868f102e2de4622406f80de195405f832309de1804347887f216e20544038bb30d1e1804433882510fe201c40a90b70e0a0acc41e850717f23e4465e483d8c0232d2382c6010d1e219c4328825224a1c1441e8e5f087a07c45fc483d97d23e8461447058e0a2fca283c6010d1e40e45a7406f8caa02fc52787dd09de2bbc3008507107a07c4300868f10ca3efc03785c3054a13d4611483d97e612c441e84f517c5141e27a8bf914fa328466881f10276141a527c0bf15de14d405f8b33149e07c45824a4f8c3e28d6300868f0496218a41ec6010b860e7441e470597563e846184655864606142948dbf0bb2151c00c8bed2189112e41c89ee817f19543ee8a35149e301c6248a87054a02fc2778ce51162336a05fc7dd1892301c15286950df22e9419181850a52176425f91130e0a151c28f82bb017e112c0dc813120b9293e51a86550fba1be434a8bb717fa13bc5838693106222441918a4f0a7224348668c32949f30ec53f911119a528d632a87dd0df21a545fe8c3f146a2e9434787dd10ca44944068b97149e13bc5b14a4fa16a293a5b1cc351f422eba51ac6010d1e0c8c2778865190644945b18c7703e22e0451a8c7f854a3d6a63bd12500de0b14152813b14952d8e5d48b63185d30fe585860117fa0c8c6418b0297fb195419181850a5236fc2ec854700322fb60e380ed17830cfc8944bb78bfa23947c64ba58bfa23946644b97987e3e845db4b6383e23f4a05fc423004213bc05f489f99d21bca32ac323218a227c822865516c62e5c5d2904b16dd2e9629c8beb0d2620c443f8891102a277461582b317092e5e8228bb519ca32fc5fd8693217d2d8e1918c9518fa3224826869317b110f6200843c8cab1a3c44f90450646195429c8c8316c62e9424a913896c71a3c364887f0f4a20545b181f120822e1629c831522260cac0b692130a1719842854b63906220a45f6849521ed1956862889f170a41145768b630d1e187c32a849516992e168228b850a721a3c1918c8318fe44e25c2cc8d17ae446c2e184f518ed28ce24a8d64921b187c530489f946640548628b85113e301c5e08693172d227e8628323202a28cc5c28bfd0c3e227c5bd869314c224342768bac913f0c8c80a8bfd0c3e0a3453084ef113e2fd25fecbb517f62f76146889e970b0c8c64a8c890c3e29842778c8494c31a447e04a338d1e40545198a610a722ff46c4883110fe224440a89dd170a0acc2778bdd175d36265308323202a320e347883110fe224440a8b9297fb28cc3478b97851a40548164b938a72187c37a90490ddd29868628a6115d92dfe09d886520ba20347874a6194661a3c1918535202a43145308bfd03e2205c61f8b7985660c541958d8894c31a3c30f8863049607c45814a338d1e43145308a33172a2e5c5bc856d09de2e4c09d912b12c62dfc40482b3102a2f76872911694c31a3c80a90c5190642ac8a18bdd14c204ec6d85143a18a0c8c80a8c8321561a3c30f8fc18a7220c443f8891102a1bd46e0832b1f8144ae25885390d424334448879d10c23704151816d222d42ae2778b2e99071a3c52e8bd703e213bc6418cfb82763432125c3fb051a1a3c3648791049602648558867104a33ec2f183932256195289bc831226b1f146fe50158bfe40522c4c3930b11277e4ef854e849307c4124511f8ada17a2862c1850646444c159914f2189243688f8b9a914307c4450890ca257122422d511f892e359288ec39d0b8612c441e511b8d262e547df8c889a3f347c16051178646444a42fc36910be179a88ac1f10135293e51d8fa1149d444609d90b0a1fb10041cf84cd02da444a87dc68f1ed943ce34891051cbd37ae09d8dea98ff125463f50bba17644ca877c28d165d43ae2408424a1d311ec2124fed8c3e3fb2872c16d1b8119561468654a1c7205428550e180b206e281ec2d3062902fe0a880be97672e8481e8bb2a1b32bbc1468b32a1af04ec82e4cb599a240f465a50cd8c3e1a8437750cb8d42187c2cd50c5869644a2860c83111221bd285fc28d092a187c32a483b8902108a2cfc8751076167a85ec4890a6e153285ac13b12c542c6152905ca15b1ff44075095a23e44ca05fc1b901fe02fa821c33d2085424e25890bea123187c3284dc18962370267ac5ff19e9423e67184b119b13716049809701b603946e2508d812a44a2842d061062902be08680aea0df0c8c82d4e798d1a39e2835c0db03a5418615c82bb0069417e04a8093037141763499134a0b706e407f81d2a0b30a345e247b18f62118282bc87f102a42fa829c3870845413e34c8e0aa09b10041d3504b88020ffa6c2cd85244940a62ff9028a09319841958fc10a1541162ff8cc8a0871abc73a504185460afa81ec61f080240c42f3832b0cca44a40b690bea0731004433887f108a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c391483d8a5220f247ec6931ec5117634788fc88b71174370845a841716646cc91ef04151d6e2cc875b125933661ed803f00ed090666c82411b4640aa66cc83110ca1f14892902706a933463478e1a8fe71a443f94cc9852a0a4c0764cc1809e020a65ac13f252132c608692669943456c8939290896712cc3594c97854e324609b8e0a990b12c409c8c83899e44c48ad4c7785024e0a625cd1f1765311629c913e987f02b475a4c3580a64432618c093012e1182611c095012e147a60cc16305d919ee33d867d025d07ee0fd8758982f0c8c04a80e3182e4232605c529181516a62d4868a89a312c42684c0b82ae03b2604c6ad0b5d216615b9120848b089412247238a86159a2f4c8590bd108063ab82010e45301e1538bf8980708d41a84bfd8d563b7a11ed037047a3fd25f1c09717c518de362863697f30cbc1854bf385fe0ba231bcb850c6d20f60c1883c8c6f12fc31b4bed8e921472478c2810be9080610088f0871701141c543bf844a0efa5f1c38700692f262f1822c90c34eb403f438d871a108238ac715057d140e3d788610a060c2a5dec6931d492436139890c976f0a0c10b490d860a2432166c6a105992ece1978352975f00f46ba4a4f8d5a2e1434549b19362293a5d5c03b00ed2e9617681290d152e5e1e983df1de1137e26f84e322012e1615a8b8489cf139c5c9c4e10d152e1615b803497031a6485d4a618d323892528c2ff02b9293e62b83371841090e05c8242946b1abc34482e887d31a4c1f449c1857a0e224dac05d02a126c6198832f18312586354896082470484091868a92c30adc174495d89820e4249fc9532449215635f9072907b131c28d47318d220da430490c88b170cfc0764589865202b414a82608abb162c15f4501830a147a20fc41f094313ac037449d81be0d2a20fc705083d10f61988350883f12742c48b81056619d4151868f00de14bc19186c70942186437386fb0aba140421e893f09623f141cf8ccf185a15b420f443d97de302c5be843d17fd157603786890aba1cc2250c06f03921282280cb810d1e337c61b8cd70ada107c30f868f1062218c448850121991286037885517020acc347852f107a128449f84b111022044267813b14c63e14528493f991e2ee46208ffd136912865c08bdf18162df42508bfe907b2e045d88bf71fee30da24ec68f00de127441e8855127e25746678ceb073e389c406904510c9257624e883d127e01bc42a90450646257487e8b5292bb2ee45d28cc0927f127441e806f208a337c65d885519ae1a3c191903890ab150c2ec483d80de14bc19186c70c323d6224ec589093a0724037449d97021a3c0378b9716ba20f464b8ceb106221fc7e287c5102a0e4c1ce8cb1093e215482c849c90ab14bc0b6836907f6069422d483d95ee2e5c5ae8b8100de14bc41e8855094312c430f84a090ab2d745cb8bff03e22ffc540902f02763baa41ec4f1191e447463d458989e601ba250ca351b5a160441e449d86463de418b424989421274076406f8b1209246768bbb0c0a01bc7f38cee84931624124806f095a33da124c249095b1a6480a83b885871a6429c84ac849316240378bc318121a4c302893f0d120a8c1598c4b0492339c29c90ca8493162403782490a660c8c0c287310586147c2a388911382215249fc58900de2f0c60486930c0a0c8c5cb8ce710fe20545c2490d822a4b5a46cd0eb1dc5215629984dd037211244d848398d561a2c40bc5771c950e961d284dc8b131624382c68f1d311956307868f1d010ff630783fc8b1301bc5c082490a6612e45868af707fb1a3c0f888651072449416282bf0262199c2c484dc874f017c099424b8a6e027a124c06f064609246778bc319ba33dc302869104961a2415182b318961a8441888910586339c25883a71c0e2982161cc4b19ee1cc429b90cc849709240378cef19ba33dc5e1860506462e5c4868ce6849301bc5c08249177e301412581f10566205c623424b849601bc1248c0519e215b45c0868f172e423c43288490fba311a125c06f04922efc60281f119e22e04382868f0646324c5cb8ce30caa21fc29a88150496444a124c06f0e0a1a3c191824905862df45e2856d07fa1a241598b8710aa2ee4258884911b121560378323030a1cc42a39129128624fc19f80be87fb01bc1918b97177212c429c83fd02da370442a881890930a94350884887fb3e5c18b8b8706560a943508db5227d0b0e124870505860acc151868900de2e04347911500de1a3c1918c0b179215b435083fd17fe12c442488d99032224c5c943fd80de0614398854712ba25841918bec85870924382806f17021a3c1918b97058633ac29c883110fe224440a8dc102da3e5c18b8c4f065644fa161c7dd0ada01bc5c0868f064623640f886c910fe219c3d28815104a2e1462082a50d420ff416148d980de0c8c5e48bff0a72444c0b68dc1103a225c86642498e0a01bc5c0868f218a09245be8bb910ca215640690b514790926862806f0e0a2e0434786c90f4a2eac15182b3149e2364347887f102a37040b684b10d921e94191856d10aa431c29a83a714c21a842f1824917912eae191806f0e0a2e04862868f10fe20c440a87c5222e05b46e08c8f228e0c525d2d0f303e22ffa42ac8d9087a2152125c16d04960da25cbc185222d2e0630786011789) (ReplayFast.packedGroup 6 0x11dc033920b0fb13416033920b0e7e1f8c8cd4bc984ea2f2210dc58d1a0a3c6c13e821b053e17341798f209a0b16342cc8d051e61485e11388c4a41703e49055215807e3c92908c3cd0e79483e22084a6a41b03dc905c7771d8948168ca8f22a4073c7478c8f1f04b608d4572520188ee3c9a8fec3f126bd47ee0478f1ca3ef0b1c10a51ef81f2397a8f6c09d1e3a09a413a8f1f1e62043c23f8e8ea33716349bf50df82163502720c46706fa10223bbce411e5e0a5c5668f2b1e323c9c86f919a841b070403182c9001a47e48e6923f00220832006c00b001a1dda8f3c26704fa09fc78d8f2303b60b24106919111b9479612d823515d144e678a82e31e4501a62d28f2f01c2037c06d91391d8a042403491ab1e5544e60ec81ef1e4e1694797858d01de038401e83d700f2094438f87211e523764085876b1e3e08d469e81f50bae44e432783871e5611042115187a30e01e28f1c8231e2947860e181bf1e2a059478b51b79e4246dc78c51df8026005491b9191040d01a6034810701d947761ea85571e554766047827323f147561388f1c9ab70e246ad51d383823c8416c8f14a3a3193c79751cf8c923c7a8e5c1051aee3b148cf91c9807a46928e3c35d1e4147163248f2aa38703ac95691bb86de3c828d7c01d2219437e1bd919f08d20f0402587e30e52467c8d28ec521be46ae3278f1ea34b03e403c50df9e424694140810521bd46963228f30a33f0f541e68ec523372e24792519785b23c828cac2d31e412e2e0478b8aa327191c797518d81f609e41ea89ac9f1b11047c6518988823c928c2c1c5037a3cb428a8f169c7b38f4790518395ba3c828bcd1f1078d2b76411812522f23c5c78f81bd1e460d7c56e87931aee45f63248f30a2f3059478b81bd1e46042c56e51778b320dec23b83c89abf1d546af5175865e2c728b9cded1bca10d46a75171990e2afc09f8bdea2df04ec5f54d359a5634d4846c0590d2e0e1c846516d8d2a0bfc6be516b9436289c09f8a06a2d3369c131516385fe1de28b0c69505ee39b28afc01307811bfe25886ff0a112fb62a48bed01d945660958188a2af04246604ae795fa2b9c59a505787aa0f3478146038c06415a7b5c4b91ed5454e34690d0a29312542a950cf827e41726d1cda3110126561128097012602540518f4f1e7210040b8899482ef04dc753409d82ee02724eec699111927164e289dc9beb024c67e4bed8d8a039404b809517d9091e30a824690c71a3c4314d7b8c2e433a494c0971251312e0f7825a924b059c7bf47a3854e312a0bac5b507ae37d204ec925013a036c6bd409d8b6a23dc04e87a3014205d204ec0e30b6a23dc04a88871c8e19f41af809ca28702548a0c2b3063539c633e8e70a2733c642c08f24a2630e0423783c8910f0254443512b812a0c848944887863e44a22cac8870b2a238288fc4bf0a41447605883210c2e098a88dc27f01d942161909084a22f098c08080bca22b0aac09a82c09b3f0cbc6cf8bb2a1fb34fc4b88eb6a1e70414181497187aa3a82015c193130d000633a86df0056006c0498d8b12e20002875c0f901ee39320afc11302bd08260eb82089b571a746d58e84a1cb1c441e35009a0122d9a86ec667057d432e34a85cca1931a542ea50c78e223942862c445020611ec25350bf83ae42ee1358206a1571c4403d508f88d24374728508d88920ed24c3c0f51ca210bc4c350598382384266cc0f919b13f363008fcc89671a7425950538b823272826cacf02762ab2824c6950b7941162ba85f4a08314c475244d78d2e0ca426b485590aa427216ec68b0b6607ac16e4a9d803e2a7216ec28305ba085263bc48518ed1fee20b87faa0730aa416050378d2e1b1429286e69f5714e44f848618a4614bc0c5430990c20e1c03f42ad866e0ab4184456f8d8e3eac8894397847e0054002877324321dac05481f50c0e15bc1cb8dcea05f14cc26e49ad88ee26b2013c03f06fa10c4013902b81e201e238ec5ff205621142f390310cb61c72815c89510ce1964378450b8a7242dc40a850b0ddd38be1cd8e2e938b271415750278d2220c22dec5bd16e216dc5ba4ff396e22db67f98b0c8b7b17042de8b6c9c5b010c11f8e2d0151400601c80a49ffb113c30c4ff7822e05ea7fac4ff090223ea7e9c4ff03153f0697f82909f7f0e0423783c29f2300e403b4b9b8c16181c5cd4f8d88f6414a7b6c01d1ed90c2e156830a9ef3023c0468f389edb00c41d849c1806600c44e04f63811e09a411a9170852f042414b4f5b820a074a007c00f18ab005462a4f0f85024e6486d4eeb870e20ea14ec41705393b7e09c84d29b6b15dc2d7438f8d0a146c28f838f10751bce6da86f29d6b12042104ea58d86184c63a4ce9981e0cac67448359d3e20d44f74e998ada209467685869d03017c5f1498d888a2632735c26b1cd5333e3068cce8e170df4025870a9cbf01849b14e5188de0e041e04e1f824a387a1adc36706b61b9a725c1c302c1367e6cf87c49c4b14947284e1b81ee01e2703c57519bd280650088909b830a9c8274dbfa24e066a6d1c76703350c5e19183169b3f1ebc6af4d89827e22a26afc2a70615347e1e8909c99e3357c03c4ced83de0972675c321062933a6145837699c73fac66fc6150be91c9623487248a0314a428044cb8c02132a66ec3211a4d02a607980a88e47)) (q (ReplayFast.packedGroup 6 0x3cc401280290502442c9c182e584623cc406b8f1503760234793806300d21194241847f0e7e3ca479587e30702467c1e0421d8252483410e8f1b01ae3c542cb8f27004a00a43ac4129a41a08c4798821d1e36035c78a81bb1e4e01a408882871e463c74164830502522b740bf847508d213fc7968f2b0aae498a118c21d1e36035c78a81bb1e4e01a42cc847704620ce478f920d05ca0b244628f22867308c4793821d1e36166406b8f1523ce3c72118cf27043a3c6c2cc80d71e2a0444012802904620ce4077920b241a06c40768f2b1e3e0b2423e847b1e463c847968f2906ba210c2ca43399e4e11dc10e8f1b0b32035c78a81bb011a018c034917f0e7e089c3f1843685cb2e2c79342319e4e11dc10e8f1b0b32035c78a81bb011a01a408882c7239a06c679380d71e2a0444012802901de482c0768f2b08fa11ec79681b11e5108760178339043a483471c8f1e843b05b419c821d005e0b9456e421d9e4e035c01784771e620a14118821c867300bc19c8283232a085219cc0d702da19ec01786e9241648347958f1f182a09f419c82b725651ba62c68f230dd23cbc2d185a50eba3c9c7988b8b88ee2b7606b8f15011a06ec46ec11100d247323aecf271e6211dc06b8f15037602340318069022200c401782c70eba3c7c906821525a21cfc0758f1d23521f8c182817f09fe36049d28f2907020f22374c16d1e4e035c01280290b6a2b7414286e90eb3119423491968dd3035c0b685b515ba0a148858f150376023403180690dd244243ac88dc95bb19ec53e85ab0d0a04ba4bac35d0695231613f8f1f1e3a48345c547d181ae3c5401280290fa2043c7918e8f05923c6a43dc87b00f1223e70d887b800608123bad19111891d7613e8759805e47da1dec069022200bc8e682e5858e0862118c2b71d9104a63ac923f03b6049e164820481af3c9c06b81291e620a1478d8f1d03b6007414081251e2e0a1c7918305024e0c741728111005e480c118817f0eba4b8c3ba4231803a035c06f81291e620a1478d82811e3e3c7411881db00d2081c8788ec500ca483417281251e2e023427f887b0e424b442378469077a3ca47958e1b21a6485243dc0d702523cc41408287024e049418e8f171e463c74182801d050a3c6c90181db005e481c3bac775111d08c606b81291e620a1478d8065024a3c5c1438f231e3a0c140ed82811e3e483417280eb011a01a408880310ee648fc90391a923f208c40bf846f0bae21ea094c9750ee6035c0948f1f04fa3c6c78e81db125a3c9a4bac1251e2e035c0948f1f04fe3c8c78e830504fa3c6c0ed82e501d601a40888031240e46a4118817f0bae178c43dc4ff274a3ca2094cf2710f63c6c90689751d8a3c840928f17024e04a4034802f05b22b7410c497581ae037c6ab487ba41a1394796847905ca01940928f17011a01a462a443792ea24b2172c12505133c5c0df811989ca3cb206bc029004a04640768d7701ae3cc486f91ce81af046431d8d471a92049409381291c7a3c8c17282891e52163406b8f26851317c4144868a85cb046431c40d78052009408c80ed01de035c78d806908de1ddc6bb919f0e023b12144c2e51c8d046679381191e56035c78d84371e3a119403281251e2e0234034887b1e6212142418f2d1e5206fc8cf828890f7076c23281251e2e01a400e892d0b321dec5c587e3037e21ec796838109023ca208cc4371e3a11940708e3d1e46035c78d81251e2e01a4014811908fa3c9c7988f2d0b3206fc5c544379c7a3c8c9058f2b0eee3b1407b84371e3d21ee23280e1078621ec76283cb010538f60928f17022238f48cd91b5238e12142418f2d1e5223841828f1ca38f466c8da8e3d2216049478b80d71e36471c2c68f271e3a06f403481110062076c1828b8b159605fc237877309fe3ca490393a50bae08c28e3c63b1c7946de9d284230a4e146a8cdce3d2216049478b81bd01ae3c6c032808d00d21ba48cd84691e4d466e71e81251e2e06f4046806901ae3c6c032910b0dd200a40128465232f35dc076510b804a00a4077920b01da11fc7954e3d804a00a4798910b01de482c0768f2b08fa38f2885cf31024a3c5c0de80d71e3601940468069240231568fc91f11e4e166462a83c89c7b1bb479640d7a32e035a56ecd471a9216a479884770b1a0234355868b0b463cbc1eb918323e92406017821681af00bc10a40699c7a099c01782151c7a01a4798827b240901a671e8267022200bc034847f090a120c7958f271e5a3ca406b821d058e467c4808f151c96442c7284901805e38f413380d7043a0b8c56e8f2281af01a479384831e520e042428f2d08fe3cac71e80d7022200c400e8025005235246a3858d0b4a3cbc1e983c30fb646a4480830120c223842d4812d1e2d2406034858d09063ca42428f2d1e4e38f413381111e3a09cc791834d12020b1c0d88f1480d338f41338025005200bc0768f1d04e63c8c10b8069236d16a62d385a89c7b475478d4d05838606fc0e28f151e2e38f47914add84e63c722b9cf23038a3cb40858f2303823c540de8f17024a2b741b7857305a2074c0d383150a8644823f6c28124cd01ee3bd91ad0fc61c7c1e1800500f51f663ec81c51e46471c3f6449989323c823ecc3d5241611dc0338275011e1fac38f8d050fb2166478d8da703ee3c623ecc08f04ea) (q (ReplayFast.packedGroup 6 0x1b403487771d8a086c796847d01da3c7404e82191e62178c13c83cb060e3c646cd8929123d09e623e87771d8a12ac8ee8906843706c479580690eee3b14006821b07960f5c10c8f3104f209bc1c0846f012248343bb8ec500c247e48f883c904de483404887771d8a018439f840b0ac61874251842b0811086e237809103623cac0368069241a1ddc762821b04323cc413783bd23ea397c2c6803d1b363c6213cc3710386478a10dc0690eee3b1404e80ed08fe3cc42c7826f1a0a30f20d8c069051606c48d58f2e836301a40d885a522f906c679380690516473c206874a80d33c7c8dd806881a3129c0d884ab0c2e15c2034c27900d23cbc10d91c31e4e1ddc76280d11e521d6c79283d11e4e01a479791c304360344794875b1e4a0dec10c87591e611d6e1f3920e81a33c9c034821b04323cc423b91c301a20e043a683c30fb6481c14c82331e3a076c5e4475988ee1d6c0ed8f1c8e9b0f2c9af4573858e460c78a4279a5463c6a10dcf271e5611a43bb8ec507aa482c068806123763c7414f8f2104fe3c8c2b9917923b1083642d826281af0f548d240d1a376034479880d71e3616647934209a18e01e20b0c1d7007a46940fa876f0e4d035e2c680691e5e035c79583f10b9d035e2c680691e5e3c7406b8f311e4e1ddc76287d904363cb206bc27d1aa60a7c19291690c2a18ca034c7771d8a027406b858d04123c6c9d78da702c23c6401e8f270b1e0f5c798807909061c7c0348f288413035c2c98f2682530824073c03d230d035e79080d70252039c96e41298eee3b140368f1b1e4e058479182770cf611a409440d7841a16d406b85ad01ae083404e85b51d1e11947938a7d0e9a3cac23d847d23da3ca4796875910b63c640b082788eb31ddc762809107ae0dc40b091f48e9b1ddc76283d7013a00346a48d47241609e478c885b03ca1ab46ad8f25086e00fc3f187292349035e04e80d71e364ebc6d38f1902c209e479346e983d6085a13cc7771d8a0f5c01e84651ae1035e1068f31013a1ddc76282790dd203b406b8f2708ee19ea374c2790eee3b1423281611e4e19ee1eb87008b2b014c878443788d20f3469b42279e4e3c6c1358067241611943248f31090612147948f2d01220e048cf919d001a070c78a87771d8a39443f087e3044e1ca41a2887a881b3cc42418f29090a3cb48cf83810122019c90584651e3a09a48ce83bda3c20dc60e181c522710d161638822860f00f490680790e3e376469e8f1c85cb024479442199e5e0856086847f23f908366c68f208363129c29684aa82c3483478f920b02533cac8dd922881af3b149068f1f050209f47988f1b1e3a1644565877b0fc63c9c1eb8d9680d346847284025821e1fb2006cf2702523c5c006847508de11a47968f291e56145486a400d804a00a40068f2d02c20834798848501da35dc79382151e36467c0148025041a3cc40068f2d18ee3c7c3bb8ec51cd6163406b8f1500d2018c0b081b123f63a740e083851e4508360b0800d1e5a083478f80d71e2a085478d81b100d23c9c2cc8306841b3c9c10a8f1b001a3cb40b0802500521ddc0db8ec5231a3caa0b0c2151e363c9c06b8f1500d208640b082e51e6216641068f2304fe3c7c78e864915963cac3bd87e31b3245dc79490d31e49058607582151e3600347968f2701ae3c5408880c7241648347958f1f0fa20a040b08f311e3a1d342cc921685cb085478d80d71e2a01a408882871e463c740e082c91ba9086610a8f1b001a3cb40948f1701ae3c5403481110a2a3ca4048821905ca3cc41438f230382342a172c1291e2e003479685151e5213fc10a8f1b1e4e166420685e31e390866075800d1e5a035c78a8111018e482c9068f2b1e3e1f4414081611e623c743a38e63068908563bb8ec50432163406b8f1500c6085413e8f1f241a01a478e808f05063c8c0e091f923e204a478b812d02563c9c6a48d47078e1aac1eb82e4868b04a478b8f2709fe14544448f288433085413e8f1f241a035c78a82831e46070478e808f0779085610c8f2701ae3c54088802f0eee3b141ea89010b1a0f1c3ef9109042a0b1c452920485cb1a2c2d18f2e843b152c24d4219801a3cb40128029036e3caa0d8c025005203bc90580ed08fa3caa006c02f001a3c6c10c828323ee003478d82190506035c78a81c300d204440d891fb239906c601781b08433003478d802f043208749068f1f04fa06c60d8858d042d0876791811101ae3c5410c8e4b23ae070c03191d91e3908660068f1b058e035c29b81291e2e04b401783710431003606b8f15001a0b2421b8f22801b087478f8f2705ca3cc42cc834501ae3c540e18069022206c400691cc886f087478f8f2705ca3cc42cc8345058e25d4790434581ae3c54088827f1e3a3c8c16487751c950c1e1068f231e420d7495642e5843a3c7c06b8f15038604a478b806902220a0488591fb239a0b1c1648f2306c6042c1a28181039508c62cc800e843b483406b8f1503863c9c034800f0b263cbc8fd80d71e2a01a40e18f210222473416382c91e460d7c985400f860e003c1e44129805208c478f8129004a483417280ed1e4e087419cc4691aed087610e8f23005208c478f8129004a035c0b68031003a0ce4163834d20c23b2219cc08d01ae3c540dd82311e3e483446e421d8462087478f42318462) (ReplayFast.packedGroup 6 0x1641c3844907610d661ac83650dcd1fa6457907a8fc31a3443247d980de1f4630b88e48f4f1fa44164777850a39ea3bac64906a91dce2e480a08edf084c934476b8d2236c2381cd870d650a2634882888b77190c1a845618c2e15821cbc68f0b7615ac30691051c5d08ae53c8bb283e7187c3128cf88087075c032823f0086022c3b9839724321dac381822b015207cc1558609026a4172328c73b1045026e04d8650835f06bc1b581ce8ebb136c286475b811e49323acc05d1a291ce608581d28dd3017439c42eb85d60bb414186e88e9b14dc712474b8c1228ca35bc6910d6d0b2e3d382ca8e7f184c47246b58d3a1a3435a4701897e1d0a2c3c69310ce1b2441287a50b0d19ee30781f1106e45542c3d0dd0b0d18763e58bb28bf720c42dfc7c51765165e3498cfa8ae7254c33545718d262dfa2aec61f1095153e1f884a2894b0a9c2ae42db89020b6a0b9c173094a2d42286c05d1ec20eca253c099046e08f2252cda502e60e645a1417382e63692104c3d10411126606b846913c5103660e8dba823f047c0c5440b81fe015405e43c58a72277a1dec54f1d7e14221cac5bf16890dc63098936868b1854190826286731a4c8684307875638aa172c5770b550b6e1c393a48593344418a428982721ada143c0310042052a13cc279159204dc5f84279827204ec554406d812e01b41428f98849b11ec22284248487025c24080ec802300447ab8f45046a3d42118c6d50dc60dda113cfb91f0e059c77a421985662162107c6950d521be447b8fb705d60ddc4e98b9284171004696850c83ff181c2db856b0ca207fc2c24207854a3242102c6150bf106c601a857d02b7105c25a41598a6602d41d58460824f185c12141198d0e19e417440dd88d607143f5407d850e03b2008c011207608e47ff4011847e08dc7fc400f80b22f8a006c6330c76120c2fc4005800a003c0858f1f04d23c72002c0051e4e0ce40074005801a3c6c0028f2105a634c2006c00d0e3e00443bd87e30eee3b140078d771e4e0f5450a80d68023003c6bb800d0e3e00440858f1f000a3c841af8205058e4c2c8e840118eee3b1400180d71e4d00363bb8ec5001a003c0778061235a47ec3f5815900210036002800d06be3c82006c1b11e3e001400787771d8a35dc006871f235a3c9c8c68f310f260b1c008cc1b1e3900360078d7701de1ddc762807d233e3c9a002c00f01de1ddc7628061000a3c5479181c123f647e491f91d7001a3c6c164812700222292006c00d000a3c5479181c10eee3b14030800f01de47ec3f5871f01be39ec06e8f18801b3c8c08c800d1e350376105800e80d3056c8c59302801b47ec0028f150382003c07787771d8a01843f5871f01ba00340348f2481bb35dc007400d800a3c540e087771d8a018400780ef0fd61c7c06e80db001a35246a38f21059e0b6c1038f190417472c793420783ca356a0d8c10b001d046600780051e2a080c79181c101de0034357859705e23c5c34482b322421ddc762800f1aee00140778f270efa0f5413c851505c90016007810b1e4e3c7c1058f1b04d6001438f91a1235a04640d8824d040e00541e241b1800a1c7c8d081191e3e082c78d826b235a00347958469078200541a282048233001438f820b1e361ddc76283d51e56093427281b11e59001600688231e3e082c78d82c7023209ac3bb8ec5001e11d46bb919f01ae223c00283950ef5082e0068498836311d48d0800f0eee3b141e383d51aed003e0078f2680d300fc1ed91a4801f08c4006820b058e478c007820b041e3c8c3bb8ec500d206c478d826b044e3cac126920d0e02070c7968f2123ba24120acc2c7001a05648f1420b844e3cac3bb8ec500d248340d88f1b04d6093433d82191e621c041e88f251e5e082c794847b0eb509362cc8288801f003c118c46f08ea3ca41268f2c801f089c795806903623c6c135920d001e08c4144c59304323cc2126c2271e5611f43bb8ec5049a0f2c1e891dd23121292126c2271e5601a40d88f1b04d61ddc762920d135a3cc410c85931e3a2b2c3bd91ad0fc61c7c1e280051c35089e78e81b11e361ddc762806904d611a490683d50e0216348c68f31044e09347918287060e0dc478a8d41012a0a221b8c1c3070a3cb2183c1b11e36023c23487771d8a0f54034826b241a09e60308e9c849b06c478d81db011e11a43bb8ec507aa01a4135920d00c23a7423487771d8a0f5403481b11e3609ac10782050ef646b438f8e1b000a0e52107c1c10ae506c603481b1050a3cc48e281b100d2083c1e582851e6248343bb8ec50c8e3cbc1f38f271e4a11dc1bd803f13c601e2107c1b1050a3cc403491931e4e06c478e808f05063c8c1428f3104ce01a490687771d8a018423b820f049a3ca47c683870882434c2eb83b1230a017c8bf8f1925c634f2126c1b11e3a0a1479885e3041e03ac03487771d8a086c78c874d060d086e0f28d5c841f1ddc7628f2507a2083c78e80690516086c73991e51e31086e3bb8ec51e4a0f4401f81b1050a3cc423b8f1d011e0a0c791826700d248343bb8ec523a6397a107c1b1050a3cc423b80eb00d248343bb8ec50b1a168c107821b1e521d6c792803f06f60f44126421b9e623c7414587771d8a0fec2f185fb168e0f447928d5d1e32096c11a8af4836301b40d88f2b23b63ca479381b11e56)))) (q (q (ReplayFast.packedGroup 6 0x181c35a4d478c0e39e2561cac3194518be317863101d934de79d82f09a631a3c6e74d2d825e0c1c01a4c998c12181c64c4c83a24206e263ece8503de31f24e0c9c1076131f67e78bde98f30ca463e44b398b632ac63c84b31849078e0f1825c941b320c62e484b99de283200cc0191095295600c8a548487006412148178032205a41cc0191071347e00c91da801f00640074d1d8032356a68cc0191d01009600c802480fb006403e4d158032446a05fc019017d344600c9084949f00645274bed80322fb2664c019199132c600c8cb098ef006463b4c0b8032302a5f1c01917c518de00c86368b1700642c54249803209225c2c0191709342e00c90609a0b00647274d0380324e0a67dc0191c750bbe00c82ee836f00640db422f803208ba1f7c01907dd03b600c80ec806b006401a4cf983e23e9c6fe4cef827e04e45214cd7873e2992431c40110c532f60bc8cde81d304dc0744c878c2e3d92642c3270a6a3a92641c5c118b531f630b80b904c531ce30383e897330c845cc4c6d9fd60812631c323030a44a23a4c4850e913156309841702b617dc2ba838486cf0d9c37e41b180320ec414e8187036131463458179803205e2625c6150dcd24868a58552922b068c0e5406981ee01a200cc01909e6245200cc01912290e861bd83a0922b248438289148c4304ec3104c3fa2121c92601c35f05e11e7e292879e948f0c8c5234bf189fe1082196c32d180642ba504c2a514112f7e19480b90c2e09925eac0c700ed167e26d89b48ad715ac2cf45b78ad616dc2c24bcb80ba43825ccc31b22521a1c159879319bd26b64d68f111a3e42824d6ce59135a3c1a447c88f058219a477e4b8ba0122c125bfc0fd24ba14b42a045098a122cec5a44b2d846a3d0210cc5150431144e04580911e790b2628984810719086610c82c922411c7630f871c92a7178c4a94abd86f62af2567ccef19ee0ffc6734abd80ce11dc8f94abb95ee0a3459c4ab5840a120c66f4aa580ae07f2138c1db04e208b22abc557094524964928eec95470c8467e431d8d2604fc68642c985920c72540c31122b129ee1ea8e6a94f3448c85e874294c71a5c68e4a5d863e0c5252dd0b32172370a52cd09f208e178c84d4a55868e41848894a53811e09a48fc410f821e12aa203c40723d63942396c72d1d3d116622f8e3708b11ec605c86170f6129265248ccb0c222f0a524c60f0c1a2e9a165c2cb06a529163478d1894831a3c7e64a3fa25a1c6a50ad13b0fe1282e303886494131a746814657892a195a4f8c09918952026276814e82870c941948143039d1d4e2ff8e788e33120c21044b3865a12ca37fc09304b5155653c92248a87085c13e825a8a13170472a4153806200840a945078a0e183459645078c1231f2239c6991a050de65ef83790b822f621bcce790c0e2f6219ac1710a0e4a4213cc27914ea04fc52242f982e204dc17c414382860ca419084f309d61c6419a837908e62b5450b8acf0e462ae2239c22b16fe2ad21bcc54315590cd638c84f309d613c40a1832906420cd41bc8a3f045629221bcc37908e62f4c5058bcc88e732141158bfe86f32fdc1158bca866b0de409b87a31412401c19983350dfe31a44c28c670d3244cc8278f4910de21b443b866905561d843ce90b70ea206840b480f30aaa47344f884730a111bfe19a8333200e04dc3d18f35080a266462e8c7112c6202440990b70ea61e940b58169222a01cc2aa91cd0dde11cc37f4a09826e28542ed835318e21f14405896286f3290450b813f14120de40b88a749483290453d8dc114a9290679a8a8114b2258c1538171101248ac5fc4a15826e176c6348ca119ad176e1a987c50f8e455443885da92ef171c73c472392ee258a38cc4eb09e6050c19283290e320c84119872317ae2f545ef8a41141704e463647238e321c8c6478c871732321453147238e321a643918a5d14b6294c258813f19051c8e09b86211e6a314238ccabd15762afc55287191415050e0a18a151fcd150e1158aa285f336fc948414386522fc41908b8b09d613c439181430a860c9425f877d05f1285e50b904d027204dc5fb42f9829e0d1c17c89b11efe30fc50bca7b142e04fc5244c3f9efe050c7d98167031246bc7764c3d865e21fc909922b0cc62fe260acd0124ed2fc62798b8a851304dc144866920b92fae15390d697931a1c1754ba58d221a4c5804b938c0e2d425c5c329064a073a50ac325142a150c19481ce968b173c360437986f2301a50ac32906421b945a28609064a12fc28c8b8b0c0e1efc2ff8a149717105c3038c6318fa1efc3d18bea845708ac3354b7f9e6a28265bf8ab5027628225bfc13f026e29525a2c32506522b7627581ce9467181c2ff8a8684ef181c539427384ee09cc8074a1598e632543d18b0a93bf062428f49d3866e44fa3ecc497092632f239fc73f0fb126b61e99056931b1a5c7b542458c0a09124bac327187d101e237840692a710b4720493787be4722494c46924210b9635582e4874b14c41d24201a34e080248fc0f11f21241601c902a92031aac6da48dd88f62632205c1ad081523161f99156823f068c08f48af81163de2452c2b7174922862ff9030911f1a4488148898c0a2282424c69310911e2e307878a84b303fc12c487b8d1a1a4c5ff485981fe38a2425c05b2289210e11b90008fdb) (ReplayFast.packedGroup 6 0x2ad42104e798a2622ec2418cc89cd7185466f862f001939660bb8e789cab2e8c7f34e4f8b822bc2725c32712f5391e0b182ea97931a1433f8bc8990714cc00e81491905277634689dc8c8b125c32246b3827e101474486b28caf182432b4107820e099269bc6090c162e8267bd06920da0f54776445988fe1162677cd3712ad316e37d8c5a98a31b0c6284a3b8bfe28ea60dc5ff19dd08862ef822104c109c660d920904e1332e6658ce7080233da19dd10106752e4e3048b929a1f182c3038af08f6314d43d84bc58b862092122c647048927b63038e468493092487c49cd8bfe39fa230c8cb08c1112e225886490770a2c7ba440d881a20ec60e851a93371a3c68749958d0a15ec1d884dc91df2814477899b128627344ca89ec97872f145208bc2953b2a741c4857e94e317d42fb857b084129965388a6481af00f406b4e478c162eea720c60d0d91333e7be8cce9c7b0d2c18a415389b6054a71dc0b700692a2630f8a8899af182c3038bc2976f299c66b8a6a82a7054c5db45ef8afa17ba51cc60b0c0e28e271cc4631c6f3d9c23045ef8bde31f2717c1850a52131420e851e9c1703ac1a5497b8d8a25ea2f7c63302f217bc0718e0a9c57445c12e4c9ba152326a714c6090c0e332a13bc60904ed344e3618d1298b71b1462d439191b20e42705c57b18fa441c31d4dd5882a12d26e7c4810bed37168c7834d0a9213a20abc41b02ad20e65308838883310646054ba38c1618243038ba2924b24947d94db18baa36c26e0c6131b8a05e26dfc5cb13cd36d63198cad2115164e2ea85929b6314240be48d991b200c42134b37966e2dda5fec6c30aea20e65fe88390069369e3618575131932a601883b2969f125c2498b4e9937326c24a8ca8969314cc29a83ac94d339e45a44a6594ca12545344a71892e124c5384419883203b26cccd991dc136960b38fb49b37017c1d8459393ea12ca2c8c53108c1163e2c785910b2642022c7d01b0b1e40926ccd01b07aa407a006c00d0be93636251817498ff31f486d800d0af6441a63ec5f50bee025c0bc4bb780ba0eca5cbc3ad0fd12d6e7f88f470472403a51dc60b147526b601d8039000905d60ba89ac8bc73c3477385e31e252bd6497877f079a1e124facaf513ea0f7c1ec8eee93eb3be41ed907693cf2e5c5ad409b8c3e026a3f4c7e913ce27d477a4b5b9df242241ea907e966f2d4c2008b64964f185c71849e793ce0f34777434d81d60d32176cbb705d92c5e8878f0a95eb422477a83dd20e520963488867104a0e742c286651b592a664e4868d244a21c46c688648ea7024c13144a18f960aba196c753162e1d4c517832d0ea6272434e86b310de455458588b515310cb663e8b3713921a7435988790f9621bc3d791550ea62c2c63f832d09422d6a196ce8515ea0cb459344a1894231f63a98c7d161533be3038b6e98fb2cdc4e4869d0d6621bc8aa88790f9631f472e8e78966f1d4c59b4c6d8bfe20c2553c3f10ba91d4e4e487528d6b405435a484b99de212c5534a618cf22982561c67d1585210e07888428b6f181c2db4513864231b225ec08d0a250e9625e83a484831a4c120420f85e6083a6cbc68f10c933c60308cf09a2b024c68a449987aa1262104c03f0411081e34e8206894f0a2c253497187be25c2385c0910e1534468958d109b1b181c2ff8c489b0f293409b8ab09b0301741da4a6f873a0e6c53742db80fe0b6c2744ce9851a4ae2329c61f10ae224467486529aef39e44e4c9c90b8205dc58a49c98b821ac468389c91ee135c636a86d904b935768778aea99b7336c7c58ada9ab71c447df4d5783020c6a64fcc9f04b9354e09f8dee9a930a948674a638c363eaa3dec6b10f7927fe30b8a6282eb05d44ff8eff07b23c125cbcb971dea0f5c83d4c158972149428f915918291bc634c86f099c71a74152813b1c15210629786fb108132ae10b827d04b90d8606f80eb09510d5e1ab8360994f084c31c4ca382c60bc264fcf8904c13276306883098b7148c3734c4d897213a2508ca1116ad30967f78b02982b1a5c36284bb0d1522ae45583f8981b01541324be5868603b2561c68905c213a2555c14304c52a9612e8aa504c1298634284e88c8b1a6429c909482ef17040bb462185660cf47a18f9682ef1ac428484f102ee2d9a1a8c211181105de35881770a122c8c6838a2d0d3218842768b5882ef05dc1a8833d148e2d8434c853914c2191484a435182ee2cd434c866b06a23d24436832b0c8e42dc5238fab16c10d4633588790f962e04323835082ef2a5c55587dd0d62341c7c58b5902ee1b1c35885fd0c1618245788b5106421bf4531417782ee28b2555ca970d62341c59182a70d32324451649c98bfe2dba45dc32119c51ef628487bc9073130441c435d86ba33723ded22510de1ef45a1464b81660ec231fc64b0c7e27223a6c6011d3112ce2598b4886170cdc85b922b227e14dc185816d1c4912ce28484b3117630343828c2517ca0cdc6268aab02da1d345614c0d8e0a316a259c509117612cc58d8d47184a2f9419b9225189a2aac43b816d0a6e20bc71281c919461fc465344b39a8e12ca506c171182922ee45d8be7184e32ac64f8607222229b245dc8bb193a414c6a348bb917617046a388bb941a30945f28337181a2f9445d813b14d530367b8863f1701283662d8c0d141a)) (q (ReplayFast.packedGroup 6 0xe2c39587cd0536099c14087eb01ba403c81281c1037a40844a98fa91fa24074092821902c90c16441901709aa3b84030843501ea022c00a830510062004731829b04ce0a043f580dd201e40940e081bd2042254c7d48fd11c3e4072182d1ff111508b680b8095012e221c7e8900f08b60c144c141c387463b848098f47038610d4397822d10e50e8e7a3845d00a23fc426f90230b02406c21a804506f60e8c21187d289bf00544b6416b8e9e05aa26ac46d08d6409463b902088bb005487844078bbe3d1a077d1f10e7900560778014876710d45b1838a8243336438f80ffa34224a480d40ef820a03bc80c810d203e3b8480d803f06f61262077c10d203e03bc234901a81df0ecc086901f01de139480d8fa901fe2e247708725221215646918fd115020c440e3915081ff2e241d98ee102ce3dcc090859e81df405c06d80e101be340c809826d01fe3d1c0828ee10072022c5f080ef09ca3ea40e08e5e8767041407f8f47021a407c80d801517c2038406f80db1bfe380477085591a06404c26a863709be117480c83b3203a152427f840688bb043480f84690a6e2f84077837b08ba2412271c72f23e224a222ec0390e421ca43ea87c10746117424d44dfa0263fc406b92c701510ece1c383eb0ab2017c7e3875907660ec44fc84e509be345226ac0ff1dc23d1c5f081c30856005407f8f47021a407c217901d086a40641c384d51fa23bac16480db01c2037c80d8d03202611a40338dff1c02138c272868b1f5217c40dd88ed2049108e8d08928802b108c00a4637821a407c32790228847043480f849501be03841778f470216404c11680df01c20bbc7a381051dc22f846ea8872845b08dc80741c3a462241200ad021203603fc7a38105002a3ad480e4015820a3b8401c8d91021a407c2358be10e1e042c80981050116019c086901f08d62f8407780e101b637fc215843511364064807838711f609a421185d7002a1e0490392e324624b4446780d7037e3ea402f8fd1024a18da00ac23704d2019c1168d3d03aa00547f88d191c663c6c0df81c31fa204947d440d79dc2035c7f84eb59dc200e4086901f08d62f84217870e9b97404c32490249b23364408590129b2340940868649203d363e324901297c30f2c086901f1b32406c5ccc3cd186a4062592c4e51f512b063478b2494cf36446c786e6898f090c0db8126853b06145cc41838306131c14e437186e201ba425c84b14ce2b0409b8be09b2f2a445808137144d333630f85ff1b95296e1978f1c8e772e1439d483b8f961da41aa883b03412776200871c925b1a4c3048990911f1a44447469b8c02365a323c6a1066e402a321c1371d7622d231fc6931b96199c82e45b982ee2c54198863f22a6191c4ee459986622c3a2b5cab3027e30da21eca5b0c8610f226ac5151d6904be3428687025d0ece26a83b280f71a6c2b585b8800711dc2cc807b125a005400190ab078527464e88ccc995f071c3174b6d8e0a2db259bcd57166d17a68aa880b0bd1160e40591550b06409a302c625195d17a616086691f95089630282250bd24a42797c32b1d1139ee6008e7a9e5b17fc4e48fec9997332c59a4c61864231824d6c9ad00ed18de31b88229e57019c048846f23f13ca639791f1086e16342e6404383ae010c85d4f2780be01641314ef78126025c22f4ef38d2e18b45274ed99de63bdc2828ed88897181c2254f25a1f63c8e0f78c789e430c6c78fc68704093c7634985ff0c3e1c74418887f112248ac37a8505180d140620b85010d0a12d2686c6931a19043e0a1810f04c93c6e0798a5288cf119c216888a9ac30c446b04f19a37a468423a915f1c1932a607593989197007465444219196108278bc91d1e153c5603080671de118ee23f863a9e2712142d94f0da03611d48104b4589ea2d12665c28d15e12b3e6658ace92bb28641468a20898313044ae84e91dfb12042a44e478d5e2e1472380349ddf468c64f4ee78a7244f44b14ecf8d8a149c6434ec98fe244ec4b14c198d5e3062762c2b71d9d277e293841713bd3afe3498b0698ff23c463f4c9d8d1e327275dd12703413a969df8376942b285485a46659b5a1994698420f8d8e083a71bce3709453a76512839f144d3a1e7438a18947b2a8409b8a3c98330adc60c445981c2104422c85f6841f0acc19e831f041d3a6646584269d1f14cc0a48bcb205d2f163038bc49d130acc6754e8783e2286a742c61f161531f663e85f9090601f2527c6c3149d3a060498260821304242314c4b8d86312a618c01b005a0ecc6184e7fa1f62c2a73cc5750c5e18d220ac41500693756963890486e3140434283709a5b03ec07b8ef48ff7300400c47499cf22a8a2c5c4110b15140620b850086e31b0c29a841706e21fec0c2874898ab0bec7364c0180663aea2c4c5890b1506c61d284bb0f3e0c1c0d841019c1604025dbc2a303de29ca505c68f14152a0e20b8c550a2518c670386311c7929de31788c094e733ac7d68cdc8b0704fc16285831d0d293e2ba8a4e94df30045418ad7116a310a535ca7314ee0e64535486994de2eda20cc02d083112de2bd8dd484031b1486a807f096e08048dc88689a2b0e946964c5598aa1c0253dc46914f509e60c982788203040468a4d5797263f9a4bac61519ba0d144ba8093016639e42c58ab50d0e355c0bc4e7b840a) (q (ReplayFast.packedGroup 6 0x32408a8009079606fc0c9804f0856009c2228f47023a40640228061118a3b82030c91f01e2093a027c11500d6009e00a8027109a3b8480e80c90796002480d8061035a015406b90ed004f045406483f1203a047480c80c90796408c0b78055009e016c7a38ee11fe21604013416f9f52407406483cb0012406c72887df2212348c7e881a3001203241e5901b1ca21f7c8848d231fa2035c745414d835a3d1a08ec11507ca0322030c0611e8d045680f80c90796035c0048015022a406402e83ed1dc2406c08e848d029a43b481081111f5230fc706411da03e3b8407c901b0012064c0d681a31e8e3f4401c891f0e3e1c842019219014e35bc215901d0b3e04740888fa903763c640bd8ff52041045608a8121a52a3b8208ac0d7029e00240c981ad032903260048015022a40646608ee10192048480f40c982de045480c801519823b8401f901b01921c7c8d0873d17a23c32064c0091c0203220b7c015198205ba0dfc0d7029d065612f8f4682df0454111415594ca407a08ac11501ae232a08ac9b501af13b406b901f02aa13bc08a415581ae407c26d901902aa1324004801519823b8401f8cd90e421f541d0901a82ab0f3480d411589b640640988009086a10cc7a3889d1dc20f6c5218ea714d9035e06b84ed094501ae00a806a81af10ac26480091c02231426d8ee1203200fc80d822307421f5c39480c9923e01dc7a380f702de404a030c38108de278c48f4009802a018480f8563039a018480f856300123d1c0648ee1007203c400a819301ae12ac251846508f611fc215901b203a029c1c0872b0f9a03be10f840881af018480f83e52032406c1bd83f120460f2c0c9856300123d1c0648ee1120a00247a380c91dc200e40788061203e005438f87212342486469d80a7204a10ac23f84a88193018414b901e816b36e427e406b86c2347a004c061203e032403580b5001243fc770400980c2407c0358445203a114c21580c9034a3f440d68f73022a06d40c98dff1c02059c7d49229032a13941ad83bb2042405c80984710a0a09b407b800880d7035c030901f094603240d68f7301de3b840b38fa900c2407c91484e52042024c035802506c640940a9c6ed202d01ae030901f019206b47b980ef1dc2406c1f2901906f60fc481183cb02ce3ea42728f0d034a3f440ca803b011a0454049901301ee33c472f806b04ce32c42c740ef80c21c2480f40d780c2034e2b1901e8193018480f80c7802a158c0e6406180c2032400a855f03990186064901b08d2018424480151bfe38040a9854b039606240aa8d99018e03bc00a80c902a6072c0aa80c701a61bec1a78e011bfe01840c4901b046638c412b825520263f0406b41bd89d6053a0aac1530a96032480d846900c2122400a8dff1c0206247708d9901f20554077c0c11f7a10ac02c849b203203bc40241559c0237fc00a80610192054c0c48ee101f21bec1a7901b08d2019c12b8e311fe209540aa418981fa2c9c92e4153802a0734064d01b08d2019c0308489002a06b40d281b51ee63f440648ee11b32059c01d8fa902a6074c0ca818920320dec01d8498832b06fc272902083130d3c77080f9011a37fc700818906b60eec80b901304da47ba0c4c059002a314c22b8ff1054205568098f63201d054e03080c91dc203e40d28fd1036606d480d846900ce00546ff8e010ab2159481086e7037e054c80c805918a6115c15080d7202648c4529900e82a701840d28fd1035a3dcc0648ee10ab240840df854b007612246cc8115011a406c1bd80f908d2397c3878cf104ce10b403582ef203a120c31390248193177c030408180aa4b62031d27500aa06b420587450a8101860de901902a601847d480631e8e03d400a8b891dc2059c7b98883202e02040e58739122a064c2ac8fd12042045c0644081837a40640308fa917123b840b38f7309b6017404081c902a902060a980611f5200540de901917123b840b38f731106405c0318f47039a064c0d18fd1022e0202064c46b0191020607a901b08d20322030cf4700c2054c411802909aa03d480d8067231e3dcc0b28fd1032a208c0888081202e0326064900e8103208c01483631c1633ea030c153110601847a381bd2032054c10c818903263dcc0208c190ca20ad4811809d002a406c1e98987203a2f8c0298ee11aea163c14084831a8101867a381bd2032054c10c818903263dcc02080f50116122400a80811dc20184272901b1b3240847868987203a025c1c38883202e1cec0e2827300be1fac5ad8d6883133dcc60c82c7002a072c1a783632086405c0c48fd1032a2434807402b9dc200e402e8489070e407480d8d990056446210cc1bd023a40620e1cdcd0ff5054e00a81bd203216542448d9902a6064c7a38015037a40642ca8ee12026241439092191086403a0a9c015037a40642ca8ee12026122432790231b320fac0e18fa902ce054c7b941c387d600540e6811d1ee613ac425411d823a167a0dec015037a0f2c1ed80851dc106f67a38435072612241d181c3037a038c441822d255906f626a8ee100c210d444182190466001c39987c11116152c39c93bf052608cc003872b202e13546648273202e03d404580150fd603740e081bd20423ea47e88481024a059460586510566448210cc883202e1354770806101ea022c00a83050326) (ReplayFast.packedGroup 6 0x204c2b687a5168e3d7c0f78974843317642a38185042b021c05f41e18962380c26841d3837a06d434a87d1066e2c6a0dfca230c162bfc0da9111037d072e2cc8145944606d40a281bf89de2cf20a2c1bf15fe072c5a081bd0276074c59f8529028a14dc202889e83a72bfc09d81b50e4642d458d8813041e1f2c1a98b2a828b2bfc0a281bc837f2bfc0e58b41037a2c3c0f081bf167a04ec0e98b3f0a5205162ec8567028a2c6a0f0caff161e06fc59e813b0a6e2bfc500913e83a72de485a41cb89e606d20dec1bd03962c3c57f81cd16562a3c51181370f462c6c15986931b4605b40e68b2b151e04dc3d18b1b0d2626441fa832b034209044ab8ae8839b06d42798a8f15fe06fc59e813f036a2d045118ec9167e0a245cd8ecf1931072e57f8a8f144604dc15281bd20b906fe27781b4837b181c5a141b5968614243038a68832b182c11d418982ee48920bdcbe51d1105be5f4860d1cb230120aac6c90f6e30f45fc830d0a7a19a40f086030eb5054e349860b110105363078bdc828b05b46af40d9867a036205ac0b5039d04262b18f16810b22740428c350211048635f8f86823b34fc75083d11d25045617f82ec81ff285c38287be81fb04dc56c40f58856355a078c52d0ac103be4f8819c81bb04fc44740d9856633ba06bcaf915c607c458a40d59fe6377a069ce87145903267f99004818f1b9c33a8314813318bc70340958a2e2e7a043c31f178101f65388e0b117501de0b6832b12b101ae2ff861f1b09019e7918572809f02cc13040498a5a3d62023c5fd12f50106023802b0082351a023c02b00820a6466581f905fe3fec573855506a901162968d56808300ac2e08b350b8216e2015c29903f22aec7f982ff1ff5009e2c38e7e802b2bdc5bb8b291fe60efc5864009802a0a5c00440138222208a004c015008a406c6ff8e011dc200241eb8223204648a410a90250026113422784e506b6054c8104013802a3b84004901b07ae408c2b1854e8013009c7b9803b0026407480d80092156394200ac02b002a064c0208f47036606d40d283cb1b324704886402b802a064c0208f47203e011402380f90055011e009901d203639443f18729002a064c0208f47008a009c7b98009175600ae3dd8ee0802b406c009901d004e3dcc00480c7203e005487a8ee11b3200ec07c804e802b031c80f901b0026407400a8dff1c02152c01580471e8e03d4217908f07962e62023c0fd031211545bf402b818e407c009901d203611bc7708d99002640740138f73001200ec07c802b00ee406439487c1093610ac21782591e8d011680d8013203a0e042378fa9008a01ac1e480470e8e398c20485d7009216343194049a036004c80e838108de3ea4022806b0792011c3a38e63081218ac81240478026407480d8fa9008a01ac72883cb070211bc02480271ee6044c0338091001200547068d2320b240847e8901706063fc4023807d08121fbc38381d9201d01f600a8095045e004c10f406b804e3dcc0898013203a0e042378009002a1f6c3ef8e63221210247068d2320b240847e89017012a08bc10f40499f52406c009901d004e3dcc0048ee10076012403e8e508093009c7b98ee1008a3ea40898013203a406c1c0846f00120f2c6cc83d7204608545e890211c1a1d1c73180ee808b009c7b98fa90026407480d846f0012011480f806b203210c47a387091dc2088c024873d00fb1f7c3f191090e522f54708406b9f52011480f842b07ca0362022c42b00264074217842d1e8e406402c825910b2064c7e8804501f22e2477040458376009c7b981132036004c80e80450e8e475c8d48f2b02f6099c282902105de12148128275201d01160dd80271ee600247084013802a01147a3801308f611142b184a88027004c80f406189fe4e92009c01320320024035871f19b20184770406b802603fc80c4061880e01160099019008a406c14b901f008203d421a892908d20f340c991f1100a087487a404581323b840788ee1002640640138f730012406c11189ad0e3e46848de873d01aa3c347088b24802701140098f46809f431c03b4041a03e009c7b98041001201ac770804f203a10bc6cc8060809f004c027406b9712013e80f90192036138c1c54045889201641c380091a5201148628154808b0164224838709da0ed2009c09700120054045804507960fb41f283eb20363b8478a901f204603e448f84690e3e46841e083c70026163c03584831f521394810807d1a810116022901f08f611043894045808a013c7704045a036011407a8009004e3dcc020807708d21c7c8d083c1002601ac7d484e52042019c0458097002a021c24180ed00fb01f413380dd202d021e80d8009004e3dcc02080f500ee1c7c033808b204a021c80b827b01b9021e4418d8e80d700243929109012e009c7b9801520b2383480b9021048608bc13f8dca809f0054043404589122e246cc402b99b24cac2334027804e06f40a692951dc200e4022901900ba064c013800903463f440278fa90ac6407c0158d9900c210ac694404f801206ec027855b2042348c3a391a91fee13fc28290d32039013e08b81bb0012051480f8ee1007203c43958d6f014e407421583871a51011602280f1024101160c980270a96005402288c51982407c80d83cb08d20eca022c19300123b8412f80d2804f))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc3bf801502f905be2ec8e2503562aaa0abc4ef0ba901762bf833b003e38aa026c05d042e13b40b78059009a055a0b7c05d042e05bc27784ed0b960e5427584b9043a1b847eb825b01761ce210ec05d042e13b40a18f2704c601440ab4217828612e430b80b7060e016c131416f89da003c27785d51ce229f43b78ac282af0174275800f056613bc47e8e5d00420a8c0a184b902ae13740988149081a355c64d8acf1aca41740b7415789460acc37085330a4a037c0e78eef06de043e2ea89f480bb13ac02e4107872a172c6da405d89de23f4341814300ba27fc6ab8b6b0e962d4a02ec4eb0daa050c02e8b851d020dd4835405d8d061b5c36a869700ba0eec15a81431549017636a8143039e01740d6801880bb1b5c0e786d502860e9482d885900331ce4130400f8032003c0ab805d056a0adc04b8c010069003e02e8019056e003c15a814b09de1b0c30a84d70a6613b42758687021e1a5c08341cd86ea1ce2083c6150d86050c2518d270dfa355c08341579e3e0062087c6150bf2025c20a405d801e185402e805b00aa13ac0ab84ed0a6216442318411021d055e27784ed001e016c02a8d5709d6050c30a82650d861a5c0ab84d90dcd055e25186d70c2a1b0c37e81079936142418c85d52111037e3de80de801f185400c8687020e008425c8307001e006e2fa87190bf1003e00c84ef0566041c0e6801b09d60adc15a86870c2a1abc0a18525182a1e7c81b81571fb6003c1328cc90df907360a180b319063f6c10e410780320ad415b81430c2a07343a98035042e1a1c5f185f309da0e9427584ef050d020e44e810701050a1e6ab88fd0c3638a464d85091bc1085e00c81430c2a073427586af09721e7c26e902f0dae085c0e784e905be0b44752421782860adc15a8753006a1a1c27286af0981073600c82b503f9006600c84eb039a084e29981ce839b13bc00c811589d6050c34b80298dfa312a00cc6c30d4615ec2be8da70c2a1abc0a184b90d2e0064014801d02c645346558c031c8d006627684ef003213ac36186a30afa369c25c811503fa43cc02f83070ba2070e251819582ea011a08ac4ef003213ac6d386150d5e050c25c86970ea6314418386150ba20e546ab8b750176099405981cd16a60e5c5b840bb9aae326c251836f2111006636186a30afa369c30a86af028612e434b80bb003213ac26c811506320d640e18cab05d104562bd857d022a41ac01a41158292073a00cc14309721a5c6fa8c510292006206fcca5045a2f9c62e82f9158902ee6d384ef0d2e12e436186a309b204540b1857d0c2a1abc0a180bb05e246c465540bb8d860d5c17540198c2a37d43618287003230340a540158b022d0a008c0bb0a924efc00883811d8a061c277816d01be40546bb801481bf050c0178f6d0c2e2a9205dc545221d004627881cf0d5e130c0b184e909da0fac1f2914d07020e4c08d83871d8a14542a3851109e213d4017801117da0e2c0ca8217183100460b182b7003a00bc35780df06820bc4109827d0176117c2a185bd0bfa184c6bb801117850e2e76285150a8e144427a84f102c60adc01786af17da065410b8c02832b3b140c3801d071606542ba84b4832b3ef422f85fd1aee285c7f987f303290e2e0a186170162098a1c3c6af0986058c27484f1221e152208ac163056e00bc357811522c50e0640480310eb106565fb8c69032a2ec21adc4e70ef10d466be8d7f0dcd001e7948006817702ec05e81430fe90cd62ff9110860b177c637826485db45346b542a1889e128a14dc9b119ed0a5e3478ebe850312ec3cf87ed0a3d039607288171e2509ee1ce8dea84eb1b244cd87a521b909ce09d888e84cf2e0c3828b8684bf0ca4625425985e6057212bc33904760a2c67642558a724302127cd97027204ec546422d848628b411685c309ea011a116ca2d045a2894347824f09d61d2c515424f945a08b4512860d144e3a74332424384aa28b2116c22d1442286c5168243029a2862121c22d144228b4347860713223e14195832f143a3a2450f422d84ae28c450d8a2d0d1e08b450c80d30c1e1b243d282431f422872121ca1b041e093a116c25714621be41218a07143628b434783251d9e28a41168a2f0c0215b436488650f4a096450e820f143e4a44277916a84b3286c516868f141a212450f84b10d8e27fc513422d84ae28c47678a29064a185c1218a07145a1b0c8208049144e45ac51584b10a72096450e86070459096650d820f066a287a12bc7051459090e5168243190a09563828a308487286c5168a2f0c02090c069841f049f08ec50f4243848607245154243945a28bc7928617145a28bc30085350d1e16d44e48a3111ee3b3c0f08a1d1452191c50f424189f6011a116cd491435088e45188a8809f0ca4027421f8bae3cb210ec61504c5072e33c81ca843315e41a841e18d8e3e7a0e9c5ff0ca5072e3388bc8837f182c24741bd8aea17ba04dc5ff013505ce09b819a828b182c4bb4047944606d42798047165605cc0a2832b036a06f41978b1b148e2cfc2778b4115fe285459e404782e62bfc0de81b50d2a1be41938a23041e13bc58d8b3d054e22c409d8b3f008e41720b9cb0f02e606fc574417383962cac5878145036a1be40e98a2315fe0a9434981bd120e1a8419b8b1b168613bc0b98b3d0276086459f84d103c2) (ReplayFast.packedGroup 6 0x3c17d8533005212e42768021028606e405c802d205e2e2427584ef094636fc083402d89da00a40108533028606e405c8615097240bc74789950fda17e2014c02909b613ac0a384ef0972050c0108e8f0a6613b434b8033005a185c057804c8067185462581bd040a2ad437e8097042900b601484eb09de12e40a180211d1e13b40078033193600b4894801106560274502805312f900b627784ed09d600cc64d84a30052136c0a1802109723a3c91081470262003c021802d0c66174c0f98395214d00b601686ab102e0e42021c05505fa1fa40214055838e021c20c403389da13ac251800f09da13bc91084db0e0a01545a1402989b613b4910803309de003c34b8029068e459c1a680d100b5014e350809a8053136c27584ed244213bc007802900a6185c251805b8966015617d810e80a700cc0108533038e136c275814309da12e47479221028e13bc0078697009a128c02a805b00a60c642c9405b928e205a02ac00f09de13b425984ed09d614cc26d81c7009a128c91084ef0ba605d2029c00f0286263415e81e704b9013605c8e37121500a626d84eb028613b42999221026213bc007869700520bf419689b120ce3bb402183d120d1010e63d8c271e122f9a019c00f097213ac26d86c50cfe19dc36186c71b8a01fc46c87b1231e1302010c1a3097240bc02183a5004200c427684eb001e059434b80330d5631348ae89c1030a152407588e901c900ce27684eb00860e9425184b9205e0e4c277800f072a01345a78032809b2d0c3de8605193607fc5ba404389da12e481780530762010c0298055097214cc059804c80ab13bc27584ed0baa142405d4053808612e429984ef09da1a5c30b862d221a0ac46d883ba809b3f5c12d4043897240bc29984eb001e13b40a18043009a014c1d8805d1fae1ce412d405389d6014639c82b0809b13bc19682fd09d600841d2891d229e077c886834b009a0a6c259404d82ca13ac8a7891d030a15246848e3c808714cc27781148067175400dc2fb2111005601986150afa006a008cd0b0635003e276869709721abc007804d002200542778043072a1744879817c8087300419d4015802213bc35784b900860054275805f00b63f6c0288307205e073c06c84a30baa05d406f401589721a5c00a86af0f720042021c4b9009a1a5c00a8d4d0022014c2988d9b09721abc0078011002a013434b86a30b46014c29885330a4a221429585e50ad207bc27780550946397428481751686037c74b80430c410156295821280a7005434b86af002212e48808fd703f9005600884ef001e1abc25c867f0d9e005402a80832362137200ac01109721b3c879815d002a46c4169830909b9005600884b90d9e003c2778015006243cc01986c50cfe1b3435781430b6647a495a826109d613743f692630356313200ac4b900a6020c275801481071b1433f86af01c20c0c0ae805505a60b6416d40558baa16ba029c6cf0cfe1abc25c84eb09ba00540708cc102ba46c44c485ae802b1b1435793ad0a923b5c62690f30355004627684ef009a003c25c8697002a13ac0ab80111ba213743cf86cf0d5e3a646ab84a30a12326c59b90a4808716a416c85091936014a008c15700aa005427584ef009a003c25c8697186a010c0088d571b621a8c2d485091936014c25182d92111014e53085571f3a3c447e490a702ce2a22008c055008608440298c350286013400a84eb09de003c25c86970a62185c18383a50ea600d40b180b501060b4c3f680b900fe004441c40b58c2e14c402681430d2e05743bc89ff06b235c2021c05502ae014c61a858d09de050c026801511fa13ac35784b90d2e240402185310c2e0c1c3a980b502ba306468240b58286185c3a986af1b620d5c6518d04810709946d883188087355c1d880590946142464d80bb206a403483280431ed1014e0ab805509de013400a84eb09721a5c04185fd0d9a1b8430b86a31a9a1374150856907620e4c02982ff0a12422464d922510de20dc4f385851685020e277801509d602d427582130286015402684ef09721a5c0418265113a01640a586cb1a9a0ec45ef8adc82972944373408382861a5c555889d0fda020c41086e68107015402c804d09d612e434b86cb1a9a0ec405c81ce80bb192c817405589de174400a84eb009a003c0a1869700aa14c430b83a500ba1a8c4ff857f03da097463c81cf06320d9408c405d802a13bc1ca805c80ab005427584ef001e0e54251805d00aa32b431990a70103355c64d405d828612e436686cf02fa1374029808280ab013400786af0d2e1a8c54e804d0d46005400786af028612e434b902f09ba05d437080830042017200ac4ef009a003c35784b90d2e005436686170d4601540f5814b0b9615fc1c480808297015402680150d9a1a8c30b84b90d2e35342d18fe9010313ac91081c280ab005430b86cd009a003c25c869700aa35347f484eb0946055c2d68d4b1982065202ac01509de185c2e59221008e13ac3ae8d8c802b00540a1805504c5005600a814309de013434b84eb0102136437383670ef2388c12e40818286020c2778db0802b136c00a84eb02c6050c0a58055277e099200ac15709d6058c0a1814909ca020c0b780150356135c04081cd04c906ae0ae918100fd00560a18083009a003c3578697155602e41268e9915ea)) (q (ReplayFast.packedGroup 6 0x196432f8ccd001623ac1bf876900b902de0058091016e1bac38e88eb1fca0dfa05bc5270a32248c005809b0642185c7ac801111d627cc1bf8769106602dc47989b2816f13b44ec869100bb1b2430389fa8023104c49185270016026c19086171eb2024404785ff0bd63ab4403832b1a2200445d2887e802302dc30b852709f23f6c1d5911d1c71002e491805309e6244c00880cf00ba002c4878069011a024449580cb128901a6198808d01221c6c3d68c4480170314159805d0646444c08f801103f2031419182b3062a036416a9113058e002c066808b011e06940028f331e7e1ce47ad8f4b1d8e059c03440d985660c8c889808b011e06947a640bb82762d5a02ec0c5002201bc28080cf00ba291c19588f511f22424349861113210176062801100de1404067808901b201745ab893912e61a4469b828d1b29017605d8927126a1a4c02e40d9830a38bc19184bb18c63a3c52a40bb8122022c04780bb0c1606fc3c787ff0c7a0edc4a740bb8116023c05d40cf802203140378933134a033c4d08501133a18441c1894a819f269400889331296023404880cb82a6207438d40c58022023448180511262367c4934051a26a022c0478789037d00662f6865b0d91004600c80510022032c25e917b018a1a9c27484c32241032e06280510032004406f88ae818b00640088efd0189014602880cb0d8e00640088695019e22bc6b0891d084a108455186a91ac5033e00880190196033c06c8ee5084d03661a288bb113639ea067c08d0116023c4fc8f3881970044062c08b0122023c7a74019802200640c288ae803313bc00c8011174a0314048808b011e105c7a740c5818a023404789fb132631cc58540c58122023c243401980220234045808f1e7213bc0ab80c500320362062c08d011e26fc5908b570c120c343488d008033004430a83290031017602e8782802302e411980c501960334067808d0122023c00880e501d626944df89e11642182418681550f6a197421440eb811a0244045808f021e1fdc31e81151339039619481a5002202b405980b9011a024404780e513c204e407589f2827302b40598329011204e2072c08901ca04e618d86150d0e0aec63e912881cb024407289bb07fe271a008c1a50a5204e40b180ad016602e4046808f0022055c0b78fd901120234048808f092e12544d58981061a1ecc3db8845113217ac74f89c71236172473c416f817205bc24a832f130105be046808f1fb1058e46e8dba82af0234047899d12fe18240a5c3e9129500462948089053a17641c78537002213147ea814b133a016c4d4414b8122023c0a589c712ce1a841988eac82971e0c02d87f71d8625e209cc529034a02cc05c8091011e26944df86090272052c14e85d9071e27cc164861f0bd63f544228973112a370a0a5c9a5011a023c590830d0f6e02340478db70d9104e64d28089011a02446e3851f0a3a131429b8011187a2c8208ac981137628fc186410f811a023c915810f13420c344c5410f902a0234048871a820f06f410240eb8bd6213c40e836901690396072805b13d1039604680910e36206c3fe878281bf45ec3538e4509d1005605680b301720a740c08cdd013200540de8c7e81b3036404680910116023c31e87f72456016c4c9830d135103660468091011e26744e385eb07fe21444dd87b7030a0c344c040d18116023c0df860b218502ee3c681be813746648df405380a613cc4914083956a015630a858880a7014c02a8923013602ec04184ef1165020e05d80830122023438d86f90d2a0234048808b1036207c3fe87690f6e05cc3c384ef11b6261439f863d136d02ee046809106d21c3440d88450176286c09c88c901a2253c6428b0b06da256a068c091011a13341cc84f5129902ee048808d06d2206440690b50459026e37c86950116255445b84ef09ea273c4d7843b0276026c4c5820f12de02ec32189bb11ca237a05dc0910116034204dc7550f0d015602989f713c213bc5828b57117a04ec386405380aa08b4029820f0df21a54046808b013610ec0f08e4b0a4e02ec27a80d9027206643b19125101a3b7c2678669058225341cc894e81b3024404588c911aa235c09d80d189220e6426990ad087102ee046808b160a25cc31188e28137014c10786f90d2a13bc045895112d610ec3218e4b11b5014e37c869500a6026c05d84ef130902ee4a4808d011621f421d8e4b11a1026e305860912623b3c4c040538df21a54046808b013610ec7258053160a232427a8a1b129a04e44798b73033d014e046808b011e1e1c3d987b50ffa1d9c24588e30f060fa430580528137026c05ac4ef16ad026e04187870f661ff43c184ef0f0e48ac046808f136e0fa45608ecf0c1624ea041c4ef12a101c654f87b280bb1ffc6e4405b8122022c047863d0e8217aa02ac95f0d26016c4a0805d0d921e4402a405d8c16250202dc69300b61fdc3fe922b10ce1e1c4cc805d139618344fe405d950617fc501405b8d2627dc048808b011e18f44e5805b090e280a02dc08d011e2a0c4cc83e90c0e27f202ac08b011e1e2c4fe405391ae3b3c463404d8d620102021cf7b1f5e059c77440338d263592016c071008d00a627581cf004300842998143005213b401686ab037202e425c902f09d613bc007805d1eda0a044118c4d24c61754172402d89de) (q (ReplayFast.packedGroup 6 0x394c34b91b11c3235ac70d81110e42377471a40038002394c07b816717561c7c8de8003058e057a001cea101ae000c7398e188007059c0008e5301ee2eac38f8f191d7a46f4089800300ea3b041c28e8281af19c43368fbb0eee16ba06ac3f1005501b601583f11a7d00ae02390c90055017e02f80010dbe1a5c36d81f918020ed4228826080c700fc01e8de4805704740158de91a5d00ae1e783d71a55009634a8b528003035c336867500020094958836301ad009600080d70cea018c00082e305b200ac01285a51cde395c37684e51cd1018e1b783630ef1009606b836f0056000406b86dd0ce21b7c36986950d2e1b6c736809d02ee018c14a8d070a122d7431a8a3102760d440a78f6100da009409392951155018e34a81f901a900060b1802b0ce20634000896907ee3682000c19908ca00ac0c683cb0306035c14a82930002163436e86710cda1b7c36986950d2e1b6c17d8a311cb634940ba83c70fb646a41b18e5702ca367470b816707de3c4c24084c706a208347b08d8100c505960ba819302ca208c6de811111fe38820ccc0d7000233220bac6dd0dbe1b4c34a86970db6053c0ba418d8d2a17542848c5483071c140c68d570d2a31e417d8182831b035c382802b0ce219d40f7885b1182186c0cc9165031a0cac5e38a5d066e2f3a0ccc6710b6a36820c6c7050cea459449f832b14ba36ac60940d7833e066406b86db0dbe00ac338827f031a08343c988c0833f066436d8671033e23c4956419f8d2a0bdc72b86dd0dbe19bc36986db065a031c4d840d78d2a0bdc0fc8ddf15ce035c6b183311cad066633686750d2a4ab413f827d17e500ae34a85cd0055060e36e86df0da61a5c36d87bf029e0d42015c6950b7a00ac1b78e6c80571a542de8183005619c47878cdf0d2a18cc0f98ec0830719c40c186db11e200320c1c9c90c663b0431289c90c663b04382861f19e505d607f835082df43f402341638d2a07e434b82fb1bbe3fcc06b80d30e0a2d646718b0682b323c467e40b386d631d2056c0ad01663a241598be506362ad40c0817882af1a4c7c240f381e608fc1484155916a26f4479414b99b62c2a09cc2b9222504ae522860b1759047e30585ff171d04562978e14821f14b4618849f1ded03f65a7804681d703f4582405d847a01745968f52819307e406440e58712118206fcc13116a2ada06cd05d0cd21ada068c6b1028a06d2067cb2916461954572400b8016214a066c00b1579032e00591ee818b002c72f40b58016259200bc00b002d026e00591cc81234ebc118408f8d5a302465385aa811b41145ba408b984a09ea044ccd315a604fc239407d827617a2038c60b226d01a60348239047e3872034cdd7046e376a02ec23d094e08e47fd405b8c3e2b7a029c2450449014629a8613082e13b40c181591b82056a024d0cf176e0c7200cc6910d9100465f78aad01462df2005c00b0e0a245a005c053001600644568011026e252a008c00b011a022c0cf80530032252c3b38053002200640a989328033014400888f48017002c464800b00a6234c349801101a2231a008c05b0022248c00c8049016a2784046809101160da440f876909162c12024c011121e017449186f700321a540468091009201a40a18c4b0a561cc44eb4069811a022c27b80c4809301c440f876902861854491800b01360234045804900d2122c4a74071811a02441b4814300d3185449186f70d2a002c04d8c4b009214ac4db405d80220234048808f00ba213c40e806900e217fc2874071802202440478e9113c901760088091011e01742f58069811a02444f4836909d6276202ec091011e20542f58ac113f500660058091011e01a440d8845003217ac475401980d2207402e801880d3248c008800b11be0234048836909de236a00cc00b119a185402d88e300a6234c008892301361ed444b80191b860c8430d804900f90176008800b11be01a440e805c80d302340488369001e236a02ec00b00a6234c3da87c900b9016e008800b00a60234048805b11a6237c38d8069103e23343e587b700bb0064159914719d5016e046809106fe1d7c40a871b0ed2004405b89e48023248c34a800b00a60224008807100b6149c5418417097e36ec3a189df09de04ac29b802f003a267c5fe86911236269c312869f0c0e166a02dc07100a6016c4ce87830c121ff402e40c58d1e3902038c08d011e016c038837f0ebe48ac18687650ffa1da40088091011618f405b89c31506263a05bc68f1bc501c602d80110016024404580711506235c473868f0c1a077431e40718016234400c87af0b7d016e49184f312250046008800b0122023c02d88eb00e2006202dc08d0122023c02d837f0eca1d7c422922b0bd60c344c9405b80a60234047897f135217fc0a540198016014c046808f11a20c3446940119246002c04d83210022006402d89f30a4610ec7ac405b8016024404785eb10a21da41bf88c2803302dc2ff805b0032235a05bc8eb138e0dfc189878280330244047837f0eca1da442280188023014c048808f002226a42ff85eb108a01761db894a802312fc02e80110a6e248c293800b01360c8430b8f590016024404780c50aba17aa008c9230a4e002c04d83210c2e3d6428c80b700ba0044062c8eb13e60dfc3af87690ece42dc41987c90dde1dd42a8405d811e) (ReplayFast.packedGroup 6 0x1b7c34a86db07e60fb42ef826508c63fcc8b980248013000c08280010dba1b7c36d8007060a177c2ca8e5507e6118a003ce770007001c00180010d2a004c2c680091a4238746fd90eb159646b438f802b07962cec2ea8e528057000434b81f700f2376c01b803b229a05446bc40098d2a004c2c680070006000436f86db005607e48a68233154a007c0ea803d21d60024709826b217648fc8d687970e3e0a441a7803f07962cec2ea8eb68013000487586db0dbe07e455281d5003e08cc8a6858d0d2e017c004834f00c601e401d81511ae629ec6c140638e3e1c9c8d6879921760a441348df68013017c34a86db00021b7c0fc8aa503aa007c8a6858d007e1c7c8d690bb05fe002202fc695079617544b8403f8d2e01e401d815122d900f636d80010dbe00ac0fc8aa503aa098434a80130b1a001c0018d391a36193c85d8d3f0ef617543f183cb00bd00ae34a80070026163400180010dbe1b6c01f803d1a72346c32790bf1a7e1dec2ea802b0fc60f2c132805f9a5e3efc21b8d34807b004c34a8007007e163400180010dbe1b6c875803d1c26193c70c85d500560f2c1328e0903ee1c7c8d0937b086e383c8468e04807b004c34a803f007a163485f91ad0e3e386c59d8068807f163400380031a2e374c02f8dec8057004c2c686950baa0f2c01585b5000e000c0008d0f007e34846ed8dfb21d604a40fb8ff30d3a1c7c38191ad127900fe2da858d0c9200fc68b8dd300bf29ec6f3403f81f61a547f991651c9209b423581c5016a346c01e80ca8057001c00180011a72384c7268ded21d6039c85f4013800e000c34a85cd0b7a34fc70c816f07961a542de85cd1d6e000472986491d82193487586dd0dbe1b4c34b86db1c6a004c0ed802b03de00fc5ba8b7113de20fc3d2805f058e167401d82ed14cd017e34a8b0d0002394c8b0834f18221a0201fc6950b9a16f471a80130c66175c43582711f6236ac583402b8026000436f86950db637c412e8b6d02c1001e00180010dbe1a5436d8203000e17342de8e531d6e004c06b8df104ba3fcc5798af10c9201ea009c23303f200047298df1046a38d2003c0070026000c01f801300d200ac003800300c6017a034c0030d2a0f2c2ea90fc80c707e42c680630b4a3adc7508baf1be1018e34a8041069e07e42c680630c9237cc01e8d751d45018e75c8e9b1bda09bc01e8e1b0e3e1c9c8d087991f7e03cc754908d1acd017e34a802b03f2001c009858d0006018c2d285d500be0f2c0348e9a80c743f41fc804680bf017c2c686710cda1a542d585d50796192475180751d2900ae0038013000600ac01fcd3f0b4a350c3248d388057001c009800300563a6c75085a50c923a8a015c0070026163400180010dbe1b6c01f85a51d6e43f402383f9043609946f8908d007a386c0158eae807f001c2c680030ce219b434a85ab0baa0f2c031806900da3a5401f8075886e1f8c3948e1a80db19240034069800243ac34a8eb91d1a09bc0668e6505f60b4c16c8e7d038236a2031c0010dbe1b6c10d8265211a018c6f68ea9007a356c70d40638c9237cc758803d1c3600ae388937a800f000400180131ca6390c72680071bb60004690803d0006393472183d5008e03e42c683eb1c7e08a421b400780021a5410d91b303f238fc6ac8233000d004e00080131a42000c72683df008e16d42c68e4307f20f7c000821b1bb624dc23490e4802716d42c680030026193c74d83d7008e0fe410d800121d61b7c34a86db1bda00f41288ea9211a359c132823f1c9e3fca009c0030c9e34e2001c02b013a000c00086df0db6004c031847f050a01a4132810301d901a60098063050a11fc30d80030db61f3c03680690ac62372036c02b0dba1b7c33786d30db601b40bb8b8100ea0cac06340758d2a2e043828267066e2e32036c69515ed01a600080691ab2353c11a8d5480c700ac2da86710cda1a542d585bc802700ac2da86710cda004a015c003000200ac03683cb07ca0fc402f8e931a7e394c7508e1b0e3e4684730873d0b1a11d423b8ebd070a3b02015c02b1a7e0fc4864402b8056163400086710cda018c03683cb07ca0fc42d78ea11f763a4c729828506f603dc0fb871f23420f0c7df84751d5e3af404b81b680db1a5434b856309f9018e0018695154e37c2015c5630056000c03184a306c20f2c31d90cb000234fc7298df11d063af476080f7007a09b40e284790189018e33886950db6018c2fc844100da011c2e5811c80db19c436d80630bf22374215800300020f2c8658d3f1ca637c46b68dd50151018e01586950c6617347418ec10dda3af2015c00300021b7433886750dbe1a5434b86db0ce611f4015809701b6038c61186ff1b1617e45f6810f022a355c477402b88fa000c000802b00be432c7498d3f1ca637c407b810d17a2156c25483cb085601e43909219015235b446e8eaf04123a8202fc0631a56012c68b402b8d2a00ac1f385ca8057000c0008d3f1ca637c407b803d17a206dc2ad83cb06c201e421584510e4235b490c80a88007017c00185b50ce219b401580d70b5d00ae8248002802716bc824400380560f2c00086dd0dbe1b4c36d806d01aa394c7498ea1007e0dec03a8a67000636bc06b80130e42386a06bc0010dbe1b6c0f28aa503f1004e0008e5301ee386471a859d1bba0b1c00940758002)))) (q (q (ReplayFast.packedGroup 6 0x3eb474441178e0a07245b341158e0a00245838b1509da2d64671822c81af447c003407b8d8601ec06b4111864e14d406a410f8a32001a086c399008d0416627904b185901fe03f86cd064e0974366807f064e098c2ef85dc80ff2b340ae835f00fe0dbc36286c30eae0ac48748425125e120c3248b68820731a43b88bf681f722ec30a85f71a8a162a07cc539201621fc33090e281eb060408382050bee013c2ba8f0e81e71a4c43f40f186423f840f140efa0ea41c42828fdc81d3093c8b540858c2e0212073cf231821039609d8ee68003000407240e380020e9a06fc00106b5036e000825e81af000452740d58002344a067c00110810336000873e819700041ac40c780023472062c0010b5102d6000856e8153000416e409d800235ea046c0011149022e000812280f700046a6407980020e2203bc001220101b600086e680d700043454069a1622c62029c2cf1ce101460678b0d16e22ddc57b856d25221e843c682a703e2014c444404d8c2a450c744817b045e373a022c527000d009e0008fd70265002601380090099009e00480290012009c5e38009004e3aac5ec4027804e3f0c6198eab165d009e3358879149a128452f4009806e00240138699008a28e41dc40458cd621bc7f3807d0255009e27580470e0a00240138007058605145dd40278e0a00dc02384eb0cd621dc4178027142623cc62140279aae04c427587050cd621bc4538009006e009c1b881b11b0e272435a4027806e002438284eb22aa009c02884ac804f009c436866a804f009c1858d86804f037c11640099aae01143828009006e011c335802710de455453740278c8a001c382866b10de1d8434c80270a6212ec2e384970f5601ac29b851b0e8605b456d8173150d009e38287bf00da19ac437887722aa202c417802709a6133c4b18393095e001c53c89c900d101b63828c4315ae31645ab40698d3212fc24b87ab00d614dc3a1814a808b0024358802109f900260e48045139200dc0048069141204dc1164069808a2a62004c9c90e0a2ac456d82a5244a21bc43690b71aae00043d786990df60c9434686170012316c55b80071bf2274c19b82ad0bc2140a022c0010df60c940228c4a806f1c14583402797ea22a461940258d521b02003c06d00d2001c215802500ee011c27780270922128c5b0839b0b860eb442a402780d20094277822d000e01dc013804718722c145ab82a502760e646f7400780f201ec0128007190a08b4045860700ee011c2e180368117009c5fd8c3b19ca0cd466940898fd2011a03dc077008e01e46598bc5197d01e62778024804f2d84003802500ee01b4013807900da1a3c00381c9169a1d2c5af40798a6a321c73b8258804f181c0fc8c25004e01b400381c9004a01b41798077008e128c3ec9002804f3094012806d11ee16d40038c85004d01de27a802480db2cc40368b0280eb181c0ab406d96c201b46fe8cd10f8901b65b0806d000e00841168b550c0e15c2036cbb5045a009427a84ef008e022c5d4406989e60092032c32f04ad00960128b6480c70a2c158403d8c361894046402b8926011a003c0070459004e1ce804680171a34437886d10f220c485b87cb0b761bc2003c025000e002c0098240800f001c43d8ad5191e2ffc09b90070f4631046388ce70056181c01dc99100ee368a009c007002600a401d803d0057339c0158007191e2c0c09b8cf9177100f60158b03026e1a64382803d0b62176c7a49133040e325c648886f10ee0aa415580f50ec21d440b48e2d0382018c0cb4013805600ec003827900262f5c5ff8699226621bc43b822b1d561d843a8819b02d206ec08b806383f605fa009c03b00262d9202fc5ff01b1004e0158279000e1a64827866b192e16c4151886f10ea21e40f787cb1aae004c2e285830cf62cbc6338ba914e6185c190835519aa0a2c3a640138056081c00981770d66334a015c03b15522b5402f802b1e6a2b2202fc4eb001500ee279800a806f20945aa400b800e2cc401d800b179a2ecc01b87c48077002c549803b18d60cbc0748a7e80771a4c30385fb163d002e5af8a930076001c5818b31054a1a8419890071e120abc4e2872d05961c5409e81350f8e1f0c29d806503ae1ea485b82cd1b86002c31491de807700ec588403f864233ac89482a302da03bc15f403b9526000400382b300762c0c01f89a3172a3a24195834300be323418d8c61173e322400e8031148a293c4488e9f1915017e34980070bfe187c4468663219e003c597403f960600ec576869305662d843038991065633aa01dc00700762f5c038868f17f500ee01d860b0d2620c43e28dfd007b001c644403b800e05345984009800203c2003c009000e0acc19e8f97063e3cec3578779207a0bc2003c03b000e2d94004818910de05dc72c8a450c1631ac5da800f054e022201dc00716ca00240c4886f006f29145fd4007845a13d42778b03008e2d54003807d105223ca015c13702762b22004c02500122d92012c70516c1004e5578f8b185d002627984f5008e13bc0048b0515a230e45ab82a51aa60e74670400989de00245818a9309ea011c4798155105201f4617400989de13d40238a1b141e29d452582a51aa60e7453f400789e62d7a001c57d005e04e40ad818a8003000c36d86df000208840fc4001800e002400180010dba) (q (ReplayFast.packedGroup 6 0x4e4897805c80c300040e4804080ab2fc44f5404f800204ca014c5d50946075c0fc900c802b1b1c60b80cf03d201ba004c041000300240e480550302005400080d100520d0c04992ad154500a630a8c171ac61e4c027400180aa00240e48015030a05b40ef85d70002382c1a58d6326e60a0c1588239005215b43008233060204f430f84010416217c8319051206614fc29e8b2f01f60a3c3cd40018bae015400a8311001207240c286c7182e0d0c35780750a5e072430b80b9056200041248ca900c101d600a832b00aa06144ee80090392077c300801506561a3c0c64015801207240148ceb00aa061400481c903be0acc094801509622cbc03a816e802b002402a82b3030a05b40e481df002a2064449869b01a2185407a88bb07f6186c1b48b2f1b8605ba00ac12900aa0acc151818502da077c3479125002a03442b682bf0c0607bc63c8849033d0056892800902520a8c02a81c91eee185460b80150689015600485592282015419191130cfa0aec77140558d120c6a004c3230012015430b80cd0dfa0dd474080ec80ab002410e8185010e00240c283232252077c02a81c500120cac068821d030a0c8c88986890cfa1a1c159823107f60a043c9830f050616cc0ed4055801208740c283231e42036c8948097044a015437e4009801203340d586fc8013032c0ef808301a2187c00488630315002606881df0ada1a3c191904b0042069425885392252444c19582a305661bcc35080088107077c30380cb0d1e0c8c30a831b03d244a401e868705660cac041812904aa0682065c16902da075406580d101e614e407c90cd023903e644888970f3a20bc38d83fb024e122487b40f381a214e4004904b219a22443ce80211b260692065c12902da032c0e180f91176186c07940f98196070c0b681df0d1e0cac07c41d583be07540fe868f202107f60ea816d0e3607f41fd80d10c2a1f7407a41d580420acc0b6832303aa033437e833d19d507561598539034a364c40e889703aa1ab410f80d10aea00da10fc61f1a661bd2079c50b01e507f6200871b212600845ab4087810e071c003c217043e001a0d5c0cd06ea0ac2076c185010e071c26380ed045606aa027c04f1979032e30a86c7017214d406682b10dfa032c0fe42818646444c1a49128843f087c5f6427184e2420a0d5c185043a08d20d0c1ab02ae0582051d15b0146068213fc22904c9028e0ad80a302bd09f64348a6a84f713ac0e484f301fd09e62f1825d14b109d60cb8137030508fe7ae9055047e400a138d0870a0a3f8a137c78504be24ba002c0051a1a0042135c6ab097211f477142698d1e09d2133c2592111099610b810e808f0f84023426387c6011a130c3cd008d097e1e9804684bb0f44023425987aa011a12bc3db008d01ce039804684a30f7c023424f87ae011a126c3d9008d091e1e78046848b0f740234241892e011a11ec4ff0a9108e627f8424846f13fc890418f89fe063a003c51b000d08d628e80068463147c003422f8a42001a115c40f000d08a620b8006844b106c0034221883a001a10fc547000d061e0c38006830b0614003421d8a52001a10dc525000d085e25f8006842b1b1400342138bfe42420acc61308b102b630a81588127024c056420d848e0262104cdbb0a91081e3038664840b1a9c5a242038d1e112a0ffc3210c6107f6443874883f7181c0ef40638a6e018a0fbca4503bd07ce6998c0e837706ec31985cb072a428a0f6c5c3008d0196032814a83d7290406841e78736011a0f2cb0516422e2c11d41e3832e07c40cc41e18922011a0c6c991031904165cb80468013002408241038012040a0efc00916e101a6004806880a30024028403d801200f2064c009019103ae00480ea80230024008405b8012016a0eec0090ad5076e0048b7483af00247f941d5801227420e6c009147907160048cce8387002471441bf8012335a0dec009149106ee00481f2836f00248b841b5801240a20d8c00918ad06ae0048c92834b002465d419f801230b20ccc009174d065e0048bee831b0024640418b8012331a0c4c0091535060e0048ac682ff002456c417b80122a820bbc00917a505d60048bf682e70024610416f801230da0b4c00916d505960048bbe82c700244a141618012311a0afc00918c9056e0048b9082ab002463441518012265a0a6c009157d052e0048ab8828b0024594413d80122d4a09ac00916f904ce0048af682570024556412980122c32091c009167104760048b18822f0024559411580122d7207dc00913b5039e432912501cd03460048b76816b00244e64067907a001a031c539022900de361806b156a08141c68321016a0812005c00f008100266ab866b10e21f84335870510f21f2c01b8b3500121c14687843d00162c5201bc86d216e1c1448c800900c6306c6878a8301f6298c00340098e0a00dc591800916b23e2c7f38a971aae019c68740098e0a0024276800f01a22bc2004c70509da002208ac701000d018e03181150e0a2c1c5b38a97022e04743ee8b22823b062443791550e0a32d42758b58822f1c1408a818910f22cd408b861d1645045e3828b35022a1ac4020800b83123cbc0054063822a062443887050d621a345838117166a0104031879516a1018e0c488790f9621bc8aa870501ce02e4591811d16de018c10f411d9546) (ReplayFast.packedGroup 6 0x1e9400c8b5702fe36240b0401980021a4c0fd883110ae000c01087dd0032185400d81dd007a1a842cd888d00c60cac00f8029092a36cc551401b83f6000c3ee80688033000434981fb10622244001831f01a2006c0244017802e000c13d81fb00d1005e00180090fba0512004c00103f603fc3b840018002017408a400180120004008c1fb01b2040a004c02103f6045402a81448007000c0088129001206dc0fd8771009900460948009000606dc0fd8771002d000e00481290d2607ec008804100061b243d28036802307bc0208129002200240fd80030c2a00640a18064803304a434981fb0d9204540088615027e050c41d40118022048a00bc003036100460fd80090032045402781290d22034436487b718da2244008861f0d221b243d2813f058a219c422876900a20cbc1998151219e037488a90390c7e199c02585e706fa1c2c00b91b525c63544331848b11c2166a028c691111a198c867401181a2052c02d8183065e301c52d871d0dea05b402283fb0021006608a8019028a013e0018020803307ec004869110ca006452b91250f6e2114027814d196a0de2027c0d118da224430f832f181e22844ee86f50cc60fec29b8bf902da035a004c0510012013c0fd812900ae05541218273073e077a02bc12900a2015c197892c80a3015c004804f00a206940cb815f0f46017609d824280af002402781fb165e06c41bc805597d6090a004c123001201540fd828d06720cbc0a24055801205dc0ba8ce90f9607ec00c405180822ef402881fb01ce04a2028c0090289013601081b0806f304400a82c480630c9c10e806c805f09646d28f82804f09c476c8259003b41f47ef850520f10036006824f04be3bd2006c2671df1000e013800315460c840178fe12559000e013802f05660c6c1908fe11d1218540f48001000600740558fd317ca013473582250d0a043c43081d080070004013802f00060acc18d83211fc218540f48031025a049403d81cb001900c6159831b06423f8430a81e902f2041c006809500f5000e013802f05660c6c1908fe10c2a07a40008003003a00c40c38037017a038402a4037804e18540f4802f00060acc18d812d1d120b54058804d0ef9000e0008321006e000c25b8e3a806f0acc74482d70c2a00dc0bc805701e100be028802f093a0004013861503d2077c190805d19ba327c0f78057096e342c0ff820303b501760288101005d0146017849d004e211c551402f8002009c28988bb0be200a4551810b15460c84056829e805318540f4802919d60aec45d851309060c848948615041a3f4c86d8229193d00a667582bb064244a428980ab1fa608846854027800a00bc06880b5064204a40138028805f07dc000802f0311012607f905c805f02d444880d102520acc19081f30cc6433c08a4029965e05bc2ff8156804f0004348883111221f140948027027e42c482e817300360124068402180120082013c11702ae0532010c133004204a43058d0d03e2077a010c00501fd007e0d2813f0305006e151866303e5004629b8234800b13bc276850909d613bc00d8021025200440ef84ed000a090c303824101d642c40b0401b89de13b400285d500b9004627584ed00222c5c00d801109de077c276801f004e00a41c981c908823c2c23f85f703d500a6013853109da13ac6e880af035a38da013c4ed09de00142278613088613ac6e880d1118a051c785847f04d6172c13c81ba803f13bc01080408037004427684eb0945004600884ef09da1752008c4ef000a006a007ced11f3a093c7c9400ba0e63bd412e907a800b13bc0078041000a00bc00f84b900161b3c00785310a66030c3578077037a077c10d87dd031e009c0144005801614c400781bd11fa14cc00881ef1f4644bc27682430a66003c298852b11020014417827500c203aa008c00b0a62003c0de853311fa077c028816d110200a43b38243033a066c09b801080a3002c298800f0a660304028406183c2154a014c533001e14c40144051801614c400781bd0a66077c0288029825600a40bd4051801e009e0eb80268053060c0f88028804f002c298800f037a14cc0ef821b0dca009c09a8199005301d4134402783be009c60f8177048604dc05191271f35009e0de81711e6e08ec008400b89de002c041800f039213b4014808309da12e40408061001e052409886af221a01440ae802703ae14242ea900480a30dcc08880508107003c030808109d6077c25c808307fa04a2041c131026a05ec0ad8ca10ee206d40de815904fe08a460e8208810313ac00487dd039d0186277806080eb13b40f3406189d6003c0df81df0d5e12e427684dd03da0e4c030813502c605941208075009e056c25280810fca20a413191490046078c31683a5170a01ac2b48d30810320dc64e85b70996078c0ed80d1074a3bca03ac135039a154c1d7882a80c304a425c83fd03bd00560a5813f02a9002600a800880530204284802880bb0bec06440158fba0bec00080150b7a1734064401580c20004037805d0dc2005202ec00100c201bc02e8015802a32bc822405d80020184037857506461b5402e888706ee33fc0e3809114ed0176355800100c201bc2ba824306461b1c19f81c706c6017482f80bf0c5e07e40eb89111ede02a44b68edd09c2059c7d2405d8002013c19181a324ea))) (q (ReplayFast.packedGroup 6 0x4040800b00ea006416380890eba013c0218925005e34b41368efb1daa11b408981c10135009e020807e8003017404b80190016009c36c8329000201141208082804f026400e801900b600e404682e705d228d403484e5056a00dc044802716922f2c5f1408d812e00742d280a28073025c00c801d02ba0264050805b014a00e402285a10b4a02341738a35011208dc2728b49000a043c03684470121029600e80a3806e0032050c01900b60acc73a85a701bd026601b8081003a0034005803900f6033407e4097806e007404b805d0019025e01b85ce804f009c117409590523aca048c4a30209006601b8018810701040fc8b8b01063fea00cc05501222c1458982a5045a2d9c0028018812300dc0484093800a0eb2048c2410102002a03fc1f901a601fc7fd402593da0792010c005003f00dc007850d006e002c01e800f24420094010801e804b3c0484e824f212d000e00180f08003009400040878006453a042c0031ab9020e00190d88103000c084407f8006257203dc00322a101de0018f1680eb000c39c40738006141a038c00315cd01a64b0800080cb000c8374061800641aa02ec0032451016e354800080af1a94000405180063252025c003165d01260018bda808f000c5ec40458b920002020c003053100fe0018b32807b1afc00040398d760002015c6bd0001003e01b8001005616d47c9800f048e2e247c7403380060bd2003c007152100c6001891c8013000c004402d89f60002015c1211f3900460018afc801708b401b800b0046089c3ae80888017000400184f3229e24741778f5d0e724154002802903261a9c0118ef5006e00b40398e6709c2002c83d80110726093c35d83ad0856027405380e30e5e1cac801823f207e1db46ec81d91a7a29040fa40298006073a011c055003b000c7ad401996ae004c5ab8b05008237ba003c00716b100561208920800f000c597868f141602dc3038071224a1f2c3b4899106aa0cac1458aeb22ea00fc5804003800213d4001800500aa2d5c5ac8607002a0132001c003009a04ec11640038002000c17980070c16181c00c8b83000217f400186bf009a088c5d180450079006600080030d7e00742fe8f65009a17fc30486070032088c0228b928033000400182f3009a0064022872312c6204c3d282c1058a0a8c0f78c4918260d7467540198002000c1798c2a800f036402640038002000c37c8204800700043b9804d000e181c0018015848200ca001c0010032001c30380a10b6a1dcc001804d000a053c116801500260a247c088b915162a5401483ac802b000400284f316ad001e000800709e62d9a003c0010ee609040268003152e00145ac813f002a001a00cc27b000601340028a10802b158c0018b16800f053c7c34003800200140e481c70326013437c8015019a00dc4dc85b5000e000c12087f10a7220a4415882d105e01243fc880b0fce1c5c0a9821300460064072827c803300040c981c7000a072400a86f9019a00dc4dc85b5000e000c29c80490fe220a43fc880b10561f9c4168717009a20bc0a982410426008c41390b7041e0c9c00c865703ce0a2c1bb832b227e30ca011c241000a389c02580470032182432b843f10ba03dc01c80a504a644c200ccb9d196e083465c4003800200540e48005006e001c37c89b90b6a083c0668327009a2d5c00c8e270006204c408880b14ca00ac3d28153008230a47af8ba10d4207bc0e989751989006600081c9000a2d5c37c8037002a0334009810d1985000e00081c9000a2d5c00a80070df226e42da81c7009a389c40788110e2e054c1098003117e28dc54280990409000e00080370df2072400a80cd0006001402090730dd23e1a003c1c703920c9c10e81851782001a00ac001000a013434980150046006402b874b18be3214028811f0061015e0008005039200540118019009a1a4c3a58057190a014467a84f500b9015e0028b4a8047005402b805b0002072402686930046359202bc001009a1a4c6428051147600c66b284f5048100560e48b2103920054116402389ea299200ac001009a00145ab86930df204ec00a80572522008c01891250bfa219200cc001009a1be409d80151d920364011801880bb0014026869317d62d5c1208d6480b7000413b8c851465015e026800500821c8c5ab4003800213d400081c703920c9c37c89b90946439c25586b90a6a033423d826500ae000c0dc889d08a6080463a4003800207240e390e70df226e435c84a3019a12ac29a847b04ca015c0288c85064e33041008c751ffa000a02bc23709863b6a02ac4f30001014600086f900fe0272014c52d000200140a78c87010a00a2027cecb04b23e0a026cb07000213d40028b010026081c00084f503da2c1a025c54d0f4e098a024c24113a9010605d8b04807b000400e80b2806f13d4000401d800213d410a86c31cee05f400e8785048e1dfc7c68200805300140748734804309141238f048037006c128824d04be3bfa00dc01b1e060984783401fa1420974788401d84de05f200dc25704b24262001c00301dd00360068ef100230034008907e803317f4018401786a60cac5d9833116423a245894015827601f40b5401184a241ea004c1a3039d000e76c825d0039000600281290012000c00080150021000e00187dd002e000434981fb0d92) (q (ReplayFast.packedGroup 5 0x22006c037000e00440038afb065e001c02a80151609002e003800b008e2dec305828d000a011c5d2902c80170014003800d0c0e00b4582802f0026002c1aa400d80aa00140038b05048201dc00f400780aa001a004c1850635001e00280070096002406c807d080a20a4448805f0c0e1904028806300e5002601f8007800a01540038b5700fa1f1406c860b002e2bba003c0050d261d2c005835500120a2c042800705622d2a005c7c9105e154c01b8240801315c403e8094800718540014001800200f402e80550012009c01b8029043a14d429980388013000402a8087004e00c4014801900121b8c0d78323034e06cc030800d05b2003c8228635202a1a142bb812f102e008c01b800b060e117c5d291b704960092005c0930015003e011800100aa021c0138009003200a419180530062003436880c509721b8c3e783fb0c72002c01b8025095e0eb40208216801b015c0a040098002006402a80310056002403686c30cfe023a004c00100aa007400c80570d9a002448082cf00f2002e1fc800c8013015400e80090bfa002c013822d000a0a5c41887c5005e0d4c8ba8bb30ae22bea005c02700aa00a402b819100dd00260008019059e0b4c18a8019042217f402a802900c2009c0048035000a2e94012809f0a6e14e40334009800a0004013801905b217f402a8ba50012009404f85370efa015c7aa4009800200ac02a8027003200240078ba5059e1b342fe80310b4e0314257808f01aa006c6d6839307f2002a00dc04b010a40b2007c5fd001e12bc5d28042801f000416786cd00ae01ac007857507f20ea430c400980020b3c1698055004e00a4098800900420c5c019859f07f2006a021c8310d6e1f14025808506a900ce00082d90d9a17f402b814701162e94012809f0a6e2982013c00100aa00a4021832900660acc01380092225009e00080550052010c01982b30652009c0d49112804f000402a8029008600ac018808701b6019431c8185004e0004019808f0b5a0b645304043800a000402a8031005200ac03d804312160c2404e404380020154019807b00c200c402b807500860c2408d8053043201e4063803500b2096a021c0371cee0032007c00f0086097c1288ecc80873b4c12c8f948083018c1de4039974a2e8c01c8539013d00e65ab8fc500161daa017c011009601c42cb4027806208f200cc0330001004e1468ae0801b000401e819480030154000400b84fa004c086916e800300a404c801d012e000401b800b010200640ae802705c200bc2d1800c805f037c00c40278032016c08c85b2801700dc0408075001600bc53282b1004d00be01b801d0132) (ReplayFast.packedGroup 2 0x1168001009a04ec00c8693000600140258b590c0e17ec4c88f2f1639000e0028001009a04ec349801b0c16181c5d6400180aa001400680190002002c00380091d12000c1958ba503de2c1c41a860713220122004c005000e2c140068019056600040058b0b1d0a17fc5d28011161200ec34f8a8d078a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37760 : (runProg 6 (evenMask 217) (s37760,get4 s37760 0) p37760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h79 h80 h84 h85 h90 h99 h107 h108 h114 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37760 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z7525 u28 28),(R u1 Z5 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4704,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1879,(R (R Z5397 u90 90) u114 114),Z1879,Z1879⟩,⟨(R u62 Z2777 62),(R Z6412 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z189 u76 76),Z3874,(R (R Z7753 u28 28) u99 99),(R Z189 u76 76)⟩,⟨(R u71 Z1165 71),(R Z4881 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z5606,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z6592,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4136 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1447,Z1447⟩,⟨Z2306,Z5902,Z2306,Z2306⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩,⟨⟨Z631,Z4379,Z631,Z631⟩,⟨(R u1 Z1672 1),Z5214,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6136,Z2576,Z2576⟩,⟨Z3521,(R Z7129 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3752,(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨Z1027,(R (R (R Z4755 u20 20) u76 76) u84 84),Z1027,Z1027⟩,⟨Z1919,Z5441,Z1919,Z1919⟩,⟨(R u56 Z2828 56),(R (R Z6454 u28 28) u85 85),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z266,(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7825 u99 99),Z266⟩,⟨(R (R Z1234 u84 84) u120 120),Z4935,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2071,Z5680,Z2071,Z2071⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6646 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4182 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R (R Z5108 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2347,Z5986,Z2347,Z2347⟩,⟨Z3352,(R Z6891 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4439,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1734,Z5261,Z1734,Z1734⟩,⟨Z2640,Z6200,Z2640,Z2640⟩,⟨Z3568,(R Z7178 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R Z7654 u85 85),(R u1 Z40 1)⟩,⟨Z1092,(R (R Z4786 u76 76) u90 90),Z1092,Z1092⟩,⟨Z1951,Z5486,Z1951,Z1951⟩,⟨(R u56 Z2881 56),Z6504,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z297,(R (R Z4027 u76 76) u114 114),Z297,Z297⟩,⟨(R (R Z1311 u28 28) u30 30),Z4992,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5730,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3119,Z6710,Z3119,Z3119⟩⟩,⟨⟨Z461,Z4247,Z461,Z461⟩,⟨Z1584,(R (R Z5131 u20 20) u84 84),Z1584,Z1584⟩,⟨(R Z2423 u43 43),Z6024,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3412,(R Z6949 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),Z4528,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u43 43),(R Z5299 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2677 56),Z6260,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3613,(R Z7276 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,Z7721,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u85 85),(R Z4834 u76 76),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1975,Z5534,Z1975,Z1975⟩,⟨(R u57 Z2940 57),(R Z6546 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4092,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5817 u114 114),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3207 126),(R Z6808 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4308 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1639,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1639,Z1639⟩,⟨(R u80 Z2495 80),(R Z6076 u99 99),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3452,Z7003,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z828 1),Z4623,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1839 u44 44),(R Z5353 u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2732,(R Z6364 u28 28),Z2732,Z2732⟩,⟨Z3649,(R Z7356 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R Z7546 u99 99),(R u1 Z11 1)⟩,⟨(R Z941 u20 20),(R Z4737 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,(R (R Z5406 u90 90) u114 114),Z1894,Z1894⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6422 u99 99),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z194,Z3878,(R Z7761 u28 28),Z194⟩,⟨(R Z1177 u85 85),(R Z4899 u76 76),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2030,(R Z5626 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z6602 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4147 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5934,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3322,Z6869,Z3322,Z3322⟩⟩,⟨⟨(R Z646 u79 79),Z4390,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1694 65),Z5224,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6148,Z2585,Z2585⟩,⟨Z3528,Z7139,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,Z7606,(R u65 Z28 65)⟩,⟨Z1041,(R (R (R Z4760 u20 20) u76 76) u84 84),Z1041,Z1041⟩,⟨Z1923,Z5457,Z1923,Z1923⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6468 u85 85) u99 99),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z270,(R Z3992 u76 76),Z270,Z270⟩,⟨(R u57 Z1244 57),(R Z4944 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2080 u120 120),Z5691,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3048 121),Z6654,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4192 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),(R (R Z5113 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),Z5996,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,Z6895,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z682 80),Z4455,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1751,Z5269,Z1751,Z1751⟩,⟨Z2657,Z6214,Z2657,Z2657⟩,⟨Z3575,(R Z7217 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R (R Z7667 u85 85) u99 99),(R u1 Z44 1)⟩,⟨(R Z1101 u30 30),(R (R Z4797 u76 76) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1957,(R Z5495 u114 114),Z1957,Z1957⟩,⟨(R u56 Z2888 56),Z6510,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4059 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1358,Z5013,Z1358,Z1358⟩,⟨Z2136,(R Z5739 u114 114),Z2136,Z2136⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6725,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z484,(R Z4259 u90 90),Z484,Z484⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5136 u20 20) u84 84),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6032,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3425,Z6965,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z800 80),Z4540,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1791 u43 43),(R Z5325 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2700,Z6270,Z2700,Z2700⟩,⟨Z3618,Z7285,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R (R Z7734 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4842 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z5549,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z6558 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4100 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,(R (R Z5061 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5828,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u63 Z3229 63),(R Z6829 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4328,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1643,(R (R Z5174 u20 20) u84 84),Z1643,Z1643⟩,⟨Z2507,Z6084,Z2507,Z2507⟩,⟨Z3458,Z7029,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z847 65),Z4635,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,(R Z5366 u90 90),Z1857,Z1857⟩,⟨(R Z2741 u61 61),Z6377,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3656,Z7383,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R Z7572 u85 85),(R u1 Z15 1)⟩,⟨Z958,(R Z4744 u76 76),Z958,Z958⟩,⟨Z1900,Z5423,Z1900,Z1900⟩,⟨(R u62 Z2792 62),Z6428,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,Z7782,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z4911 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,Z5634,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6620,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4160 u20 20) u84 84),Z387,Z387⟩,⟨Z1485,(R (R Z5094 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2325,Z5960,Z2325,Z2325⟩,⟨Z3326,Z6876,Z3326,Z3326⟩⟩,⟨⟨(R Z651 u79 79),Z4405,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1706 u99 99),Z5233,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2620,Z6164,Z2620,Z2620⟩,⟨Z3534,(R Z7152 u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7620,(R u65 Z32 65)⟩,⟨Z1049,(R (R (R Z4766 u20 20) u76 76) u84 84),Z1049,Z1049⟩,⟨Z1931,Z5466,Z1931,Z1931⟩,⟨Z2864,(R Z6476 u85 85),Z2864,Z2864⟩⟩,⟨⟨Z289,(R Z4008 u76 76),Z289,Z289⟩,⟨(R u57 Z1254 57),(R Z4960 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),Z5703,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6670,Z3071,Z3071⟩⟩,⟨⟨Z440,Z4199,Z440,Z440⟩,⟨(R u63 Z1560 63),(R (R Z5119 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2391 126),(R Z6004 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,Z6900,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z691 80),(R Z4491 u114 114),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1761 u114 114),Z5275,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2664 u99 99),Z6232,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3593,Z7242,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3809,(R Z7677 u85 85),(R u65 Z64 65)⟩,⟨Z1115,(R Z4811 u76 76),Z1115,Z1115⟩,⟨Z1963,Z5511,Z1963,Z1963⟩,⟨(R (R u56 Z2899 56) u64 64),Z6524,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),Z4067,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1370,Z5029,Z1370,Z1370⟩,⟨(R Z2161 u46 46),Z5761,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3199 126),Z6743,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4275 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5142 u20 20) u84 84) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6048,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3437,(R Z6980 u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z4560,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1822,(R Z5336 u90 90),Z1822,Z1822⟩,⟨(R (R Z2716 u84 84) u114 114),Z6292,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3627,(R Z7322 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z156,Z3860,(R Z7742 u28 28),Z156⟩,⟨(R u7 Z1141 7),(R Z4852 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5564,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R Z6568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4121 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R (R (R Z5067 u20 20) u84 84) u114 114),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5848,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6841 u28 28) u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z609,Z4340,Z609,Z609⟩,⟨Z1650,(R (R (R Z5181 u20 20) u84 84) u114 114),Z1650,Z1650⟩,⟨(R u57 Z2518 57),Z6104,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,Z7089,Z3498,Z3498⟩⟩,⟨⟨Z882,(R Z4652 u114 114),Z882,Z882⟩,⟨(R u108 Z1861 108),(R Z5374 u90 90),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2757,Z6394,Z2757,Z2757⟩,⟨Z3666,(R Z7491 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R Z7589 u28 28),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1908,Z5429,Z1908,Z1908⟩,⟨(R (R Z2821 u114 114) u120 120),Z6442,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨Z247,Z3886,(R Z7801 u99 99),Z247⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4917 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2048,(R Z5657 u114 114),Z2048,Z2048⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6632 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4168 u20 20) u84 84) u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1497 u85 85),(R (R Z5100 u20 20) u84 84),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2342,Z5976,Z2342,Z2342⟩,⟨Z3337,Z6887,Z3337,Z3337⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4415,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1723,Z5245,Z1723,Z1723⟩,⟨Z2632,(R Z6188 u85 85),Z2632,Z2632⟩,⟨Z3550,Z7160,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R Z7637 u85 85),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z4778 u76 76) u114 114),Z1082,Z1082⟩,⟨(R Z1946 u46 46),Z5481,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6492 u85 85),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z293,(R Z4020 u76 76),Z293,Z293⟩,⟨(R u121 Z1279 121),Z4977,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5713,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u108 Z3105 108),Z6686,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z453,Z4227,Z453,Z453⟩,⟨(R u63 Z1569 63),(R (R Z5125 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2404 63),Z6010,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3385,(R Z6920 u85 85),Z3385,Z3385⟩⟩,⟨⟨Z703,Z4516,Z703,Z703⟩,⟨Z1766,Z5290,Z1766,Z1766⟩,⟨Z2668,(R Z6248 u85 85),Z2668,Z2668⟩,⟨Z3608,(R Z7252 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,Z7706,(R u65 Z68 65)⟩,⟨Z1121,(R Z4824 u76 76),Z1121,Z1121⟩,⟨Z1971,Z5524,Z1971,Z1971⟩,⟨(R u57 Z2933 57),(R Z6536 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4080,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1375,Z5040,Z1375,Z1375⟩,⟨(R u108 Z2175 108),Z5772,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3203 126),(R Z6769 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z499,(R Z4288 u90 90),Z499,Z499⟩,⟨Z1634,(R (R (R Z5151 u20 20) u84 84) u114 114),Z1634,Z1634⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6058,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3445,(R Z6993 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),Z4575,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R (R Z5346 u90 90) u114 114),Z1830,Z1830⟩,⟨Z2722,(R Z6356 u85 85),Z2722,Z2722⟩,⟨Z3642,(R Z7338 u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R (R Z7748 u28 28) u99 99),(R Z164 u20 20)⟩,⟨(R u7 Z1148 7),(R Z4864 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z5592 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z6578,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u108 Z2282 108),Z5864,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3303 126),(R Z6846 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z620,Z4355,Z620,Z620⟩,⟨Z1659,(R Z5195 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6126,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3505,(R Z7112 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4668,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1867 u99 99),(R Z5390 u90 90),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2770 u85 85),(R Z6404 u85 85),(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3672,(R Z7510 u85 85),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R Z7526 u28 28),(R u1 Z6 1)⟩,⟨Z917,Z4715,Z917,Z917⟩,⟨Z1885,(R Z5399 u90 90),Z1885,Z1885⟩,⟨(R u62 Z2780 62),Z6416,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z190 u84 84),Z3875,(R Z7754 u28 28),(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z4883 u76 76) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z5609,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z6594,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4139 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1459,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1459,Z1459⟩,⟨Z2308,(R Z5906 u85 85),Z2308,Z2308⟩,⟨Z3319,Z6861,Z3319,Z3319⟩⟩,⟨⟨Z632,Z4380,Z632,Z632⟩,⟨(R u1 Z1674 1),(R Z5216 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2579,(R Z6142 u99 99),Z2579,Z2579⟩,⟨Z3522,(R (R Z7130 u28 28) u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3754,(R Z7595 u28 28),(R u65 Z24 65)⟩,⟨Z1028,(R (R (R Z4756 u20 20) u76 76) u84 84),Z1028,Z1028⟩,⟨Z1920,Z5447,Z1920,Z1920⟩,⟨(R u56 Z2829 56),(R (R Z6456 u28 28) u85 85),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z267,(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7832 u99 99),Z267⟩,⟨Z1235,(R Z4938 u90 90),Z1235,Z1235⟩,⟨(R Z2077 u120 120),(R Z5681 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3033 57),(R Z6650 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4183 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1536 126),(R (R (R Z5109 u20 20) u84 84) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2377 126),Z5988,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z6892,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z679 80),Z4440,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1735,(R Z5262 u114 114),Z1735,Z1735⟩,⟨Z2643,(R Z6208 u99 99),Z2643,Z2643⟩,⟨Z3569,Z7182,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R Z7659 u85 85),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z4787 u76 76) u90 90),Z1095,Z1095⟩,⟨Z1953,(R Z5488 u114 114),Z1953,Z1953⟩,⟨(R u56 Z2882 56),(R Z6506 u99 99),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z298,(R (R Z4051 u20 20) u84 84),Z298,Z298⟩,⟨(R Z1312 u28 28),(R Z4996 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5732 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6712,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z462,Z4248,Z462,Z462⟩,⟨Z1590,(R (R (R Z5132 u20 20) u84 84) u114 114),Z1590,Z1590⟩,⟨(R u107 Z2428 107),Z6026,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3413,Z6953,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4531 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z5301 u114 114),Z1788,Z1788⟩,⟨(R u56 Z2678 56),Z6264,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3614,Z7278,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z7722,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u85 85),(R Z4836 u76 76),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1976,(R Z5536 u114 114),Z1976,Z1976⟩,⟨(R u57 Z2941 57),(R Z6548 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4095,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1384,(R (R Z5058 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5821,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3208 126),Z6812,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4316,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u80 Z1640 80),(R (R Z5168 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6077,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3454,(R Z7016 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z830 1),Z4624,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1844 u44 44),(R Z5356 u90 90),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2735,Z6368,Z2735,Z2735⟩,⟨Z3651,(R Z7357 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,Z7552,(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R Z4738 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1895,(R Z5413 u90 90),Z1895,Z1895⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6424 u99 99),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,(R Z7768 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R Z4904 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2031,Z5627,Z2031,Z2031⟩,⟨(R u121 Z2964 121),(R Z6604 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4150 u20 20) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5084 u20 20) u84 84) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5942,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3323,Z6871,Z3323,Z3323⟩⟩,⟨⟨(R Z647 u79 79),Z4391,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1695 65),Z5227,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2586,Z6152,Z2586,Z2586⟩,⟨Z3530,Z7143,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R Z7612 u99 99),(R u65 Z29 65)⟩,⟨Z1044,(R (R (R Z4761 u20 20) u76 76) u84 84),Z1044,Z1044⟩,⟨Z1924,(R Z5458 u114 114),Z1924,Z1924⟩,⟨(R u63 Z2836 63),(R Z6469 u85 85),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z285,(R Z3996 u76 76),Z285,Z285⟩,⟨(R u57 Z1245 57),(R (R Z4946 u90 90) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2081 u120 120),(R Z5696 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6656,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4195,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R (R Z5115 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z5998,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z6896,Z3372,Z3372⟩⟩,⟨⟨Z683,Z4471,Z683,Z683⟩,⟨Z1756,Z5270,Z1756,Z1756⟩,⟨(R Z2660 u99 99),Z6216,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3579,Z7221,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R Z7673 u85 85),(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),(R Z4805 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1960,(R Z5497 u114 114),Z1960,Z1960⟩,⟨(R u56 Z2891 56),Z6512,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4060 u90 90),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1363 u28 28),(R Z5015 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2145,(R Z5741 u114 114),Z2145,Z2145⟩,⟨(R u126 Z3195 126),(R Z6738 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4263 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5138 u20 20) u84 84),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2454,Z6036,Z2454,Z2454⟩,⟨Z3427,(R Z6971 u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),Z4547,(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1818,(R Z5330 u90 90),Z1818,Z1818⟩,⟨(R (R Z2713 u114 114) u120 120),Z6272,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3619,(R Z7310 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R Z7735 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4843 u76 76) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z5560 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6560 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4107,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,(R (R Z5063 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5833,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u63 Z3230 63),Z6833,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4331,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u80 Z1644 80),(R (R Z5176 u20 20) u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2509 57),Z6092,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3489,Z7047,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),Z4636,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1858 108),(R (R Z5367 u90 90) u114 114),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2743 u61 61),Z6380,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3661,Z7385,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,(R Z7578 u28 28),(R u1 Z16 1)⟩,⟨Z961,(R (R Z4745 u76 76) u114 114),Z961,Z961⟩,⟨Z1902,(R Z5425 u114 114),Z1902,Z1902⟩,⟨(R u126 Z2806 126),Z6430,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,Z7784,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R (R Z4913 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u56 Z2042 56),Z5636,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6622,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4163 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1494 u85 85),(R (R Z5095 u20 20) u84 84),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2332,Z5964,Z2332,Z2332⟩,⟨Z3328,Z6883,Z3328,Z3328⟩⟩,⟨⟨Z652,Z4407,Z652,Z652⟩,⟨Z1712,Z5237,Z1712,Z1712⟩,⟨Z2623,Z6168,Z2623,Z2623⟩,⟨Z3545,(R Z7153 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3764,Z7622,(R u65 Z33 65)⟩,⟨Z1076,(R Z4771 u76 76),Z1076,Z1076⟩,⟨Z1936,(R Z5467 u114 114),Z1936,Z1936⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6484 u85 85),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z290,(R Z4011 u76 76),Z290,Z290⟩,⟨(R u121 Z1274 121),Z4964,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),Z5709,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6672,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z441,Z4203,Z441,Z441⟩,⟨(R u63 Z1562 63),(R (R Z5120 u20 20) u84 84),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 Z2393 126),Z6005,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,(R Z6905 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z692 80),Z4499,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1762 u114 114),Z5285,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2665 u99 99),Z6240,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3594,(R Z7248 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R Z7691 u28 28),(R u65 Z65 65)⟩,⟨Z1116,(R Z4813 u76 76),Z1116,Z1116⟩,⟨Z1966,Z5513,Z1966,Z1966⟩,⟨(R (R u56 Z2900 56) u64 64),Z6526,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4071,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1372,(R Z5030 u114 114),Z1372,Z1372⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5762 u114 114),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3200 126),Z6746,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4276 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5146 u20 20) u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6052,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3439,(R Z6982 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z4563,(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1824,(R Z5338 u90 90),Z1824,Z1824⟩,⟨(R (R Z2717 u84 84) u120 120),Z6350,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3632,Z7326,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z3861,(R Z7743 u28 28),Z159⟩,⟨(R u7 Z1143 7),(R (R Z4853 u76 76) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5573 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z6572,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4122 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R (R Z5068 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5853 u114 114),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6842 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z611,Z4343,Z611,Z611⟩,⟨(R u80 Z1651 80),(R (R Z5183 u20 20) u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2521 57),Z6118,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3500,(R Z7097 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z885 u20 20),Z4659,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1862 108),(R Z5375 u90 90),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2766,Z6398,Z2766,Z2766⟩,⟨Z3668,Z7495,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R (R Z7590 u28 28) u99 99),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1911,Z5432,Z1911,Z1911⟩,⟨Z2825,Z6448,Z2825,Z2825⟩⟩,⟨⟨Z261,Z3914,Z7806,Z261⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4919 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2052,Z5661,Z2052,Z2052⟩,⟨(R u57 Z3020 57),(R Z6634 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4171 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1498 u85 85),(R (R Z5103 u20 20) u84 84),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2344,Z5978,Z2344,Z2344⟩,⟨Z3339,Z6888,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4416,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1724,(R Z5252 u114 114),Z1724,Z1724⟩,⟨Z2633,Z6192,Z2633,Z2633⟩,⟨Z3563,Z7162,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R Z7641 u85 85),(R u1 Z37 1)⟩,⟨Z1083,(R Z4780 u76 76),Z1083,Z1083⟩,⟨(R Z1948 u46 46),(R Z5482 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6496 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z294,(R Z4022 u76 76),Z294,Z294⟩,⟨(R u121 Z1280 121),Z4981,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3114 108),Z6688,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z456,(R Z4231 u114 114),Z456,Z456⟩,⟨Z1574,(R (R Z5127 u20 20) u84 84),Z1574,Z1574⟩,⟨(R u63 Z2411 63),Z6012,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3386,(R Z6922 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4523,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1768,(R Z5292 u114 114),Z1768,Z1768⟩,⟨Z2669,Z6252,Z2669,Z2669⟩,⟨Z3609,Z7259,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R Z7712 u99 99),(R u65 Z69 65)⟩,⟨(R Z1123 u85 85),(R Z4828 u76 76),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1972,(R Z5526 u114 114),Z1972,Z1972⟩,⟨(R u57 Z2935 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4083,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1376,(R Z5043 u114 114),Z1376,Z1376⟩,⟨(R u108 Z2177 108),(R Z5775 u114 114),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3204 126),Z6773,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z514,(R (R Z4291 u90 90) u114 114),Z514,Z514⟩,⟨(R u80 Z1635 80),(R (R Z5153 u20 20) u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2489 80),Z6060,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3446,(R Z6995 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),Z4581,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z5347 u90 90),Z1831,Z1831⟩,⟨Z2723,Z6358,Z2723,Z2723⟩,⟨Z3644,Z7347,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3866,(R (R Z7749 u28 28) u99 99),(R Z165 u20 20)⟩,⟨(R u7 Z1149 7),(R Z4866 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),Z5596,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z6580,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u108 Z2285 108),Z5874,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3306 126),(R Z6847 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z621,Z4356,Z621,Z621⟩,⟨(R u1 Z1663 1),(R (R Z5202 u90 90) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6128,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3506,(R Z7118 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4679 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1871,(R (R Z5391 u90 90) u114 114),Z1871,Z1871⟩,⟨(R Z2771 u85 85),Z6406,(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3674,(R Z7512 u28 28),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R Z7529 u28 28),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z4716,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R Z5401 u90 90),Z1888,Z1888⟩,⟨(R u62 Z2781 62),Z6418,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3876,(R Z7756 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z4885 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5611 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6596,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4142 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1461,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1461,Z1461⟩,⟨Z2310,(R Z5926 u99 99),Z2310,Z2310⟩,⟨Z3320,(R Z6864 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z635,Z4383,Z635,Z635⟩,⟨Z1680,Z5218,Z1680,Z1680⟩,⟨Z2581,(R Z6144 u99 99),Z2581,Z2581⟩,⟨Z3524,(R Z7131 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7596 u28 28),(R u65 Z25 65)⟩,⟨Z1032,(R (R (R Z4757 u20 20) u76 76) u84 84),Z1032,Z1032⟩,⟨Z1921,(R Z5448 u114 114),Z1921,Z1921⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6460 u85 85),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z268,(R Z3984 u76 76),Z7835,Z268⟩,⟨(R u57 Z1239 57),(R Z4939 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,Z5685,Z2078,Z2078⟩,⟨(R u121 Z3046 121),(R Z6652 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4184 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),(R (R Z5110 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R Z5990 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,Z6893,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z680 80),Z4443,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1743,Z5264,Z1743,Z1743⟩,⟨Z2646,Z6210,Z2646,Z2646⟩,⟨Z3570,(R Z7205 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R Z7661 u85 85),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R (R Z4791 u76 76) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1954,Z5490,Z1954,Z1954⟩,⟨(R u56 Z2884 56),(R Z6508 u99 99),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4052 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5000,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z5734,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6713,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z465,(R Z4255 u90 90),Z465,Z465⟩,⟨(R Z1600 u79 79),(R (R Z5133 u20 20) u84 84),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u107 Z2432 107),Z6028,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3422,Z6957,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R Z4532 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u43 43),Z5308,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2680,(R Z6268 u99 99),Z2680,Z2680⟩,⟨Z3615,Z7280,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,Z7725,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,(R Z4838 u76 76),Z1128,Z1128⟩,⟨Z1977,Z5540,Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z6550 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4096,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,(R (R Z5059 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5824 u114 114),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3209 126),(R Z6823 u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4324,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1641,(R (R Z5170 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u108 (R u80 Z2499 80) 108),Z6080,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3455,Z7022,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z840 65),(R Z4627 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1855 108),(R (R Z5357 u90 90) u114 114),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2738,Z6370,Z2738,Z2738⟩,⟨Z3653,Z7364,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,Z7559,(R u1 Z13 1)⟩,⟨Z943,(R Z4739 u76 76),Z943,Z943⟩,⟨Z1897,Z5419,Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z6425,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,Z7770,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2033 56),Z5628,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6610,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4152 u20 20) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5950,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3324,Z6872,Z3324,Z3324⟩⟩,⟨⟨(R Z649 u79 79),Z4392,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1703 65),(R Z5229 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6160,Z2613,Z2613⟩,⟨Z3531,Z7146,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R Z7616 u99 99),(R u65 Z30 65)⟩,⟨Z1046,(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),Z1046,Z1046⟩,⟨Z1925,Z5462,Z1925,Z1925⟩,⟨(R u63 Z2842 63),(R Z6470 u85 85),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z287,(R Z3999 u76 76),Z287,Z287⟩,⟨(R u57 Z1248 57),(R Z4950 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u120 120),Z5698,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3059 121),Z6664,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4196,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,(R (R Z5116 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z6000,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z6898,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z689 80),Z4475,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1759 u114 114),(R Z5271 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2662 u99 99),Z6224,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3589,(R Z7232 u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,(R Z7675 u85 85),(R u65 Z62 65)⟩,⟨Z1113,(R (R Z4807 u76 76) u114 114),Z1113,Z1113⟩,⟨Z1961,Z5499,Z1961,Z1961⟩,⟨(R u56 Z2894 56),Z6514,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4063,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1364 u28 28),Z5017,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5745,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3197 126),(R Z6741 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4267 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5140 u20 20) u84 84),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6040,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3428,(R (R Z6972 u28 28) u85 85),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z4548,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1819,(R Z5332 u90 90),Z1819,Z1819⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6276,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3620,Z7314,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R Z7736 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4847 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5561,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R Z6562 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4108,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1391,(R (R Z5065 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5839 u114 114),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u63 Z3231 63),(R Z6839 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z599,Z4332,Z599,Z599⟩,⟨(R u80 Z1646 80),(R (R (R Z5178 u20 20) u84 84) u114 114),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2512 57),Z6094,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z853 65),Z4644,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1859 108),(R Z5369 u90 90),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2744 u61 61),Z6382,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3663,Z7386,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,Z7582,(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R Z4747 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1903,Z5426,Z1903,Z1903⟩,⟨(R u126 Z2807 126),Z6432,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,Z7786,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R (R Z4914 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u56 Z2044 56),(R Z5639 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6626,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u85 85),(R (R (R Z5096 u20 20) u84 84) u114 114),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2336,Z5968,Z2336,Z2336⟩,⟨Z3333,Z6884,Z3333,Z3333⟩⟩,⟨⟨Z657,Z4408,Z657,Z657⟩,⟨Z1717,Z5239,Z1717,Z1717⟩,⟨Z2629,Z6172,Z2629,Z2629⟩,⟨Z3546,(R Z7156 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z7625,(R u65 Z34 65)⟩,⟨Z1077,(R Z4776 u76 76),Z1077,Z1077⟩,⟨Z1937,Z5469,Z1937,Z1937⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6486 u85 85),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z291,(R Z4012 u76 76),Z291,Z291⟩,⟨(R u121 Z1276 121),Z4969,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z5710,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6680,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z446,Z4211,Z446,Z446⟩,⟨(R u63 Z1563 63),(R (R (R Z5121 u20 20) u84 84) u114 114),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2394 126),Z6006,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,Z6911,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z693 80),Z4508,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1763 u114 114),(R Z5286 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2666,Z6244,Z2666,Z2666⟩,⟨Z3595,(R (R Z7250 u28 28) u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R Z7692 u28 28),(R u65 Z66 65)⟩,⟨Z1118,(R Z4816 u76 76),Z1118,Z1118⟩,⟨Z1968,Z5517,Z1968,Z1968⟩,⟨(R (R u56 Z2902 56) u64 64),Z6532,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4075,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,Z5034,Z1373,Z1373⟩,⟨(R u108 Z2164 108),Z5764,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3201 126),(R Z6754 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4283 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5149 u20 20) u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2484 80),(R Z6054 u85 85),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3441,Z6986,Z3441,Z3441⟩⟩,⟨⟨Z811,Z4564,Z811,Z811⟩,⟨Z1825,(R Z5342 u90 90),Z1825,Z1825⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6352,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3633,(R (R Z7333 u28 28) u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,(R Z7745 u28 28),(R Z162 u20 20)⟩,⟨(R u7 Z1145 7),(R Z4860 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z5577,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z6576 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4123 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5069 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5855 u114 114),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6843 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z4344,Z615,Z615⟩,⟨(R u80 Z1652 80),(R (R Z5185 u20 20) u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2544 121),Z6120,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3501,Z7101,Z3501,Z3501⟩⟩,⟨⟨(R Z887 u20 20),Z4660,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1863,(R (R Z5376 u90 90) u114 114),Z1863,Z1863⟩,⟨(R Z2767 u85 85),Z6400,(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3670,(R (R Z7502 u28 28) u85 85),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7591 u28 28),(R u65 Z21 65)⟩,⟨Z969,(R (R (R Z4753 u20 20) u76 76) u84 84),Z969,Z969⟩,⟨Z1914,Z5435,Z1914,Z1914⟩,⟨(R u56 Z2826 56),(R Z6450 u85 85),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z263,Z3966,Z7810,Z263⟩,⟨(R Z1232 u120 120),Z4923,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2058,(R Z5666 u114 114),Z2058,Z2058⟩,⟨(R u57 Z3022 57),(R Z6636 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4172 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1499 u85 85),(R (R Z5105 u20 20) u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2345,Z5980,Z2345,Z2345⟩,⟨Z3341,(R Z6889 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4427,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1726,Z5258,Z1726,Z1726⟩,⟨Z2634,(R Z6194 u28 28),Z2634,Z2634⟩,⟨Z3564,Z7165,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R (R Z7646 u28 28) u85 85),(R u1 Z38 1)⟩,⟨Z1086,(R Z4782 u76 76),Z1086,Z1086⟩,⟨(R Z1949 u46 46),Z5483,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2877 u127 127),Z6500,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z295,(R Z4023 u76 76),Z295,Z295⟩,⟨(R Z1282 u90 90),Z4983,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2117 121),Z5725,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3116 108),Z6702,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z457,Z4240,Z457,Z457⟩,⟨Z1580,(R (R Z5128 u20 20) u84 84),Z1580,Z1580⟩,⟨(R u63 Z2415 63),Z6020,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3388,Z6926,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4524,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1771,Z5294,Z1771,Z1771⟩,⟨(R u56 Z2671 56),(R Z6254 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3610,Z7266,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,Z7718,(R u65 Z70 65)⟩,⟨(R Z1124 u85 85),(R Z4830 u76 76),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1973,Z5530,Z1973,Z1973⟩,⟨(R u57 Z2936 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4084,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1378,Z5047,Z1378,Z1378⟩,⟨Z2187,(R Z5777 u114 114),Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6796 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4306 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1637,(R (R Z5155 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u80 Z2490 80),(R Z6064 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3447,(R Z6996 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z825 1),Z4583,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1834,(R Z5348 u90 90),Z1834,Z1834⟩,⟨Z2729,Z6360,Z2729,Z2729⟩,⟨Z3645,(R Z7354 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3868,(R (R Z7751 u28 28) u99 99),(R Z166 u20 20)⟩,⟨(R u71 Z1161 71),(R Z4876 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),(R Z5602 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z6582,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4130 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5878,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6850,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z623,Z4364,Z623,Z623⟩,⟨(R u1 Z1666 1),(R Z5206 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R Z6130 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3517,Z7122,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4687 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1873,(R Z5393 u90 90),Z1873,Z1873⟩,⟨Z2772,Z6408,Z2772,Z2772⟩,⟨Z3675,Z7516,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3696,Z7533,(R u1 Z10 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R (R Z5404 u90 90) u114 114),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6420,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3877,(R Z7760 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z4890 u76 76) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2024 u99 99),Z5615,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2962 121),Z6600,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4144 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1464,(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),Z1464,Z1464⟩,⟨Z2313,Z5930,Z2313,Z2313⟩,⟨Z3321,(R Z6867 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z644,Z4384,Z644,Z644⟩,⟨(R u65 Z1692 65),Z5220,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z6146,Z2582,Z2582⟩,⟨Z3527,(R Z7132 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,Z7599,(R u65 Z27 65)⟩,⟨Z1038,(R (R (R Z4758 u20 20) u76 76) u84 84),Z1038,Z1038⟩,⟨Z1922,Z5452,Z1922,Z1922⟩,⟨(R u56 Z2832 56),(R Z6464 u85 85),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z269,(R (R Z3988 u76 76) u90 90),Z7848,Z269⟩,⟨(R u57 Z1242 57),(R Z4940 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),(R Z5687 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6653,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4191 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),(R (R Z5111 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2382 126),(R Z5992 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,(R Z6894 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z681 80),(R Z4447 u114 114),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1749,Z5266,Z1749,Z1749⟩,⟨Z2652,Z6212,Z2652,Z2652⟩,⟨Z3572,Z7209,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3792,(R Z7665 u85 85),(R u1 Z43 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z4793 u76 76) u90 90) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1956,Z5492,Z1956,Z1956⟩,⟨(R u56 Z2885 56),Z6509,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4055,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,Z5010,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z5736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6719 u85 85),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z473,(R Z4256 u90 90),Z473,Z473⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5134 u20 20) u84 84),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u107 Z2438 107),Z6030,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3424,(R Z6961 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z798 80),Z4539,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1790 u43 43),(R (R Z5321 u90 90) u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2683 56),Z6269,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3616,Z7282,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R Z7733 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R Z4839 u76 76),Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z5543,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z6552 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4099 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,(R (R Z5060 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5826 u114 114),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3210 126),(R Z6827 u85 85),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z548,Z4327,Z548,Z548⟩,⟨(R u80 Z1642 80),(R (R (R Z5172 u20 20) u84 84) u114 114),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2500 80),Z6082,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3456,Z7024,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R Z4628 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,(R Z5361 u90 90),Z1856,Z1856⟩,⟨(R Z2740 u61 61),(R Z6374 u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3654,(R Z7377 u99 99),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,(R (R Z7568 u28 28) u85 85),(R u1 Z14 1)⟩,⟨Z956,(R Z4743 u76 76),Z956,Z956⟩,⟨Z1899,Z5420,Z1899,Z1899⟩,⟨(R u62 Z2790 62),Z6426,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R Z7776 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1202 56),(R (R Z4909 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 Z2036 56),Z5630,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6612,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4159 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5090 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5956,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3325,Z6873,Z3325,Z3325⟩⟩,⟨⟨Z650,(R Z4399 u114 114),Z650,Z650⟩,⟨(R u65 Z1704 65),Z5231,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6162,Z2619,Z2619⟩,⟨Z3533,Z7147,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7618,(R u65 Z31 65)⟩,⟨Z1047,(R (R (R Z4764 u20 20) u76 76) u84 84),Z1047,Z1047⟩,⟨Z1928,Z5465,Z1928,Z1928⟩,⟨Z2863,(R Z6472 u85 85),Z2863,Z2863⟩⟩,⟨⟨Z288,(R Z4002 u76 76),Z288,Z288⟩,⟨(R u57 Z1253 57),Z4958,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,Z5700,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6666,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z436,Z4197,Z436,Z436⟩,⟨(R u63 Z1557 63),(R (R Z5117 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2390 126),(R Z6002 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z6899,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z690 80),Z4483,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1760,Z5273,Z1760,Z1760⟩,⟨(R Z2663 u99 99),Z6226,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3591,(R Z7238 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3808,(R Z7676 u85 85),(R u65 Z63 65)⟩,⟨Z1114,(R Z4809 u76 76),Z1114,Z1114⟩,⟨Z1962,Z5504,Z1962,Z1962⟩,⟨(R u56 Z2897 56),Z6516,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4064,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1369,Z5019,Z1369,Z1369⟩,⟨(R (R Z2159 u44 44) u46 46),Z5748,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3198 126),Z6742,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4271 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1606,(R (R Z5141 u20 20) u84 84),Z1606,Z1606⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6046,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3433,(R Z6976 u85 85),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z4559,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1821,(R (R Z5334 u90 90) u114 114),Z1821,Z1821⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6284,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3623,Z7318,Z3623,Z3623⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R (R Z7741 u28 28) u99 99),Z141⟩,⟨(R u7 Z1139 7),(R Z4849 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5562,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),(R Z6566 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,⟨Z1392,(R (R Z5066 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5841 u114 114),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6840 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z602,Z4339,Z602,Z602⟩,⟨(R u80 Z1649 80),(R (R (R Z5179 u20 20) u84 84) u114 114),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2515 57),Z6100,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3495,(R Z7085 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z864,(R Z4651 u114 114),Z864,Z864⟩,⟨Z1860,(R Z5371 u90 90),Z1860,Z1860⟩,⟨Z2746,Z6384,Z2746,Z2746⟩,⟨Z3665,Z7387,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7588 u28 28),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z4749 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,Z5427,Z1905,Z1905⟩,⟨(R u126 Z2818 126),Z6440,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,(R Z7798 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z4915 u20 20) u84 84) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2047 56),Z5648,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6628,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4167 u20 20) u84 84) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1496,(R (R Z5098 u20 20) u84 84),Z1496,Z1496⟩,⟨Z2339,Z5974,Z2339,Z2339⟩,⟨Z3335,Z6885,Z3335,Z3335⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4413,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1718,Z5243,Z1718,Z1718⟩,⟨Z2630,Z6184,Z2630,Z2630⟩,⟨Z3547,Z7158,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3776,(R (R Z7633 u28 28) u85 85),Z35⟩,⟨Z1079,(R Z4777 u76 76),Z1079,Z1079⟩,⟨(R Z1945 u46 46),Z5471,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2874 u120 120),(R Z6488 u85 85),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z292,(R Z4019 u76 76),Z292,Z292⟩,⟨(R u121 Z1277 121),(R Z4973 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z5712,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6682,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z452,Z4216,Z452,Z452⟩,⟨(R u63 Z1566 63),(R (R Z5123 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨Z3384,Z6918,Z3384,Z3384⟩⟩,⟨⟨Z695,Z4515,Z695,Z695⟩,⟨(R Z1764 u114 114),Z5288,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 Z2667 56),(R Z6245 u85 85),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3596,(R Z7251 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,Z7699,(R u65 Z67 65)⟩,⟨Z1119,(R Z4822 u76 76),Z1119,Z1119⟩,⟨Z1969,Z5519,Z1969,Z1969⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6534 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4079,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1374,(R Z5036 u114 114),Z1374,Z1374⟩,⟨Z2171,Z5766,Z2171,Z2171⟩,⟨(R u126 Z3202 126),Z6758,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,(R Z4284 u90 90),Z493,Z493⟩,⟨Z1633,(R (R Z5150 u20 20) u84 84),Z1633,Z1633⟩,⟨(R u108 Z2485 108),(R Z6056 u85 85),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3443,Z6990,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R Z4567 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R Z5344 u90 90),Z1828,Z1828⟩,⟨Z2719,(R Z6354 u85 85),Z2719,Z2719⟩,⟨Z3641,(R Z7337 u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z163,Z3863,(R Z7746 u28 28),Z163⟩,⟨(R u7 Z1146 7),(R (R Z4862 u76 76) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z5590,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z6577,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5071 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2280 108),(R Z5858 u114 114),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3302 126),(R Z6845 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z618,(R Z4348 u114 114),Z618,Z618⟩,⟨Z1654,(R (R Z5188 u20 20) u84 84),Z1654,Z1654⟩,⟨(R u121 Z2547 121),(R Z6124 u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3503,(R (R Z7108 u28 28) u85 85),Z3503,Z3503⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4667,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1864 108),(R Z5380 u90 90),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2769 u85 85),(R Z6402 u85 85),(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3671,(R Z7506 u85 85),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7592 u28 28),(R u65 Z22 65)⟩,⟨Z1025,(R (R (R Z4754 u20 20) u76 76) u84 84),Z1025,Z1025⟩,⟨Z1918,Z5439,Z1918,Z1918⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6452 u85 85),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z264,(R Z3976 u76 76),Z7817,Z264⟩,⟨(R (R Z1233 u84 84) u120 120),Z4926,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2067,Z5670,Z2067,Z2067⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6644 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4176 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),(R (R Z5107 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2346,(R Z5984 u85 85),Z2346,Z2346⟩,⟨Z3351,Z6890,Z3351,Z3351⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4431,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,Z5260,Z1729,Z1729⟩,⟨Z2635,(R Z6196 u28 28),Z2635,Z2635⟩,⟨Z3566,(R Z7176 u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R (R Z7647 u28 28) u85 85),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z4785 u76 76) u90 90),Z1088,Z1088⟩,⟨(R Z1950 u46 46),Z5484,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2879 56),Z6502,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z296,(R Z4024 u76 76),Z296,Z296⟩,⟨(R (R Z1310 u28 28) u30 30),Z4989,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5726 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u108 Z3117 108),Z6708,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z459,Z4246,Z459,Z459⟩,⟨Z1581,(R (R Z5130 u20 20) u84 84),Z1581,Z1581⟩,⟨(R u63 Z2417 63),Z6022,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3390,(R Z6947 u85 85),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z4527,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1777,Z5296,Z1777,Z1777⟩,⟨(R u56 Z2672 56),(R Z6256 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3611,(R Z7272 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,Z7720,(R u65 Z71 65)⟩,⟨(R Z1125 u85 85),(R (R Z4832 u76 76) u114 114),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1974,Z5532,Z1974,Z1974⟩,⟨(R u57 Z2939 57),(R Z6545 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4091,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1379,Z5052,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5784,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3206 126),Z6800,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4307 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u80 Z1638 80),(R (R Z5165 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u108 (R u80 Z2493 80) 108),Z6068,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3451,Z7001,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z827 1),Z4584,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1837,(R Z5350 u90 90),Z1837,Z1837⟩,⟨Z2731,(R Z6362 u28 28),Z2731,Z2731⟩,⟨Z3647,(R (R Z7355 u28 28) u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3873,(R (R Z7752 u28 28) u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z4877 u76 76) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z5604,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6584,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4133 u20 20) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,Z5898,Z2295,Z2295⟩,⟨Z3317,(R Z6856 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z625,Z4371,Z625,Z625⟩,⟨(R u1 Z1668 1),Z5209,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2556 u114 114),(R Z6132 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3519,(R Z7128 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4688 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1876,(R Z5395 u90 90),Z1876,Z1876⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6410 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3677,Z7520,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37760 ok37760)
