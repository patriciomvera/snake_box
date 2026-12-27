import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s39958 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 101166210138144) (lf 57349)) (node (lf 53330676293649) (lf 102263910383674) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 112155823800374) (lf 15235375299) (lf 15235375299)) (node (lf 13134604255219359170596) (lf 1103496271471706186) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 221195) (lf 3490145) (lf 999900283486847014) (lf 221195)) (node (lf 7046733833) (lf 1117012563415990362) (lf 7046733833) (lf 7046733833)) (node (lf 58829979639883) (lf 1026926275271098432) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 7010510420318724866056) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 85765396856843) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1026906483659030556) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502292496) (lf 134699301470216) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988130267224) (lf 738667307118886924) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 32437539397651) (lf 119852807651335) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276699) (lf 1026915280154820652) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 134705073340448) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 7453367392674450538516) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 3162439) (lf 6494001601647080685604) (lf 1597573)) (node (lf 15235063971) (lf 105560230330379) (lf 15235063971) (lf 15235063971)) (node (lf 15369609413) (lf 136347495612470) (lf 15369609413) (lf 15369609413)) (node (lf 65428391780423) (lf 6051162634893771505672) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017453136398098442) (lf 3457387) (lf 8560289140584953397286) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 1035953267949748324) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 1117004865827848268) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337872) (lf 7969786148149640167432) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10403094675) (lf 1026906486007955484) (lf 10403094675) (lf 10403094675)) (node (lf 4362477585) (lf 1026915279751774252) (lf 4362477585) (lf 4362477585)) (node (lf 6107586579) (lf 1103512759717183496) (lf 6107586579) (lf 6107586579)) (node (lf 1941693) (lf 7010510422517748121612) (lf 1941693) (lf 1941693))) (node (node (lf 6862900449933387776138) (lf 136348502523956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244527) (lf 1116994970222805044) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756520526) (lf 134702523793446) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3277083) (lf 7305658333195195957270) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 7969786163542802956324) (lf 4630585349)) (node (lf 29140078338053) (lf 9060401236) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035941177349128326) (lf 102260353433658) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 6493929528659879837704) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 3473779) (lf 8191327243009885143088) (lf 647185)) (node (lf 1351104630041640972) (lf 774704901438930972) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 1117019159478976596) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 5682263784414951669772) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122309) (lf 94563637493767) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 864785692227010604) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 1103478675661520916) (lf 65426780905495) (lf 65426780905495)) (node (lf 135255903944894) (lf 8560262104693537964044) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 121506572230797) (lf 9328836662) (lf 121506572230797) (lf 121506572230797)) (node (lf 864796144299262110) (lf 123151745450036) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287299617) (lf 101166881873968) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 855768595756744730) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 828755801064947750) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 136347495596043) (lf 56628540203047) (lf 56628540203047)) (node (lf 15637979273) (lf 1008911876090396736) (lf 15637979273) (lf 15637979273)) (node (lf 8121032805) (lf 1044909887320227848) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302663) (lf 3441021) (lf 8560262142076933308496) (lf 1302663)) (node (lf 8707655931444491223180) (lf 981870486713974812) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 9150612001129799385178) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 5682272791614206427148) (lf 2040053) (lf 2040053))) (node (node (lf 12416376981) (lf 1116987274916986924) (lf 12416376981) (lf 12416376981)) (node (lf 34638307581975) (lf 1035922479140995116) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040025) (lf 1103509462121775126) (lf 2040025) (lf 2040025)) (node (lf 3514795) (lf 101165002129428) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 136348770959414) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1035951066443415604) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 134706147819630) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 6494019610548032061466) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548869) (lf 3375425) (lf 972868784883023904) (lf 548869)) (node (lf 87046201075363972919820304) (lf 918839882200645639) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505150531) (lf 1117004865827602486) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474179749) (lf 1103503968455868496) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1269899) (lf 3391845) (lf 8781505954281794551846) (lf 1269899)) (node (lf 1333122667527847944) (lf 1026943867054456843) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 99740291233317385788735498) (lf 112155958083660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960551) (lf 7969741112153366380552) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940557) (lf 837755301658050588) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 9150593952646429409308) (lf 12819226795) (lf 12819226795)) (node (lf 15101206733) (lf 1103475376321282056) (lf 15101206733) (lf 15101206733)) (node (lf 9445854497302812229816) (lf 855760899175350284) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85231410240267290920763402) (lf 123154362794036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 1116987273641803820) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305051) (lf 134702523777060) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 6051225692985136201750) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3293511) (lf 7453232293481722200100) (lf 1597575)) (node (lf 12013887651) (lf 981896878013235276) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 1026943867054456886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 7010393326728413020168) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552868493) (lf 3285391) (lf 8560081977201117233194) (lf 112711552868493)) (node (lf 837765199746654346) (lf 1117018059967332363) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1495239061920055308) (lf 7114244180) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657385142991847472) (lf 1044936277747367944) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 12013723795) (lf 1116978477548142599) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 864785690750533676) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 1103472078054785036) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249001663) (lf 8781397853597086302220) (lf 17249001663) (lf 17249001663))) (node (node (lf 1286173) (lf 102263909990454) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 981890277923356724) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913148743045081579550) (lf 1103496269055787046) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440925) (lf 828755799991205910) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 1044936279626416164) (lf 2483200005)) (node (lf 125905692565637) (lf 123151745449991) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277897) (lf 1116994970223034426) (lf 13356277897) (lf 13356277897)) (node (lf 9076870068535266394278) (lf 8559964864919107715080) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385055) (lf 3375481) (lf 1044939579503476798) (lf 385055)) (node (lf 130304007577771) (lf 8486276978811053899804) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132620) (lf 1026943867054456918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 6272559594774731063308) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 94567328825388) (lf 10537312389) (lf 10537312389)) (node (lf 3959840803) (lf 864785693569187884) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 1103500665894404116) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 6051225691885624573972) (lf 17249018081) (lf 17249018081))) (node (node (lf 990878240020267148) (lf 123154362794038) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926223028256) (lf 136347495596084) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401054597152) (lf 1103490772168654896) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522857) (lf 936833390257373210) (lf 3522857) (lf 3522857)))) (node (node (node (lf 319495) (lf 3440987) (lf 7453277330577507614758) (lf 319495)) (node (lf 1035923583015338118) (lf 125353386082390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143113) (lf 1116998268757901376) (lf 15638143113) (lf 15638143113)) (node (lf 136904835916005) (lf 828752500516749320) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 8486529217773582450784) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 6125012663782550487052) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139159) (lf 102263909990452) (lf 14564139159) (lf 14564139159)) (node (lf 11437512780695877238806) (lf 1026915279752052780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 909811794976522266) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 909808493555613716) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 102263641767994) (lf 10671579287) (lf 10671579287)) (node (lf 6644342851) (lf 125351439925300) (lf 6644342851) (lf 6644342851)) (node (lf 6913024067) (lf 1103500668712976446) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 7453250302382673575962) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3506497) (lf 101166478606368) (lf 548875)) (node (lf 2617548835) (lf 105562176667712) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021381) (lf 125351037141046) (lf 55531042021381) (lf 55531042021381)) (node (lf 9003074083391570215076) (lf 1103509466550960216) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 24740957921293) (lf 3539301) (lf 8191246172719034187814) (lf 24740957921293)) (node (lf 58827831877675) (lf 123152416636939) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 1117004865827684428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503516619794991923246) (lf 6494019600652427411464) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 936845489248239752) (lf 85770967351324) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16040583343) (lf 1116978477548781596) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 1103489669972656136) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105589) (lf 936825693675978764) (lf 2105589) (lf 2105589))) (node (node (lf 102815008792731) (lf 126452897726516) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559227) (lf 5771804724) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 1103496268921569316) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 747680004065984534) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3244363) (lf 8560036937906308562980) (lf 1335443)) (node (lf 6778298403) (lf 1035940071326973963) (lf 6778298403) (lf 6778298403)) (node (lf 12027664488512300269574) (lf 125351439925302) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608643239) (lf 6051198663690790535176) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 882806693846089776) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1117019159478976519) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1117012562409111636) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 7453340364479616499720) (lf 958515) (lf 958515))) (node (node (lf 7748434236364146507923) (lf 94567060111404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 1008900880973873196) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308434414017740820) (lf 936825696159399948) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577847519) (lf 828759097855049740) (lf 16577847519) (lf 16577847519))) (node (node (lf 18143888187405) (lf 112159246352438) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 105560230330420) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321375) (lf 792727000757698602) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 891813891356016662) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 7674737337554715590692) (lf 10000343173)) (node (lf 125355399856260) (lf 125353386082388) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638143175) (lf 1008908578226700346) (lf 15638143175) (lf 15638143175)) (node (lf 9076870067985174806694) (lf 7010456377123196321800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 3473785) (lf 1071984267011932264) (lf 1187979)) (node (lf 97318390243469) (lf 918820090991247388) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1035953265466703958) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 47832446984211) (lf 1008900883859898412) (lf 47832446984211) (lf 47832446984211)) (node (lf 102266595197074) (lf 8265060173910305767468) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769429) (lf 1103473178237517846) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 7010456383720266088468) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651824268) (lf 126452897726518) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115557171377) (lf 126450683002932) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490649) (lf 1103509463866605616) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260715) (lf 6493992588950267789338) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3162463) (lf 8560081975002093977638) (lf 1368199)) (node (lf 3288653861) (lf 136348502523990) (lf 3288653861) (lf 3288653861)) (node (lf 1044953874094915720) (lf 105560230510656) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 136355080093924) (lf 7453223270889304653832) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1140957193) (lf 9060139019) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8412634117704157593628) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1117015860944126048) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 7010456379322219577356) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139145) (lf 105562444922932) (lf 14564139145) (lf 14564139145)) (node (lf 34638576050203) (lf 8412697176895033917484) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 134701180551200) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195149) (lf 6493992585651732906004) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 981886982408585274) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 136347495776308) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 1103500669115629636) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 7010555466210603302938) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 111063023042592) (lf 1106053)) (node (lf 3422871587) (lf 1026926274868150283) (lf 3422871587) (lf 3422871587)) (node (lf 11953940565911115702276) (lf 123151745466422) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61029942616103) (lf 5460866824533992112136) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217805837) (lf 3457383) (lf 7969930279830390702118) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1117015860944044043) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1026932872340865100) (lf 1679437) (lf 1679437)) (node (lf 7449944145) (lf 7010555456314998652936) (lf 7449944145) (lf 7449944145))) (node (node (lf 3422724115) (lf 981870489734168604) (lf 3422724115) (lf 3422724115)) (node (lf 4362477615) (lf 94563637559340) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 1103496267042521096) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 7969732107153134878732) (lf 2007277) (lf 2007277))) (node (node (lf 120409073885339) (lf 9060565044) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559197) (lf 7113982004) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034775) (lf 1103512761596231716) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 7231862349700968775702) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3457357) (lf 7231916400593078714404) (lf 1089541)) (node (lf 6778363941) (lf 1117004866834595916) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821735768159698950) (lf 136347495776310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288199) (lf 7674512142180183867400) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046286980775231620) (lf 3506545) (lf 999900284157935664) (lf 7527046286980775231620)) (node (lf 11068262641749675245580) (lf 136348502524010) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886871693) (lf 1117015860944044116) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 8560226073697495678984) (lf 811091) (lf 811091))) (node (node (lf 46732801122323) (lf 94567328563244) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 8264979109117012951084) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1103512759985618956) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999085790) (lf 7453376395475658784780) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 86322065875085) (lf 5637586955) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575599) (lf 112157300195380) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1103503965905731626) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 738675003700281370) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 8560226089090658467876) (lf 13221601413)) (node (lf 3691307043) (lf 7114227723) (lf 3691307043) (lf 3691307043)) (node (lf 15638077637) (lf 1116994970223198266) (lf 15638077637) (lf 15638077637)) (node (lf 7047274597) (lf 792708304429383688) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695889) (lf 3219847) (lf 7969930299621600002122) (lf 1695889)) (node (lf 103915460010125) (lf 1116978477548339228) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 136347495776342) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 7969660049559096819724) (lf 991349) (lf 991349))) (node (node (lf 10256777044239291965446) (lf 94565113888779) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11363716796102272647188) (lf 94563772039212) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549304248956297300) (lf 1103490770423824406) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3326211) (lf 7969687075554907602964) (lf 3326211) (lf 3326211))) (node (node (lf 4228128799) (lf 7113981963) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231151800) (lf 1035947767908483124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 134704134553680) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 7010510430214329516058) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122437) (lf 3318163) (lf 891813892429758502) (lf 1122437)) (node (lf 7046832167) (lf 1026940568519524363) (lf 7046832167) (lf 7046832167)) (node (lf 50033081294923) (lf 9150566950839874437184) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098538) (lf 8560027915313891016712) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731785) (lf 774704906874748956) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1008892084881096732) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1103458883646619656) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7674539165976971395084) (lf 2039929) (lf 2039929))) (node (node (lf 118759605059720) (lf 5637570571) (lf 118759605059720) (lf 118759605059720)) (node (lf 1414164371814563866) (lf 8412724198492798189612) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066907) (lf 134703328296992) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 7305658332095684329492) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293663) (lf 1026922976333217803) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 981890277923356726) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1103500669249847366) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 792723697592205344) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3277119) (lf 891803990382395424) (lf 90117)) (node (lf 10625612834976808796176) (lf 1116994971229945914) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 1008918473160097846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604253569890156580) (lf 1103500669518282826) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 352267) (lf 3514795) (lf 1044936279760633894) (lf 352267)) (node (lf 7046832137) (lf 1117012562409111563) (lf 7046832137) (lf 7046832137)) (node (lf 58829979607107) (lf 9150611986836148224064) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 7305658325498614562824) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 85771235524636) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1035913683047989276) (lf 12819243183) (lf 12819243183)) (node (lf 14027448525) (lf 1103472077786349576) (lf 14027448525) (lf 14027448525)) (node (lf 136904835801273) (lf 747674506507845644) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738724379) (lf 119855827861556) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 9150611975841031946284) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 134705744511008) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 7674728321559367811092) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138823) (lf 3211591) (lf 828753601907441700) (lf 1138823)) (node (lf 11476983971) (lf 1116998269764829248) (lf 11476983971) (lf 11476983971)) (node (lf 13758931077) (lf 1026940568519524406) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 6124949611188743929864) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 86321394720901) (lf 3506539) (lf 8781695105466144456742) (lf 86321394720901)) (node (lf 102816082649251) (lf 125351439925259) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104516) (lf 123151745466452) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317522337840) (lf 8191147077034557440008) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 12013707411) (lf 1035913683047514123) (lf 12013707411) (lf 12013707411)) (node (lf 532529) (lf 1035922479140732972) (lf 532529) (lf 532529)) (node (lf 14698569923) (lf 666609718516678668) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 7305658327697637818380) (lf 1810621) (lf 1810621))) (node (node (lf 8043492070650799079562) (lf 136347495333899) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244511) (lf 918839882200645684) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 1103489671985922086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 7969741119849947774998) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 8191147092427720228900) (lf 1409392645)) (node (lf 55528894341157) (lf 5772050443) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027382981) (lf 1008908577555513402) (lf 14027382981) (lf 14027382981)) (node (lf 135805726941351) (lf 7010438362724686807048) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253963) (lf 3506547) (lf 8560262124484747264048) (lf 253963)) (node (lf 1351106279510409228) (lf 7527046286976412385308) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898132676) (lf 136347495776340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007267) (lf 666609712812425228) (lf 2007267) (lf 2007267))) (node (node (lf 10182836931262867980292) (lf 94567060373548) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 8043645201829859950636) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 134702523645972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105593) (lf 8781695091172493295628) (lf 2105593) (lf 2105593))) (node (node (lf 103914386137229) (lf 119855827861558) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 125351037141044) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 134702523875376) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408169) (lf 882790193923620890) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1105927) (lf 3342681) (lf 828759099599880230) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 136348770959444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143185) (lf 1026926274868314176) (lf 15638143185) (lf 15638143185)) (node (lf 860261) (lf 6125057697579801018376) (lf 860261) (lf 860261))) (node (node (lf 1433735) (lf 3473789) (lf 8560289163674697580624) (lf 1433735)) (node (lf 8707709976289488486540) (lf 1035913683047727132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 1035947768177016922) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 675616912067182604) (lf 2007269) (lf 2007269))) (node (node (lf 14563860629) (lf 9060139060) (lf 14563860629) (lf 14563860629)) (node (lf 65425170161687) (lf 94565114216492) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 1103472078994309146) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 855765297221861396) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 918836587625283642) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 123152416636980) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1103489673596534846) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 828755800259641370) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155655) (lf 3408193) (lf 999890383049900064) (lf 155655)) (node (lf 10625756967207516225552) (lf 918839882200645643) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042021443) (lf 5772050486) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 1103509466014089296) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1400971) (lf 3424613) (lf 7969876236634862157862) (lf 1400971)) (node (lf 1333122667527831560) (lf 1035951068658057312) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 120410416455883) (lf 1008918473160163404) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960527) (lf 8191102041038283653128) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456905) (lf 837755301926486044) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8486529180390187106332) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 1103478674856214536) (lf 14027432081) (lf 14027432081)) (node (lf 9187586568371679461560) (lf 882782497342226444) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85232590831888008332066826) (lf 123154631229492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844155546) (lf 105557411676212) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853197) (lf 1103489671851704356) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 6125012669280108625942) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3342663) (lf 7674593222366639472676) (lf 1204363)) (node (lf 15235113123) (lf 981896878281670732) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 123152416636982) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 5534689829625983565832) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 95118293049477) (lf 3309935) (lf 909828291207708714) (lf 95118293049477)) (node (lf 837764100167843978) (lf 1117018061242564708) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 136347495612500) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317119488048) (lf 1071957875511640072) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 14161207443) (lf 1116978478555529244) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 918828887084285996) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 1103473177566429196) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248936159) (lf 828755799320117260) (lf 17248936159) (lf 17248936159))) (node (node (lf 18143888236565) (lf 105562176487478) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148511) (lf 1008911876090232884) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321435) (lf 1103500667102363686) (lf 15101321435) (lf 15101321435)) (node (lf 3473693) (lf 7010555464011580047382) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 7969849213937586257956) (lf 4630683653)) (node (lf 94569074278532) (lf 123154362794068) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335815) (lf 9150566947541339553850) (lf 14564335815) (lf 14564335815)) (node (lf 8781695141208057757862) (lf 693629111553441800) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647199) (lf 3408249) (lf 1071965575314260038) (lf 647199)) (node (lf 95119232770189) (lf 9150359765465805717532) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1035951066443415638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 981879282806915083) (lf 85771907383428) (lf 85771907383428)) (node (lf 3959840787) (lf 9150449846254446313516) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348821) (lf 1103509461987557396) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018049) (lf 6125012668180596998164) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282651873428) (lf 123151745204235) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 175926222913568) (lf 119852807929908) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212121) (lf 1103492971191943216) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162411) (lf 972862187813208090) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3473755) (lf 7674638259462424887334) (lf 581639)) (node (lf 126455045701766) (lf 126452897726550) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044953874766020804) (lf 1008911876090413120) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15638257893) (lf 7010501413119470108680) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695919) (lf 85771235328007) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 7527136358968959959068) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1026943867457142880) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 6272586616372495335436) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416360585) (lf 105557411659783) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 94565114232876) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224275530) (lf 1103500666297057306) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 936830091722489876) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 102260219002891) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1117018059967332404) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 1103509464806129726) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 7674611231267590848538) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 101166881308704) (lf 286739)) (node (lf 2885984291) (lf 981890280943468608) (lf 2885984291) (lf 2885984291)) (node (lf 11953868503918561476612) (lf 7114227766) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074085041038983332) (lf 1103512765085892696) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143965709) (lf 3359079) (lf 8560181054193896308774) (lf 42333143965709)) (node (lf 58827831894059) (lf 123154631311456) (lf 58827831894059) (lf 58827831894059)) (node (lf 927853687049044106) (lf 9150566957436944203852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911055) (lf 7010528434717234380808) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 85767544340491) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 94561624293420) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 891787500862357512) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 972854491231813644) (lf 2105581) (lf 2105581))) (node (node (lf 120407194837147) (lf 126450682724363) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 119852807667764) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 1103500666968145956) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 1071939182068498454) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3260747) (lf 828755800930730020) (lf 1597587)) (node (lf 29140078338083) (lf 112157300195339) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106338197510) (lf 1117018059967332406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726957799) (lf 6124985639985762959368) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7526974222789667537028) (lf 3441009) (lf 891813893100847152) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 1117019160485757030) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1026943867054456916) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 7674701293364533772296) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 94561490010123) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 1026915279751790636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 1103496267310956556) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577847487) (lf 8560081960708442816524) (lf 16577847487) (lf 16577847487))) (node (node (lf 1279039888305635348) (lf 112155286749195) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405487) (lf 1116998268757737524) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967070927) (lf 1103478677137915946) (lf 14967070927) (lf 14967070927)) (node (lf 3211553) (lf 8781587010278994346006) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 7969885242734605287460) (lf 11074084997)) (node (lf 1026915284114751620) (lf 125351037141003) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564253833) (lf 9150593969139103825978) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 7305604282303086018568) (lf 1908841) (lf 1908841))) (node (node (lf 1187975) (lf 3506553) (lf 8560199086184591867974) (lf 1187975)) (node (lf 130304007577765) (lf 1026906483658752028) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 1117018059967332438) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691))) (node (node (lf 47832447049751) (lf 1026915282100977708) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 8486421102795223040044) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054346977364) (lf 1103478675795738646) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3227907) (lf 7231817312605183361044) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 126453166161974) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 7114244148) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 1103512762401538096) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 7674584209669826576410) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3211615) (lf 8781442903887011250214) (lf 1630343)) (node (lf 2617548809) (lf 136347495612427) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874766020744) (lf 1116998268757917760) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 61030076604459) (lf 7674584199774221926408) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 105562176487435) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 9150503880653881835548) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 9150621013826612281444) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 7231817308207136849932) (lf 2040055) (lf 2040055))) (node (node (lf 101165137297544) (lf 112159246352436) (lf 101165137297544) (lf 101165137297544)) (node (lf 32439015923739) (lf 8486484153190006341676) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350219) (lf 134701583253536) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 8560027921910960783380) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 981886979388424203) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1008908577555300406) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1103509465208782916) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 855785094605422618) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1044949469739221024) (lf 1138821)) (node (lf 11208532131) (lf 1035933476472012864) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 125351037157430) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 5534653800828964536328) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 8560226090190170095654) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 1117015862219309152) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 9150611993433217990732) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944113) (lf 7305703361494888349704) (lf 7449944113) (lf 7449944113))) (node (node (lf 1812127763) (lf 981870486713761803) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 94563771777068) (lf 4362477613) (lf 4362477613)) (node (lf 5839151171) (lf 1103500665089097736) (lf 5839151171) (lf 5839151171)) (node (lf 2007261) (lf 8560027917512914272268) (lf 2007261) (lf 2007261))) (node (node (lf 102815008776339) (lf 7113965579) (lf 102815008776339) (lf 102815008776339)) (node (lf 12684992669) (lf 136347495350324) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034719) (lf 792724801734443046) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162395) (lf 7674584207470803320854) (lf 3162395) (lf 3162395)))) (node (node (node (lf 872488965) (lf 3490125) (lf 7305703376888051138596) (lf 872488965)) (node (lf 3557072901) (lf 1117004865827602443) (lf 3557072901) (lf 3557072901)) (node (lf 13893165251) (lf 8265006138411358617658) (lf 13893165251) (lf 13893165251)) (node (lf 135805324288167) (lf 675614713043927048) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 139275) (lf 3359091) (lf 1044936280431722544) (lf 139275)) (node (lf 1351106279510458404) (lf 136347495776267) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 1035953265466703956) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 8191327221019652587528) (lf 811059) (lf 811059))) (node (node (lf 29139004465157) (lf 837764098019508268) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 9150422824656682041388) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470535) (lf 1103472078591655956) (lf 52232641470535) (lf 52232641470535)) (node (lf 140753999085758) (lf 8560181039900245147660) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 103914386186389) (lf 9328820278) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575583) (lf 1117004865827602484) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018385) (lf 1044928579890905130) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 747682203089240090) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 8560289139485441769508) (lf 11074183301)) (node (lf 6912598055) (lf 9329000532) (lf 6912598055) (lf 6912598055)) (node (lf 14027366537) (lf 8412634137495366893632) (lf 14027366537) (lf 14027366537)) (node (lf 8121032807) (lf 101164196823048) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302667) (lf 3375485) (lf 8191291228506517274698) (lf 1302667)) (node (lf 130303739076749) (lf 918820090991263772) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 8191020978444014092300) (lf 958565) (lf 958565))) (node (node (lf 84023517546408279781031942) (lf 1116987273641295879) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387172460461588500) (lf 981879282807242796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711950553) (lf 1103496267982045206) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 738671705165398036) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 9329000502) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231151792) (lf 119853881704500) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 134704671424600) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440941) (lf 7305658335394219212826) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187977) (lf 3342687) (lf 909828290939273254) (lf 1187977)) (node (lf 7046750217) (lf 1035947767908483083) (lf 7046750217) (lf 7046750217)) (node (lf 58829174317131) (lf 8412724209487914467392) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545428901930) (lf 6272640657369000624136) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473609) (lf 774704900767711243) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 1116978477548601372) (lf 7449468967) (lf 7449468967)) (node (lf 6510223439) (lf 1103463281693196296) (lf 6510223439) (lf 6510223439)) (node (lf 13872496543863466164312) (lf 7969687071156861091852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118759605043336) (lf 9328820276) (lf 118759605043336) (lf 118759605043336)) (node (lf 1414162721943142426) (lf 1008900881645305900) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 134703462531104) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 7969741118750436147220) (lf 3211535) (lf 3211535))) (node (node (lf 35736342732817) (lf 1026922978950807610) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161600707) (lf 1026926274868150326) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 1103503967784779846) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473723) (lf 1044925280483049504) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 909818389160312864) (lf 155653)) (node (lf 10625756950164884652048) (lf 1116994970222805003) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 1026932871938015286) (lf 1613893) (lf 1613893)) (node (lf 13134604255219358924836) (lf 1103509465611436106) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 614411) (lf 3539297) (lf 1071957877524906022) (lf 614411)) (node (lf 1333122667527847972) (lf 1117012563684425818) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 99739700883462732043010058) (lf 9150620994035402981440) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307430383788) (lf 7453232278088559411208) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9731940489) (lf 85770967105564) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 1116978477548617756) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 747672312786239496) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445854497302812360920) (lf 765688905285763084) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738740763) (lf 119852807651339) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 1035922479409578028) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 1103473179177041956) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178773) (lf 7674755343157132083220) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3227975) (lf 7231871364596804927524) (lf 1204359)) (node (lf 12013854883) (lf 1116998268757737483) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 119853881704502) (lf 15369543813) (lf 15369543813)) (node (lf 65427854647335) (lf 6272523563778688778248) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95118293082253) (lf 3539307) (lf 7010555475006696325162) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1117018059967332359) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 125351037157460) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657385142991847472) (lf 8560081958509419560968) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14161191059) (lf 85769020735499) (lf 14161191059) (lf 14161191059)) (node (lf 401425) (lf 94565113954348) (lf 401425) (lf 401425)) (node (lf 14698569875) (lf 1103463281961631756) (lf 14698569875) (lf 14698569875)) (node (lf 1153055660864929980) (lf 7453232280287582666764) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 8043618172539944263818) (lf 136348770959412) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356211759) (lf 105558753935412) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 1103490771497566246) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 8191102048734865047574) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 8560081973902582349860) (lf 2483134469)) (node (lf 55528894275589) (lf 119855827861588) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564253893) (lf 1116994970223018042) (lf 14564253893) (lf 14564253893)) (node (lf 131407143297191) (lf 7305586267904576503816) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385035) (lf 3539315) (lf 891817192172601406) (lf 385035)) (node (lf 97318390292645) (lf 774704903452196892) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1008926169741606998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007251) (lf 6051198665889813790732) (lf 2007251) (lf 2007251))) (node (node (lf 10182981046450943836164) (lf 94563637493771) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405347) (lf 8412580083304722071596) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 1103490770289606676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105569) (lf 5682272796012252938260) (lf 2105569) (lf 2105569))) (node (node (lf 121506572181645) (lf 119852807667723) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356162593) (lf 126450682986548) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 855780694075883568) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424553) (lf 891797393312579610) (lf 3424553) (lf 3424553)))) (node (node (node (lf 73735) (lf 3359067) (lf 7010555472807673069606) (lf 73735)) (node (lf 127005338427555) (lf 119855827861590) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335753) (lf 1035933474257272896) (lf 14564335753) (lf 14564335753)) (node (lf 8121032805) (lf 6272631650169745866760) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695879) (lf 3506557) (lf 8560289168072744091736) (lf 1695879)) (node (lf 8707709974640019669132) (lf 85769020948508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 9150621008329054142554) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 693631310576697356) (lf 2023543) (lf 2023543))) (node (node (lf 12416376969) (lf 3624304651) (lf 12416376969) (lf 12416376969)) (node (lf 11437512784544503578662) (lf 1116987273641623596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 765696606900404250) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 882786895388737556) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 918836583665713163) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1117015860944044084) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1103490773108179006) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 7010528444612839030810) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 1044926379994693664) (lf 155659)) (node (lf 10625756967207516209168) (lf 105562176651328) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042086981) (lf 119852807913526) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 1103512764549021776) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1663115) (lf 3457381) (lf 7453376409769309945894) (lf 1663115)) (node (lf 1400875) (lf 1035951066443415563) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 1117004865827668044) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960495) (lf 8560036922513145774088) (lf 7449960495) (lf 7449960495))) (node (node (lf 14026940553) (lf 864776894657298443) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 9150611967044938924060) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 134702523547656) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445854496202495295672) (lf 891789696731185164) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85232590957989897477251082) (lf 125353386082356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 846779546229620890) (lf 112155286749236) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853149) (lf 1103490771363348516) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 6272586621870053474326) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3162443) (lf 7969741127546529169444) (lf 1335435)) (node (lf 1351717) (lf 1008918476045942860) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 1117015860944044086) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 5682263782215928414216) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112710479093893) (lf 3342703) (lf 936849888971980842) (lf 112710479093893)) (node (lf 837765199679471754) (lf 126450951569419) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301387) (lf 1008926169741606996) (lf 121510062301387) (lf 121510062301387)) (node (lf 958563) (lf 7231979435594699227144) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 1116978477548142603) (lf 12013756563) (lf 12013756563)) (node (lf 864788446912544912) (lf 94563637575724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623812) (lf 1103475376589717516) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17248936127) (lf 7453250294686092181516) (lf 17248936127) (lf 17248936127))) (node (node (lf 18143888236557) (lf 105557411676171) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 1026926274868150324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 1103509463195516966) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 7453277321781414592534) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 7305793448880598712356) (lf 4630814725)) (node (lf 125355869642914) (lf 123151745449995) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638077639) (lf 8412724206189379584058) (lf 15638077639) (lf 15638077639)) (node (lf 9076843046387410583718) (lf 6051225685288554807304) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647215) (lf 3424633) (lf 936859785516154954) (lf 647215)) (node (lf 130303739125901) (lf 85765531271196) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 123152416637014) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 828743704692031500) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 981879286095626284) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 918828887621337132) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 134700240994326) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248821441) (lf 6272586620770541846548) (lf 17248821441) (lf 17248821441))) (node (node (lf 990895282651873420) (lf 123154631229494) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691421881) (lf 123151745466420) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212113) (lf 1103496269726875696) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 1071941381091754010) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3490139) (lf 7969786164642314584102) (lf 1122439)) (node (lf 126455515504774) (lf 126450683002891) (lf 126455515504774) (lf 126455515504774)) (node (lf 972891882010476680) (lf 1026926274868330560) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16712016103) (lf 7231862342004387381256) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581133446) (lf 9060122635) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 8412580074508629049372) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 9150612004428334268512) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 6493947545257412608012) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563844233) (lf 105562176487476) (lf 14563844233) (lf 14563844233)) (node (lf 16644571321) (lf 1116987273641639980) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224275482) (lf 999883787524096026) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326217) (lf 972858889278324756) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 102263641784378) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 126450951569460) (lf 5570617411) (lf 5570617411)) (node (lf 7181459523) (lf 1103490773510832196) (lf 7181459523) (lf 7181459523)) (node (lf 3522869) (lf 8191120065332397817882) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 1044931877552914464) (lf 548883)) (node (lf 6644080675) (lf 1008911878707740736) (lf 6644080675) (lf 6644080675)) (node (lf 11953940561512599404548) (lf 136347495596086) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 1103509466953613406) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888517) (lf 3408231) (lf 8560199068592405823526) (lf 24740957888517)) (node (lf 58827831861283) (lf 1117015860944044039) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982156300426) (lf 9150593979034708475980) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911023) (lf 7305676339897124077576) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 85771235786780) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 864785690750517292) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 1103490769484300296) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 828752500785184780) (lf 2105565) (lf 2105565))) (node (node (lf 102814874558611) (lf 126453166161972) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 123151745204276) (lf 12685107357) (lf 12685107357)) (node (lf 1008927827197264028) (lf 1103503965503078436) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3277079) (lf 6125057705276382412822) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3342667) (lf 8560054952304818077732) (lf 1597603)) (node (lf 55528894275619) (lf 112159515033676) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504384708614) (lf 126450951569462) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407277777095) (lf 6493920521460625080328) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3457393) (lf 909828291610361904) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 1117019159478976523) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1035951066443415636) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 7969849198544423469064) (lf 974931) (lf 974931))) (node (node (lf 29139004465171) (lf 94567328546860) (lf 29139004465171) (lf 29139004465171)) (node (lf 105564995960976) (lf 94565113970732) (lf 105564995960976) (lf 105564995960976)) (node (lf 65427317923927) (lf 1103500665357533196) (lf 65427317923927) (lf 65427317923927)) (node (lf 16577716415) (lf 882806691430170636) (lf 16577716415) (lf 16577716415))) (node (node (lf 1279039888305635340) (lf 112159514787894) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405471) (lf 112155823800372) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070879) (lf 1103489672254357546) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 8781623039076013375510) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 8560181053094384680996) (lf 10000375941)) (node (lf 125355869642884) (lf 126452897726548) (lf 125355869642884) (lf 125355869642884)) (node (lf 15637995657) (lf 9150611983537613340730) (lf 15637995657) (lf 15637995657)) (node (lf 7047274597) (lf 738665108095631368) (lf 7047274597) (lf 7047274597))) (node (node (lf 1302673) (lf 3539321) (lf 8781560015069509140550) (lf 1302673)) (node (lf 103915728511117) (lf 1035913683047710748) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 126450951569494) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 7453151215494289850380) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256632915856606773254) (lf 1026915279751708683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461703204) (lf 918828889097732140) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248486510676) (lf 134702523662358) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3260675) (lf 7305604288900155785236) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 7113981959) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118384) (lf 136347495612468) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9445746397716005191888) (lf 134703329247300) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326251) (lf 6272640667264605274138) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3244383) (lf 855785095410728998) (lf 1122313)) (node (lf 7046750245) (lf 136348770959446) (lf 7046750245) (lf 7046750245)) (node (lf 1044953874766004360) (lf 8412697187890150195264) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 58830516477995) (lf 7969732104954111623176) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 136348770959367) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 85767679016988) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1117018059967381604) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 7305604284502109274124) (lf 16712130791) (lf 16712130791))) (node (node (lf 118757323341960) (lf 112155286732811) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414164371814629418) (lf 981879283881033772) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350171) (lf 134701985955872) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260685) (lf 6494001592850987663380) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749213) (lf 1008908580441292858) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161584323) (lf 1116994970222805046) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1103512763743715396) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 909828290133966874) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1044953867785797664) (lf 1204357)) (node (lf 11476967587) (lf 1035933474257109003) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 126450683002934) (lf 15369543875) (lf 15369543875)) (node (lf 61029808365639) (lf 5682227753418909384712) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 8191327237512327004198) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 1035953267681312868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1035940071595622476) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449747505) (lf 7453277314084833198088) (lf 7449747505) (lf 7449747505))) (node (node (lf 5570224147) (lf 981870490002604060) (lf 5570224147) (lf 5570224147)) (node (lf 401453) (lf 981879282806980652) (lf 401453) (lf 401453)) (node (lf 5839151123) (lf 1103503963624030216) (lf 5839151123) (lf 5839151123)) (node (lf 2007229) (lf 6272640659568023879692) (lf 2007229) (lf 2007229))) (node (node (lf 120409073901723) (lf 9329000500) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 1008908577555300404) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 1103478676869480486) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195163) (lf 6494001593950499291158) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 7453277329477995986980) (lf 1409359877)) (node (lf 6778429477) (lf 1117004867103031372) (lf 6778429477) (lf 6778429477)) (node (lf 15503777987) (lf 9150449853951027707962) (lf 15503777987) (lf 15503777987)) (node (lf 128108608413863) (lf 6051207670890045292552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253969) (lf 3391859) (lf 1071957878195994672) (lf 253969)) (node (lf 11068262641749675245580) (lf 136348770959466) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 125351439925332) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 8560289124092278980616) (lf 679987) (lf 679987))) (node (node (lf 46731190509573) (lf 864785690750451723) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959857203) (lf 7527136367765052981292) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 1103473178103300116) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753998954686) (lf 7969903243938975268876) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 121506572230805) (lf 9060401206) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325103) (lf 5772050484) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018337) (lf 1103509463463952426) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 765696601867157530) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 8781695104366632828964) (lf 13221666949)) (node (lf 6912663591) (lf 136347495596039) (lf 6912663591) (lf 6912663591)) (node (lf 15638143173) (lf 9150503900445091135552) (lf 15638143173) (lf 15638143173)) (node (lf 860263) (lf 855758700152094728) (lf 860263) (lf 860263))) (node (node (lf 1433739) (lf 3391869) (lf 8560262138778398425162) (lf 1433739)) (node (lf 6936768500368374268044) (lf 85767544553500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 8486529214475047567450) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 8559955859918876213260) (lf 958549) (lf 958549))) (node (node (lf 86871553228934) (lf 1116987274648551468) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307680279) (lf 1008900880974118956) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843417) (lf 1103500666028621846) (lf 1843417) (lf 1843417)) (node (lf 3449251) (lf 747678904554356756) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 136348502523958) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231119024) (lf 1117012562409111604) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564909264) (lf 134705074077790) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457325) (lf 7453232287984164061210) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3408225) (lf 936849888703545382) (lf 1138699)) (node (lf 3288637449) (lf 119853881704459) (lf 3288637449) (lf 3288637449)) (node (lf 58829979623499) (lf 9150593972437638709312) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 6494001586253917896712) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957257) (lf 774704907143184412) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 981870486714236956) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 1103464381204840456) (lf 6510223437) (lf 6510223437)) (node (lf 1693419988264583272) (lf 8559982881516640485388) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 9060401204) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 9150593961442522431532) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410684874907) (lf 134704133701664) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 8560036929110215540756) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777233) (lf 1035930175722176523) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 105560230330422) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1103509465343000646) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 765703198936973344) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 936839987327189024) (lf 286725)) (node (lf 10625756967207516225564) (lf 1116994971498381370) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 46734412128323) (lf 112157300195382) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 1103500669920936016) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155211) (lf 3375461) (lf 8560145025396877279270) (lf 1155211)) (node (lf 1333122666856742920) (lf 1026943869403299936) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 99740291179273090748661770) (lf 1116998268758081600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 85771235541020) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 9150566931048665137180) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 1103473177297993736) (lf 15101206735) (lf 15101206735)) (node (lf 9445854497302812360888) (lf 101164465258508) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738707987) (lf 119856096297012) (lf 50031738707987) (lf 50031738707987)) (node (lf 855787295844221098) (lf 9150620983040286703660) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999919527894007962) (lf 1103478676735262756) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195157) (lf 693636808134836246) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3260743) (lf 7305658340891777351716) (lf 1335431)) (node (lf 15235080355) (lf 1116998270033264704) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 1117012562409111606) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 6493884492663606050824) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112710479126669) (lf 3244399) (lf 7453277332776530870314) (lf 112710479126669)) (node (lf 783720904639398026) (lf 1117018060974129252) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495237412451287052) (lf 126450683002964) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317522141232) (lf 891813890416492552) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10403111059) (lf 85771235967004) (lf 10403111059) (lf 10403111059)) (node (lf 4362477585) (lf 1116987273641361452) (lf 4362477585) (lf 4362477585)) (node (lf 119860928987282) (lf 134699569905676) (lf 119860928987282) (lf 119860928987282)) (node (lf 17249001695) (lf 8560036924712169029644) (lf 17249001695) (lf 17249001695))) (node (node (lf 8043618172539877081226) (lf 102263641554998) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356211743) (lf 105558888153140) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393488019486) (lf 1103492970520854566) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375389) (lf 8560036930209727168534) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 909828290805055524) (lf 4630618117)) (node (lf 125905692565667) (lf 119852807913483) (lf 125905692565667) (lf 125905692565667)) (node (lf 15637995717) (lf 1008908577555529786) (lf 15637995717) (lf 15637995717)) (node (lf 9076870068535266394310) (lf 7674521149379438624776) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647179) (lf 3252619) (lf 909831590682116158) (lf 647179)) (node (lf 97318390292621) (lf 8412490002516081475612) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1117012562409111638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 6124985642184786214924) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645083369476) (lf 94567328809004) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691405331) (lf 8486367059599694495788) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038389123694614) (lf 1103496267847827476) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105537) (lf 675621310113693716) (lf 2105537) (lf 2105537))) (node (node (lf 846763051944411276) (lf 119856096297014) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028272) (lf 7114227764) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457250336) (lf 1103489672657010736) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457321) (lf 909811792090497050) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3391835) (lf 7305703377987562766374) (lf 188423)) (node (lf 95668720124038) (lf 123154362794070) (lf 95668720124038) (lf 95668720124038)) (node (lf 15638077577) (lf 105560230494272) (lf 15638077577) (lf 15638077577)) (node (lf 991337) (lf 6493992579054663139336) (lf 991337) (lf 991337))) (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 1116978477548355612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 1117012562409242714) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 6051225687487578062860) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563860617) (lf 9328574516) (lf 14563860617) (lf 14563860617)) (node (lf 11437512784544503578646) (lf 1008900880974135340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 134702523695130) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 891794094777696276) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 918836587893719098) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 1035953265466703924) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 1103496270666399806) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 7305676349792728727578) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3473729) (lf 1071947978161569824) (lf 286731)) (node (lf 1335331) (lf 105558753935371) (lf 1335331) (lf 1335331)) (node (lf 46734412128261) (lf 123151745450038) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003056068993060733092) (lf 1103503968992739416) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3506533) (lf 7969885243834116915238) (lf 1155085)) (node (lf 32438747504683) (lf 123154362876000) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439491) (lf 1008918473160179788) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449927727) (lf 8781397851398063046664) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027202705) (lf 918820095219302428) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 9150620974244193681436) (lf 16040452263) (lf 16040452263)) (node (lf 15101206673) (lf 1103486371437723656) (lf 15101206673) (lf 15101206673)) (node (lf 3113076) (lf 909804095509102604) (lf 3113076) (lf 3113076))) (node (node (lf 85232590957989897410068490) (lf 125351036878859) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 5637586996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 1103492970386636836) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 8781343815899115896854) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3195211) (lf 8191102056431446442020) (lf 1597579)) (node (lf 3557072931) (lf 1026932871938015243) (lf 3557072931) (lf 3557072931)) (node (lf 56630687948871) (lf 1035953265466703926) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643271) (lf 666607513789169672) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552966797) (lf 3375473) (lf 1044936280029069354) (lf 112711552966797)) (node (lf 1417261) (lf 126453166194790) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 1026940568519524436) (lf 130306155323595) (lf 130306155323595)) (node (lf 958547) (lf 7305766411889671651336) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 1116978478823964700) (lf 14161240211) (lf 14161240211)) (node (lf 105564995961004) (lf 94563771793452) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308436063486623764) (lf 1103478675124649996) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248805055) (lf 8560054939110678544396) (lf 17248805055) (lf 17248805055))) (node (node (lf 15944730714125) (lf 112155286749191) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 1035933474257109044) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321423) (lf 1103512761730449446) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 855785094336987158) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 7969876235535350530084) (lf 9463472261)) (node (lf 1026915284114751620) (lf 123154631229524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027382921) (lf 8486511182484352008250) (lf 14027382921) (lf 14027382921)) (node (lf 9076870068535266164902) (lf 6125012661583527231496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 1044946176573243466) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 864776894657495068) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1117015860944044118) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 47830836371475) (lf 1008900880973791243) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550824083) (lf 8043699245025388494892) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 1103472078725873686) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 828747003763834900) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 125353386082358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389105) (lf 125351037157428) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 1103500667773452336) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244331) (lf 6125057707475405668378) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3539291) (lf 8191147093527231856678) (lf 1237127)) (node (lf 1035923583015338118) (lf 9329000534) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476048404616) (lf 1035933474257289280) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016101) (lf 7305649318299359805448) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187857) (lf 9328574471) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 9150449837458353291292) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 9150621011627589025888) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 828747003226963980) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139157) (lf 105557411659787) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 8265123224305089069100) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 1103509462390210586) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178765) (lf 6125057704176870785044) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 102263910219834) (lf 12819095703) (lf 12819095703)) (node (lf 6644392003) (lf 1117019159478976564) (lf 6644392003) (lf 6644392003)) (node (lf 7181459491) (lf 1103496271069052996) (lf 7181459491) (lf 7181459491)) (node (lf 3359031) (lf 8781415875692177211418) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 108863999754272) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1026926277217255488) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565910645915652) (lf 119852807929910) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029942616135) (lf 1103512766159634536) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42333143932933) (lf 3424615) (lf 8781559997477323096102) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 1117015861950873696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 8486529206778466173004) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407076245678) (lf 828759097586614280) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 85770967367708) (lf 1812111379) (lf 1812111379)) (node (lf 401455) (lf 918828887084269612) (lf 401455) (lf 401455)) (node (lf 6107603027) (lf 1103492968507588616) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 7453223273088327909388) (lf 2105533) (lf 2105533))) (node (node (lf 120407060603027) (lf 7113965575) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 125351036895284) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1103509463061299236) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 6493992586751244533782) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 828759099465662500) (lf 7158066364012550996100)) (node (lf 3557138469) (lf 1117004865827602439) (lf 3557138469) (lf 3557138469)) (node (lf 12027736550504854511622) (lf 1117019159478976566) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407277777063) (lf 7010429355525432049672) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 936849889374634032) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1117019160754192486) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 123152416637012) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 8560181037701221892104) (lf 974899) (lf 974899))) (node (node (lf 46731190509587) (lf 94567060127788) (lf 46731190509587) (lf 46731190509587)) (node (lf 105564995944592) (lf 1116987273641377836) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775720983) (lf 1103509461450686476) (lf 52232775720983) (lf 52232775720983)) (node (lf 16040845503) (lf 1071957875780075532) (lf 16040845503) (lf 16040845503))) (node (node (lf 1279038238836817932) (lf 9060384822) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575611) (lf 1008918473160097844) (lf 12953575611) (lf 12953575611)) (node (lf 1008928926708908190) (lf 1103490771766001706) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 8781695096670051434518) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 7969930278730879074340) (lf 11074117765)) (node (lf 1368103) (lf 126450682986507) (lf 1368103) (lf 1368103)) (node (lf 14564335813) (lf 9150620990736868098106) (lf 14564335813) (lf 14564335813)) (node (lf 66527500755045) (lf 747672307484590088) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 3187075) (lf 8781623065464292442182) (lf 1433745)) (node (lf 130304007577741) (lf 85769020932124) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1117019159478976598) (lf 7449747535) (lf 7449747535)) (node (lf 2007157) (lf 7674512144379207122956) (lf 2007157) (lf 2007157))) (node (node (lf 10256777031044682629126) (lf 1035922479140667403) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387172460461703188) (lf 9150503889449974857772) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248956297302) (lf 1103489670912180246) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3318163) (lf 7674539170375017906196) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 9060565046) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 1026940568519524404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1013431976714764496) (lf 134703463465030) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375405) (lf 828753601236353050) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1188959098322862084) (lf 3277151) (lf 882806693175001126) (lf 1188959098322862084)) (node (lf 3288653833) (lf 1008926172627337306) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 8486484164185122619456) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 8191093033839028895752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957261) (lf 136348502523915) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 981870486714220572) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1117019159479009382) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 7453178237092054122508) (lf 2023655) (lf 2023655))) (node (node (lf 118759605059732) (lf 9060384820) (lf 118759605059732) (lf 118759605059732)) (node (lf 1414164371814629402) (lf 9150566939844758159404) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 16443179040) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221))) (node (node (lf 53328528793629) (lf 1026922978682372154) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 105558753935414) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1103496271203270726) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 747687700647411744) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1044957166320730144) (lf 1335429)) (node (lf 12013838499) (lf 105562176831552) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 7114244150) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 630578716770140168) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 8781623047872106397734) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 1035953265466703883) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 9150621000632472748108) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047094321) (lf 7674638242969750470664) (lf 7047094321) (lf 7047094321))) (node (node (lf 10134659219) (lf 1008892087766876188) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 1008900880973856812) (lf 4362477613) (lf 4362477613)) (node (lf 6107586627) (lf 1103509461182251016) (lf 6107586627) (lf 6107586627)) (node (lf 1941725) (lf 828753600296828940) (lf 1941725) (lf 1941725))) (node (node (lf 120409073868947) (lf 136347495333895) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 102261695397940) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001951) (lf 101166210785318) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244315) (lf 828753600967917590) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 7674638258362913259556) (lf 2483101701)) (node (lf 6778298373) (lf 5772050439) (lf 6778298373) (lf 6778298373)) (node (lf 15503843527) (lf 9150503897146556252218) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 6124994647185017716744) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 3424627) (lf 7453340386469849055280) (lf 385041)) (node (lf 1351106279510458380) (lf 774704901304713244) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323533) (lf 1117018059967332436) (lf 130306155323533) (lf 130306155323533)) (node (lf 13651122103079349665842) (lf 5534689831825006821388) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46732801187861) (lf 918828887084204043) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 864785692092792876) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 1103475377126588436) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753462083774) (lf 8781559983183671934988) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 103914386186381) (lf 5771804683) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 119852807913524) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 1103512761998884906) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 101165404782618) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 6494019617145101828134) (lf 13221798021)) (node (lf 56628540137507) (lf 136348502523988) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564237449) (lf 105558888316992) (lf 14564237449) (lf 14564237449)) (node (lf 8121032807) (lf 936823494652723208) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695883) (lf 3416479) (lf 8781695125257353756746) (lf 1695883)) (node (lf 8707709976289488486564) (lf 85767678771228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 1026940568922259546) (lf 6375989319) (lf 6375989319)) (node (lf 958517) (lf 8781316788803793485836) (lf 958517) (lf 958517))) (node (node (lf 10134659209) (lf 1116987273641295883) (lf 10134659209) (lf 10134659209)) (node (lf 30239992635415) (lf 1026915279752036396) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950553) (lf 1103503964563554326) (lf 16711950553) (lf 16711950553)) (node (lf 3482023) (lf 765693303332274196) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 136347495350283) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620096901296) (lf 1026943867054456884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214430691536) (lf 134705745166440) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3506477) (lf 8781397861293667696666) (lf 3506477) (lf 3506477)))) (node (node (node (lf 106507) (lf 3440993) (lf 972878685722574886) (lf 106507)) (node (lf 7046832165) (lf 119856096428122) (lf 7046832165) (lf 7046832165)) (node (lf 58829174300739) (lf 8486529200181396406336) (lf 58829174300739) (lf 58829174300739)) (node (lf 15906676941) (lf 828753600028393480) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 85770967089180) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1008892084881113116) (lf 11879702699) (lf 11879702699)) (node (lf 6510223377) (lf 1103466580228128776) (lf 6510223377) (lf 6510223377)) (node (lf 1693419988264583256) (lf 8781343810401557757964) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 32437673631771) (lf 5771788299) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 8486529189186280128556) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 134704670638112) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 8781397857995132813332) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 1035930178205564986) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 1116998268757737526) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219359170628) (lf 1103512763877933126) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522875) (lf 792724797103849504) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p39958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f720e3c1c90e46071a787cf0f035a06ac76a4f0f9e1e06bc7b4525f8d06130a8fdc1df00d20d848fd47a181021e82802c1ad200911060398440a3df1e4c40047a1831e1e8414e480587260e2a3d0d1ef0f411ef643c880487af1c5439183d687bb1ef4463880087ab0f7438b83d4906b201c41a479b91ae1e6a133c0710062099a92ec11502a9496e1729259820e0cd292bc0330851495604481ed2489494e11e9102a32701c48c9525186020cc2927c0350851493610d8250a213022c88445698ad2442a3bfc5b90415033e3bf80cea49715742ef5249821e139c07652478a324442922c10f09d203b28dfd1bf013d490e18283348f1722a43c55241878a080a91fc083239148f64108764a4770194042875b244148e63ce88228bab15742ea51f1a3e2082a91bc3eb242948d60879230a467208c417c8d9105d48c604582ff01d912560468494a43b019490e522f80ca48ba8dbc0cf236e055a917c077001210c224bc08d092d48b6038830101d948ae8e5820aa4530364913c0eb066109b6038826ca44b00ec04f522381b20cd2910c4d100ca0fac219521f80ca10ca90ec00900ed1e0e3c180cea43701940ab5219823e052a90bc0d501ce0cc290ac6730911484e3b4884086c70d8c1ae910aa423039c07082668ef31de406748bd91be22f435f520f80ca010403b520d87860cd2401c8a910051efe06787bf0415482e157832ca4131e4c3cf51a1802e033c8d087508fa721e43e951a58116469240dc8c71035481e10e82e29057201c4155205879e0cd28dfd1bf019d480e02b82cb043a092a3bdc77b019d468e1b880cf23460622900c03d00ca03e40d580770f0e050a8ffc06501e2026c03b91fd8ed21dca8fdc11b02a90a5e1b88296a3f314642cc856ca3b701c48ed51ed81ce47b28fbc083052d47d618182dea3e70c6c1e547f791be1fda8f8c7930f6947be45487d0a3db035419a51eb820e47928f4c845100e1dda8f3c3010669470e043810705a2470a8f2c2d10661478e1808266a3c31bf48efc70f1196237c46e51dd8fd21f1e45b87c68ec31d8442751db8602464a8ecd1570b89219e46f8866a3af0c8c1e348cd919e23323c0c781019d212646f88488feb1b7c19e83568ec70f1c3b187f4a3ab0cf41aa47878f0e23643b351d38a2e442a8e8c4eb01d946f608291bca38f1b7c19e91c68f97235c3e551cf842e188c13151cd918e1ef28e5c7b50ed3231c3b451c980ce033c8db815aa38f0d548be8376a38b23a43fa477191b21dc2885c6bf0e1e442c45d51338c021afc8998886a387015c05847cd91b21f328e0c1d5035a033c04e91bf8ef2235c3b751bd810e013c058475b9056033c3ad87828efb1df40674825918e20928ddc3eb0a7e10e28dcc08d09ca03b28dad1b5019d1e4e4638792a36f1e4c463877ca36b1dfc89f8154a367113c323478f91ae1e3a8cbc0cf232e1d928d8c30d235f01c413351ad91521e828d5c8210f6146a60ee8154a34f19ac128479d91b21e728d2c21d0559208646b8820a3471e748d0c8d90ef5467e3d882048f7f465c3d841a5811206923cac79511521efa8cec78f11ae1d928cdc7b3233323643c3513391d222ea12ac08b04a91f0604691328eaf1d5c3e0489d91be2272154c1010405095618482a8849b093400f8254834f022409381a6a32f235c3bc519580e20c348c9c21b04cd22d6351875f8ebe22d246dc8db0e1d464604481a6a2fb45f43fa518f844a089c36a518d8732164c8b047618ec2234a8c5c0a7099946260c181b2a30f232c3f2c8df0fc91d76466875d101a0f1a8bfc70f0b8e45fc46e4809844200da3b1c7631011461640487ef91d21fba8c1c32322314606424917f91be21f28bec8e90fc544d61ab87e78e1e44d43f346ff8db21bfa8bdc33b04ba0d9245fc8bf0d7d45e63d4884b919e212a432c86511d21e9a8bbc6f30e7545d643688830ff945ce423917191d221928b7c86511d223228b6c56d22d71afc43488cf117d214e4748852a2d30e241c5834d054d459e3d49165919e1f9a8b1c22b06160a9a8b0c0a70399457e1cc8724a2bb0c24152515b860e0a9a8acc5c322af2334467887ea2ab1d0c3835153843e08741c6515187120e34045821d06120a9a8a7c3b7071144761fc911ca29b023427683f9092d1c363a4870ca2970e4c1c6514981aa03642db51478e8e45161cb8724a2870024002800109a614e421881572283209c89fc8a90f2918e631786390da944f60f8815ca277037c0728036a2731b6c30291378e1e222c89ac8cf11c1088610f82210da944ce2778496a26301cc38286f5088144be27b80eca25b0494293512b8b1e1322894c74b0e19449e37a870aa24b00cc0a5487191ae21c2891c58f0999448637086f30e11447e280882111ae20f288ec08d09da12422e9c5d30b9a1c9288dc08d07e612ac2728490a2331c3c1e388dd11be202a88bc593222b0e6c39251138b261c92888c47d221f15ac886c70f10ca442e47488daa2130c2c154510784460a92882c47d0cf5440e36c86fd0c024406465888991be222287fc2bb21fb1c3c3ee88b711c543ee23e8570a1f3141c28780eca1ef04bc0d150f58db21bac37f50f38db21bfc35b8354a1e30c7c35550ef86860e7c1ba426f84460c1c13750ed8b3243ae28c856aa1d30c7c15d50e784ba0a1237dc6d90df5) (ReplayFast.packedGroup 6 0x295c53d8a3126124c7441c886aa6474c64040808501064c8c1bc837b073a1ac439e88c511b6165c41c91710ade29ec992d31d0b1628c2991c7ff0e1e4c8636e8a56a63f0cf41bd531b843a0a9a451c8a326364c74518867f155a4c5454f531d810a01fc989531b810a020c41c8aad0cfa1ab44625315810a020c98548a3810a01fc45188a110764c5433f8a9f0db6231298cca6d0de62ad42a786d90dca4c5e8ef86fea62b28c4989c4fd09494c4639a8388836b020403f81b4a61f020403f8395124606d60ff81b4a61b47e443488cd0dfd4c2e2f2867ca613145c2b85307810a13743bc5305803a092a8c6c593231a0e64076808703994c0e2c58584917718a444c88baa537080c94d809aa603016405952ff86e20ec297ec05b04a14bee3b88822a5f3019c29f88e32282056a97bc1b101350eb617783c507594bd63718250a5e716440e852f1808210cc79fd23d00ed3ce679f86231e714bbe2c4858f0346007405952ed809e02ca975c30509d61a5a974c0890b5e16ac076802503454b9e0f4812703414b9634184caa1ef15e487b45dd8aba175e2ee87150bad4b8e1818330a5c3026c94d8204a5bf078c1b08154a5bb03dc02384a1013d4b6e0878330a5b3158c2db46418066048c09284410c7f18fc32086d4a5af164c05a43fb87fa0fec36a51a381060bd48d152d586060f3c96542d585aa070c8de526b85ae49aa969c59303954b4628b856aa46f48dc3cf48dd80762372967d13f259b1dac03b52cb821e0cd2964c4d50ef14b1e03781ef01d9486e02d921b11594b161e88724a58700ec25092c180ee4afe8fe809ca57b00ec03b52bb800a01da95cd185078d4ade0f78303079e0f0295ac30506594ace1828330a5630bdc3be52af807e01da956c1f307814aae1e7830306694aa61da80eca54f0c0c0f99244a54b07cc89752a38f6e1d52950c5c10a014a7e1f18430a53b047c0ae526583de01bc932529b8ee21eca94cc4f3088144be188912ea52f1e243b95295a4261402949c33d06e94a46250809ca51f0d543f2880b078d4a362e08204a51718d422044bda27e1d5216cc2db05b21c920e2c109038a12f4059528986860ddc943d1c511b54a168e38142a507206424c8414a50314fc0ad519f8ef2467a93fc52b0289454e8a9824aa4fb055c904818aa4f71e2c3aa527987e2110293bc027049549d61b783c0a4e7185422052718eb21f8a937c61b24db0f8c219526b897e02d2170c4f501d90b76170872105b9497641e8500a493080c91dc7b5246f1da403b48598a8621644605225a2e215aa90fc76500ed486e018814aa42b042425d80b487ef1c3c40983c887eb0fdc1fa86d4a40307843bc51218e8644828ffc8e1239f22042e151c190762382892c021224946fe03f91bea37703cc8e0513d89b248ea14bc083052d44c607e850091d3021490a48e7810a48da472c06b239d238e26d91ba91bf045c90048dd80fe47fa46cc6e12261235e0eb925c919f01cc92448c783ae486a45fc4d3243d22de03f9224915b016c12548ab80de44f203bc06500ed180e36d8602831302040c4409f80fe027a14cc0830531062e040818a831f02040c7443580d610d2219c06b0865026e03f809a890f0214243443180d610c221cc06b087110de0358436831b02040c6426380d2098a0adc06702b5055e033815682b3019c0ac415580ce0552242c0850909027603f809c814301fc05048a989fa128a1acc6df06b10d5e36f835686b71b7c1ad45318dba14c2297c6dd0a5d0d5636f8354853b020c14e4489810a122237ec6d90df91c0636c87008a5b1b74296429b81060a6a302c6db0c0917fe36d85fe8c031b6c3004897919e22fa445c8cf112d215e46788568fe7233c3f947c5919e1f12441c8cf1115217e46f88dc8fb3237c3ec4753918e1d4a416c8c710bd1e2646387888ef3235c3bc474f91ae1d3a40ac8d71059204e40a88128fff20543ff47ed902a1fb23f0c8150fc11f2640a87c88f5f20543d7488191062202436c88310d921664418858909f220c427483b910620ea3d6c8830f59228645b88a0913322dc44c4839916e20e2446c8b711191d664748758913723a444d489391d2224a403c807115921ee403887a90c7201c4314845900e211240fc807103d21e643c88aa90ef22a443b4861915221823dbc8a90f6d1d4646c87509033236440c470f91ce1c3a470c8e50e1d237646e870e918b238c38748c391c21c3a35fc8c50d7d230646186be9177230435f475991761afa00bc759002d1d563aa80168ea71d4c00b47518ea2005a3a7c74f002d49a61b881df05ea0eb28d4c11b00ce46a27b4c1d51ed1478e03891e2a3ab1b7c8ea51638116458a8adc08b22b54576045915ca2ab1b848aa470d8dc21c32893c6e1224d44a637091288923023424840b9810e02e205ac08701691836371860c89270234249426b80e209aa134c07104d10ab604582ac854b022c15242a781160a9a883c08b220d0aae04582aa8e0b1b84382415d80de0572059c087016502c604380b0816f021c05b460b8dc6182a309c6e30c25183e371860e8c231b8c30847078dc21c1a385c6e10e151c263708708a1ef022487b41a38112068a0d0c089034109be038826ea4cf1d14392526586224742931c7b50405498633f87249ed3020408b81ab03111f763f481c9916e)) (q (ReplayFast.packedGroup 6 0xa449e289daa7d34f1448353e7919a29fa9f2c5e50c014f1637593b09ebf023404485ab0b053c1604593c51e0a06b40d78f5e9e0b4f14043808b1d9206ac78253b18db2477c53fc6670df9295e53f892693171b642a888e11186213c52b49878732021c04493b7038e0734099858d12f61fd43f686d90e1d25ee36c898b12f64ec44c353e388fa19da9f0c6630c014f7e23e856aa7bb145c2974f478a5e145c4e34f459e8a3afc0d68f469f134f5450389e11f124f744978183150a4f7c2c48a9b14c626941a1813f06ae1fac427934314e94f7e50393d51f124f744978183150a27841a1808d0112160c53a8a63134a04fc1ab87eb109e4d0c2d58a9aa7bb27841a180870112298c36e81c7026644d44d253db88fa19f29ebc52f06ae4f4e3f68850a38f0e64043808b01120b9438f81cc9f133e249e989a5046e471a7c4d3d313c20374016808927ae46bc7c4823713494f5e157801b005a092a9e9c9e1068603740168961072e4f5c8d789a50dbe4f4c11693d98fce0d529e9c087011602241728681155608f47c4cfcf06c23e227c3d3d306c23d147c381b11dc14f5e1cb8087011626948e3822d047a0b943408aaaa7ab036c015815c8c5b18b436a4ff383063fca9e9c08701123eec7a581b11dd14f46462875f0d414f3e045808906f6359494353cda5ea0b929e5c29106f619e49e4c8a10ff522d645a88c4a78f231444685fea78b021c04580891dd63ef40d88f4ca7870b8c9e0c0dd27813d8e2f28f62a783034419a53bf803600b412853418cd64d029d6c9fd0cf13f06462875f0d4d29fe0c18a7e9ec719843004f09810e0224778cef1275a3d8c0d78f089de33bc47e04f518fda3d429dec08701123efc77781b11e9d4eee19e9134a3fb00ac00d814a916f00ec03b91fd116d296e52d855115254ee64dd855113994ede04380890b22073277cc1b103563be29dac0dd01a20cc29d9c75f11894ec62a8851714f729ec46153afa65614b2991c6d926453d4646a86fc9de33d440d88ef0a75b06ac0d68ece9e2706bc78953ab8d661ae42a153a98522236c8e28374845708a411586d4a74f1c5c388834d0daa08ac1c653a581060bac3c053a3843609a2244d331073602ca21cc4d907d610e49198488a743043c288539f89ba0fac3118438a73b188c21b539b823646da9ccc28321054e5e17c81e70ef94e5602a9390a72716ec2d35391820e0b1c05a538f83d60e0c0d0538d85fe0cc29c5c5170ad94e26330860522021bf2301c5e50c054e1e9b580ed01120e329c2c49d09363b429c1d1df21e94e0618f9118a6ff1a8c9bec75f11a13cfe79f8430a6f700ec24e809ca6f3159c24253778c8a09a29bac673090d4dce8d6877501394dc60ee811b03114dbe28b9110a6db2204470527f809649fa9b5c08b061203b29b4c52b0aa51e1e295878700ed4d9e08a811b1d811e1e3c38144897f12fc2885365825a46428dbc067236d48260ee81892412055a9b1c05f26c31824128535f86560e5c34180a905c54d76175821305620a629adc4e10c2e10ca9acc1e926af049c0ae535583d60e0c18483c0a6a70b5c19bc10701690cbe19b80d7065d20368b2880ca6a3164c05781d0a69f15742ec534d8cce198c5f55347a68e0f7a9a5c65d0d454d26876849b0b854d1e95385dea68b178c30053438a2a152c29751338bc644ca9a0c4210c154cfe36e88c4a67b0424288533b86d61c2299cc7af036d4cde441889ea66b1b7c4625333918a1d7c3555331821202d2997c33b0fda0d52995c84f11c14ca642488890bfe1ae4296532780fe020c35853218b1602bc98cc199039d4c3e46d889b0cf535ae46288a10cf9359e3fc91650fe92ad62c68a8c955b21f42e14a8d8332160253dc84b0a5d29b646586fe94af233429786b50dfd28c619186aa92af17d42f980368bab2ab42ea8743156a1b643a28a8d010a020c46d885f1136232c33e86b30dfe29b42a58a568bab4ca42ea492387261c92358c31f057d17563588a8d1246255c53d85ab146215fc365873d0e720c4434b84eb0ba928c652b86b1151a16ac5184a9f827e06da518c08501062ab4518868709e219ec34b889f0622233439e86e50de629b455a854d0dfd28c636e87390dca1bcc5368ab5143b153498b49fd914223124abc081010a4c62491c081010a162498c8a7a91470e741e447aba38a1e9a358c8a3010228c43588a7b153e287499089fd0f561c9436b86e114ae2ad42a88957036a248c0cc8d671ad6264e0b781ca92af1ebc38747ab80fe020c98783930f56255c4c981c9046e0b02990d3210102020c9934a9f8102020c54f89fd13264c9636f9324a64f264c992c8db067a47141bd4a9f914628c41c887250dae1b843718a57156a2a7c53685510dd21984991d1df0df51ac651888a30d62248c040808526461c9436b88db14ae45c498453238102021499193290ae14c8e04080830d5e1af446d870f238a1ebc1bd81b513fa0e4450e46b19462228c04080850d624c669848a568d630204041886f22e21ffc46d86b10dae0dec392839513f928c65189327124528c65188a1d010202140da87ab0f4e1ebc41c9171264a29ec2b886af0e1d28c698c8081010a4c8c4fe83b70e7a165c9958a7b0b1615d42b98a311ad24cb68e0931ca6570204042856f265321b499088e0a64f0204042858d0b26) (q (ReplayFast.packedGroup 6 0x17c44e649fb8132279e46288390951274e8e088a8936b1a242f3867693530e6c34180af05c5265620e8425006d259e00e92569277016405c474b845a0d2e36f93ee8693242c1a4834b0de60d263a580dd069202441cb890b01be021c045893b0ce21a0434b82e305ca0c4c116896692d3418483d86732109259e06e802d235e259c55b89e1157a0974344908492cf274c37e88cb11a21f943e391d512ce439c4ca493b8e96242c06f80dd011a022c49d90af219e1a5c557867321a124ee3a580dd1216037c34b80dd005a46bc49d896921a125ee44188b292d31a244ed493b84ba420a481c65d156d1d2e333874b0ca6242c32e8ab70ac244a23a5c6f70cce242c32986a5069202441cb8087011627841a1866315561a0417289a5045a1c1e36f93d88d4b1d2c383434981220e5c485808d010e022c4b4834905ba0b9418986830d02279c50089fb0cc6179411e8601208e3c548198889093a19cc45886a4869326a41a493c5140d0d26485834913f61d2c33786f30e0d0d2600d802d0bf20942048c09106921c2650393c513510d2604889a912161d2c48186f30e0e19b44ff893b01be0374068808d01160cc418e825d20d2417c50086970ce641ca048c90b0e121d3404880958de60252048c709276e0d24048890b12c224bc4bd858f136a3d7c54249b592c24edc497834303064fa455e497b947a02644bd8291157925ee043808b1e551c26048870912c20d241a18a630dba25ec4da88c511422af414893a9073a1d1c4e38ab70dee1cec34386790bc21794555867f26812736335860a938f1bbc2f3910a93830e7439d49bb934a04fc49749b5811a0224289851726062a124bdc0df01a2144448580910e12258454d8a3d011613f455e829121592526377894784ba22ea49cc40d2271249e2f186db2215247e04680890b1a160a48ac2f30ef1241e1f591a09207037447ec02d235d23be27e91fe8e13242c379834b8e9615843844349921602340448349139a0d2c4e389bb0dba238442789c111de4d0c2cb85830b1a241c09f896691df1b74470884f010e02242a5851507ae14bc09981c7120e06ac9de43d7a6da17121a5c34b120e0e644e68087011226ec36e89c107ae073c099932b26850f5e4e689c10b3226ec28b86dd0b2626d488889da8697060c4e6856301be036c04485b7138247e42cc886d1ada23821a4c09113c2242c1a493b7120e060c481893886931d2c485808d0112271c2c485850d9602562af870881234f5447e891512f60f5c48389cd012225444e3409193761b640c1851711b645c444d93090ada136c0c188ef010e01f4045808913b60a442418eeb1f1a4f3c048809503ca1aec1a583490cf21d44346877a9207022c0448fe30522276a1ebc8fd122a242c4bd890307ae0a441a1808701164f3c79581ad20210f5e48a8a9311fa2454485897b07ae240c0438089123e28d404c8eef1ebe295a48fc6eb0db2217c46586ff0e9a152448ec5090bbd243e2cb86870e7d0f5e48588fd122a25ec046808b123e16242c7892705220f5c48e8947121d0f5e1a186d905224ea438793cf073a1f841eb8a2a924f23f448a890b12f6247c2c78589124e021c0448a3514ae252248fc91f145a162c53b818315260d0c9f44a2d9216247c5168099010e022c0448f2b14b63bba4bdd3b712f627324a3c47d215523064608935909e14b248ac935128e24542dc897a929b164c2644915928e1bac36c894d122925ee1a186d9010e02241cc81cd038e1634099913512f5251e2dc86d9010e02244838399277226ec470884f039a071c2c681331e8d24d649a89bb11fa242c9ea894687af0f5c04c8313057d251e37586d9011a021c03e808b0112238442f888111961bfc2a7894714dd252604c8eee928f0d0c14893a91fc63ea479590ab07560ea404881ad2736134426d85c6926b1b642a893830aa21b6442f88cb0dfe1ba44e048fd921624e44a3894911fa021c015801b011224d40a5813f130f3d847a781ad1d9925462c48f5e929b154498b49498dd60e649db894d12a1242e1b58f89130e242c78489391e1e0d0c375894711fa3e1c2a689489f0f24d409f8f6386ae23563f688d50dfd3c3e49c86eb07324edc4a88947129b154437f88cb1092021c04481cd038e163409993dd12993c26784831307a60f3c33386d92762217c37288b10d461a1c39d4f09872e3c16043808b05c60b7434093be9dc718044f7c88d0fd1242e1b58f8913521bac48588cb14fd242e4c3893b238e4f541b58f89135227bc48583970dd60374043808b005a022444491af0cce29fc46887c70ebe3c141168f0f05c60c4c1e782851e123e1c1b08f45035606bc7714f0f8d0228047b189fa9e0b27bc485808d010e022c16e8313079e3c147c38a011e1e199c33986a2a38f0dac7c489a9130e24ec4f791fc93eb0cec1ab49efa76e471c4fa822d27d604cc4b4833b06b21fb446a89eea7d7021c04481c6930f0dac7c4898727d626a29dbc399276d27be87a854f13dd4fae3758969046e0cec9f58354a7e33d6c0d68ec4a6734ce43874f87810e02247c38f0894b70a4452d49d38dd61b9c4e94a5b8db2276c52b86eb0b12296c98b53ef8fce4752515c90f030628aa9f6c8cb0fca4752481c9030dd608dc8ea93eb8fda235453f53e985224f3a4c3c36b1f12261c8fe93e91e0a) (ReplayFast.packedGroup 6 0x29fc374897e8fb3021403f8083262a19f44c786b30d0229fc3ec8932a933021403f80832932268c15f87db0fae233444d8a7f0d6619f23ecc8cb0fb20afaa4dc3b70e755266389808500fe020c1b5896f057e52643eb81c91136203c4da83c70baa0e7437a873aa933021403f80830d0e526449982bf0fae226c33d899aa9331a044c7899b262a198c44e88b10d45525e32c823926895256180826c828f14ac0a3549380620074128549187120e3c1c99162a91f086c135548d8da21932a45c6ab26fa1c02a44c3e30869521e94e817aa90b13c418586969fc7085c7f154838e8a1cf27e5c05b02953c4e20686029df73bec7898fca993b4d1430085e5193952060858334a5db0e341629150a25f33042068c9e8c0b18144bdc97b0d4542be09790ae958f01b4082912e958b04149764ac395862b1c2068ac4a8ff0b14304824f843a093aa3ec551264550ce1f2849b0909456e111915aa04f409c13b9432a8f718dc1365479809a17f420a4abfa8f22afc11e8ac6a8f308dc11c8ad2a8ef51dc630854d18f951de2a5854f18d151d61cc94738e8e0f62784c6e70bc63c2437e4a6794ce292c2a78a4094cf15442a68a66a8e30cec88552d781a6006496b80b0a8df164c0e8546d81663872a35c5170a5951a6424887d0b91519e191820aa6db4db42e454658b9e4b62a31c57b034551861258610a74b47dc3e993a4a8bf010ca2ec1b1253703cc94d4efb836206ac77d54398a7e50e4a2dc1e524ef14fc0ab42cf859e49da48cc593123149de00c9276a8af06c4a2b54598106085c3a8545781e60272a2ac14528a71e243cf5451893e02727e2c04301e63f12a27c2ed05e63a42a26c2b7013d512e4688700a893204c1e35447904e21dc2d3544584ee3b2aa21c27704fa3dbaa20c2731ee14b169e683d387a64b12a1fc29121dd50f61ca81a2a8771fb41ad54398f3221ec2d354378dd21bfaa1ac0250032052aa19c273207550c61388e9aa85f1bcc382542d83ae082aa15c0e301a60cc246ac8d50fe950a635b8356a84f1bec3ac88c8a84b1bdc3285423904e209489f877d001a055a752c5f10c193a367528e8ca84324ac0ff8a22a37702048dd464f905e1eea325c64f0d92192a94bc1d71f753f160d892969e1b50847e281af1e1950860d881ab1de9507e34180af099950761f58484a73707749cd541b829605ca725c8cb1c5f1f941aa4e2d847a475270fce1d1c5e38640d68e2c9c3b387470f81af1c9538760d881ab1c3950661218604a52f027494b8144a2ab1bcc8aa54178b6e4f5e1ca93d6a82b010403b841510321d9a50ac56114294bee97d809ca8271a048a3541184a24ff63408724a7e708f44e74a15942a4484379836b0e864fcc38253fb8a2a14b29f9c0e301a601c40368019004e19bc12893f31d1239d413893faa7e7038c06980710032009c12893f3205a09f49fe53f381c6034c1398277066a410250aca15153b0dac8904a15a7e613e4039806d0032009c50a84730cde2a72947c33b251d503e405940d86460f2a7cac5391f294bc61f192f0a81725b411e8a16a7ff01cc038806d1d06409e813827d20cd4fce2b086f327d61d0c38293ff27e6285650a86f30e861c143378019004e094407180d300e20cd4506897714a20c8c835c23d204140ae038806d1d0e40ac13e906a942b1bcc3a1870527e619bc07180d3066a502c1918a150a962842a05c019004e0944039807100de419c7ce90210a7225f411e8a68a81349c41aa53f38cde00640138a9d84a2038c069807300de0cd454e827304ee40ec7cb853927e52a7606980e3066a01b400c802704a22a74733866d280209741918a1aa8030c8c4d54a9d8cda500411e89cf04ba2a72a00c96304ba26429ffc6f30ac21d0c38293eb01c6034c0368019004e19bc19a825128024ffca03c27104e63a82a02d345280727bc1aa51cfa39e22e2a00c019004e094406980e3066a01c403693f99d124fe481653ff80da39d482b827701c6006401392cb0cde094482053fd866a41b29fdc3351d414fe613e906c94ab295412e89b6a7d70dac9f553f79392097454553f58cde09429f9c66d14d54fae2b0912094d729ac12e89bca7d3098c3ca815a9d4b09c4752535187364d429ebc58d0332072a9e7ce5704f239629e6c0e301a60cd29dec27b05063ffa78ac39107b5254e78a8931046e08f44a953b98b1a1c929a0d3d30fe9495e815827b1ce548be13b8273206d3ae61398eb8a3fb01cc03891c78be219328e0c019004e09428c3c71d279945b63b58827245d0eb60ec83aca28b0e4c1c451398c7a4e8a80ad01504ee4032889c4b5219f0fcc24850af8af24642856d18f235d41ce1ca9112a0bf159c0c7504783ba046c0ad503388021b52808c57b22393f8e17982629f5304ac0ae4f8d80b618427c4c39b039a4bcc09091909f0f13c420084929ec3231445086769ebf22844354f4f83064f2a7a3c89b0fc53cae037806d02e93c5611c823713193c3e0388269005a03b2784c8cb111217fa6b6c343030645b2557c3910e492a4e37b873894ef1b9c37d4a6f8e9a451252dc5e50bfd1ad635a86b727ad295e2c885da946b198451a888d0c021acc35d86fd230e0d6251ac7e911a20d6435b86fc945b1c8438983da94571b6c4f3913910be0adc500c8b10d5527fe390871f039a072c02a80b4939b)))) (q (q (ReplayFast.packedGroup 6 0x52724f2c3b713c955960ce83bf0b021b2c39e54fb8a2a53eaab1c8931191558619d86ef0eb1557eaa78c12aa235444659555d93de0d6aaadc3950b1606642c086cf0da6454430884b50399556640991f2a99b53349a15557a9f627d29d7c6dd275d392e72590f4aaab1bcc39c555380ae02e2aa8c2432a9f0cec1aa54ab881a1b7447088c3295620ec44184a7056a3c4a98ec58d072a4c72819c3ff206550eea1d870eaa9b15342a88cc8aa974cbc387554989e203b2675c5bf19d5551e09f94acaa8b015c05955438a9e2bd2aa0c1ff07ed32262a78c88aa7f0c4c16f553da8ee31aaa56c6b5295954ee2a68bccaa73152c6485537821202ca7a3cf470cf954d61168354aa671b348a7553189ca124aa65c13f299554be36f9316aa1f543c676552d87f213b424949e593ca1cf2a95c54d15fd54a61b68172aa4f179489b86009c970cec7254f618bca3d828bcd1792685549624b84e50999455e2e291570df545be8b78570aa471b6436d8beaaa431d0ca58551f8db21b7c4d0551d8dd24ef2a8dc2ff0559540e07380e92a052ab64338aacaa3305f498f55178aa21c029f3d3e7113d545628a88968a17142c076550d80525432a89c6e10e921c92a88c54f1949543e2a58cd2aa1b039424b550b8e8a2a4aa84c7470e7145f68be9292a7771b7c9dd5507909e223aa82c4f10616540aa4cd4990d5a1abc33e8f5f0ae1526646d8d6b22e25262a81c2ad006a125aa80c54d199953fe21089cca9fb07a409381a2a95b1bfc46587e5109252b2a7dd3d30a5d53e611684050c2145ce8769173268552d61db94b4a9ef1984a54542990be230c465916528521bf2a7ac6b91ad553ce2f18655278d53c69958530a9df179441b54ed8fc60d52a75c5e71ad5203609f880ca9d34ca4465480d83fe27d440683caa4a7199492954e7a2ca21a2a72c02104a1538e3608724a9c3521c0bc54b58e8e52d2a6fc33b138d53768ab8700a9b7225c44f867ca9b3087430854d7827e4d0aa6ac66d0c9151a62a5813f03fe51a49a154d381c600daa68c4210c21533e21184cca99b2144a65c7ed13e9532621382490c21531e8b28356a98b1b6436e8bc8a98745944fa54c18a963362a5fc323266552f62a894bb8a9629c2a5cc8cb0df552de36d94aaa96b1cfc39e86f7290952ce22686510ce152c6379873ca95f04840a554059b0638542df8e0a9b0350142dd85c11b0152b629786bd06ad52ae2f28d6aa6731b7409f9338a953477c38054a78aa2152c5ea54059afe16fc70753bd8a9e4c5a970c65528093e262c88f88a34703cc9704f0983be468a0a3c04b028d195e32b8f08a30f1c648c3516d81fa45b280ad3bd20294e5e0349396a94b03e4102539389aa4e4a97cc1e525f14bfe17a92fea5d307b4974464189ea190289ec0fd227952463689490958f021c563544d808a5132a2cc06928b1417e0f0905e897f042425f539d89c24e72948c0f72521482608d9208a5df164497752f780864bda990c39526414b0e07b92c2852f0bd414b48e989ba23a2473c4d911cd239617b88e491c701ac47153e18b1a4f82a3fc05f28fd50ce2689432a9470c04a3d54a183da518aa2bc04328ad507e2c9941ea4a3042c928549f8caa4d12a17c30f26ed12260848488a4d7042493548d780ce235a8a7c391229d42be0f690aea2ef1d0ca1750f783da43da0e2c0550389441e3a19176951b0c1c8834a199432527c05a42ab892a124c01a83ff151a0aaaa4fc01f00420a9c0758492a93b1c7c38987390e7e1b2c1c18580a9331ae42b853e18332160a9a5c7210e3e4c760cc903d8b021b4c1c64a2f8102020c98f4a1981ae036415380350925282e27b830b01d925d64ba8e7104ee40f24bac27104e63a72160c2bd12ea282c16047d989fa170a160c7d9010202142cb8a2f0ade29f450c82c0945f1f64160871f0e26021403f886b10724c745174a8987060f6a517c4a5152213e49254a19a63a16ac5484975857a1f64160897515224c74505c83926692796366838692eb1c7c389934e9297196c37e47d985821f6436f8713010a020c49f93150cf626d433e86870baa1ae4549894b0b2e2314888883914f24c742d58a8892971c4c54985970d022314888883912964c742d5894e92b319a438286490c8e0c3422291930c1d24fe36f89fc8fb31b7c0428083261e021403f808321fa0afc34e88c510721292160c6df0e26021403f808305821a0433f8a33127e27f433d89b50cfa1a1c2ea86bb0dee1cec3ec8955a1fa0afa3ecc39d063e282c9d487d885830b0436f871300fe020c517868312aa2a8c87e82bf063e28644fe8081010a020c33d89b50cfa1a1c2ea86bb11b61bdc8e2873b06f60edc4fc42c185822564341897514650b06041807f04860b043f086df0e1d25664ac8975a62a179444f8883106f08f49f047d9876e279215ec2bd0fb225d4341934a8fb35274a4c898f010a01fc252883711361f62a4ed499131e0af434e86db010a020c987899aa9330af4340934b863a24ca3ecd31513350af64cd949f114a1f843ec82bd0ba91f66a4f889d11621a249a542bda93e227c44182bd12661a04341898f12ea1794331949d0bfd0af63ec89a300fe020ca4c82bd22aa08e4334898ea93f1f644d18085136a4c542ea898f0cd21a048aa94991265527620689788fb3266c3ec889f119a) (q (ReplayFast.packedGroup 6 0x23844368517080a300c4619165072a06a41b790e5138e43cc87d8407222205f4040859b03121e7c8a895f5139945465589610a1e7327c2f8866b2a69439628b95ea98070ce419d8c032ba2302266ac4050a2e1b7c461916511c221b40d4836f192a2a6454a8b7d2b96101c888817d03c2300c0c4833906aa583c3cf4c0d8dbe230c8b295bc935f1b7c470886d1972330c646847d2b1525064a089ae8f9f084c3a987cf23ed26be4d78c0d0aa256e4a9786e9182d323e10e95e6981b1b7c5ad88c322ca56ec60649af995a1b7c50e8cc492831ca44d78940949b1d3c40b8414935f29342a885170dbe0e5447088c32b7255c4427886d22ca2334202852f026604e40a089af191e05f48728c0306721c04ad88354991f154428b90fb0dfe1c0487995b319a926ce2f8860e935f10142a883950bf22cac4d7817d21ca43ccad88700935f26bc4d9855126120f9420a88170e9e08cc8794c03872a4542526cc030dbe293450e94d316ce1b7c50e88e110da145c87d80811186459446d87ef03520dbc9048c190676442c1aa913506d217bc12080692c3128763748a1c949b1b7c5264c03aa0257625a8c5970e792cb624e86a6949b230c8b28b512b76300a524c54d191d25061ca81a914922934b0d847d0dbe230c8b2836f29ea25144a08b2d06761bacaa791350092587435c851f0a4235ac0a2821324f5587636f88c322ca553c024833b11c221b4a3885ef2c3153d623e961d0dbe230c466916511b6226c470886d1076587c19d86eb06aa1bf411694f50ca6101430786130bc21b2487287130cee05f4343856f0b2e1ce2b0fc47d0dbe238443690ed1815587636f88e110da43b4adc8c0aac371b7c5b18c1318030cec46191652b9d293636f8b4d11864594add8c0094931b7c0d485f906de29345248b5d196e322c23e88e1118620ec4369165181e0cec375835706aa090411996190d72147c2908d6b0e9e0ad440b8417094d5866888889721f607842f6960d822e58325c6d3831719585e17f83daabf715acafd8570ac2b43d45c756138b2e15aa426c839109958463a982332a9d56c611695b0ac1f08cc3a954f588fa128c25385bb056a53d42b5560d831246b43aa5159a2b21bfab05d10d2715454687291510c2257d638f81caab9732547c68cdb21f633c2aadc51721f5549687291510c194e9e38787ed06aa1adc98b44278b2619fc01080ad084e5492872c6d10bea56627c6ccdb0a2e32e2394d5cb0b2619fc1ca872903324394397838907161b4c368834f011616149d380ad084e3e340e750e58cfe556c9f0472988421ca280ed0e1203a16fc87255d58062149caea550dabe60e1aa6cc089005a5662394d5cb0cfe1d1ca3087290cfe164ca8684c300de01b401394612a4a0db4b054729ab96164c33f83952a4a57d404380ad0d9a1ca4a6c8386ac170e540bc817308c606e430586d12b3157d62c9867f2a4a582c04380ad2baa57d2a6cd4d901c60a8cafa560b872a1b3c36985270c2206548a85461806a00842f99460ab9b1bcc1db95dd220e13dc2db80db2b992ab68fc859915592e465cc8b932bd22e42b04c4952c0f13bc27894b4abf705f4afd56058bce1a2433c56038dd61ba45c856018b322f52affc06d00e6034c072851108dd52a636c94a8abfb0e241c5808b2be557ee2cb9532abef1b7cafb9134abf30224045838aabef1af419d95eaabeb0e54af98037032a5662af9c34d069e00daaf8c089010e073a7d6cfad06c241a2af1c38b0712022c36695e2a26b1b7c89a5533aa665772af7c3b707b157b618f8b88abd7309c6108c091872166488855e988fa574aa92d5250995579e17f82a6ab9b07b4ae655e58d9a5782af1c747076e45a41c595e186161ceaa69c6e90dd630629d3c199072a572c24687270e5e4e9ca699168a2c70e1c8b186d4abbf05148cd8204abbb1d1c1db873cabb7236c8b890faabb31b7c9c18c2aabaf0fcc24955d58dc60d342fa86d4aba7166455690ecaba305f487d5535aa6a183aae7c23706a9573607381f322d153fe33f94feab971b8c33f9072a77b1bac9de55c98ca61a8aae3c221049557160be8570a2c3458407655c3867657061ab95bf8266072aaafc6df11864594aaf51278ac2449aadecb89187256ee11b954eab731baca9755b78d0e1a8aadac13302fa072aad9c22d0be256c6329860eab5f0f2c42f880aab5b553c61c555590ae21a2a5ac7432aa927961c894b50e8e2792ad5c6e92a5d28d60998a34ab53440c46586bb1c5d569e35b9402ab4b015405855a38486552a3aec39d0eb956864f79344ab3f2ddcaa88c26ab3b17dc36a559ba1da334aaccc38d07120c2415354c78db2531aacbc6d9262d47668ec86feab2b08e4a9354c7aa5e230c35b94c6ab27153c65455918dbe552a5b0c6df197652745b054d9a9b20a9aac7c6cd0c9955d6aba8b5eab1b14645ac475d8eba1bf2ac5d0ed1955562628c8caaab0f43b45de4cd58dce1ba466a5585847a4a3a49aca5b126a223aac1c5172b031454663518b8b26462aabfc6dd10bd55f689b8a5aa9b317d4a6c55698fda55a2abdc40d275d55e68d7864caaef1b7488655758bca08f4300557382fa0a341c655718a2e4ebaab7c33b117a29b2ab6c40d265155ae8b295698d6e0d52ab3c17d071552761219526a6971b04361864685571c7c9a582ab09e2) (ReplayFast.packedGroup 6 0x179433c49ef847a27ba638c149015a073a527c31f12a9108e1ca8a4f0845300e3a186e120e6164c1ca81991805203e40786aa93df553c4f793e4980b120424191a09703500c9f24b6b863e43c440783c696c70c7c9c0894990be0e7445895b7220d140e18591068847252415585030ac2108c0cc819102fa45dc33686530dbe338c1368caf193a0e745b18c051702238443691f918e24e045b54c058dbe460c60291371682152c86c51378dbe52744708c6d10da47e286cc24d168a2ca45a3823d04ba40b2602c6df1686527463a4b638dbe3014633938116c53016ae086df2232230c441831f2ae9108e2b091770cda1bcc3a186e1084641ca281c2ab0a062c5e5928be90db615848bb866d17da44dca4b45038556140c0be8199032215848bb866d22ee194c6718caf04da32741ce90d90dba2c5c8a88ee318094c0e2f386ef0d12458612e8628a2a309345c58b15175e2e9c5d6825d0472152c81650d997862efc5de86db1dc744348fc4ce38e8603ac6714c9d8e86441c27b94b0980b4e0458d45038e861b844a490730b261bcc1ca91510cda108e6028c9d0846036c06e80df195d108e3a183950846140c0738ce3877a16dca584503a2d20efc6574423869e0d34b0385030836108c89d45038a06039436886d30b26131405695f30876100a657c5b70d2e52d264ec3952b1532660b081ca980b164c1ca8c03978a1b4c98184b903992f162c98bc5072a5364acc838d0712009c18483bf22c12f162d9848b0b052ed6aaa8544972313bc2db4b8589e240cc24b450b8a06142a5adcf5f0ced0b8603982e0969b2d349c54a2b86aa194c77144a388fa128a4a4c395149e1b843a182ab072a15848bb86530cda1a14392858d14562e044a48bbf16b656f46574b8199c62f6c66f8c2516c308f419d92e092931b7458b89492afa2e4463a4b3d89fa4cca58bcbd72b2a2c72515d1770ca628ac58b8cbd178e08f4aaf4b17ab822c5c36f8b611292230c60188832ae92c5e5da8bc316322f1427e86db0d122d4a515d1770ca61b7458b8a2b1186220c59e84fd26662e145c0831f19012e1620694190bfe178c5c24b3d993208f464e4a2b97722fa4592840d09fa28aa58bc5170dba58243a191770ca62c5c4a4847d167a217c888880b0b2e52c4a5a839d077a1a5c1e484eb0b7a16fc86c4b3d8dba2cf45fd94df18fd2cf636e840d293a296c5a38887113626d24a4c949293a230c60291652b752c5e28b86dd162e2cf4abe8b2109fa531aabec6dd081a55f259ecbad162a2ebc206831d04721a243024b17962e2cf2ae0cc63174a2cfcadec6db29392cf662d8b3d293a2e8aad9c5990b89562eacc838d0062562aad8c3fb0881562e01a85270455561e36d9526aab3103449a5535863a1aa2a97c66f22ed203e3af880eaa4b1ba498649598be2256258bcb1710be22c418f9119073a441c34386a329eb194c66a54c796a64444343859729694f9e37393e71369522e33383232915530637b873aa8c31a1c1ce9106a6fb4df435553bdaab21c3a93dc4ef0929482618e86a29f8346644114b55863e22d25a9c31f1f812d3e8b8856c969b21a4425946a965715841b591288d4b0dac35248b9910222e24a4c6df169a2d545958b4f16a6145c19d85e70d1225228a8d155132645da155c2ab21e719bc66a503d80b2073a66ac56122ed31862cc87d8980711f436f88db11362384436870f0fda179ca7586770d0e52d48838597073a15ac88c86bd05620d525c8c4fd297d2e3e4ca860a971b00c401a8526949f1d740cc95cc94331b7c60048af912622ba394c0352ba914d618d86a285571ca429a82ab298a293c5dd8bc917ca13f4a538a18949f14d439482ab298a2e445c78551149e2e325c7cb8f277a2ef25c8c2ab178253142cd42ab8a6a06641ca875d0555293e27e8a188ebb0edcaf142ab8e520e5429a81990556293c2c686df1722300c27e8a190a961d746104a1990be21f40cc858d072a170c2cb81cd207a28642c14c038eba30225c8c75d1829293e15586df0a6a06642c6839511864594ae18c2c949713bc24942ab8a6a06642c683950556292c2a88b90949706642c683951806153c3ae8c0a85570e5429a858d03320aac601854d18321d7619d95bf22690aae1ca853503321634a6987291496293c5ae8c61181e0c7c19d82ab0eba1c4c66a838b071257948b44cd5833216341ca839d078e202c3f295c08ebb0e54371872503961cbc0a495fd083a5182155c1990b1a0e542c085830da60aaca9283890ca61d72601c1990b1a0e545c8d5bf298d250609c91a08a6b14d4a62894117ba2a565df8a1d1795250629a894117921ca45dd8be5298a145c5f89601222125063948535298a250454a8c0319aa154427e9383172143962cb85c299ab15445c64c03976a11f4470886d2b0d2a565e3855127062e624d7c34524f6050a4a0cbc10b3728745e645358e52250429a86df16ee230c8b295bb184d14d636f88e1107626bc28b859b180614d454a847d222216ec251852b2bed303619d9134952b1b7c461916516ae56ec6044535935e166c60185170dbe230c8b288e110da06a41b78c9515322a545be9111185a553c19d8241046644d466785352c31300ea608cf08b3726bc28b86df11c221b442795710a5e04cc09c8141181a33542cd8b5708fa43b45b6459b8dbe))) (q (ReplayFast.packedGroup 6 0x3adea1393d89c93392429f8eb69d473a8c83782831d153a8e13c827b1d45512e1878268a84f09f41388e7ea833064c0e554099d52500e85d827721052536057894ca7b3418c9178e9687eb0d441fa53a78b22544a9d2c123024a1b529c1c5610e0944de89b906304f63a5a99dc59325c94c362c6857ea5a70cf419d8bf2a5530c8c354528f84ba33ba938c0a50399489607680a51f11474e2928580a26f09e41418e7ea21b0c8c45a50f186462eca873c3b325513e361cd80a506560b8a7afc019005201b4039842908d93c4e00c802900da01cc21484709dc70c1439d4ccd89e611ca664c4af0e4933160cc8584995b100caf94ca98bca19da638c5091795319e2d58ab498bf08e44bd4b1984722c625a7cb4f11b530a637a87490ab6305e3368704923b1d242ad891c980b1d242af933a98070e541df819107112f2e3a285910ab6177a5e2c1190e8a2efe2c88b7b8a12492a5b4c5172b192d9e28b958896b30ef4af083868a0b143428280ec96933d7c87d4a1d8db254724c0c1331819180ead38600894f260430044238a9e5492155c6e90dd6305a119c08f094d046608c82ab084608cc65986d9143a3322211c23302320aac21186030db228745b4460384660aac08c84230db215449c18b97046e4e9a211cbc318221b646008b5e8467046421182ab072a33b465f86dd04661d740be819919c244348fc8cd284670aac2118beb19da2e0c67a86dd0c06338428b8b4910be202c461916511c221b46418aa9154a2aac619833b2a9e271c89a8241046633cc09981390dee0c7c9c083cb074a0e9c1008b5902fa30149844b59872a072c8b4838b0e2a57825a4cb3f1905180e36e88e1109e0e540cc858d0c06334a59fc39d27012cbe8f48500935f45c49c54981911a512a33ec6db10be236ca9388b111361a8c1588cae8bf71a1c3a0459b85d64e9208cc5fb072a166c3ae819902321b6c33e94d3130233345e68c19198a179419d91d29303166c08c83950eba06642fd867d0db6287233ec6db084633c46678be51f1a30b42f294188bf70e542cd875d0332046436d8423196e32e45ae8ca3195a303c2f294d30a32300c5e041198b360e543ae81990bf626bc2a881190cfa2604adc8c1e93031b6c2f289810a2e29b49ec8b2e94db1bacab74981ab72305a33ec5512b5504662a883950eba06640be83b70e8e1b6cb01811917a62f2c2f2851714da219c44e88bd0ada0ce42cb83870e7e0a343438678823315449868bdb1726179428a8551076e1b6c1ca8981130a43d44658849113a22f49a1852d06720d1408c840d081610441c38017051a20d433c867d09ba12124d7c5fb0b360e543ae819902fa1b6c21181a9135e2cfc5b695a318412cfe28a86db167e17947718ce6967f230c470915110da47e461349af8db62f545ee89a3133e2fc45cd94a70a2a16648fc85e50de22d345bd8869081610440a8884b112e26bc9a145fb8b360e543ae819902fa1b6c2fd8b3f0db6547436d8b592b46302a59fcbbf177a153c8fc8869119a58522fdc3950eba108c9128caa8b3717ec2118b3f1692166c36d88c3143a45945b395511831166e2fd8423167e2d2436d859a96931b6c2118cf116fa2f94331949c967f32dc65c8b5d178249c465145fb967e1b6c2fd855129ed180eadf93428bf72cfc36d8423072a2d245e288c322ca220c2fd854b19b22db412186030a560d6a2fdc6db08460e545e288c322ca567c61495710bca17ecad64c298db6230c8b288e1109e567c28b852f026630a4aa7915104862db2614cc292bd605f49694bc58db62c9c5ea8bdd17e223842cc90f1109e21b49c58bbb268605f42c995be96932d2459f8423072a06646338bc518722e24af6833b04864a3c62f8354978b108c59f8c670db61794461916511062f141218b6d226e2cda5e2c4230332163459f8f132a9e30244f089dd178a1b4c638858498cf1b6c5cd8bd5294e2fc437885150bca4ebc885840d06722f145dd4b49967e319c2a886db1952439c5a08b4916521ba428a85e506761984a1350e78db61984a3e949d0dd62ff2654d60321cd319e59f86db084631cc6438bb30a2a1794461915117fd2cfe2118b3f1952319a938c2430bca1984374910299531b6c938854f177a32a45ac93d98cc25272938c6db29ed2f160cc8bc498cf1b6c1ca8cab16ca2f241219225063e319a912c17d03323b8c6584c67982a4a3caa78c5f873a1fa41c581c9051a0aea59fcc6918be2e9459f8c6728ee1ba4121866122031bec88093e4a1cf1b6c98b4c2baae643ea614cc211dc6309a298d3d30a612ed65a787e296f72ed42b64a2b945645da5bcc8910f92439a598d225110d108e5988423055630a46598b3108460aac5bc86dd11864594add8bde9663108c5988be318562dec121833b0db64f624bdc663064625ec9f24c9d9122222440988b1078e51843514c0384860ceca044b31872a300cae68b3096df1d0ca588c9d0b6d2cc621186db0bca300c9389403163e2dbc5988b670a2e50668a888c2a807108c2b086db22ee194ca4e8b63175549c636d8cad1782328c60794030a321bc419d9270a8072d74aa88c0e98e316340cc8395091a31c4af9536d9106527a601c58d0dc20aac1ca87430e4a300c342515186761bc444b513786761bc4a8a50f188fa52aa86cc4fd26d9338e36d885e995f) (q (ReplayFast.packedGroup 6 0x1b9436680e501c201c40368063150e0d94501839d074a0e54988877907122a042db876502fa3a2c9078b4c84bf0cec130825f0c3e468435f88c1009a4cba988c6cd0d96066455a83952621215e28a85c510fa21fc44287e510ae204caa7854507960f241b0827d1cad405e7b18faf142a26844ee833b02a63ec4372806f00da297c28a854310aa1f94a6483569f633d8c50a8a709f5f3d8c7d786f314e13ebe3798f6302a61bdc55986cb06da277425385991502165c07180e100e601c4037957d1f6241e41b08faf07822ad4a109016aafb01c4037853f04ba3e7aa94c6f314453ebe039806f1f5e14fc862552382060f2a28ec1150a3a15127b1c4a70dca1bfca9188cb1092054c7b189770df201bc03694c926853d8e25386e52a46054c7b181330df201bc03695289ec71bfc465884926863d8c19d89b6aa47054c37286f900de01b44be89bd06763d8ca64c1332a514a8e0cc83950711054e372815314ce565a924c18323f147f6a1583daa13f04fc4fa508f93ca15fa08ec11d022a14ba7d2c33d06ed3e8627e89b09ef30d0c1b24ea78a2a150a30ec61525e1054e0a986f31341054e25380e501c21bcc538947102a63a9c2db87310e6a3e9437b8ab313ba0cec3a38a5f0a2a1b7c372807100de01b47d08f79213e18743ac8847268604cc0ba4f798dbe1b9436080e301a601c40b78f79027e24ac1cc858d07b6074439282d706613de628a8f7926853e8652f85150dbe01c4012801923b251d49a1814b1ef3211c7bf861d0eb1054e37989dd0dee2acc538947114be0f0c039807100de09748478fa102a63de483c51d980de01b4848c13302e53de6039806d00e23a0c0b78f79200604fc0a0900b81f24922753c6f314e23a9c4ee86f71566297c372853f1f4a402c2f38ab8a0170cec28a86df117a1fc41b44fa58dee2acc12e89dc9d4f1bcc5389471094e277452f85150dca1bdc5598ea710aa15140a9887d0676170c2e281011f4a21443f68357078601c4036813f0282080c3da876904ba01dc7454fa5820214541e1807100da14b49a1813f04061ed43b4825d241e3a2a753c33b0a2a23dc36f83c300e601c4037806d00c621249a1813f028204e412e90911d163e94805842d02a622f407c82030bd64a8a257c07300da11bc25795fe952f15448ec4a8f867a1d62545ce7f0c463a9a543c343073e0d924e4ccaf131308b414682de894f2a2c4c48a15152e47f4253866b150e2a3c2f292530dd627228fec6f71515129e50a8a970cce2624545807300e219348fe85e1150e08f453384a6a9630c4c116827127fd2a2e54593f781ca038c34b4a8b9516285454b4a8b8cce52c454586e714fe234444c94c927ee2a2c31485e7151d52c603880730c9619ac54394250bc2272437594b0a9931a2454754b1a4a62622a38ca6714be152c54b516d89a645b297fc1df25fd51363a39588a67702bc99d491d8b1e2472662c58d1989508e3a68a56a6fb1a0ca644ac783e62b1a97bc0f5289946d607992f68d6b1d0c35a41978b1a065a2fac6810be93cfe36f9522986b1b7ca384c2580ce46d24acc0672845131e37a8958898b131c38f84c4983f075ca6f48c7a2da44fc4638015000a3cfa609c053101128c6195832901d927561db83db06561d7235ac6f30e720c44a5840958d6a141c35a84f90e8a02545fe855d13aa28c461c86f3220e1c14343865317321b7c19193b30d512cd637b86950e7528c635a809517fa307c37484f90cce0c8c4edd37d14fd275604a8bfd073a2752407c323101e0f1a4ecc519030615b24eacc130dba460a04ac09506d630e435a84f90e8a276c4eb850f2b1a199c60f86e914fe23443af86ab06260c741ed83971669025635a84f913b6275c04a8c390db227542ae85071462276461a83d50cb60c4c9994c07a5d61cfa518c6f7146227642d7958a94631bdc3a2873b29060f5434a85b1248927661dd958d021a53824eac0951872199c04a8c3913aa22cc46686fd0dd2307a4eacbfd0d6a13e45184939827e1fd204ac74501291ad63a2924b173216445728c13027e24e460f8589184a146429788510fda0d5c19f834106b6211c42991710d6a27644ea85dd0b2e15b42b585430a8a0fac8d4879104761d4249cc7450a92177c2c78c132afa301c61c86f30e0a54bc3298c31173208f449c559f8b62176aaccc29f0715565636c885ea31346248b3d1670fe956361dd83b901d928b63a283b90e760c14516558b89d65422ac4c3912bdd56060ff85c4aafb304c2a68c1eaaeb0b9c1728329055955ce36586cd026155be08280b4aabf0e6497945f58bea091c3065555806e0654afe42bb85220aeaaa8c23b23a9549e1469292aa4b0224045838caa3b1c5c0e85513811a544a8e9c1f30711065e0cb91d2aa2b0a441ba530580be182a948c047252143060f59190a13b00c49824ebb9d76427413b90c0aa270fcc01b4fb39f6616fc7c954df822a055aa6cc30905594f669ec8b26a9a719cc14c4cad8da61b4465645658fee22f42b28376a98b1b7ca6254c7976608dc5a554ab861a09a29cdc53f273552762c68525032e52745258584a93b163498685810926065c89d547d96ce5604658419383261602917c03d00ed3ade75b8e69245e408aa3bc33d2751518611b8284a84f08dc8ea53d997420a445f8521580b24852837c1f102f1) (ReplayFast.packedGroup 6 0x5c0ba806f02f61c6c38886e106da4f5457f85df0bb213a40f88a3100de3266388871d07b61c6c2ec85df09d258ecac64aff8266152400b817519322c0425e8aff0dc2529a580c5490266005c0ba8b0119334d648694b01993212f4295964116021bac11e9388993312f409f85490266005c0ba817b0e361c749ac8c9915bd328e168824c983f1aec1aa44bdac7a12f45de86e3194a1b843018caa8f230f6c1b64017ac7a152438d8711002e14ac3c88ca31bbe37cc0b2845b1ac2177c7058c1f03ae17043c987b52c6a4a32651d63d002e14ac3c885490e361c4423084671baa37bc2ef81650b82355c60f81d7179a1e4c09f87b525191e466c184611af1005e00b84bd8dc6329411e8bbc802f595cb1e8017097a365c6c481651a9e307c3cc886308ce154c2e08d90897b58f425e8ddf02ca358408a8c1f0f221e6440c91991056218c2a985c11c16116c2278df31bfa0f8c9298434897b1b8c0298251041e119c22a8461097a05946ea8dd91bae17042698553253e28fe410885a897b28fc5218ca30b8237bc6fb8d5b00960f8c08a84bd2119005e3718d771b0635c40b2846700a635346be825100ce0454107821d1ae6020c22a8d7b08c235e4025942107c6005ab2bc5490e361c442ef85b92c7a595cb1e84670aa6377c42d81650f1e307c6b0565788ce360ab2ac6e3196608f45e0565394620f6a91ed23d265d38262a48d811c1235f2b28c5b90a21593e41088169c1316f42e08e08ac9b12d4214564b89764c02b24c443089a37cab23c13f17754bee07b932f093a4beab22cd1f088e3442b21c0fd241d5906370964096031b8c5808bceac832f543708cab027e2c12b1fcb09027e32e2af8ca6714e126ee099871b0e3a1b84af889bb14c52c0609f8b00ac7b1b8c37086670cc6334a929c6e10a56012c1f18417028e32ac2f186e724a558ee38d87112c73143c2ef4f6380963d8ab1bc79706c21ef41d74aff95fe58d65e6813f194537ee29c85371bf545863779160a8c34774a30553f91261f8a877c12129410f1e1cf90ef078e0a34a9f56338bca30d24e4c313139158c6ae18650ac5f08e49f2457787fe15dc24b49c18d0e2702a5cc2430c054ca699494b8ac5b0a848a5562b80aa02e28e9c23d0c0541c6340860c898f1d0c26391069ef307b48e94e8d84ba3de273cd0711d1a39e2838d07104ee09cc8225071a06209f48384e4580ca019c0358e44ac53019407d82eb019d589e38f87210399589601a802d004e007c1ca950cac47086c97e5621a96a4a9c88355df822a075caef556f8b1216440d150df809e55ba86ac05726612cc628b85e5081a17fc23e8b30a18b14649ef4fbf8dd629fa777d0c51f7e3bba309c67f0c25049609081250b01434e38e871b039543160d88eeea12f06c40d58ee8a12b431430d9074a11b14e460f4fc383b204043c14f6d8d2e13dc39e4f6786160ab2543c6ef04ba2a1a3b1d0ef073e1d8a7b2cf65209242ec13890829ecb3d9413f827520c53d9681b827920453d763a3958d0e793c2e785909521a6188c86f4f0b9e16423430b90969e17186c30c90d49de73bcc0d781ab1e153bce77981b11f853d567aa8ed29e973d2c7634f599db23d640d68f6c9ea73d4c0d68f649eab3d9c0d68f549e973d2c0d68f5c9ddf3c1c0d58eeeac3f00cc0ae4fbf835e3efab0cc6672c31587611b823917d5586eb0d8b97046e2ccab0dc23d04722c4aae3c0532b8d5866331865d19e523f647e80ecac2b00ec04d56118236055ab07c11b031558061cc81ccabff08ac15255f789de15ec86755f589de433aaf7c1d7201557b6111863704d11efe17787be8c6318c436a55eb85f21de2af3c3eb09b210caaf2c1f11f510dde1a18376abc7020c0408eea87eb00d401983f4a3e3075c8f88154abc3116c2ef55d9903e1ddaaeac05304a2092cae8c6810c1557363a485dea51b040494655cb8be219a430655c384460c1c8d755c18216479aadfc4ed07f21102adcc3f3149556de27184d70b8556a639e94830e8e31ea359c30f04d9180ead486b30c0556a6ad486fcab5b0c3c9d147618ec250da536c6df14d9094e02f924f04a5100636785810b0a1004525487389de12422d1c5a303161e744394241848247524e4c5e5111a22844e48600a67b12c499e55ab8e92569e2ad8704ab4745d42b6484d8a9622a442693faa80701d489b9402ab2f159c7eb5169872a0e24363838b011641cc3419168ab170a7c08c558987d61364035808503ba1e0c3bd88350f9a1dc424291f70306028200bc82b002d55f60dc81a2a46f00f408b81ab01f248dc0c55529893651e2a64c1e50a6e537aa1ac4df253d50862698539253d4cbe26c83eb08614b8608b81d503154b0624f92c0a50316f40ed94a4a02f049ca504fb1816600842494787807a1e1a7d7c1e525013d8e1f18b518a56104a5a6c10909ca12c4059802109212ace27e917e91ef1fd49e9934291af0e745a848c1847a4b8242bc3a1078d1afe07c88d7007a4b3a217c827227e055a216c1990da60e22130c66f04a20cd475b41538de6054a12fc06f00da50d40ba415382a6299c0a9947114e1054e0a98f631f5e2854a8f89a11f62405c50a86e5094e54a437b8ab313ba0cec52f8515085a10bc47b807100da018c42b942103f2080442f87f110aa09842a2815104bd098650a89dd11ee))))) (q (q (q (ReplayFast.packedGroup 6 0x15a6a7a8a6313c253d42b48e6493c353d40118a9b0dba13e453a854b12a316648ff402f957a037c0178441147a2a6c06f80d1011a022428884fd12a22a142c3858314ea144c38f854b275e101420689cd15552546046847d21b6166453a435f81ea037c017835f088119d623e8b5b0ad515a60468087084213121afd4f514c6008c1af859715361b74a7f8a75147a152c477435fa9ea3992011c0f501be00bc0118c2908810cce1c8952481b71b6c7b040918d06445a011ce5101ea036c0158abd14ea057401193b7125e25445428333073a5974048856906bd0cce9db892f0a32278419983b7140e02440c183770ad245d42b84569a25611f473d435f811a0224503890b03063fd2199c0892cba281c4858ff280472af451389e10de2037401180d1011a00bc00d80890dee1d144a88a851ca61cec322835f073e281c40295fd12c20ccc390831f22563eb21afca2701ba0344046808b011238944b08333063e3eac8528ff1217e41946e2835f0cea15a2712c8051c4a281a729ca2701ba036c1ce83c1134a1b7c729839322320c4c7824e7b8d0628f2729c9a50dbe4e044b04e5181ea037c727c02f0881389e36686d10c8d38964d286df010e022c88c93ef062608b416e4e21872e0e4404840f5a9ea03d2550d3f11e91240e7808fb9035e3d6a0bfc27b05060a0481040f581be037406d802301a2022c044865302fe2a849db80f5140e04648a588fd1cf6240a07ac0f505020d2c4d2490789b2241a550c65301ea008c06d80df01a20374710417f81ea05fc5038aa101be037406d802301a2194c710c8fd06da0cd4a014aa1876e59720bfcabd01ea09ec06e802d235e05fa47ac597030314642b6417f86de24bc07a806501ba036c043807d011223d40c08aa109b20fac7108293052a278448583c1144e0e7c7908fd901e200ec0bf4e21810e022c0448fd51e3a06b47fe4aa1811a021c0448f25200a3f720c0c08701123c8c7ed81ad200505fe0bf8181234123d6032808d010e01f4045808920f63c7c7eb907920c203c401d817f030213641f58293052a4682217c1af1e0503d62178653291a03d49da88f506920edc40248f5a78203d6217865301ea23d45504d139e1a3d52550caa11a26037401682690036092c1db90f306da3d92689c08701161a047484d058de64e0a550c0dd01b60d241e048f5885e03740168653235e2a822d4ce250b5238841588e268b530acc15a8e6681eb10bc046808700fa022c0448653292216a468988f513c22af45138d051c9e4f545038e53073e39447498e291d623a64721829305220a5407a84d907d6077408d9589019e468423e91ad012e062a727c0dd011602241c58e4f0e424252682c42f144e278406e808b005a02243298ab704d234147408a07071e0e2c4d286d10e421834116954a9d03394c1cf861b1d01344e21780dd005a194c3798d130be255e2689d10701be037434b4d059a26186c6824e538116022474a8eaf1ca542568c98ea48b53194c2d49491212a289aa48c087011659740488681072e0b8a84ac9e10dc6194c1e19491140e0e7c84a54918046036c06f80d101ba23f40458089071e20141b686d30d9a571c7b250958786008c06d80df01a2037447e8653291a2adc1b69094a91b034401180db01be037447e8aa18be21bdc326442f954210ba748c39305c53a3e06e80db1d1d2a865508e649d1f02441e04e7b8d9a5232727c64b011602241c794912b1d2a8632985a8914f3b142fe8ed08b5345dc0b89154885f3a44b2d80dd005a09a4046808b085e16a473d8e852cc63a3c26c83eb0c2e0bdc348965f114d16a6329861b0b5110be217861b0cc62a822d4ccd5156d10be01580db01ba00b4134842f02ba38fa217c0dd005a09a40468e8509b2021c71180891c9e022c73d806b01be036c03e811b03ba16a474587371d020bd41b8842f0a723a24b3285b70ac6063c8d680cf01ea03dc73e92eb1d0d59962e78e871cae03dc0d68f08885f022472781dd02360234742842f265d16a60448e4f03ba023474283eb09b214fc2b385a910ea209421856639cf619cc7475661835a0812b2fc825086559760458089247120160458089100948e61c8838a9d233a4473248e391c648e482f4e918e861bdc32993829ccb198c5554e259c4a399415b8e909d5f0dc4757512b811a021c4a88a8508fa28f4284912aacb7037401691af1d06006c13a82511cdd596601a803306a1595e33f860aac6317c4b1856418dbe146423e9151113e19daacec6f72b3958f633291d2ac6b0e6cb29538987264e24150950ca71300dc0cf95fc95130e4c54482e2a4a70b9408380b286830d0409a8356a11b1b6432d88b499471b8c6514f519b8e111c6e44d73881a296a6a6c2c723792c6e58d8bc8994b1b1c38e87190116021ca9282e301213266278857e979f198432d8be6963710345dd4b0181fa03ec6e64219a45a1922108c21104320d5257fc23d197d12f63758f512a9d005e2a481330e361c44370801702f605d40378b01097a2bfc2ec81f106da4f542a4871b0e22177c2ec84e90dc62f3c11c8b1b1462326232bcbeb04722c9a25ecb01097a14ac2a480172c7a1b8c3708ca5049a340c6b88d971b1600f407c8d4d088e116403b8d8d1b221d942e084d310422f945ef8657086d353638d871108b2177a652c5490266) (q (ReplayFast.packedGroup 6 0x47ec0ac8ec103da3b6c29b853f1db2112c7695679844a3b1c1b082f903a6039c3cb87bd04ee3b2c96583c3075d59de16292daac9b089413d8ec6845708ac156559d86c23b3a93bd5bf1da9494607f8ec28c87074c0f781eb03e63afc9b392771db508963218ebf1f5a0892321c0e704da089432184550c8a113c76e966b1dbd190e07391af044a3b0cae18ec90106086c762826d0c2a074c769959d0c6e3b7413f8ecd1d9605c476c85390c863b5c08084d3086e39a441382f5227e3b3c0ab81eb26cd190e07391af01aa05c476c853904da190cae18ec90106086c762820f0c2a019c074845b1da24b2c92883e3009a52241e783d110460b943a8868326ce14440f69482ab3b3b4c07391af044a570c7648083044e09b40e98edf09c20bdcace95c78dee191aacecec308d2119c76c8ed70a720404734544789c23b7a112ce1901aa039c8d7821b1d8a09f476583351c323b3413e8ecb079e089476152ffa35e3b1a908c533288e50d27dcd2ff1d9108961128edd1c3203e476781d301ce01948c995c304da3b14764863d0c6e3b4c76f84e128121da49574225844a38622bbc2c506610896908828104363b120a7c2231d92020c10d8ec51d7e571c186853f1db607cc10786151a4a59341128ed5029e3b5c0878fb8844b036411285772b3959367628ebf0a723b6429f8edb041e00b401380ed09d213bc76b8ed5029e3fd67fa8e18829f0fac035803f244244f4411814f0ea1571e1118ec904363b1401a802d004e0bdc76f95c7254a3b6c29f8ed30c8a3a4aae3c2f71dbe0bac765964d2b8d59d60f7815cace713bc76d5671a3b63b12b37c4d107ca121ab36c00d02a959a6b348edeacd71a6476b56698d363b2ab33c3e52a51599630a83071d920c04765830f1dbe019ca0488250d363b7431e84371da5598e1e2820aacb70c04765830f22554fa60f1806706c2003c3be91c9239a004c131400f801a003c9f4565585d20c041818ec71d9e085c1b0904784c61e54823564d8c6e3b7406c80d501ae0344b268e19021a524486dd0db1dad593631b82811db957b634c8edcab8f043c76b95c7021638641398ec701ae593476995ed04d15936761810b1c32075c0418065021e3b5c07788c70a7e4abc76d87650ed21de4a0482f7241a3b3aaf6c03501b21102ae3c4d109a6570676a95bf1da5563e29f93ceab133b5c086844d1c320a0c76e5579821a3b5c0858ecb08aa500aa7ac08d00463b5476e84671dae11548108ed2a92301b408580eca91b0b14197546f83520682a17c1d905de1de2a04c08305ea1df291ac2ed05e63b2c91a8ec8a8071a7c76e5021a042500c765520d8e6e3b7a810d02108c24e140858ffd020201ac26880850b824a8441e88430ef21edc174920d0415500ea0181d71f5a3afaa01d3d500d6021426881010ef220f47fa810109a23b64950846127094fc696c9432a7ab0ba417582ed05e23b2476395ed1dbd3ee613e8eca9e4307940f08fb88873088c10d839305ca1a0c38f822522960b7476482650c2a00d4018802d00e207440d185631e423b5c08792452a6223f476d8ed509d6057476f8ebf0ce614fc21c4f21844600c476182af1d920dbc10784f909a604047908edf05ee4f52790c22304360b7476294a31dba3c84927c2811c313c86111821b05ba3b5c269806b055e3b0c080924f072e0b9438f81d11e424fbe1e78ecca7ab01ac04191f70f9a1dec0eb93cf82ba3afa790c2231d92020c112820f00623b3c1c390bf05ea06843bd8f211d814f0626b8edea49f088c10d95c105b945d6762827f1d9544ae34e8edea22f1a7476b50db8d3e3b2a85fc1d91d8542962778576a12b0fac1f28ed308923b42832cec926aa3b02810c1d703aa3ee67dc8ebea02b119c802c69b1db9400e13c82771dba386434e84671dad3ff676c8ff582e23b327f9c57b22993fc634f8ed69fbb0e54a374fdb84fa3b127eccec303aa3ee69ac8ec09f5b05947664d679ace3e927d5c2d1242918b6319862c9ddf0e6c05281d0930f3bbc4c34f8598d22bbc09f8bb2832716340c94f83a70a3e0a7b0cf611f0a127c76b4f618942126c76a4d4f9b26353c6c68f051a753d6e1f1935a9eab13d47aa4f598dc649327aad42f0c8a00d42204f4983ae14e40ac4f23822a3092790c7cd052d3c7670b8dfd0c4636b2782c539002d3c0e90e88be9e03017c21448b781e222da77dc05502953aa602c86e31d513ac641f882f090d3abe02e814a9d530fccb264e998dc6007c9274e7d8dc23a6473e854b0a9e2f2273ece990dc239f4b2a4e998dc61b8474c96550a9a08f46764e998dc61b842a5854f15fd357e29c85331abd3a5629b80169bf735646fc8d451bf6005a749c4f508813a4674886190c3637fa748cdaf0c2e3692740c6e106da343273ec54d17c939ee370836d1bbd39e607e92af241e362a734d1b712b2399600a84309cc7394c824908304e63aa2729ce5304f609d47344e53a0460a0473f4e51a26e5022712c1ed0aea06926e2d015279e39825adcff704f6395253ac28104ea395a513c12d0341281e73c8a2702fe281c73c8a2702fe399a513ce7904fe0a0413a8e7c940f09e473144b3896615ccafa49e189fa17222b4c5150a9a14ba1afc13f226903d677d8f58805f164493340238cce53d401180f5011a0224531835f005e15a4542858b0b05) (ReplayFast.packedGroup 6 0x3b1c17d8edf09e23b5427b8edb004a229c76b82f31d920be476780cd01920ba40898031055a0dbc1c18ec10ace417c3d2887b0b4a16fc76148a785f63b7c06284eb2469183e03284d510c654a2113c035088256fc74984cf09e63b5476f8edb2d063b1c1118ec90ce6089c2288455088e3b6470c8ed1270a16ec1f28eb12261089e10d8ec5044e3b749278edd1db613e422484531d86175c30788a719d55a0e2798edb099e57b42288455088e3b6470c8ed1270a16ec1f29131107e09cc4178ec5090e08743398ec8acff19c4b0c8edca08f0bec29f8623208d59de26b84e109ba3b5c7698ed5011a233ab2fc86300ed51be26b82fd0ef951660348ec901061d943bc90bfa17e3b3a908c76510421d9c96a844d08b23b3c7698ed105f20f8c9088ec9042e5164089946f060a3b7c2708623086551be9088ec925aa3b3c3b587b70eca1f2c06292cb25b60f0c1578ec323ee0a5c0ec836f1d8251bc101521185fe59da7dcc5bf03b63b4c26986991dba11a49088ed88c3b3b4476983e309a601ac0468863018a13bc30e8edf1d863ee4036810b292248b491883031d8e3b24767862303b2597ca044fb9811a187476f8ed31da23864b3f86151f7159fe269886325e118767698ed11d86031427783052922386426988630c3a134c0358863290a1cdc7648ecf0106076417a9528acf320ac76885c110c659e4769806b09a60f8c94f869d086614cc76f86151db6521439b8ec91d9e020c0ec87bf878a1efab3cc69f0d3a3b7476f966d8c6a56fab26c86309f23b547b084d10a01567627a80c5060a524401184551db948160859204a3a30c148e854d384f2119c76e539387c6138430a843310561db40209367a4ee3b0a967d0031d954a5607d8076a4ef03e403b51f19e42138417b808323e249dc7dcc6231f7149de04182f709c201ac431878310561de4781c7651e0547c603588630f0620ac3bc87650c2a3c0a7fac2f729a5200e30a88031f73525476348038c2a188c76f84f710030c1434b464385f201bc75f81e306c24f341e183af1002200c3c9966d019d096e7658edd0d363b7a112c959086107be06282e905e2524476541598eae3f8a062c1591dae218c3218ed3044a3b1c06284d51db607c40f981ed1d7e3b3c760836103de38648d4827b227e3b743b5908c83df190c7699277044a3b1c0ac8ed7018a135476d81f31d9e07c475f83611d8607b49b388630b824b3c8f840c582b23b5c0e980c51d9e07bc0f581f31d7e4d9c76d825b1db214dc0ab879910f64e4a12dcfb91fe903160ac8ed710c6096c7dc8e19018a3b0c1128ec700d2074c17c80cf0f6e4a5475f81f11db616fc10592cf81aa039c1e183c5066a3b2a94ac2251d8e01a40ac8ed710c603140e982f90efa47341b0826300263092062c1591dae218c3218ed3044a3b1c04080c51d8207a40f581ed1d7e3b3c76d93e90a6e49de2298ed89f73056476b8863044a3b1c7dc80810006003476081e903d63afc76792cf25bd3ee61128ec71f723b0c0ac8ed710c6190c76982251d8e49dc76f8635088e3b44ace82f905e63b3c76481f3290a3b6c9078f610b7e4a52acec6431da6111c76881591dae218c1128ec700d2074ca94c77d273b1da4907527782b23b5c43186431da60894763806903a60bec3be8769211b483c2238ed090c70404761425b8c2a190c76981591dae096c70c8ec308aa11242298edd1da23b642e088630c863b4cadf81591dae0894763806903a6039c76a8f6107ca1404420883d10361de4a9482f305da3b147648ecb043a0b14153425ba11a089412d8ec6a11b190c76982251d8e423476884471f7142361128ec700d2074c907876504ba1e3c3bc8081001a3b040aa81e91d7d3ee613d8edc90c7021493b464382b23b5c1128ec700d2074c26986431d7e07bc0f481f11d9e3b0476d8ec305f202042df81010efa033c3bc8825100620f44318e190a0242342998ed9273a3b7cace86150c363b7422e8ed11ec2521412e8fb8ab3b10cc13d83e31dba1174768539d82b23b5c4318e19044a3b1c03486431d7e3b0c08084d303d23b0404081d303de3b3c17c877d0ed22094311926f80ee0024219508d844a3b1c3218ebf03de3b3c17c81d303d23b0404081591dae3b0c08081f11db601a426980cf10ee169e2df85a690c7056476b84d30c863afc0f48ec10102074c1128ec700d23b0c08081ef1d9e0be406788770efa20940f88edb10c63b6429993928c87056476b84d3044a3b1c0e98ec30202190c29f8edb03e607b47678ec126ce0be41b080811849218e234845f1dba49bc768464382b23b5c76184d30202231c70c8ffd1d8614e40ac8ed709a60894763806903a604042e086430f321e4c4158863086210dc9ce855700221df4176908c82b3056470c8ec31d9a05c40b28ed9089e593475f8ed3104e44fc321c2251d8e3d24321959cac9b59e476e81591c3208947638465089e116c76c8ed31da2186ca4485330a72593476d567d84f23b1ab3cc15908ce3862b26c1f11d7d05661128ec702b23b3c76692d528890566b268edd044a3b1c0e980e705f2056475f81e903e23b0476d8ec3010203e4b3e8ecb2cfe5a0c3d89678ad070894763806903a61de426f9681889a3b4ab3fc3c3259559f6112967b84ee3b1ab3cc20b0b7a118c76c4159844a3b1c1b081d32cf2))) (q (ReplayFast.packedGroup 6 0x44c012802b018a1e54077886324a218e40768ed71d960d8427484e51d9e3b3476d8ed5079e49d4471479583fa3b1c967812b1d7e07f476386471d9a0d84767812f1da613840ee837d0102019c3c1882b0ef61e743118113006603141e783c106de063c2b194811c320cd496580d91dae125c348d2211da9191e0978ed309c218ba31cc12f1da604ac75f8113004a00ac06280ef10c603b476b84e909ca3b6c97c8ed483fb07f4018826a86e713a42e785b683fb00c48d886151d9e07f476e863706e518be0958ebf01020774089837d18490dce0978ed31dbe13840958ebf03ba0204033837d022600cc018829d1d9649448d795c30ef61e040758ec90f3a21e41b8818f0ac6125c76a825b8ce61a420fec12b025e05f432981fd061e099a0fed5731c4e191c3678130825f04ac75f81fd04b63b1c76683611d9e18e470c837300660074012802b018a349431d87951d960f3c1e086f72be609ec1398edd1d8a18bc36a812f065e0e4c97647958c72493a31dc3032889096e1b980310c8a18f48f1825a8c7307f40958ebf006218e476783611d8e46bc227965b1dad18e61b980250056031421f84552af23b740768311060659a2312c12b1d7e009401580c50c490dce019837308811896953810f1d9e48b41b08ec686e704ac75f837d0226133c27984ed09ce3b6c76a8ed703ca021443191b709ce3b5c431812b1d7e019c26784f31db607941be84ed1daa02143bc87650a6e3b6422284531da2483c70c41fd83fa13cc76d812b1d7e133c0f284e71dae218c089837d09da3b540428c2483fb189489f876b0c76386431c8ec703fa3b2c928920f05063b442238edc83fb00c406281fd06020dca31cc63b1c32189489f876b04ee18e476580c103f918ee3128799108a113c22484531d863b5c7688ed90b825934b3c8ecb03fa56749e0463984f6423476e462582563afc312863183ae3b0a312c12b1d7e044c0aa41fd82563afc033837d022600cc312830506020c0c17f8edf1d8e3b3c76481e3010607f43be88631dae113476e86191fc61d5c3cb92de8c5b1e547f1462582563afc1be8113004a00ac06280ed292203bc70c8ec303ae0554612913f00064b321b9d67726ee3b7a14ec30104cd07f68e692731fc5077e3d187bd0fa6085c1b08297063649a2095c1df02563b7c1828ecb061e3b1c13b8fad1c3104ae0fe81df024e3b04040812b02520df469283731d960c04763829d0c5a3eb470c827b1dba189431c8ed28c4b3b1c03484e10c4a1dea316c29d03be0dcc76583011d8e01a40938ec103fa02041be915d0ef63eb470c862581f23b0a14ec1271d82077c1b98ecb06063b3c17f8ec906e20c04763821703fa03ac1be811300661f343ce829d031e19cc29dc563092e3b521b9d0031d8e3eb470c8031025204ac69282831dba09ac31d8630865b1a7480a8ed683fb049c76081d51d85077e0158025018a07f407680ef03be3b3c1338ec700d2049c760808106fa4e1476e832d1da6111c22684551da23b5c70c80411d86075493b860f0eca3b6c3bc873727810cb60158025018a07f407680ef03be3b3c1338ec700d2049c760808106fa044c019832d1dbe188c80184e11d9652440878e191d863b5c0ea8ecd019e44f495b91ad1daa0dbc0c78563092d0cb6094812b03fa00ac69282671d8e4e1476e862d0d2d07f60ef8ecf04ce3b1c03481271d820204094837d0226348c06c84cf106607f476487a11da60cb476f84f709e23b6c76a81e107d6033c3be91ad104a417c3d2932f06e6187c312853a865b400c7658ecd256e0f3c8a5832c8f43099c763883303fa3b2410b84cf03be3b3c03481271d8202041be811309e613b427a8edb1daa3b7c0f085670ce61e0c3d0883506de23a484a8e1904ee3b3495b8eca8a7714ec885483383be3b3c1338ec710c61f4476b8edf20063b2c96a8ecc83fb3f6426780d903be3b3c1338ec700d2049c760808106fa033c8d681fd1dbe400c76593ef06691e96267843283fb044c01884f709e23b6c76a87a520bd077e0938ec10252044c018839d03fa077c8d6923509ee13c44198edaa46b07f41338ec7025604a40158d25246a18b476e9385818a09e413d8ecb2922386291ac69703f920ce76a905f06e248d20efc1fd0fa2049c76081df04ce3b1c0348081025604a41be8d25019e20cc26984d11da63b5431f95be906707f40938ec103be02041be82671d8e01a43e880cf0056009406284cf01da20cc76d8ed7248a0434765924f84ee3862419c4d509be3b5c769810f2b123b2a3e8c02500560314077886301da13ac76b41fd824e3b040ef839d0252044c012802b0062031476f87d101de218c0768ed709ce13a42728ed31db63b542b381fd1066239c91acceb1d9107f64318ed709d23b6c2728ed50ace03048d68877031616940fe8ec2a2bb138426e95c08fa33b7c0938ec103be0e741338ec700d204a40188ceb1d92085c1b887d1052e3b3415781651c3209cc84e8ec48fa302041be81130fa21f348d6877b031e138426e85631da6453476a4ceb855a451415347a586de0ab21bec2e9006246bc1748033003a009401580c51d8e0be417682f31d9e3b2c76487a52922386467595f307060df49768eb184e63b12675cec705da3b2c062802b05d21e9417c8ecf004a03b41798ec90062457419583c08f4b) (q (ReplayFast.packedGroup 6 0xeb476981ef1dbe089476e80231d8601b40628159060a0b3c19a8ed701da3b541e1886309a613dc1f58edb0866076c2df88270f6e082a312c2251dba1876085810d21b50eb61128edd03de3b7cace8ecb075a04347f843ad83de3b7cace8ecb09ea089476e802300da0314183c0ed061e59f20f7c2251dba07bc30b8ed3089e59aa0f7c3071dae07bc76984e108b63b441f1843310521d5c1d68ec70c3a40547658fad1d9a3afc1b08ecf0606481230ec10d044a3b747f1827904ea3b242bbcecb1d8a14ee17f8576875b0eb4220c2251dba5254a479174875b07bc76984e1044a0c1c76b845b1da20f8c219882500d61a1c761800f018a192c1d6815d1d7e476cae1919503ae3b2c7648ecf24a250221d6c687044a07bc32595c307590ff6178877c875b089476e83071dae116c76281ef1da6138476883e30866208c3e6810d004603147649175042648b418084e51daa0df619882af1fe90cb6b398ed483df07bc2738ed7060f0894af641ef844a3b74011806d001e07bc765827904fe3b1c7628053043600dc1f883fd2ba907be1128edd004607bc761806d018a042c9189491245a3b241818ec70106085c7d68ecf00d23afc0ec844f06c23b5c1318863239a51ba112c22508aa3b4a112c3071d964f547d68ebf08ce3b5c76188631ffa004626981d70a7208940088e68860f3b0ca7a832d060e3b7a196c4671dae3b0c062959d059e3b4c8108ed4860f118476884671dae3b0c22a8ed31f72408476d861d1da90b3e278830529210a760d08ec0844b075c29c822484cf134c936418fa92a13cc7658441006a512c895415b831e043470c815b1d963b74b3d80d728f5063e0ad8ecb031e3b720fec53f02d23afa0efc1d92cc5063e27580c5031e3b1c13b94d31c31063e18786371e1d056e76e92eb0c6e3b1c2338e1908b23b440208ecd1d8603e493b92111d61056608791d08257386409581591d9601cc76984d91daa01c47638ecd01c6034c2678d2504e63b1419882cf05a64b142e984ad0a2104ae0ad80c502560c14922415b811a008c76a8edd09b25a020acc0712cf504ae70c8ecb04ee3b1c70c812b025f464c7ed412b861e59ea007c033025e3b4c0c78ec1001e133c26f84d9075a3b6a007cec302b2056c76f81df001e3b6c14e81fd02563afc1be811303ae46da0adc00f1db6056414e81fd031e3b040978ed302563afc1be8113004a00ac062815b1d96495476b8ec303ae231c70c949109de3b5404291b682b7099c8018ec682b307f41338ec7025e3b4c0958ebf06fa05641838edf0c464fa47678303259d056607581fd04ce3b1c0078edb025e3b4c0958ebf022602f443192511dae3b2c312830505fe056c76f8ec90f2e188c0ac430783fa099c763812b1d7e0df4089831106163b3c76481e306c248fa0fec2671d8e003c76d812f1da604ac75f80c50a723b640fe886324a20a7476b8ecb01d6173c312830505fe16dc76f8ec90c463f8c327832c83fb04ac75f863104ce3b1c3168ecf03fa0c0c1888ecb20063b7a0fec30702563afc1338ec70a763b343168ecf025e3b4c29c8ed9031e3b04033837d018a1dec3e6825903fa3b2c1e7935507823b241b791f7055e0cba0fec27703f918b60958ebf04ce3b1c1b0853b82563afc1be8113184a0c1e0078edb031e3b0401980851daa13bc18343ad9daa0c1e2bd849684cf3b0c133800f1db60c1c764830f1dbe020c1be83011d9649440958ebf00ce0c3476781e30f0620d419687790f6203ac06283c503c61dfc2db432d831e3b040978ed30ac615ec4738ed4853b009401580c501de218c07684e91dad003e018800f1d8e46c4767800f1d8e0a74765925102563afc0f2812f1da614fc018826b2cca46ba007c12b1d7e003c1b0862d1d9d003e1968ecb025e3b4c1d68edf0c4614ec0958ebf03ca14fc1be81130c72003c8e4462d9d860cb4765812f1da60eb476f86230a76063c760812b1d7e0df40898ecd079e4d5476480830c5a03e4a408e188c5b079429f91b68a7704bc769812b1d7e044c17f83031d923b3c1b0862d1f5d0eb61968ecb02563afc0f2812f1da614fc1be8113060a1f448db81df831e3b0401980310106021476481df1da90cb60958ebf03ca04bc769853f06fa044c9288ec320063b7c8db803101063b247b3818f1d8204bc769812b1d7e044c1b783831d9e0d847d791ef0759077e27882ad033e125a0c7c12f1da604ac75f837d0102077c7659251031e3b6c26f939a831f063c767832d241907f60b88e18831f077c76581fd1d8e04ac75f8361031d077e1968edf03fa3b1c0958ebf03ba02040978ed306fa044c012802b018a0c143e881df01da043c76b84d32736309476d83610e6e3b3a0efc32d1dbe04ac75f81dd010204bc769806706fa133c27884f70f063b5476d882b07d614fc218418f831e49440fe8ec70c5e04bc76980250056031426784d301da3b5c086924e831f49441968edf03fa3b1c0958ebf03ba04bc7698113006603ac188830b1d9e3b241b0837103be18bc0c784d90a750cb60fe8ec702563afc3ca87a11d96494419686471c320d8431d8ece8f431e54075812f1da607f4763862302563afc0ee8113018a0bfc1818ec91d9e085cb2a837106c2411c29c88e50c8e3b6c76c87bb10c61e7476b9465031d1e560978ed303fa3b1c311812b1d7e) (ReplayFast.packedGroup 6 0x2e72169c32328910a7608d927c84cb1454206852c84b71b74b0542258d06253210bc1212af907be07f83fc831f0e641ed415b82b642a415a904482b70adc1599034829f1c54a8e412b89624cc4010953081bf040496440cd87ca4dd2062c0592a2501861b6870302e9003e03081ef1c32003c76382ed05f20bcc1398ecb1d9e3b247628ecd079e5232007c061019a003c76782ef042e3b2a007c061019a003a030c0611d9607bc70c82771d8e018476580df03de38640a78fda80c3037c0958ed300c2036406b80d1018a043cb3b8ed71dbe13440ad8ed51d8e0fe49c2928b1db9056e0958ed309aa135c76d8edf0c8a063a095c1ef09a6138426f8ed71dbe04ac76d414f8436018406b81ef1c3209a40a78ecb05063b7489c8637288e3b4a0a7c06101ae031408796771dae3b7c26986451da5037e06f815b1d8e003e0078ebf00c203bc06b81ef1c3246bc13691951d8a09f41408ecb1dba043c31e8ed71d863b4c0a788c682b7037c0078ebf00c203bc06c80d701a207bc70c806504ee4e147658edd1d9a043c1e78ed71d86075c11287790efa1d94412920f02b63b440048005184a097445f84471da50896041808120c9056e03080ef03de01dc70c40df801e3afc03080ef03de38640328ecf03c6056c76582251d8e0d8413d82731dba037c762422582b63b2c767821783de38648ed8ec5007e01840078ebf021e3b5c0f180ef00ca570c76494090ed2597a0adc1ef1c3209f413b815b1d8a086c763415b80c2035c0f78e1904ee4bfa06fc0df0ef230943b292ba81bf01840078ebf01de07bc70c8083001a3b240aa947f227e3b443b5920e801f003c062815c80c3018406f8ec703de493a097c5750345037e03080df061e3b7c88b80df061e3b7c03090052d0207bc70c812f00c2523c7ed412f81be0c3c76f806104ca07bc70c827d1d8a4d8c9c98ed081bf01840f7812f1c31018676582251dba037c0308ec70c7a5252030c15b1dae3b2c06f8073018a085c03084d709a23b7c76a8305011a03b2030c2171d9a3b2c06f8073018a018476f8305248603b448583cf2cb901867658061053a3b24179815b1dae218c0f78e1900ca0b4c041877d239a3f8c10b80df00e6003c062825b1daa0234076830305f63b3a12dcecb00c20a7476482f302b63b5c43181ef1c32019416980830f06201c12d42d39d9a3b2c95590be842f0a74764821705e607bc70c815b1dae218c76580df00ca03ac26784f309da13d476d8ed51dbe3c8404187810fa60df214ec1ef1c3209cc2bb415b9d96089476e844d01bf01841128edd1da6037c0ad8edf08b23b441f181ef1c321164768804109c210cc415876d26cd07f63418a6e81bf037c7698061018a3b5c0fe8ed5053a3b240459231245a3b1c169806f1d7e07bc70c8631227a0be4196429d9da601840f78e191dae07f476a8307075a3b1c179829d227a3f6475f43ad81be0314038830111f90c1e0fe8ed51da63b5c18391e71d8d0c1e03081ef1c32488441187cd042e0bcc89e92431dbe42fc7fa8303241507f67698ed709a607bc70c886301be019400780c5011a48b476381fd05a63b2419a924306063b7c76790bf2812473447282fb86c24f3a169c0c5279a48c20fec0df018a02349168ec71da6134c431806103de386403281fd1dbe0c14076802700de3afc14e8ec9055a0edc3218ece853b134c0f78e1910c6019476683cf1d9e42fc1b09409239a3f8a0fec4d303de3864431806100ca0bec1398ec51d9a0f3c7618ecf03b214ec76494592812209493740df9da603ac0fe8335244e133c030822503de386414e8ec71d8603e406f8ed7060e3b7c27b84f105a63b6c76a8825010a4e5c196d3ef1d9d0c1e0f78e1905f609cc7628ecd058a0f3c76490bf23e244f419640df83de386476180f9099e03ac07280df00ca003c062815b248a13944538edf1db63b540ed80850efa2094ac7939e85a707bc70c815b09e21a4476b429da44e1c8c38f8227ab86476c17241fd9da603ac19884cf01d607bc70c8065001e031415781fd0e420cd416482d31d923b14041821304e63b1c76683cf1d86074476780f903b20bd43c0949523c61f4c21c8297053907f607583351a4a0f4c7664061860e3b1c03092431dbe188c76983071d8e089476e806124863b7c17d844d088e3b5c76881fd018a01cc9188ec90c2a56fc76b84d710c607bc70c8ed51ec20f943398487273a20c20fec4f309da3b6c76a8085044d01861838ec7044a3b740f78e1900c24acc1988edf05d20c0c17f86231da6111c7688041044a3b740f78e19089a3b5c43184d728b24d9a030c3071d8e18541128edd018a0ca41d68ed703fa3b4c03980611d92020c17982271db613cc72780ec844f111c76881ef1c323c843074061844a3b74223807303de003c06282c52462018421d8227227507f611283071d8e0eb430a88031db607f4220967e83fb3b5c269842b10c6089476e81ef1c3209cc7628609058a3b442368ec907c6020c9f78ecf272e209476681fd086111069f79520875b3b740ad8edf0c465a02183c61529290b8618282e0844b07bc70c827b050259c476341ef875a185431281ef0c5a3b2a0f7c62503de3b7c1128edd004601b406284411dae13ac1834441844a500a1d6c2251dba18741d68ed3044a3b742208ec70c3618b413c8eca8c5b)))) (q (q (ReplayFast.packedGroup 6 0x2f1e084964a977301b46094bb1872a55525cfc3972ae92dee36e87e6964b1bd4a6a4ad7803a527253bc6df22a128062c78b7a93c31634a0c475d87221d724cec5b52ac9266e36c86df17b90df62bd837c9013016c404499781e659822e2c1dd2c21151e1599614837b07ac9b5412f83da04840de812e8a5b0c2c98d451d8b1e19fc284842109850c36186826c89ff10342a89328847f13fc2e2823f0a5a147211fc23f17c638645d881f917d2265c2a345c5940217145f8823f17c62f1c2a88e19176213ec4cb95b7177223443af92a889ff17145f8823f17c62f1c2a88e19176213fc10089970b9114b62e28bf1047e2f8c5e385510db22f4c70c8bb1047e2f8c5e389970a8e07fc56b899b133a17145f8823f17c62f1c2a88a0114ee2fb438088cb10921a04745852c933728042e28bf1047e2f8c5e385510db238645d88b2502324c8c3878b9f0d6e1ffc1d0828f06e9265e50085c517e208fc5f18bc70aa2537228eca010b8a2fc411f8be3178e15444cb899b0ef61dc428e8be929ba151e53b8bed0b8a2fc411f8be3178e15444f0854697d317145f8823f17c62f1c2a886d917a753dc5f4451d8b8a2fc411f8be3178e154470c8bb10a3a522a5dcca010b8a2fc411f8be32a2e2f1a28ece19176208fc5f181ff15ae29dc5f68a010b8a2fc45e385510db213f45dc94ff17d21474a74870094ef08fc5f185c517e22f1c2a88a0114ee55fc4654b1786321a3c3514a018b8a3ac22bbc5e304ca1954a8385768b8b1d0c11f8be30b8a2ee427e8bc70b8a2ee45e98e19176215848bb86530cde2fa4191956d140117162e28d05162e1b840484e2f9cc20462682c67f0cde108430586c92705171656b8d050ac245dc11f8be31c322ec40ff8be90db62f4c32983230b8a0e7488c4d058cde34125e9ce2f17a5398634190729c5f08fc5f1854b178d386675f93eb17e1301636986cb2bba15e48a74a4d8bc617ac5264bdb8bf219c25ccc7471e2927563a3839113a926663778e8c8e0b19b466a4547a9fe2ee228ecbe909f210140d4941f25222c9411c831d1c310d8e28a86e90aa21bfc54b88cb1192234c4248853110215a49fd85450a3a170c02581d7028604043c49262868f11d493c8472847f2f4c75f8bf118522fb43768e612b5619bc5f485e30db626643828ad71c5e165c4cb8c0517322ec419185ab193a2f6c9a28519046208fc762918311b60d8cad7892710aa0e941d3917103f60d1c2a3869121d53b166718be89cc33afc3798bf093333afc5f88e611d7e2fc432995aa8e0b3afc5f886f31d9a2664390870493333b347638bb11d962e7c71785ab17b616444cc8b251d8a0732766ce2f0b562f6c2cb817d04b62f1a765cebf17e21b842c8839524ce26645e286851d931bcc3a4866f2b4d266675f8bf10dc216444cc92669d8f3afc5f88b6b8de63012382c5911d7e2fc43a486e10e4a3b1c592859107320e545d88b9f16d62f6c764813317b62f4c28c87050a9225345e347059d7e2fc4382839f17313b261cc8bb1072a2e7c59281c71d8b023c7624b6b8b5638ba382c7490e0a177c32984f916d53b1671785971d8a2f1a763c5911d7e2fc43a486e122293b1636e825b149e0dc49c0432d8e9a16441cc934706593b0e2c792669d83060c5a74ebf97a61ba49d84ebda6fe1bf275cc51727ba56d42b64eb18cce2fc2745c405139939a62c885d89cc31bd432e8bec9cb31a0c4914e558bc64582727c6e327f938be5e386dd1c5e2fc446188cd1f7e2e62717cbc70dba1bcca90839d230630145d8499d8a2a2f4a4ccc68117d21c8438f871313322674614855b2b9a2fb42ec84f90a1e141c32a85b11c5e5634b294e2f8d022fa436d94bf1761132e3369126836704fc0d9448d8b1619fc246841f0995389e04c8e19a1fa0b0a2fbc5f70559349632e93029a4716442ef4b5baaba527a5a4d06106e241d253dc47d169219da53ac5e30aed253636e8a7a917306ac1eb45c5a20e548434385970d4622e42e249078db2478247ec39d0e8123a619d8e2f0f860a12473c23d10c523961a188bc91c722cc463c88b22c1229e02384132bb20272431c6df118a1c3c44687ed10c521e612188890fca218e60f8600906b153c88048338a9e50da132c54b04c920a626988c6900f075c10248038dee16bc3498738819b137406647d1861a4ab22a9c4cd0b16125c26240c18aa6216c41688210f6a10c406580c104091ef626f85bd0a6610c451f85528f771bdc39e47a589ca12423d0c49b23fd1e5e94091cb24ed1e56946919b24fd1e0e08b87868f03136c9bc477f839a01540e5475780b6015c0e74691810a241a33cc2912c09193e33c93c906e9191e09081a28c870154a9b463b80aa02ca31cc19927ae4e54b0041fd8d8207f2318c6310c7239641398ffe8c7309f41388e568c633fe472a82771fed18be02380f3035a4dcc0c5462d89fa1a82312d56f24cd187636f91188c1f183c30e8b5b0c4a16fc92b4625a05e09ec73b461d94ea0a0413a8e8b0b7e3a1a307c60f1ff6416c2df90588c1f183c30e8273201a16fc850461d9cc216fc75e460f9d72426a2bbc40d0bfd11061cd81ca887750f41c34439811a01c4187954887fb1394258849482b7056c7998f1b05623cba1d6c50922450df60f68b90865b1d341cc83d8860f0e641c881a085f71a0430842ed847a) (q (ReplayFast.packedGroup 6 0x1b413e82711d1118063738600942f1a2411f4a1591121f9460f88368c031a2475e411d84c23c3c08e860121e6297a08ed1c1023920d619d8a2a823b20d408e860101c6034c038897714be43cc382833514a22954835499187362642509c5111ebd180608e8600932302bc34182e68c03284c300826101c6034c039807100de01b419a836d0ac2285461481750266285c4c8825d1f3a14e4833499193222dec4fa4a1780e201b400c80271d4241b4139827b20824fd48614a13906a284407180d314e20cd48bb897d00e20064013866d0cde29ac534825120d528462b08a70823b0c8c08e49bd8e8a5302479d19d0b8920ce0a581748ec315343b090d68c0318041b682608c0320cc61489d112c60474a00865d21e6273c11e85e3193a180241acf0f04c120ce4de88330ac2277450e84a6906701bc0368175026626dc4de84a70a964d0c428884f0fda234ca1b89dd12c60d6c87993f284c3098441a894b094e290441988cb0fca01bc0368173026625dc4fa89b6906b20d4130c26111e6268450884a7129715744a54a11942223cc4be4a118a2a1544a1b88cb1092476429748f380de01b484888f29357450454b496d83b60812479c26111e6252e037806d02f123ce2a494ad14e21574253934310a21fb44fa89dc906b098452f45698ad22992130d1210abe285208ec11d01c6034c038806d0032009c41a8a2304c2455241ac8351436047407180d300e201b419a894b1d6e232c11687e51356553c4b64835906a23ca506c6eb1d7923ce08e80e301a601c403683351ca120d607180d30032009c335833504a20474038806d1d6d189e34486a0823b04748b345e980e201b475d411d9422047450a855b2a5e285c6148a1b01c6034c19a85e90b56284c28c896d0bc61b6c41b88872ac226aa2f4ca150ab654bc038806d0032009c128940b208639dc13b902e823b038c08e8a230b2e52d40728697023a1c14511411d8b2e047450d86f70bd2189c3358a17143e23cc3438a930e8a129c508940b106923ce08e8a1b0c4e19ac50b86f70bd21794508807100de01b437491031d7a09f413894b10a7e38fa313c11d14361bdc2f4807300e201bc036864b238e19343438a170bc228443748e49220609f475e45e980e601c43298661238e285a08ec11d0d12287a08ec61527ee1b9c32d86fd11a21d7c44c88cb109223cc0378063142245d4253862d0a9e28342b493fb00963ed408e8fb708c63eca08ed3fb0a7e047431385e914993ed6039806f1f6945d60398a110dce196c37e88d10ebe232c424806d0aba1a8427c846d080a283486bc54d27f53ed686b853f1f69459e7878a22a07b017481e515d8db653ca8a8c6d5070a57fa8a0c6e90dd626f27b5d58d28e53b4e1848ed29e231084b2b4aa196f60d5c35e94f0915f349445786a294b7296c99b8ca89207240c5504ee79dce06bc0d68f6a9dcf003c0d58f109207240c0d881ab1dcd44ee388871d07bd438e3f082baa03f407c2e090e2a27354241e0512b8942011c1f182672c9e1052893c07f010a3bda1c7c38f2321448e2708436a22f0e4c1c351158cc6326a87ec4d1093a14048f4809e8c0f523c87e86068f7b14ac3de50fda1fa523a86dd0db0b6d105e295804b082d43f602990fc906b1ba441a510b8e8a2cd2880c6d50a4b149429180368c0f181c10d805304a217c4aea50fd8436469a86dc7450e75181e23084490436014c8d7948f061e493430395c6a17f179c34486749f9b1d142ec4f939f963abc30844c189824c027c8c05704a13e2e7c581d503ba3e427c5d2971f153e3e7e68f9303aa3e3a7e6c1dd03ae3f3221dc6df027e50ea1c7c43b071d42a627884929417022c505509581024802846c1eb0702289a37dd3ed0df541961db905f87220e1a80dd05f20ca406a839c06700d23e9a832c5bb2039417e2de901ca0b713849785059838e07442c690c0a08f45042e2503581060bac3be50219d7e48cc99750158e8e0edc0c75005a3ba0a2a801c6cd0da2192258bc23d1c5a1964ad0494187362c1457d851515b20e4c574833d0dbe24a4496839715de400c58786ed0e1e231488588130fda1d7c2f485eb0646503432e95510d461874355913502022c5c26b83a31281400e1cd8ad92006239c586500387260e6c5748ad90e423ffe3a58fb89ffb13c486748e78cc6239a4d7c1831dae24e42de89af0fc53fee9e993dc9ff30e7c95c8a869fef07b40d24ff1864656127f1c4fd0d553f6e36c94289fb315449ee4fad8bc23eb24a5c6e712953ee63358ea49f5f17c417d4edd81ee3b727d6c40505f53cce202822d05f53cbe1b681769e43021c16e4ed7830604fc76b4b8f8bea2e3a5dac183176a1fd278dc1830a2e3c6a76fcedf0f693c6ead183769e1f1be41b64edf8f26171276ec49d09a246fa76dd34127b93b661cf83768c0719843014b81867a08f45c04ed7a2ce06ca76ad4c30f510bd617c82f520c13b4e36686c70da608aa768c1292ce93b3e24e88b6932f07544cb4ecd83aa48da765c0410f2d004608080109d8f020cb144ad780622b5a762c27727313afe26c941c9d63126cb374e698e9a39a2746c50f0bb907f62c781fc9c33134c94f42cf811a0b3a682c10f2569304e07892bc97e31574b1d4bed89ca4cf25f4c53328692f8e0d592e090071d144014bd380fe578a0d3c1e9034d) (ReplayFast.packedGroup 6 0x245c37487010a2a26ac46588c91092214c9a18545007a57ba1e9c3d31256245c374915887a7170c43e887f109223343808a5f14e2535c4d04275823a1d1c1e180e100e201b401285972bba1cf40d083cf079a18c4503803d0b7e076c231900b205606ac1398fd2841b04743a3875b017a097c12584a701c6034c0148019124205bc257827502020f4c390820d0d220cc42d4ce4f0d0610a21e9c07100da0f4c1e685a90e4a340c68588f184e2341a2d4c11d01c60384069806d004a00640138397060e0e442d443d3823a01cc038806f00da0f4c1e78d0f19f6341c67e8d1503c60be41b0811509a623c4612420d8e42047407180e101a601b40128019004e0f6c1e683b7034208342d4c0b1054a38742d488f8841b038401281a10e42034c03680191c9e1a0ca36820c8d2304741e180e301a601c403683cf06620abc34182d71f4224c40eb86911c66517c7114931823a0f0c037806d1c5638f47218e1b00920764a2e4691823a0f0c03681d706c238dc7568e6b1c520134a2e44af823a129c07180d300e201bc03684af1c76395c680863107a60f3c72e86910661248612587c780de01b4012801928351d6e0ad874702391a461b086831f41097e125825e8c4b551c4be44ffa8e257c2257c11d00e201b472f8d0104be118c6e283af07a6396a13ac24b017a009400c825f029609d21d7c0e501c6034c2318457075d09d608e874701ca038c069807100de01b40b9815b04ea341c743846308ae281c1e983af897e12bc19892e50a2109d608e80e501c6034c038806d075e118c50383310a221a0c8a38d0304ea347a1d7c11d078601bc0368e391c8e39cc0eb811504e23a7c1e78eb305f20d8496f91ef075d09660d881ab212e09dc776424b823a0e643a382591342092c50184ff154e180611e834a89ff393c4ae8287846e0d2a125c25914be047405e874702b618940a984a72bba13fca5d824a84b3189408e80bd0e8e054c12c95dd050e13fe07280e102de505a143c15b14ce092a12cc11d017a1d1c0ad862502a60e640d4914114ce1bfc46588d10fee1f1c3af824b02de264c0e8817d126209640578e4f050e0f3c39d868712410a1e00c8029085201c40368a070c620f34231807100da281c32980bd094e03940718029004e19c430a82ad09260a1c300897712e613fc4c64601847a3e944fb428780e201b45038653141a01bc031898b050e399ca278e731c7a39c4736810309a6099c0eb80850eb5096608e839903a21d1c0ad81a901c6034c038806f00da018c00c8027054a02d449b83cf140e18c450683cd0ca6117423189750e4a19fc25c86010ce2254c30a898b050e399ca278e731c7a39c473682590206075c08a804b0d21262e08e83c300de03e401e900b2bde032c9788f9892eb01c403686e312a6340c4a5cd8504ee361a49bc11d0e8e47f2498c11d073207443a3815301c6034c1ce873b07b61a1c1988921862604741cc80e501a601cc036802900320b5c05787250a221b8c21495c908dd092e08e83990352039407180d3124224c4392839d07b60cc434080911425056e00c802702b6092a498c11d078601c40378937126240b47d19009007e57ba49bc11d00da3ad473a83cf14363a82498c27304ee412c1e79040924301c40368019004e4bd447fcd1b1b5609cc6c94625823a02f43a38399094e01c4037806d0032009c0bc9475289a05cc2a4839d026622b4312872525ea362468682731b41189608e839907be50ac16b81cd02fa18944c589b6915b268452f8a7111ee280a312d0f511961fdc4c589771f4a27a21e6c07100da0f343128e3304e238d2312c27304fa3dd2106c92b124258f447f415b823a0e5c00c802725ea504205ec0bd13ba1894482815b139e27744b1820d047a28d2300c9cf0cce24dca5c896282b704742c883990cce1d3407180d30032009c37187250d0219fc1988937016a275c153831d2abe180445689d10cd6056a312c1a9004a00640a5820c879b01c40368f6f1c6209dc7b8420d8aba3caa103cf75288238d205ec11d0e9a01c40368019004e252c2ae8f2b152604cc31283cf079a02f43718a6b0e3e1a042ef824b09f2281c3298c0d1342081c37589da840f0c7449840bd8aba2a4c3128737023a0edc4a583cd079e039401485ab0e9a280424885b90786038c069807300e201b400c802704a2281c31886710c2a509415686c314d61a1416e80b30352283405e87b5104a579c4ba902920d209f474240bd841a02f41034a0d80e601c4036902727fe3a6c1388e6e8c4b157454985ab023a252c54b80e501c2189455c942b07a2283486d86c114d60b5c7c4825e9573157408e874d031e097a506c313141929ae08e874d0ba629aa506c55d15261cc4343811d0e9a038c03980711eda283433591c6941b157454985ab023a1d345008a971419189654985ab023a1d3450080e1004a0e441ed83132856307c39d86871572445c1c586c70c4a1a045064ab9823a1d3460f873b0d0e0c4c07180d30a760b247b68fb9141b3c4c3298ab9141a297c51c8a8116622a9a55cca0d1571307e08e839101c2009436686c120ca453c1648624952f165c549c11d1cd2097a535c55d1a46097a2b4d3dd0ad129a61398f9c94ab1a2429a4a4d89a610c232dc65b0c0128ae2b184909447158c0c54a1f839612240e34a1b80e2))) (q (ReplayFast.packedGroup 6 0x1cec0f685aa94930424aa24a458dc619fc7614a4182de0f6251cc39b1c9d28d674992990e7128c620f965694531fdc50dc39707b5284e2c8874d22bd273e38989ce94231a0453748d58d022352506c30125b5282e06b80eb0a2116b62d685da940f1544524460b8046194c37d88c90c15197e32f8a070a9e282a32fc5510a9a197c6654a0b8cbe32d2503c65f194d280e620854f188527ee2248607238d27dea958af893e304fc4a649ed8b121c924f4c26f27460b7a4f1c01d016927763bf80b52c01276e01a82a493af10149fd49d185be3e4417149cf8e3e177a4e4c43f0c95270e0f980ec936f13dc18280ec936305ac23a49638aba1d144b185450bbd02f62c480bc934f1d142c889a6935f16c42a249ab8e8a16442ae89a791fa258c2a249a189ee23424cac6950d2603b24c6c4fd13f5262e3ad88529313163c2ef4983873625f60578593039925de3a6818e865b4edc1968e6886a3164c1a849758db64f1a4b9cb79292d258e2d885d892bb3db439d4957910e226c6574953a02a0edcb2e89532c0206443fb495385ae40524a1d2e307b124de74787ee92631cec18283da925716c434b873e92434644b004919a662177a3acc5af0b620ee43ac49178b621fda488d10904aa1d0213ac39b04e9242692d82de920b07ac0e545aba1ee068c1a791628acb39a447e85b10ac903862d580e091fb164421648f9820e02da476c39d0c39006600c8a0a91cb00647b548e380324402404c0191011235600c8b8e837b00640de432d80320cb2469c0192371031600c80c482b300640ac48d1803258d2466c0192711232600c8956915b00647ae487f80325882429c0192a191fde00c8a308fdf0064ac647c780322ec23d0c01919591d8600c95128eb700648734505803214123acc0192449142e00c850a8e030064af946ff803257f237dc01913291b9e00c92308d2300649b5462580324e1a2f4c019231916a600c92a48ad30064953456580324912076c01901d9151600c90f8806f006401b4543a30256ca297c89d1129149e0ff940c8a4b230c8b284ff93ea12be0999350894f07fc86c442d8e8a177a211c13f11ed0f4e341914687a31a1c47e43cd80321bdc4018f5c875f26bc76d436b847a178c19d956129d90d8e1ce8fa486130ab47b383090e750d461cd80af2676073c23b95c4860f165c887425f84be4f9213ac683015e0b92130c75f13921a8a12fd0e31121096634380da849711f452d420d8a2a24d20fbc4fd219905fe04781c682b70e542168cc482a71b4c662411d872a4ee2072c3952631038e67188b081c357743658589211d034e471862c817b16ac7e6407380324c7455a82a10a4901c61c181a480df043c9164019823a00641b5826080db0f8c20940298a2a2532013c74d07b100963ec862d0b2e1a1ca844019817a006401284ff0b1a00a4a8f8026805327744d08a5f1256034c5384027a2824c5a012c0bd023a129c1e18025134225dc4b189830aa243d446588d3109222047ec897d08461664ad981ab06c5009605e8019094e01bc036802514be2a0401387e30fd645c44278881005204cc09f892b0b2628e40ba8549142251ac2cc93488053297c28b94bd0a5d009e08e8025017a054c07280e1004e1fd40148a02804f00944ee8a5f213e24ac013887d0032164c51c8a81017a129c037806d026605d42a48c611421009e01280190b2628e45408a5f017a547c253806f00da21244338027026605d42a48a1128d643b42cc87a0804f212405e84a7268629c2012d51f00321c6c38a80bd094e038c03880271f7e00945228a290aa2551c48c4027936e26c42a895470b262412012c0bd00321c5438d951f00e6038c03881530e461c7c25388cb0fca056c01391d5004a08b411e86eb0dce273c7dc89d082b7047407280e1005316dcaee402793d2278c2a895470b262422012c8cb0fca054c012802706de0cf4a1391d506a208b446587f71192047407280e1005200942db85270e7a1b541ce83cf0bc20dd43ac828d05be2da2071c153023a00a401280270b2e299c39e95dd0a4e45041ce83510dfe1b5446585e102b6038c19e856482b7270c5228a6513e214544724071823a006405e84990b2a01cc0a9871b0e461c5438f80e501c201c40368029004a009c2db852709fe450439e95dd0dfe0e741e78351119617a475186d50fee05bc2f0905925ae038c19e837513121bea071c9e9134e27b428a8a6c80e7006405e84a700e60474037806d02e6513409988ac81a7145409f955680e7299c08e91410dfe232c424806f00da1f1c0b9944d0b1a04cc2b4897711aa27a2031c4d325e1006610680bd09fe092c253811d01c2034c038806d004a0064490825f02de054c3a3815b04ea018c1cb830707a202c41e6863102fe09642574063823a02f412f874702b6083407180d300e601c403680290032018c329817f04f60a046c28725075e0cc42d4846e80c702f4253824b041a248412f816f023a054c3a3815b04ea13fc1e984af00c629c43128a4080c7018c52f89dd134204fca6640638e02232c3f28063136e25dcadd8e4b128608f47278a5080c71c0446488530fde234444c88cb10921ba48ab81f701fa018c28a95470ec24d0c2a188ed12c601041f19643026e134c3b2876925e21d3c12e85eb068a0d94a379160895f04741e1892b1222) (q (ReplayFast.packedGroup 6 0x1d64194856492ef00d4a724759a76e39a44bb80bd202a1d624eec7f52b6a3e92490c9dd1242464279dc24d15012b6e79386231e7519863308adaa11f205492e506f8066068a835cac5260211b272ac7452b3d148e32c8e54891f148c24745ad8e9a16b2834c591039528a60688a2892a71c7c4a949fb88c227ea2b2d3b70ac90dae36f836aa037165c80d462f83aa18ba833c1d10242430282cc6971eda13c427b86cb2619412e1cc8cad1482557a821c96708d52a064d3866715022b6e8e98adaa08308f425e502f83a616da48bc747076e2e64194902f122e3db497587310bb9245e1db965d122d2a065408906922f200c48b8adea05f0edcb2e8747137a1cfc49585af0fed40b68ef8fbea0570c747134b99876e2e62814c31d0585400e287807b02213f6e18883da9fb359648194e3587324ee2714c39b1c511ca639482a6981703dc87e4ae58a2a24da570d0271d0639ba4f1c61108c21832490c9e3124127762c8839913b92b369d28f92924316445c78920934f38d456686b7276e199c57094a9120e15243728a2d134d1f1e212841d0f8d2b8e364895c95c31b8c5094acd8cce4f1471a8acd120e1ba46054acd959a199c7ec8adbac06241a566c6670db22b945668adb15c22b044618907046e55aa570c6b70dc60e5c34089ed15c211f47e993e715c53f6609f8fda9fa71a047dc4531827e14c484f49b38cd626ca7ddc5b101d93ede39182e68ebb07b407642a385461d724f6c74d13d93ed6646809916c915f6965857d04493ece5c6918e9f4313ac274873e9e2f128424d8f1693cb0df44f24e83a04e50c47414afd86462bf27cecc9b19c211f467a49c98d2627224abc95727c93b4e6298c450a963122106ccb919da33c46678ed304193e0e32e8cee9f03198c65f4f7590fa22c40124f719ec2314219bc057066d2a1e42f87f1150d2cd63a383b91669251e1a189469edf11f42974afd863a2d2a57bc66318a92bd657e8af50a322bda7b5cb6516da152c5be4d6d8de235b253dc5e7030629ea297c9b50a5e34927b0cfbf2ac634927afc5150a9655627aed53919293c3e7878c149ea7543c65f4f0f9e1e308257ec5170a2a2bf27a5cf4b18421bb461b4f4b8dde1bc466b4f3daa0232da795ccd919e2152c6614f1399da2c340ff8c829e1f152c6164f0782ba05d2779cb0915f6152c582492b8e8e039c07483bb12553b6e1a189269da732e42068c949d7b1a249d64ebb995632c49248cb89d6b45c48754eb38a2e443a756d36d11853a8e00f80b0999b33341a34ea199a632fc9a18cec9d3f11f4a4c4e9b99ae33042a58cee9d273bcc7a9800e861f09a4a55830e9d1f0e7c59d4e898c86177a12ad10904aa1cea0c9c5b50325280e44988da8aa3280c2a68551188d0f1e42f870f10161ffc1e34e8781322552742c55d0e461c5cb1c4e77a0de5382130c65504c139d60108035011a238c24a4e73a4a60b7a247c5b3091d39c628a95589cdb10bc1b08ef09cd7397c70f4e339ec23e0c7c04e319c6209c47194e6789ea542254bc7ef152d397e4818273085d185e30b86190c36432a30bd0790c2e421272ed1e323620f6a72dd3f9280e39d413b9040891f123c2c34e578a7e20a2725c0f101f23c1a15ad0231e3e0ad48304a7194e20f62724c4a1116d323e1628c8e9c8f00f401d800e9c8703e41054e3ba39e1aaa71cc7c3051538de2cb95089c5316347274ab98936128479e430f861e1cea35bc667278a38d471494a9120e1ba435b8ab92c060d7c6054e29920e1be4714960302663f6a71ace1b1c574f145334ca98116021c9e14c8b8b1a06642004c898dc61a040174351a7ba51ac0998350977b022c04382e48f9f4c54654930b05ee1f3a553c39f23ad14766448c8a875b19fc2ae94ff0842147428483ad2b7e46f4236454f954e2ef42a78bc09c5316442ae8f2f26b2072c0e38717140217642ef81f1091200740ae46fb8df60bea711c40d0495387611e954e9c37199ca544b41863a2d026e2c2e52a360b9a691c25d175d1d86a0f87610449310e11e823916291f5641587d4833703c4621402b8056066a2d6c5890b592a3e36f885e926f1b7c547491f876e24da039c91f00e532be1cb92708a8f03c42a345a789aa169a60fc101183d20a607c8828995b1d34691407183d601c2072c58d01c92b5e0198ad6946317cc5184ca78102449a630c37f1da518e62c686389887011c96045a383c2168a620c0ff285d037e0ed80de8b4f076c2d34c258dbe558260fc4d32541233640288cc90a757e442949f793ee1544aa14c1b8d2623922edc5050bb518961df83bd0c4930661df8f790f75301e3a38bb1876e25725c7c5912abe0484b004351880a0d425bcc7130e2e0b7a52bc74514ad0cde168833694e305e4538967496d31574598c74d0bbd2be63a68a0095bf1d1c1db87ba94cf2b7c5338c0e95bf15442a78c0a95bb165c4564ab995ba153456f4aa78aa254ea54bcc0707b50f36283850f0fde0f342d8910b0a892a4e27484eb22712a0637486eb183529c60bd811f02f129b636986cd215a400a535c5512b25299e2a68c1894cb11cc23a843d0851066e1c98033003a214c37f829f033603b2217cf4b212e10bc7dd4a5f86864f2a52dd54d2a21294628b93de9317016c01b475d8722262a2d5c33b06bd03861c8874d0dee0edc3ae80e12bba) (ReplayFast.packedGroup 6 0x25f40908089015e1b8c1158ef3083e123499d9033070a540c9b2422ba6a20e6c4be8121011208544c8822b084e232417d841f006e0a8427f422b93220bfc1cd897d015a085437181990afa08aa056c6c9015a108417d44ffa3da4642056c4ff26a20e6c4be8121011202bc779841f091a4cec0569503232102b69a8839b12fa0484044824709fe0a7c0c880ac89ff1b249be86cd26a20e6c4be81210112085405782751352091c77991ed0ec2123496591b923210fbe75588dd1e6d0e9e35b8c8718720e7c62c42158b261b8c1e94049809214ec5f740498ff2315c024811917de085467986db009233bc3fc8c5707de327c1d384fd19ee279c4e9808f08fa339466080e5026624da1d3c215225e33ca10ac04919de13fc64f84fd074e1fe462b8119042a0a8414691f719ee2adc2858ce50b1a06642008ad70df5142e470883b08fa128c7d68d6a89ff1fe462b804902320fbe8fb8bef0e1e1fb427f8c36874f2fbc11691f7074d08563fc8c57009204648fb8bef042a09d411683a7aa9630da10ac50b17de0e9c64288ed04290e9e2858323190908560248c9f0ff2315c08c91f719ee33bc1ca838707162fbc368819911c21c3c61b8ce510761fb4aa7847d1e6622a2024cbef15422b8c672839d19ae14643a286df0b221fe462b8395186e3d2c024838902fa08543fc8c5719ee2f14aed8c9e842b28e467b963319e50126550850b190a30dc1d3839d1e962b8c6728cd70a321d143fc81a915621754366873d0b2e0cec36f8c350e1e236c89a910f07de1fb48b883550ada0854024960c95c70e743fc8c5725461b4c6334aa18a163214191861c8ff32a843fc839b0a16321461b8bef0dbe2b8c38f834b045a0f1a571c50b190a2fbc55087f9186e0e7c1cd88d18dbe236c38791c511a11fe62858c85186e0e7c5f78b0f0ff233bc0ff83c910161f9457147f9961e142c6428c370ff23b640c18ce5017b157405e4b87873a1cf439d85970d0e45fc1e286a68ff32fbc3fc916515c744cc3fa4aa1970e0a1c5f749378dba2a82468c7ed13b9142e5f7850b0a772c3c61b833b23dd142e600853b065224dc80a8c56815b1a0c28580ad0ec114ee5718c3717de0cec36f893718ae300455b87471806234406c8cf712ba1b3436086c90dca4c448328e6119ca335c14682a1193e146423e94db0bca33cc3e382fb0a76063a601c74718061b344ae4ae3926e0edc62b493797de24dc5878c37068647ba49bcbef180224dc34086e3072e1b7c3a3915f005e327c6779201073a063c189832909fa0d2c999822d0ca62b8c8385201986e300449b868119820e5c371802f19de457c64f86df0686238427e933f0e1e0d2c89a883b0ebe1ffc11681331f4a4a4c0be828d038e0b7c0478313094a1a9c3398cf6926f33cc67b8cc117de48047a585e5126e221ca7752018a2a335a8fec51914ed47de36f8beea05356ec11b87e9039240a2600cb8717de1b7c6008c36a3e31b7c46151ef86be33028f4c0f9233d479e31b95ac9cdf39bc5734a6994d2396a8f0cbbb046e2d5a8efc57b10e5477627489c282631b3c3688130a2b31b6c8ac50f7a1ee2faa33ac5190ce9476604192b0a3a7449c59351cf849a365c32bc657239d474690b83daa39f58745c14657847a195a3d5c7ab153d457e1cc86e30e8e457a8e6c70f2ad2241a8bed17d0fe9472e32e831d04ba5184add51c986361f728a5c65d22c520de18e87dc8fb71f6c8b288832b9e1aec41b47dd846e0aee15d87dd284d447e191831d16893bce1248247006d391e723807693ef27dc77950f99eba323286ac10104160c6488c503b80d6021426c877ca04f12845edc773103620941f18267082a18545ed500784ce195420a4c4398862eb411b8b4493f727ec4e64bc38cd241c25afcb5f046e2f0a7cbc19927721b1c8a542618d1209827cac67f29a13a0e35090f90ced39be09f8c149ccb1b7ca1d44899a4a54fc4fa42db80ae122486a82db0ba53906162824c9c7f128488f82669c7b134424d913087030e049b2491581062452664c78f104214fc26f8e6528b52e3602080772c8603e48034221971a0882256c4ad199129a65348e411c7a09c474185391c7d38f673785391c793906813827d04ee3e521fdc3fb146929a681d85391f2e29a47204b4186462d028e3c0eb24452b2612e8ac8a383570ca4a82dca37f40cc24851b98606445a8dbc10d0bbd469e1819106a0773a0c81d519d861a1acc883519b919e19427e4d07909be42027abc6df28ed3be62cb88ee9dcf3b9c7e48ee71df23d5a8c7d4ab2896441a835c4f520d54636370918c8ceb166433a518d8e8602428c0c59911dd45068de9140a2eb179c9d6516782fa17a28b1d3b32411457e2c99260a2b31b7436f8bc2a2af30f415d8c86a28358ac0bd5045ac3219c48225139962204fc6615133998204fc587436382fa0d8a893cb65027e2b2a58cc23d1631442e9d786b912e92c7611e82391639440e0c18bdca203060c7d250fd8e261c841ef50f989f211dc92f50f78caa2fba87acbe5294e2f22503c6db22651476503851ca1cf022c04382e2a1c70a84b1250d78d8e0242865d587047d3c860458f209e7b164492540ad8b2602b4a674a6b94d63cf2861c65108a219224d0c747076e300caee89a10e75425e27984f50e7d20264bb8808a123346c46e8d348eb3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c83e84a1183e2104412881b28423d8c7cf815f1eed028603880a120f2054478f863f0ff241dc04f907d0216418c399806b013e41f426984a111524004085906300fe31043b7897c8ff3117c31fc151014241e40389001031b3c7c73f803b013e41f4269854901de262c08887730f3e1ed441888410626304c3b2806d20ee0634280899709321274319cfd70af357dc83d418d80fe027c83e84d300d603bc6cf85b92292158c296849d20f615ec7eb81ad03aa080c0c6877907424462296c0ef01aa515c04e8ebf154101b6609876710321d94410803b09423864a2b802900d905460508105020e39fc831812520ee0a0c22e9082824b041c83181051cfe027c83e907909a603bc06c80d725e2185434e86972109028604f907d08a2420c0508f1f020e02a634f90628143368406c807108a2420c222809f20fa0284831810b200239fc43a8699210a02a439895b0815341dc04f907d0942023c841807101de03546d0863f214a41ec26284d10a0216e48a491550ac615e43338fd719223ea4604862f02a23e7a038c09f20fa420403885bf20010286228809f20fa1a7c8414071a10201c483c80a91e3e400403f806b013e41f426a80ef01b2028406f883d0a02126424e84a1024a41ea050c52d013e41f426a8ab11cfe042c83182ef05d641d48308633108220fc412882f0ee2028483d83eb093a4cbc3c084850a7e3f5c2b18f9f0706069a050c09f20fa03bc06b87f925ee408c10e931b1ece0abc1c1895701411fe624c84a10ff118ce04f907d01de03646d085010d3e126424e90830c6641ea558c52d013e41f426a80ef131621042808499093a128483d87f9a0ee0fcc854452d813e41f426a80ef210a14b4831810b1cfe1fe483d849d0a0221d64c588408ff342142969063021601ac3fc852d20c640040ed810b1cfe027c83e84d501de03643478e3f20ee262c42088750a02169424c8563219d262e3b48c128ff3400403f809f20fa037c3b287f88a5b027c34e907c815301c483c9081013e41f40839063015214b4399c69d210914b6840907b2002076c0839063020a39fc04f907d01b2035c296906105d644f430a86968a5b041c08280d71d6e0b2c98d40c9a1524212054d00103b6041c831806b013e41f426a80ef01b2368405485010d3e1a7424c9083210a18cc83090350a5a209406446339f0e42a4a4286331ce914b606c83e3024b575c83b40c9813e41f408390630d3a421426a80ef0a02126480081db020a39fc06c80d5086222fc29f86151f3e52148308ec710ee16942b1961f092102a680081051cfe027c83e80ef17de041c83180d91b420bbc1789075210a02a42498f870e6639d2054c10720c60bac83082f1210a04140544071a1022ac4038907b01923c7c0838b0f20c502a6054852d1d6d03268408ab100e241ec06487730ed22c3c831810b0ff103268408ab100e241ec1fc80d1019239fc085906320020bc4175908520c242a424c914d25ee515c2c590231eee049410e898a819301c483d80c9013e41f426a80ef18261d943b68871108a140424c911d0ac616924abc1ad1fad01c604f907d09aa3004420883f0ed2206c417877100e2418c083810b0ff23c7a038c09f20fa0bbc17882eb20ea41844ab8f1f00e241dc2238ec51807112473f4071a8664a442b18567035201c47eb49578626041473f8e51013e41f4329844720ee010424d83e51d62105413e89569803027c83e80ef0a02127424d8f1f20ee2b8e0838ae320c52ac604f907d21022ac478f8105020e39fc8318c010d3e2c3c841907b088e38f483b4c019cfe400404f907d01de2fbe0328841107a1da406f800300ed2c3e04f907d0d3a1a7c842966d21052ac6558900095c71a7c55bc44721052ac603f809f20fa420426a8ab101be019403d8e7e9563027c83e80ef0eca20f428084a120ee112495e8e7e95433ddc545c10d20f528c634e906282cf059c7cf4991813e41f406c8499093a575c83d497da8ae05b47bb410d835206b47eb812128c5027e087810d013e367c72884f90ca64f424b9c5bd210123b60ed81d9210222a639b90748ff3304c73f409f821e418c178810d1cfe01940848f1f007601fc80080ef24ee1d9404f908109c6076c3bc409f81de043c08681091e3e400473f803b24ee3adc3b3877120c6035c04f8fd7035a151c04d9061055e4c6a04fc7670ee21d943fc9077021e418c178810d1cfe01940848f1f007601fc80080ef115231043bc907503ae3e7c093809f093e41ec2bd9017034e06a42a3838320c1027e04f809d056606a49c790609153035406b80d109c2137483c907b202215ec28291488ff3043c83182f1021a39fc03281091e3e00ec03f900101de110c83c84e108ae49dc3b2877903ae3e7c08680d5290d1d869ac8f9e8afb1b6c46d453b8f6203ec2e094668a17352c39244ff8dc21d0c717448d863a08e44b9425f863a08e4331825e884f073c146951886f71fd43f191c5067a0e6c13a828d06f605f44be441f8cde17d21f7c4050c0909262c78e8284571a241d342158d22006486d40ad8bce3af2037d351073625f40908089042a02bc0d48499055e17e4056822b04ea26a412482471de623243b091ed238e0f84518841f091a01bc0ac84672676453432886b70cde0db402483ef1516392ca0a88dd1e6908ae05693510736) (ReplayFast.packedGroup 6 0x52bc7eb4385a3564cba1bfc4c524be46f215bc5c120010a962278e7e8453000410fc4e50a21079e51f855483bf17147eb412da47a304a091c6992109027e9df880880071284453400182463c7c0828e7f020e418c00090812002027c83e80ef025a418400182cb1d6d04b60ed85bf09aa3b1c3db94668007048c78f81051cfe019408390630002420480081db013e41f42df84d500061b4436686d301de035c6d08229054a45441bf8fd720ea02043df41238002420480081db013e41f42df84d501de077c28088430f6e08140968f772002048c06a81a9035a18fa0efc09f20fa12844c89076825b027c83e8001210240042df84d501de010c0d8820920ee2644597809c8247158c0ef812d1fae048c78f8151835a4002091c0030ac604b47eb81df035240040d58f7702463bea096c1df0352027c83e80012102135400180d5025a42340d09075070a079c83081511e3e04140838e7f20c6400476385bf078a1edc72141518006077c0d4908d20ea04b406a81a1070a4184000908103ce027c83e84d501de0544831810b1cfe01944c5940882a3000c0ef81a9211a41d4000908103ce027c83e80ef200216fc0a8966283bf077c800400790f6001a104c4a1165e4a420efc0012102076c04f907d0b7e03bc1028151800242040ed809f20fa16fc26a87b1021b21c42d240a180d641e2003c7b904090006001809f20fa03bc800821f000241dc0038e7f171a01043b287670ed61e6c3b887b703be3f5c05092912016081478f85b9020e45248318563078a062c83a811b02a102860868f1f2002077c7eb81ab1eee000c09180a11df5077e0009077013e001c73f8b8d0eca2054050800320fa035409681a3294215e2086c00120ee027c0038e7f171a1d9440a80a12002000c83e80d5035a04347eb907b025a068c2b19432800f02848008003020a3c7c00381ad03623f5c7bb812d018b01440a540a1800241dc0019001043e027c83e80ef035202847eb80c5021604148318f1f2c4e011c250929123161dd43db869d210a1cdc83a83d5078a0bbc504820923761704269907f024b114c83c40c581423f5c0d4800120ee000c800821f013e41f40778e7f171a010496187650ed6402c78f879b0f6e041c10290630b720f148a490750ac63b440c5811b1f3d02860d4800120ee000c800821f0da21b34369809f20fa03bc06b8da1014239fc0328b8d25861da478f8107024a0294053906322a24044830907b09a240d2050c1a9000f000483b80032002087c04f907d01de042c08290631e3e4a443ba87b70d3a421439b924120e900060508e7f0002117c83f4001814239fc0828f1f0216418c0019001043e027c83e80ef01aa170406281a9035a04347eb907b03be289c2688c0b06de0e1400080070b364182062c0a11cfe041478f80032002087c04f907d251a1ee442282b7018a0fc41f9907920f6127460f42b7813e41f48008003043e4a343d987710b82028473f81051e3e042c83180ef2346027415b849d07e641ea10fc1d903ae41d40a8ced11f3d03160828f1f00061b3436980d11b42011402190231eee048c5dc40a1a002027c83e80d500ea1ccc7cf81d7018a41fc2e0821f20f2111c0a8876b0eda1edc42294a5115241ec050810d83620432454c09f20fa1344600421f8a7220a20c6cecd1fad031680087331f3e075c03a80650006027c83e80ef088a41e4269818d020e0164831821f0ed240d4830822911520214040907b1fae04b406248a9800601d4800844520f20634083906300ca1ccc7cf81d7013e41f426980ef00b2087c3b4903520c222a46309074843f01d40018eb702a2087c9b048a980ea40042229079031a041c831809f20fa134c0328c410eca11740a8473380060354094815c856f000c06b80d1055e0adc159902320c2087c02f8701054915e62b1857883bf000c36886cd0da6035c6d082af0566077a2bcd43320f5077e8a8906082a339fc60980a19e3e041c72840718b8248ac93b40038af23c7c04f907d020e418c399809f20fa2a8483c84d30af23c7c050907f02a239fc800810720c601c40ef9277000622a429dc06503b2310429d41df813e41f42bc8f1f014241fc80085c1020e418c03880ef0ed61edc39b81df20e92a8655090770af23c7c04f8ae320f92a86050907f02a239fc2bc8f1f2002027c83e85c1020e418c0388405024a2e343b688450d3a38f4842907b07f24a6431a84748af315e48004a8b89a241ea2bcc1511cfe00ec050907f00e2027c83e85c124ee1d9c3b5876d0ee21edc42289971fae2a8483b8a8b093212742bc4a8b813e41f407780d528ae02742808f7709a22a2a550c1511cfe028483f803b24ee1db442287670ee2027c83e85c100e2035425092911c7a515c550410d821a3dda4abd07b0ac61344847943282a3027c83e815120f2042c296d0630d3e11548414151820a3c7c03f90010216418c050907f00e2027c83e80ef02a241dc2968499093a41ec1f995f523be158c7eb81ad03aa255c5f1818b1eee25f608d883092af134c03585c1235a1e6c06787b106320822296c09f20fa134c80081051e3e028483f8071183e210441f8825105e1dc4a2b8f770a5a002421888758a7220c60af8f9e8a5b041478f900128ae3ddc07780d5013a14b40d487f9835a158c31fc6471fad054680081051e3e)) (q (ReplayFast.packedGroup 6 0x14402d8e6283bf01b40b6844b1cfe41e410f812d265e3c7c4138e511cc644fc0ef91c2843f01b4225907909b205b473f908300ce021403890770a7e420410f81a920020b56274804120f2008c033800101f2075caf7920f25e21d9430b879b0ef21cdc174907501da0e840f693711fad087e036844b20f213640b69083010a0adc3b288212bce185430b873720ea400462092eb20c500167cf806d0a92001429c907902af113c0bc40059f3e41ec038907700da087c2279079265e208c4138771227e17147eb8005035206e48008f1f008e03cca28400580da113c83c932f104e44fc2e28fd700e241dc80081d702ae001416a8499093e2b1478f42d5a65e209c4308823103201c483b83e5204210542b186610c8e155c0f68972843f3e7c83d8e7f043e0adc3b2878f0b8a0f5215bce7f1826394473191c31e3d087e0389077008206a40cd8f1f037240047eb88f324ed077e0dc81de80e301b400080710956087a038d07b00da110c83c845b1cfe115c83f8071178e3c7c0968533056d01c60369001088641e483d845b1cfe115c83f81a900e20ade73b908080e314cc1c2928080db41f4036907f056e01c2054c49d1e3d01c6054907700da41fc83e9001020201c4224846102be41e48418f9f0a72134c00881d705d206243d8942d0d3e0f0c167d48120c50626410878f086200540ab40098202000404395a50c76126425a907b010a13442808841107e1da44179277255e0024811848723860b2c4b490630b5214ec83a407180da01c40bc412f820200ec60987670ed61dc43db809d26f6265c24c863280e3047c03888ab210101c6054907700da41fc83e85bb09aa01c40d4812f1f3e057c73f80fd20024a040c487b50f7214cc3b4884520f2304c9578501088e3c7c8118499066e39420c4c5bb25021ed43db882d22da155c83c8667156d04be03881a920fa01b483f80a920ee079429b81891cfe04bc3c78157200200143cb418980e206a483e80a920ee112483c8733200101c60389000825f14dc0c4812f156e41e2097c5bb025d062607e81e52286332490f4071a0fa01b4054907700e241fc7cf85370b7605e4224846120f2420c664812f90b6199c2ab407183b641f408084d500da41fc2dd80a920ee00040af8e7f00ca046c280849926023c7c03f803b182601c43b283c3098a037a08dc1db020221044218bef0ed21edc60992af1c863c7c18a90232386418a054c06d20fe41f405490810b761354800811b1f3e057c73f96431d961db40d488450c7e44c208dc4d50b7614dc2d3810110ee21ec42187b90a020d9440340a9a00202a47cf81f1253902a683e806d20fe1704080811b0c7e02a47eb812103da52844ab81a2815304bc83e806d20fe17044cb8f1f02fa0404a16811b0c7e02a473f82cf1082307c280907909ae134422a908520f6420c56395bf0cce06242658c2c859f000408d812f20fa01b483f85c1132e3c7c043817d020250b40548e7f104a1e4ca1091a920f2115484181890b52048a0c4d083000218ec2029075073e0f1483191c31a9a0b548118613071617f4626412fa0fa046c31f80a91cfe01b483f85c1020236843da87b30f7220943b888452842140483c84d709a21154842907b21061a7c83182cf242e0abc96e8f1f0c823bea08dc1d720fa01b483f85c103524a343da87b3104a1e4c3ce877128424a4483c8f1f09e606e47eb811b23520624b0791210ac616dc0f9907528ea0e7ca9e40a983ae41f4036907f0b82040400080412c8601c43b5876d07861edc4228807035218fc89884d706464214921906280db41f42a4816d02c6400473f8f9f00da41e4222845120ee420cb218765102a0f9c840835d1fae04bc05443e7ac861db4422876b0f6e04042df84d5100e44c41b2c1a90c7d0d76279837d03da4fc483d412fac861d9c40c87650f1e008c020907903ae019408080011b42367c040811b0b8a46a4378812f01be1de484084d709a2421483d85a90c820fe483a835d06ca1d44107803700b60524811863f28f10d961f383e910b104beb2187650f1e46a43b587b70082075c0008d9f05d204bc83a90d50b7e420427989c2825f00041d282f52bde06a40d68f1f058e5692036d00102c63e7c0eb816d1cfe019483e81011b3e134c414853f0a7a4204036845d2106008c0978fd701020d143b9879f0efa150483183651e3e06b4b07937b221d150600081ef05de42142d4907486cb05b473f80652002058c7cf81d720fa0404414853f210201b422e812f1fae020426983450efa0ba42cd4345a10610ac73f88250ed2304c03b8f1f0012394473188bf0c2e0c148f5412fa10639fc1be81ed20f604bc3b48c131e3e394473181b9238504be011800120760ba407684f7024501b60b18f9f200241f40b68e7f105214fc84084d3085604042a480011b3e41dc23780412c860f8c97886530eca1d9c3b4878f0ee201b478f83451fae06e4097837d2b4a497c31d4345905214f42a081d700ca0404040811b23521d441a285eb117a22ec3f8946f06c91efe8238e188e6704042df8cc90f62201a31fc0010932128431d8f1e8b3747ac73145798de23a9a2aac1a903723f5c04081d502da04040008e7f00ca0104b21900b0eca1dac1e187b7040a13ec3bc84c585d20c6419a906287e340ecaf382e90d1e421439b8f6c87ab) (q (ReplayFast.packedGroup 6 0x14e42e2400980e241e414e907f00a2000426980a9108220f43b4800920f6055c78f8c131cfe057c7cf90010a72075c0c44157896a18ea054c07120f202a414e907f09a613e402e80050b720b3c73f80fd05a205442808f1f20f6126460984290ed611cc3db88610c122a042ab85332102477c0ab42cf80e241e414e907f09a613e400285b902be3e7c59890010a7200440eb810105d206243d8942d06320b3a054c29d20fe014400083f320f60024420841b20024c040548c1e82a300142dc80fd05a202a42804009853a41fc02880050b7220943b4932f0a6621d48408e7f182640040048f1e80e3300c038844320f901c60388f1f02a200140ee8499093a41ec04684ed223a0b6c8428699156d0b6e27c8001088e420c34f9063060a03b42d691ec83bb304c3b688450ed61edc0788051000a16e428084d509a2420483d94a102af055c7eb407180a22f1c83e84491cfe03f416888410ed24abc81191c300e1054602880050b72000408f81211f3e3f5c033808103ba054478f863b178e08a483e42d180a22f1c83e80010c7600142dc80fd00d908a625a907b09a211242238e7f210603f4036883d0ef20ba42cd913682a3047c7cf81211fae112422384431cfe420c83e815104510a762ae800480ab014400285b90c7e590c909913080a30154002859100a210b20dec563229901460de907700aa41f40288f1f0aaa400202ac1bd20ee014478f900103723f5c0ea8005035216e402a8e7f008205b607c923b04090156227800520f214240de907707c605b483f806b00a23c7c80081b91fae075404081c300aa06a400280011b4202d414e926b05a24e442e9902320c24204026821317d2208c4be8750853b16e46d0906301fe08143da882517d2420416d84671ec906f60288f1f200206e47eb81d5035200140de8443053a0ace22d8e7e853b16e407c82050f6a1edc3b4829d255e408a14ed215097636847d582cb05b6418c8308fc91d8d06f60288f1f200206e47eb81d5010206a400285b920fa040410287b50f721da442281bd20f201ac269919f053a39fc957806d062e408c19b9062853b41f40de907909a6400400285b9035204040b6829d20fd06f660180511e3e40040dc8fd703aa00142dc81a920fa040410287b9108a1ed43b48075255e408c036833700e3111c728406d893212d4545850080a300140d485b900a241dc0388e7f200201b483e812f81e2304c097876b21021edc4b6406d80da3f5c80080711cfe014483b8005037a0a9622b907e837b022407881a90b72000460987670ed61dc43db820525020764840907509d206f42b490610a8e418a036d00100e239fc00285b900da265a114c1dd0076077c6098499093a1d9483d879b2c1e158c7fe812280e34004038907d000a014483b822902da41fc0d485b9089241e4269829d9062093e0eb88070a7206243d8407180a2016e22d907680a308a4002805120fe016c7cf816d035216e473f9001100e01b64c587b480b7016c028c0511f3e01b403881c59fae00142dc8c130ed61edc0abc997200101c60af8e7e80db1d84028c54900a214e483c8005008e06a42dc8071013a01b43ba4071829a12840ab907c80a300142a4832d008e06a403888270eea0144948809d20f241f424c849f20f644742b181c51fae077414e41c58352404484090011d960a92038c1a9000a16e4036c7b7100e4002028c3e3008e16e4a10843508624cbc83e86150196138483d90852002468c1578d0520c60acca429060800b3684036807120ee001402881a9038a12642588f1f008e077c73f816d08ce113c0af907f210641e47cf83e30a72093c04e87730ede20943c98cc926b6171484090851fae06ec39584ac849f01b40e2800509623c7c114c0f32001077e60980f1257d071603682290009058e2a790f480a30014036800100a212c431d405180a239fc000900100da113c83c816d20fe057c7cf853908ce420c00284e500e2144433381630cc6197466994ff1d35058e26591290e161b24b2b81630cba332c0ff8b0282c731bc32c8c6c80a33c7c036800509ca0144036800509ca00042888499116e0abc90d40519e3e304c3b387710002408c2888499116e4bdc15782b520c6485c3734005800a014402dc16320fd01460389077000a057c73f804100a2016c78f8001000a057c73f807120ee41ec1f287650ed620543db81c503e207a484090011fae4a043c081a9093218ea0e2c76500b63c7c00280cd03be420c011800100da00140af80710a9211c427380ed05d2016c78f84bf038a39fc032907b20ee36840d481c3037240043928fd701f23b2c0ea930721021cac84240cd823e3bea02dc1df2106008c002815f00e215242388e7f20ee41ec1f2806d0336304c078849f0eca22dca0a8815055e17e42fe902300b6093c8009061035a0acc0668fd720c642140f48305119d077e002815f1cfe01c483b907b07ca01b4226907909b2077c78f8c13093e04b43b28533102a420424284e903e24b620efd07b00da113483c84d900e241dc000800502be39fc0208065010a021c0ef81a9037240047eb80f924ee3b2c0ea876521021de427481f1043f0ba407641df80aa4864002d07b00e241dc0368f9f000a118c226846720fe41e473f853900824cbc415876d00a349dc80040059f3e41ec0ef907f000a) (ReplayFast.packedGroup 6 0x1d943c794c91f3e015443885bb09aa032483c85330b41032608f8ab680ab00147bb81e9031a400200ace7f0002139400a8511000a3ddc01e849909623c7c0ef80518362400200ac5091cfe005422c8e511cc6110c19b90791e3e066c0c48fd6802b16e483f80051eee00f483b852b00ee1d943b5882110c22fa42ac9079089a199c8414003800a3ddc00181151f3e045c02a4003800600147bb8043002a032473f81df11ba12641578051056a094c304847280a300147bb8043025e032473f805103bd0ad6157808f00023adc9c682b48193000c224907d025e000c1f982cf09321184841869901910b3e83e9079002a41fc07b80051eee010c04e8777108a059e60f9000825f005483e80f7000a3ddc021907b093a02743b98789028a000c0028f77008641f483f907b093a077c73f80f7013a1ddc42284d10a02152c97d844920f1005683e80051eee010c00a8e7f025e41ec24e81de825f005473f854920fa03dc0028f770086023c72387650ece1e6c8cc8145200241f40028f7700061014167812f210216e41be957117c63f5a00ac45f000741f483b92910ee61e249618e7f000a3ddc02182db20fe000c2948015028604949488773103620943b784a100fe01ac1f18e1904ce10543a786ed046a195419f8a06802b00147bb811502cd000e94887730f1203dc0218003002a051216dd2910ee61e2407b852b24fe005400142cf800a3ddc0d885bf025d0adea7e8fdd034d0a7624c8477095612c414e90771e3e1dcc3ba877100fe03cc3c987b7059e3f5c22782b6859f00147bb854909f2045c4cb862f2ba617140b342b7856e07b42bd8372856f41e403580051eee00048408fc903b603343bd94df05d23e7c0f488d2849f093c2328e7e849f093c83c80051eee03e415b87650ed61edc16781a903623c7c5a6857b21020b466648760859f139400085110b72173c10281db21010ade07c8005245e3dda127c0051eee119473f803d01f248ec83c84651cfe03e40028f77007a3f5c0ea81ab0a9213e423b820508ae01dc76690770eca1da4ae988210f1e07bc2e2929f1f3e07c47e4405b800a3ddc0d5811720fe093c93f805b1cfd0a760028f77093212c4a2b8f1e83df000446984e5000a3ddc3cf8f6903de418c3738303169107be0028f77022e07543cf818b0ac60004469828f210a07bc8a6907883df0754040806b09c207ba147c3050622418c0e29074849f00147bb81d5251a41f407c878320ee446c2b18ecc83bb00142a48176838b03fc92041af822a50e20cdc5b9200201fc26f806b000a3ddc00081db01e606c48cf820505d21ed4469879303d23e7c29f94de831300147bb804300fe137c03585b9022e07840d7900101e6265c8d1919f0f660abc174879d03163da42b1836f051e1e944ed906082af00147bb811709be14cc2d18563223641dc0a8cbe91f8249fa066c5330a7e059c83f400980121124004907d1cfe03f40028f77007a111c222807721061dac3db80cd023f008c000869f0d32418c1709084819b16e42eb80c5800a3ddc0f881ed1f3e40047eb81ab100d02a6b2180470eda41ec422913100a31264a9640098aba0022023d643242638f2004c0051eee41dc83e800120fe00247cf81152002175c0eb8795036206ac78f8fd703da4bbc216400991fa175c800907720fe00147bb852b02f6002422a90830e1a199c57d400983e200147bb8001036206ac78f8fd7009e02cc977901706fd0016028800920ee011c7cf811f000a41f431f815f1cfe07740544005800a011c7cf811f02be033473f40058002014400285090c763c7c3b587b7008e3e7c2dc9001132e01569ac8fd6808f011c83c8051000a16e400080c502423f5c0a8805520fa113415b876b0f6e142431d9001132e3c7a02ac1511cfe03140239079001241dc6d0805509ae19048424151818a011c83c8da102a241f422a90830c82048a0a8c047025b113c83c40c5829a014409680c51cfd04b614e807502f103360288c1301533bec78f4071808249da023c05100e23c7c02380cd1f3d011e023800100a201c478f95a50d0600142c7829d20fe002483b85390a1241f426187bf1fae0484a5085dc80e3011c00280710a1241f2023c29d20fe002483b8051000218ec78f80a920f6127c0238f9f02be39fc0cd8c13025a1d94299881521023afc80081f10ff1011e054907b09b20004028863b1e3e002483b849f008e0f8c14e907f000a16e429c929f1046209c40c8861082a19842ab40a98002014431d8f1f08560a7483f80050b7205447cf853901523f24800815721de3f5a0abcedf132d054614e907f001241dc028815f1cfe304c3b2882117d2420480b81c48153014414e907f001241dc00285b90a724a7c413913f10c217142ab8fd7150204847e54071853a41fc004907700a200142dc84d30c7e03dc02a85011cfe21040af882528423e7a004c29d000a00242c4807120f202a483d911b0966175a054c051000200242608f1f000a162414e907f0b7213641f580a91cfe057c7cf8539200210c40eb80f3049e209c4ac81ad227e1edc7eb8f49285a191c1d281eb20e902a626c8051000200242608f1f053a41fc0028c13025a1db42998845210205442e6907c80130a74004907d08b639fc0288bc71e3e01c483c805d20fe304c3b2878f0296047c0908f9f1fae)))) (q (q (ReplayFast.packedGroup 6 0x114c7eb8e7f037a3b3202bd0010202420402d85bf040900ae8008051096241f424c80051eee003483b8d9f00563f5c040811703aa06ac05880c900ae02a4046800105d203b40f9907505ea0bbc83182c71d460a9a064c0051eee40040158fd70356075408b808100ae02a402884b120fa12dc24c800d20ee02340008d9f283e072c1ca80b105d203b40f9907505fa0bd488490848163134c1f1806b0202012c3bc877d23421e1440b88250286105413382351d5900ae02b8051097212dc0048da1005606fc39285d106f900ae0548001011a015c0f680ed0af652847fb801d01620ef4015405780a212c483e800d20ee134c80081010932420402d81db0b7e081428081a91082046c41280571cfd02a602884b120fa134c8008101093200147bb84ef0916420402d81db0b7e081428081a9035620f47eb8cc929fa3e7a028d001001a41dc0028f770002014483e8101015203a426784ef2102016c0ed85bf040a06a40d58ac501663f5c73f801d2c86068c3b28563021902a60549001001200147bb80c920f24474808856308a63f5c7668e7e819302a40048005019239fc56290df01e2172c220857b24f503c60648e7f21be2b14054800506fa11042c684948193014483e84d3001a41dc1f1806b0152165c8008101000a3ddc02584771b3e590c978876510421e6c70c86ed019216e41be8fd70102045c0ea81ab11be062c7b4874f21d6146419e85eb22d50326028907d001a41dcb21876b0f6e134c03580a92002040404680051eee000406280ed05d203247eb857b0929032604081d5035647a2054d00100a241f4080800d20ee00147bb908109aa076c2df805b040a06a40d58ac51fae39fcb21876501520b4483c40a9a0fa0034054907680b7003483b80090f6a1da4b218e7f024a003483b87b50ed2590c73f88252102015e0668e1880a34004004844b049d0056269945b0a7e1e64415929e801b00147bb800d1e3e00540288002802b115c004400d801a002422e845720fa420c2788122801b12d4aeb4009802a0324004844920ed002600481a901920fe4276800d1fae015c84081e1000a3ddc08b805b1e3e41fc93f87850f36062c2b18491096241f43ca90008013032402d8f1f002a013c02b9081001a3f5c83f80051eee000405984b1096a41f483b85bb0a56047c2ac86f9001203c44fb411f800a3ddc08b885d233203c493f40c980b63c7c00a804f00ae420483f80051eee000483c8533019202cc24c84b1096a41f483b8e192c9e3d8a064c057210241fc83c85331f9200540028f77001a3f5c08b805b1e3e06a40a89077096a116c83e85bb0b4611842b190831ffa185c32585d71995005602b9081001a3f5c02d8f1f20fe11dc0008e7f002a063407d907d20c6139425880c9066e41e408f81a92ca2055a08fc533000a3ddc5e38a8120ee14ac0f38be880af00147bb800d1fae045c02d8f1f20fe047c25884b520fa41dc02b8e7f01fa03c43c34057823e016c78f84b520ee12c483e849920fe00147bb805720f23d8c40d884102cd015e08f805b1e3e00147bb907f096a41dc295804b093200347eb811700ae408c093927f0f1a115440f90830bfa1062093c0051eee03c60d5900080af047c02d8f1f00ae02bc258907d238614b202bc00500b63c7c08f84b520ee00047bb800d1fae045c24c84b120fa015c07880b080af00147bb907f0a56012c02780571cfe408cb2187671032466420c823d028d047e08f80211495047eadc907700b63c7c00080b301e306a480080051eee41fc0068fd7022e49fc3c481d50f2a41f40c481f103b9030608b81ab28aa3da2006c00d210203040d4812e818303c483e907f00b63c7c006908109de15ec8899077000a3ddc0608f9f022a49fc3c2882128423fcc83c40c1801a420409388aa8143206c4208c1e801b03c483e805b1e3e41fc23b80051eee16ec0cd900103b6030408082050f6a1ec43c9882d29923e7c0f4800d20ee12d424984ed0142047a006c1010b76076c10287b5105a1e243d8808d08ee00147bb800124fe002c006811f043e037a0cdc05b1e3e11dc078907d031a41fc2dd84d5000a3ddc0d48ac5093212d483b804b0a56066c2808841103620b420c86610ab1066e078907d020240020c6ce7f01fa0052078c05b1e3e000427284b101e206a47d840f180b63c7c07890810962139483f9001092603062de80051eee0f841f983f920ee41e42958533018103c62bd83fc80b741fc0028f770002023c021900101e606c407880032102016c7eb857b03da446c46990770a5606347cf95df0b720df20c6c57b202e0adc0d3839525e6282a02dd00101e242040028f770362000c83f811703aa07740f881890f1249fc02d90770f66446c3ce8a2283131ed40f7412f8af6528401987c081e311dc07880051eee41fc07981db036216f4001820508b61ed483b882517d204b2078ce7f01e20052064c4b1089a113c8418e7f01f6418c19b8e52802b41fc83d80051eee39fc01e8065002a41f42dd84d500ee1d943b5876d1042218442285010932047c064907717d254b483c411f90e2208426a85bb20f613b42789079210a14cc34c91230c4229342ab868f0dfa16841f6909522dd032683f801520fa16ec73f84d5000a3ddc01e80770eda21142808499219e158c73f907f20fa00147bb803d00ee) (q (ReplayFast.packedGroup 6 0x420c831802302b2185a02bc0051eee000422584e7089a41fc84194c900463e7c0768055801241ec0f4959700a9013e05f804f1cfe00147bb800d20ee012c004907b0016136c03b87650ed62084430929f20f2112c83f85bd26d1013e004907b001a41dc1f2800b000a3ddc227846520f21ef483f404380020bbc17582f120ea4184842808b24c900f689f876b017e00147bb800d20ee012c03b400d854a003400581db000a3ddc2de82b3005700f40b6400d800a3ddc0d481b1178e3c7a005c00920f6002c26c84d120f241f4006844320ed0036840800d001241ec00584d120fa1374842907f000a3ddc0158e7f007a49dc3b587b70ece20643b287cb0196133c000852b07ca104c24c849f08f611e478f8ecd010e3f5c0f6801901da0564830828f20c606a49ae9545204500ae004907b0016136483c84d100b5004e00281768017004c842802b20ea0764006907f2102002483d8085000a3ddc000800b1cfe00f407c927700e21d9c3b582ef05ea1dc43db90630032010c06281ed1e3e17047eb82c720fa06ac3c1921520ed002e0099085005641d40069081000a0004036800b009e0bd402b80188017003483f800920f600147bb8067001601ac7cf9079013641f422490770a56126c02c409b80d604b2036d081001a001408080f301fe41f478f9063010e056402bc1f102ed013e8408013210a13dc015907503b2003483f800920f602140028f7700021df43bd877910361dc43d880431e3e021c0278057035206ac0598fd7093207b4076830520c60f1410585c120fa113c22d90791ec641da02bc1d9001241ec042877b0ee21de43d880431e3e1df440d81c5251a418c83e846708b6420c02b9076808707640028f770362000c8da81c504060abc83183c31a09004e015907503b2002483d8085000a3ddc17e801320ee01b478f804301e6000c159807180ca01c2036c02b20ea0bf40ec800920f602140028f7700da39fc032803d01f201c68cb927680db004c83b802b20ea0bf4006907f089241e4035806d08b641f2036c1d9001241ec0428001020217047e1919f108a01460d4806d2601004e015907505fa0764006907f001241ec04280051eee14ac0288e7f0026019c005806b1f3e41e402c849b00b7113c83e4059801241ec1f280051eee012c2098817103a20543c58485028a158c0d481ab29fa3f5a009c00920f60214006907f005641d40ec82fd00a239fc009810101e603fc83e8f1f20c6119c8418057102e20847ad812c80af002483d83e5000a3ddc295804b082e104c2fe8499066e408a009c00920f602140ec82fd00a239fc1f280051eee14ac025877d0ef64c1c3c4881b0f9a1ec42098499093e3c7c0278ac521be06a415781c524fe418c00993911fea4182028c06501f2465c038402b801a00140bd80051eee003483f805120ee14ac840800920f600040159085158e16a478f8089093e3f1408b8fd6805700147bb805120ee012c84081f3000200ac274869120c2002483d82f700ae15a404480871fae071c4c38f1f11d6127c8dd405788ce418c34d908280a300ac15980f9000a3ddc01e908103e6000401584e90d22418493b87670ee2014478f81b10136151c157906306064b6a028c76723321d943e5876901f200147bb803d00ca07cc00084e90d2241841ce800920f6021c90a8bc70b5247742b482af035242144b482e920c63fd48ec829b26ba004c0ea92848057003483f9081001241ec0028f77000241f400181010b823c7c04385a9210a00ac73f803d008e49dc83b87650eda1a7402c87cb108a418c03680b527220cdc15790612046084c7fa402b80063c7c006907f20fa4204004907b000a3ddc015907900ae41dc24d80a100a1015e83e80012102000c78f80870b52421434c84612105014624d8f628057000404385a9210a07cc27980ed060628c2006c00d2101000e0028f770362000a006c051005600147bb805120ee012c004907b001a41e41f584d90b72173c83e81010936011c2808e7f108211a4412881b200e420a028c00920f6003483c83eb09b201ac04280051eee000422b845f08ba41f473f9083020200f403b8023068a1d943cf88210f1e10cc30b85a920ea0764620940920c200640f681f11fae3e7c08b81ab1ed257bc3b181548057002483d800d20f213640358085000a3ddc0009077005613a423284631cfe420c07c92f1241e008c30b876511da1de417480ed03da07c47eb8f9f03560b52015d077001241ec006907907d6136483e8101093600ac2348e7f2c864bc43b287690c2a208440a9433090e158c34490850e621cac27b902f07e100ae83b907d20f2420c0158fd703da008c000869f0d32418c4db90848057008c004907b20fa04040028f7700960fac26c806b010a000408b81ab00063c7c34f86990056418c8429023060a16a4b339075102e3c243a79061041e0b1c153402b80021a7c34c9063210a0c148f2400d801241ec222907707ca112c83e81010936114c2288e7f2106198ca0a4009800a3ddc004900100563c7c0d88003089600ac78f9001000a3ddc0d88003001a41dc0258009049e126414e81df1cfd00ae800805b2102076c02884b120fa016c02b81a900a212c483e900100b642042df84d5005641e4080849900121404229811b1cfd016e0159079200200240028f771fe6) (ReplayFast.packedGroup 6 0x1c04b16438595fa0e1488c94c6874b438c08c438595fa231488c81c922ae2d2a1c0cd430e490dfe81392dc86e7086c7c8436599c61f0a1aec75b07110d4637086f307f50d1627992990cda236219fc23d16b50cb68458ab921310bf603495ea85ef485c08d42f5abf2242a178c5e701a50bbe4458d25047d0bb62d483da85d70bac540822d0cce1b6442f88cb0dfa0824b0142eb9c562be435b42e98fea0772170c1cb143e1c5c2ef4207840e510c71842db860a469a16ac625222d0b4e7d281ab0fe90b4627e86dd267e44643af8b86819b066406642cf8dea305a161c3231fc50ade34485e7140618a2035c65d00d50ad636f861d06961c3c189822d0ffe549c16f42b394063492153c5911471077e7fd89f4807700ec0ef40f3866603ca152c9fb1f710a8e0348914853b523c8e0425381d2094a11ac74d04690a6e2f88bc2852b07ac1c042938e8e2a5a147c0dd0545034e32e80d284c31d34825425381d62a4a11ac0d51451082e09f851703062ed446b8d6684131b648e641b7a51e30b20a9c5e727c5025e04b820b17c9025e9f5809717c21bdc0a98743036e0822114c84910ce02c2104cbdf041219845f24209812e1c145f040978cba025a0a9c6b717c9025e04b8be517560c8c0a94097812e43cc5ef409797562e54191809704120e4c19186db193a01b453a8bb70d0608fc13088c4812f025c5d5420984162f9411a8bab04a61bd410486530d4908261148b1f063a0822129cbe10cba08a411f8b1f172a093e692888b1166482211ac229163e08fc11a8be10bce197452a88b3111645845ca423584162f943a1823f163e08a462f8bdf04162f9433486f5270508a611f820b17ca2c7c343868917c21bdc3a184c70e762f7c1ce825f0cc60774b1783b711220b4c5d5420b8cce082a10fc41d1399082e10589068433036c9e8849b12e9082e3748bcc84131a8c458957f00d906de3349382812f3fe40ee409388fa060c8c48d670fea07643f487e30fd622848b891c50f5a43ec2b7931f036e1ae428f852105260a5404b80930cee138c8d042038dbe14920f7c7db04860c7c16186df0fce0d6c0d893bc83d31b8ca0941e78d020b920f0d00523a907765ce81c503ce31340ee8c530cde2caa0e2c1e9189a07840e28c5283d32e740ee90f318a5079e3308c5327d607120f0cbf3173a199482041d5847a0c6c43c8e38838b07540e241dd8df207746278bf31f7e232c42487e52b762ce434089cd00da311c2a889d683bb314c7b88bf283ab07546268bf3187607843439107073a07720f0c1d5189a30ec62882ed12f507767f88b9c83ab19a466a41c5989e2e7496988c0837b0db4000419b966e3a3c5a5418d95b63d0a0c5c6891711062607b820882f714545b2414397ba050c5ea416d8f76416439f4167847a33820abcc0d1859050e0a18bba82ab13cc73341538cb608fa0a8c515124d051e2c78e58828b1a849e888b30d5a231a0a1d0c5047d04be7da80992c8d04b609f8936824f4c1430641259cde2e6a091c723070e0e2c1a7956e823f17cc308411b876a3c52086cad916222c344f78ae681ff195c6c440f38eb6417a078c657209103360a9838c81974ea43568dbb1b621a6c32740c98402548c2e440c58dc6284205fc25d000102d65c39380807b48a401e40b18a2e0d42054c593073602bc213827481432f3c87b407194d63caa036cc0f014232cc0368b5d0d0201c465b8bc10dbe217c461889522ca3494aa78cb5045a572a050c8e71781026e3e389cc80e332e49e28c0e80db303c50c8bc080d71a2419188ae80cf134c71f405b80b2198402d836d223e0cbc809405b80b619c4033911f00b20cbc035836d0c2a093481b8e97007e49dc13987650002208431b863d217a42cc036912280d7016c3388615223e0934197846108ce11541b69037216242dc859804d2256099c1f18f3110464a0c86f405ba23e016c197806a80db15345af406b86da42ea033c05b2952016202dc66700b30cbc57e824d0cae0db481b40578cc62c3202ac8632195014663e8cf116fa314c8e48be4809f1adc57e404b9a3e011e6cb804384fa374201ec74706621fbc771402b9c9a3f3c13b8fd0804709b437b90ac80271d1ca4d400d8e421c4c4a190fc8017406c80f901c80130cf47a7400581ae0c1410c400180024002001c38329b10006005800d20fa16fc080800920f6136c0028f77004641e4000907700960f9424d80470a0239fc420845310362d4483f4001804641e400680031e3e002c83e85bf03b6002483d8085000a3ddc00084491cfe019401582290025008e00680031e3e002c83e85bf0202076c004907b00020fac01e9077004641fc2998a4d104e20943db884100a24a3201ec00920f60fac005800d20fa16fc08084db0936011c2808e7f1082010c4128a4c804700340018f1f001641f42df810103b6000422f845d068a1ed442080510409004e0d49300801b002c0ed800920f600147bb800d20ee012c011801308ca112c73f907901f201dc3b4903a802741fc0069077001241ec0028f77001600f47eb9359002500f608b81ab0ace49fca298be28047002c0278023007a39fa021c0cd001500f6227846520f214cc83f4023809e02fc17480051eee003483b804b001241ec00584db007a01dc3b2805720f24bc42998cc920fe3e7c231804300aa))) (q (ReplayFast.packedGroup 6 0xbaca544003800600644b789ad014e24f403f90288007029c03e89330006029c03e8081129e06d43d688110a4d020603e8003014e02f405d894480fb01f4040822d046e259411c8085057a263cae585d50a5e08fa040c0c300060c6c03f808305721f7c3d681b50fae45c40408085012e02f44c2930912f1030e36f84268007029c001801911f6243448986dd084d02ee040807f153e02ec3d489c522ca427a05dc081010a01fc20b40a78102021405d87a90f4e45948b880c3014e000c48d8985148e04fc4fa89c48177029c001808100fe02ec48d8985153e291a05dc081010a02ec061d3090ae2146452140bb80fa0b04041886922ca55dc4bc89b90dbe553c70e822d14a6572c52c80ad0ba9029e053807d0006006405e890112de025c0da81ff0f5a25e440888a3018d029e00c808100fe030c08e80a7141e2a7c09f8ed4814f030c05382c100fa1d0c08e80bb0dc2020404281b503fe1ea43d691651022427c1e4839d2a4227ac49185750ae63f1a053c0bd023a030c040807f02561fac3d680a6825702f484f806c823b02f44e580c3003226b44dc81b5027e1ea44259343137d030e03e86df0ac2000c03e8743059e021404185d529d6249205dc0030176240436f9287145d02ee05d808100fe02f404b80c300d902ee05d807d0102020c0da87a7238a28bc1bc839d12f2031e0da87af110a54842cb897f0a96560205dc0030032020403f80bb1219030e3d58a2e817725bc51787fd0f5a2a7c50740a7953e01b203ec07d00322894001892d014e23843d681b5017a2a62053c6df134501f65418a61000624b4040807f082a020404287a722e2104a001c003010a020405387d722e201f42098a8280fb02f403e40a78006029c4af8019264e2892053c07d017a000c54180a710d6228455d80030352250403e931519122aa2053c00301020214209407d8006277c00189a300062a6403e895f00061b7c0428083157652dc554806f265a28ea03ec0030032289403f80832b760ff43f44003803206ec0014007a18e40641e290b48007000c08c80030dc206a405d80c70186020404186f30e860474b0381bf00fa09545e98fed1fb23ef409584971fd6158c2df80070b4901f60df811d2c0e000c37986e10102020c0e081c3220e3f947ec86870102020c6b28bd300fa0a542da8a4b014e3ef4076899508720c142ea95bf1faa3f847f383c50c3e4eb45104295970a59643e041c38102020c0df8003023a07045e9812b1fd61cdc7f781f32c0e01f42db858d0386100405380ed06061a747f041c3810602047f787d11faa2c942ea95bf0c463f9a0e0c7430de609520dfc11d06fa548435a81eb0781047600187430de602040428083023a09547f4411d800604743a186e1037e07040e1411d8e861bcc042807f010609547964003810a01fc041811d0536000c16582951e5a329ca9086b5218200c41564295ac0e0b2c14d811d0dc20fec5e986f3231a548414a91be87f70b2c001829b2a0a52d2165c00305360474040807f01060b2c0f681f3194e3baca82910685970a6c001811d17221bcc3708ca723224d9485780310daa16dc03f808501063cb407584f709e617dc16585d4800713fc08e807f010a0fec0418f2d0542329c001819105362dba1fdc29b2c110b2e79c82691e490a6e1cd86e10e860fea08ec39b0dc21d0c1fd811d05360204041841f059627cc99289848597020404282cb2611107e040808313d64c944bc42cb90da1b6c470429b823a0204042829b13f229e44c78a2f0ffa21b49848a528537047421680af083e1d0c3798081010a020cb0483091fd104763a1842d015e1b8403e8081010a020c08e96091fd235a41658431053617540568a33265a2a42218c07d0dc210b43a1811d01020214041843114f25264551411d814a02ac1cd858d133a047403982cd0b66110e1c583bd01d910c636d8081010a020c46d94b722e229649848a7c885b1d0c0e0839b0dc2070e16087248377070c0dd441b817a58220e1c39b083506ee1608c710ab616443a493a7085a17640e181bb03da4d5c0ba846722ed070e2c887490ab617641ca8c290862070c86f9331003a22ac0ba44318baa020403f80831dd6329c54694851dd23bfc31186191dea113477e442d8b225732213c07f0106293a1fec1c90d61006600c8b6b07f9106e16093a687fb0ff44968a611346020403f9338883355dc9844417a612219454f4415953e268a1fec9a30032020404280bd15060ff45028a2f0ffa21b4209d30914c10ff64ef80190b220e643a6807d00fe40a4160895f29c600bc36389a080330204042807f00320ff49f58a8314c24c24434886f22ca212c3d789a313be2a7c49695bb12be104c099934314e5104e00c83fd27d602140408a8314c24c24435883900fe4d449898a3a8033020403f83fd27d6268c00c8a05145e1ff43d68413125a2a7c5304413934600645028a2f0ff622842098aa9262a2aea209c3990e8e1b8c1fd40198e8e0e441db8c0514e6104c496819926222ad40c9838b0e76275400c44139346020403f8a61027e45e454f43fda7d62a621fdc2c127710fce1268f7287e3181c00043ed8b160f4a174c2e9012d055e0ab809687d7214c837838a87d3440c5d043e7a40e0b9a1f0d0dd1e82127487043d58e3e39cc38f8dc5055a035c2604037806e) (q (ReplayFast.packedGroup 6 0xc8c4bd89ef29de1a2444888130f921fb4a0691d703b2078a0b3c20d0476059c104cce718f20824024806b184d08263408a850cd63ee44e685f5196208b4191843b069618745838c4b073a1f1a0f2c20d1336098c0f2820916ee31e414282b905760ab459f89bc855b339c024868905590ae663c868705720ab64cd885f00922ddc45882ac857331e45bb899b0dee1a5415d8b3f0e520ae215dcb7719b604640dd8b0685731a5437b8a85290616c40918962850b083402d420984c61ada0f2c20d0476016c14282b9134e0794a7f820916ea196c5b94209846e082215ccb77050e312a142c22d050a2ddc6258c79063e0aec67342ad8cba14d2142c22d0413199c104426384760834142826285570d7c6584285850a0a6e15593b0852b1974904428596ee0c745428c27034240a40248b3529fe339c64987dd0132312c58389ab0231098e1318ce10cc6309c4f78ce684c7098c58e860284c72dc43338237097a308a11dc20d17ba266c54a421197ba2e4c3308bd729fe2f647b0823e841b083410893eb175108463a186f327062e4c3368bd900d608fa106c20d0e861584167952f11ce3374611806b19bd08369f587430ac243cc1678c7518ee08f42f1883517f1079618e83231685078e14291d504220be41d883dd04c506ee0ff93bc835f199c7c0412b8dee0c3410640c1847e08f467a40bb8dee1bcc024865d04ba0e5c106800b0d9a451482f80c10e623de414a80bb0c8e0b1c56c8a17201e3ca40d88f7e81831b3482f829f228a4d641cb820d00161d1c37b873f0d2e03a42678fa1212e191c1ed86f30dee323c06086710bba06ea060d0a11f4e40348498f7d213607942df81ae8177008c1cb820d0de6002c37b812b0e8e012412e865d055e1b3439f824f052a0cac14d80bb058e03048a28f7926b24ba44f2811d0fee06ec84b8671210e3e9c8188f0b214641cc84d8f2703c608ec3478edc8183008c1cb87470dee1bcc024825d052a002c106832b0cba0a6c05d82c9058e0c4c39f859706761b943648ff7118203043e18895051234945cf8b1119ea00c47c98e5e81771d1c39f859706761bdc37980490dca1b24366905f1fee230406088951a4a33d40f482fb098202ea060c25d06761b7c3f28867113a553c4fa823b055a179c3449605117a42248078fdf2b060dc406042ad99ce2c4462c89d919b10a6e189822d11d10a563a38a1a849f0e5c19483da841b1d1c37b949507b5008e37b86f30092197436486c10d9a1b2c1b680bf061a570c14e948f00461acc135911701ae007c059820d219208ac868420d9f2a19c2042c6f30dee02120e0cae723962b2a0dacc2123962db20d0cc2723962dda0cfc6df11c221b48fc817d071205ee59d91cb17e905b637985b90dee0124a3e816d15ce2ba41b58b0d0e9606ea0b6c6f328fa16e437b804902da3054622836b1d7632fc43481bb22ca08b40e0416d82da04fc62483af198d05be37994c50dee01240bd809702de2eea0bdc6f3298a1bdc024805d033e05ec0b78b08833f53140b7806c82f71bcc09f817b199e53ec174417b8dee1bcc024816f8cba06d20b6c13f11ee4d0c5fa94cb10a1017664a8af3192232342118c3e801705ec0b6824f0d820fb4379800b18122eec57985ab1919002e3a382ad0b661cfc34386f70de6093c02480bd00162e6c04b82f1047d002e36486f70de602f40bd824f02da0a5414d871f0e8e0ab47d090970b661cfc2789473001605c415e83db02de531436083ed00ba11bc3388611066e38cc0da963e80bb1b2437b86f3025602f40bd824f02da0a5414d8747055a3e8436585b30e7e13c42c39473001605c415e83db0d8203ac01180e907da1b3422e805d20be067c64788d50c1e083202ed4c5034200c400e83d5045a1f9c0e0400b8d960ab42d987470e7e13c42c393590d8203ac01190971f420a6c38f817b02da0a5437b86f3049e012405e83ed07b6017456282b908c2002c32e83e0857b1974024400b992a197400542b9958a01d418980bd0de61bdc36486cb080611ac03c86530ce22334308822d05722eec0f08c3e85731bcca6286f7065a06d40db405d82ea52bc02e846c855b05ec37b812b0e8e0ab214dc17b0dee04ac3a386cb05360ab61ed874706520cac34b80ed0b6a1cfa14dc5b319321cfa0b6c6f702561d1c365818f03260ca43fb85b302d90a5605e86f302f6093c14d86f70092197437286c9052a08b411e8f5305f6109420e88cd1da60ab40928c15184223dc61642ad8dbe097415b807085371bcc05e8162852b1bcc12780bd1e1e1bdc379824f009202f4aa787e911323494038424f8d8205ec1f680bd0dee2a041168e1b0a9e197c25e8a6682f7006437b86f300921b9414a865d038605ec5cd824f164d05ee2f3865d0dbe0a6c5b68b3704ba0cec0bd88ba85371b7c8a542958092079e34481c3987208fc8e58b888383553c092835a837f01246198b9b162e2fd20ddc6c903d23e542ca41b589fa47fc48793d0825759741a4411d89d21d72063c39901ce0ed40c8811b039607348b493952471030e05e8cec81770e5c0f340a9834a068c00e83ea814f0d2c54793d1116209fc3534085a3960122041c5fb0d4d020609980a880ff255499f930f0ebe2cb203ecbbb15b202645934003800601f453f80030dd61ba44df407d9196565400140198cce) (ReplayFast.packedGroup 6 0x2546138bff0d122d540cd915d0afa338c59b8c09080a226c45882488013017437986f700920024042802302f62e6c59381fd00d62eca0bdc05d148a1bcc05e947d0dee01243a2817b166e0a9c1c98e6f27762fd20bdc5e7298a1b9411540238e8a1bcc04a8b89054e07f4011408580120174379816d0e8a021404a823f17120cec153835f16210216379805d017a51f437b8049298a1b940428b9b17ba3dbc5dd40858bce08ac05e8c2703363022004c05d017a1bcc37b8049298a00245cd8bdd142e08fc042817b177502162f380bd148a01ac5d9915f07222b641f48a5f1741002602e80bd0de61bdc02494c50d92021404a8c270d12066c6048a4500122ffc5aa86531e21002637986f70092179c8af839115ce00245fa419b8d1205ee4fe815282db1bcc37b816d003201245e48c1523962d920b7c395005d05b600c805d02da02f437b86f3009232c460a816f06e232347b78cc282df1bcc60a805d0e8a05b4153802282db1bcc37b801900922f2460a8b61197d017600c805c82a3178c2f38cf48183166412d88b9005102ee76d8ba080bb1bcc37b804900ba2e6c32e80bb164e0c7406088b303ce1a8a060c2ef009102ee379805d0dee012404b8bc917aa2e6c15994c50dca02ec5d080c117d605445dd8a8717661d1c0b68e2923022f720b6c05d0de653145cd86f700920acc04b8bc901762e840a88a8717661d1c0b788c3073a1fcc4cc41518de6017437282b30dee012404b8b9b17aa2f2405d80c117d61084379806f15b21bdc02483c117aa1b2436082fb291e00041b683ed04220fa42cc825a81832e841a1815081771bcc5ea86f7009203045f58577177608fc37986f7009219745ea8515173624d4297806b080a11dc5d9933b017503063798b9b0dee0124060806f047e01ac05d8bb281832eec11f8a1705e1017637986f700920acc060829d00ba333c61691cb16fa05ec64a816d03ba105c67893110d12179cb208cda82f71bcc61686c100de0bac0ef416d8de6333c37b8049185a472c5be86810a2a1b241a594f9275d017614e86f30dee012415994c500ba06d428a89f1038205b40bd88db0792179c0e1416d8de61bdc02481b50d9a0dbc9888395034216640b6836d15fa0cbc0cf8735217105b61b786f30dee01240da86cd076e067a02ec16d053a1bcc37b80490566066c02e8417056d017602e84fd267e1d7c32e837d0c4e44e20cdc0c102da0a7437986f700920acca6286e503360a5434485e7070a029c0698bf4870b30246488c3f0cba14544a3429583520abc37986f700921b2c14a8e290e4e4c3423b865d194213f466c90d911de238459e884d0b3e20ec191840f2536129214ac6f319421bcc66c91810135066e0b686f30dee012415994c50dca1b34988947d033633646508ce70cba13f42cc8aad1c7605f4191914f190d066e34485e7033608ae19d88bd112a34920cdcc21184e19d4604416d853a030437986f700920acca62816d036a14544f881c10232457c1c2885f033608ac458829482db0a7406082b30de61b0403782b700460fb420b816c856f3084573851513e10a7637986f70092531437286c100da305432e833b04ba472c5b28cc30d12179c03580d311760e9464683ed28f9077e58481df19b5030637994c511ce030415b86f30dee0124619825d19a633b4360865d239619c45c1841519c2166420b8e2f015e1c9c14e90a0882f008c05dc3b701751056360931105d70fb401142b78de6531447380c118661bdc0248c9b23962e0c1c982b701364c4420a8022856f3dbc67a40c18de61bdc0248c330dca315412e865d056e03041a542b38de60bac78786f7009253141598070882b0edc00544138a3a43e2187cfb3061d03c612680f088070c4c37c807502c607842a84401930602440f686c10e790fee08483fa87fb1cf427b873a87f70e648339600831f1d1c1dd9217031d0fae1828fda846b200c59a83b715be597411a8fba87bb1fdc19583dc82e759d47e5817287c3200c59a86f70a1a14141eec5b111590f563f7873a833b16d40ce953287931bb457241c5812e47540e243c184ba2e6a003c47d000d0ec61e083b119a10f064738bd083bf04fc0ef43b1a1e630740248bd10dbe40b21d7c6df01590e961d286b721e631a21d2cc63074a198463443a5874a1c1463243a598c62fdc5b08ba486fb44d435e894c86f3348c5c543718b1e03121b5c6370e750bf63718acc8007000c17e40938006024a19bc0031e450cb600191e881bf000c06f431b800651ba165c0031f850b2600191a0858f000c3aa42c180061d4215ec0030e9d033e00180ce8577000c3bd42b980061de214dc0030ef90a16001875284c716bc10a423b8e761cfc71294e2814f1b7c27e80a6841b4fac33841e5a13a05720f1c6f30b62175c38195aa82cf056443f409b8536079411d820d1336059c67381e31896309c19d809b0d9a1b9437b906500920a342f39605113e51f444b409b84c60edc14283a519b6339c3a38a852bba1cec4d0868709ee435c64984fd0556222480a880112a653bc04d8ce0855b217c155c8b10d4e0c4c5cc428593361c3c3f68b07184e427c6584263984e0cec10482ab160d08262ae875883c7083411d8ce7069608b44cd88c31116309c692823d00923f4c6704167841a079411d8ce7041233840b38c790cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x118c24c8d1b1be235fc6fc88b701f24bc469a84d917da380a001c71d0e2211b45208169000635f468c8da91bce351c0cf8d5a8007000c6808d791af603f403140039c8a000c68a8d451ab236946f2819f86c21afa001c10109a6067c0018da325e2341a0cfcd0f25e2378a001c4d302020be400182cb0eca20ac1338433243a34420cdc45d08b2346c6bf8e071b5637a46fc806501fa0be426982cb057220ac781417b800a194c18986e30dc2152401d815502f60fbc236417b8dc21b8c0aa8163062613e43548a151161048602a83cf000a194c363816508ce11a40b58173007604846a7819b20bd05ce6ae8d7f1c0e36ac6f48df91a920d8408082f909a60cda090c07506261b8401d81630806078476940e380aa0f3c07786c10e22038c1fe949081c70064360812102e601541e786e30e221b840718c3307fa1b843718beb0fee28645c1417380aa0014228843f0fee05ea071c6c30d82194434380050ca60c4c07186a2824303bc0d080050ca60c4c37186c30d821b842a4803b024219442368687080a18140aaca5b1ea50486370816300aa10fc3fb80191ed6286478740ef8d821c440e1405580aa0c0437086e30e3a1c6402d9259044d0156090871b12c6001402a94810dc20db4740800104e6362202ac01925961b8432983130dc61b1c38e87110e3208b4651824d2926066c1579481066a03bc0cf8155229201541c38f9706da05ca02ac6e30dc21b5c38780550fda2fac8ea8c54833f1b5c38787c90515055637194930dc2067c0aa836d1bb9067e370836d1bb105560aa8d810b7e11746938e491af1055626a809700da05540fe8d2682ab01940ed8155065a237469582f31a5905560d4813f1f9634f469f8e4705461d92090c3050d821b0c8f680050dc61b843388651218611541b694e080771b8c37081631cfa08f452d8cd2800b00ec00c80050216043c083847308de152409086e30d861b0438e86e10e3239ec0da8227025b1934b0c4121880a041c087810b01b2035437186e1065606fc32b819f1a0634a46c68d911f02586460984d30c2a1d944108433086e146c9d7400583be006401d86c30d821c743888005033e37f4157812d0fee048430a864d1cba570c01a820f1b7a1fbc39e85b51bd607b424b8d6f1c0a0a5c3ea95e6825b00640cf8329007604b41368693269504b600c819f065200ec6fe871b0d861b0438886e10c9a36b4024862307fa258c5d88e170e6e06dc1299404800b00ec37186e12c324d2c349803b0dc21b8cb0c86c10d8619340ef8019000a4d347c0871b0d8e1c7438887f723b6570c8f188e507ba1fbc60c873d0b6a007c04d8af703da082c02b90d3132609d40b593a114c901660d58d6e8077006402c871b00760014194815512c604b20aac6c102a904b602c803b000a0ca438d86e30d821b1c38e87110dc203b4090843d025a4d347c088e50fde22b460c81ed0b6a2bdc04d820b00ae10040e5877f13264e8421489b080af1b8c3708056825b03b40e983c30d821c443f788ad0e7637ac0f881ed1eaa35846b78dad23f60be4b1b41218d821c4440083d4800b1b8c36186c10dc2485c9148331033e0014b0c403b8dc61b8406a80d90216043c083832b037e195c0cf8d911a0635c46949619087a00eca968211093a363a01dcd2918261d9c3b887190932154c01d9457035206b469d8d6302423aba02cc6e30dc21c648e381df0216043c0838bf103ce54b41fc84990aa610142228059025a0abc68f88b71a6d04b637086e300b24d347c082af025a42443318f5283cf1c6c38c84c90dc21b8c02c82af03ce4d347c08211043234647008d33093e04b446e42198dc61b8427e866319d9084637186e1222907f646e88b7094204b20f3cd1f1c1638147678d3683bf471c8f686c10e2203b40e1c3031dc5070629b8366837f1b8c9df87f7049903fe37186e1049a03fa0dac6e106da1b8c1268d890347006432b41a18d861b040ac919a833f1b8c37091ce83371b8c720417b8dc6093447f416d929244620a8c5e5043104ae3318b80821b08dc73240bb851a02b204ac10704c102162f383c880bb006465f874327d60e942b082cf197630440358cbc804f1bbc8eb918522f5008e04b929303b9002637b86f300320024b0c86f30032002437b867100ba1bdc011892b0de6006400480850092054405e947d02da1b3457c80270a1e141c0bd90650dce2e62013c09500ba008c57c855d0dee24ac3798019001202140b6874516d23cf42ee8ccd01761c7c39187350e624a6456281230476009c095912502ca06fc0868e6d027e3d1204ac05d00462be42ae86f712561bcc00c8009010a01240a880bd28fa05b43a2809502f611ac79e8405021a14c40df417b869201243a280bd0a1e141c2a287ef037e30943f1909f049e24840e040bb8aba1d1437b8b690bba333439187350b5e01ec37383da812b01740118af90aba1bdc4958019001202f43668333229e41945cc82ff0aca151482181a2810b1bcc00c823f00122fac37b804900ba02f45ee8b9b00461954344808503fa123459340238032002402e80bd0de651f437b80490e8a531437286c100462e6c5f58bdd047e2ecc50b80a116aa2c9c042858f0d06248c05d40859636092c5dd4023803201240a88023186a30ca011c01900920544011833b124d008e32a80bd0032) (q (ReplayFast.packedGroup 6 0x1dc3b282a303a605746a981d71ae900e600080030dc60134126821d24060abc97a805f007237346858d2f1c92371a01cc04d043a4bd402f86e3049a0abc901802d000200e413b8da91a5639246d1403980020134901821d25ea017c01c86e3049a0abc025802d0dc234646838cf91a220164032408b9a2a1a7431a8d2080cb1a7496e84a11a3e34845ed86351a290136016803f807e01340bd8d02809b09f4478403f8006342c01f8d86809700b400186e30dc219c4b0c80ff1a3d00b600186e30dc2012c338961904de347c6e8802d00061b8c38e871904360402025c04d0096000406f804b01c6019402680010dc6093404586370059022e371824d0115038e026804b000218f43228e0b0d3a385a032c04d0096000403280df9a3e346431b869d1a410196026804b000201946fb8dfd0c6e1a746ff4065809a012c00080df0c6e11bc032802c81bf0abc026861500021b8c06f80e301fa37d413388230ee24b7413e8d3906e6366207ec69d0099038e0018b011c1a416c6f740df80ca022e045827d1b21022e34e827d1b310136025800100061c7438c8dd11b9a18f46e4804d0036000c000804b1ba218f46e48dcd009a361c37186e10345013600186e30dc201947ac8373049a371c01c8d2f055e0dfa025c003009a342c0008dcd0ca61a646e9864508de000c032804a809b0a0c026406580be3d62026c0010d3e3462021c52b27750016274811d20d21442000c04300020014001828300970a046c340478caa0552021c0050006342c000827f1a05006eae182de800b001423180e2800b000400281791b25001600d8001000a000c4a5800304fa00fe1398d9c800b000401f801b0086011c07e8459000a012c11191b08097012c3b2812124ee000c13e8d7480971164410804d009636d46db8be907c636e421984e10e6e36fa026cd8d1b160f8c5f484331b2a138439b8d98809720840328003042609f46e48dc707c6522415e8539022659d46a940478036000400180468087006c00080030086011e22680468087010c23880011b2e185401f871b0076142474c94ab01161cdc7e640438c2a013200dc0011a06000c68588f10002340c00186e30e3a1b8438c80430a12570c16f801a80870004681803b1a3500fe01f804308c6347a021c03f0006012c2318042809700fc00084631b2d00fe02586150002000c06f803f1b0e340c6cb8d8d08b200146c583e302421d94410843309c2366431b817b84ee3612090c003252a361a01fc04b00061b04388803f1a16347c138836b1a0d00fe06f80030242000c01f8459008500fe02580df000611c401f827d1b8d00fe01f861500060f8c13e82731b3a18dc6e984e1086620ac3b692771ae905e60018d1b04fa373a090c27d1b91037e000844d01bd03f66cb80030085012e0008003009a012a07dc2af00b5013637186e10ce100160028d11009a340a071c00101bf000c025402d84fa365a000c02d0001022e7488f1c8003000c371871d0e32048400040598006022a000c00100060164045c27b04f2342a02cc0031b3a0a0c68340558c360122000c0030e361b8c38e87110e3201542268d1f1ba2000407e850a800301540008003089a112c70896490266347c6e880fb01161e1c0ba935900b2360a045c1150116358202ac00300aa037c6e880e300061b8c38e87190243086cae1810193a2093207fc0e31ba103f6b1180e384ee36b206fc6e30dc2118c33880df0002038c077c14d02e9038e3719493049a4efc001871b0d861b0438e87110dc21c64b1192fd1f9619441f3821d135213ac0848511269e16a43c840df8dc6000400180df2c4605846a882771aa5037e000846302ea022e371949300061c7438886e106da59d41ed405580021b8c3708d151a22347c1f18463292619c468d861500aa33f40b08cfb002e14cc4558d1c80ab1b8ca49824d00061c7438c8539002e10d467d882725fa3f2c89f83e70b8a06e467f400180023754016c05f00061b8c38e8719049a25dc97a842909760f9a000c0030dc61b846e18d0d005a377c338844d0c2a375c02a8277000101560018dc301f6479c82d8de0805b000c1418dc280373cec32b4005808200fc6c540038006006c045802d010e461c9da4003800a000c12b80ef00aa194c18986e104da476ca5186150c7a006407180ff0202267c5e48bd5173608fc0b18515126a10141b2828919c6215445886a30d56135c34680fd1cf24bc43b28d7b01be15e2080c6c10e2208f46c483cf0e7503fe077871b12c5038e0028003294603bc00c80550ca61c6c4b186e30e321b845f58c33067632fc18986c10e3a05546768a1906be2e0c5868227015e326c27e8e371c75000e0018055000a1b8c106400380aa001436186c10e3a000c071810b08aa306c32840e38006001402a871b0dc61c74388871901c60404083832b14e211742668f3b01fd0406071800301de1c7402a871107b2001430a8121258e133c21f8a7108ba35dc6868dd51bb2375c08092f082431c7438883d90d861b040bc845121861cdc6bb8d0d1bb2375c6aa8e571bb9038e38e80550e22000c1ec80050dc61b0c36086e1021e118ca59926502f1000e077871b12c601541e780050d821c4400186350e75000e00280e3242e0abc0e980e901aa01541e786150d861b043288687024205ec0cd80030a22) (ReplayFast.packedGroup 6 0x182059c55f22ee02cc614817108ce2f2a0b8c7491e423f342d785b102e2035c05980bd0de6085413a8179083602ac1cd82a7035245dc8908a9d0b7205ec27c844d033e066c09981cb034e01820cdd19d2242081c0b082170335067e3d08b588337467454e86f9033e0c445708a6903360ec47c586231f1d067e8ac91770ca6441c34393d08337396c5708a690c62052c2ab885b105a20843da932f040a52941908e9c82f71d2479e80b282f31d24059917708b23cf2059cf211f9a16c42d7817101ae1d2448e8e890b6245dc8908a9d158a02cc00e817382ba01820b8c0ed021257320b7c71f1f6d05a60f980bd034a0ef4974415f8cde2a74236896702ba3abc030414b974e052c4738c6c829743cc0a54081a3aa1fd41168080829700646394147817a026a000c001061d04b6000816e824300041f6411d800246fa08ac0010441027e000809e8227000471a4105800227b2081c001277100be000802e8203000453640e18002038207fc001142503f60008ec281c700041e940df8002238a057c0011c5d02460008e6081170004933406980020fd2032c0010121018e000892280b30004537405780022aba02ac00105b101360009146809700042e9404780021c92020c0010da900fe04b8ad9174249245ea403b95ce1bc4582402d8b16026a00dc7710575005e257837a802b00040a34005847a2852001c32f15fa0db47984001802a000c2a4800500021c6c37186c30d821c44370803f02d6005c2ef801b08aa19c4328803b0c0e353a00dc001007e1c6c00185490e2205ac00b85df0dc61b84020866302a9005e00a8003000a000438d86e30e3a1c44370871908ce113c9a596191bfa3584782850a802b000c2a480010e361c4400a846702ca177c0254015800a000c2a480010dc61b0c36086e102ca377c0269619236600b2001c005002e384c0018dcf0002006c23380148037005c0028e130006373c34d8e10802f001400086e30dc2005c00d934b08ca5864020c0050006385c6e8869d1c15006e2348000802f114c00040158d3a381a002c001007e05940b8816b00b20014233845508c237ec00b80411aba381c6f88e0f022a005200bc03f000205c40b5816500b2001422a8dfb08ce1c4438d85d900321b847048d5f199d00160028059000200fc38c871d02d605c40b2871b0e22142c7088d611d2a3852002c001007e001437186c100b205c4388871b0bb2181c00c86c30dc2194c00b844f0c9a01540238048802f194c000803f000a1b8c126816b0006181c00c86c30d821b84b0c8f81269a193427a84490036005c9a88057027e34f413c8d408037016400187190dc60014000824d0e3a014c97a83e70e36130c00d8ac480b3000401f816b00b1006e002800100a600fc97a821d0e321c74371824d02d61c6c0e5800307ce0414a4993bf0d8e1b142bf801b01da0c441c7401b800200fc38e816b0e361b0438889050e79005e00080050c0e1b04361952d0c99001601f800102e2018c00c80010dc61b8400d8065000a11542248d971be614ac57f8bc8800b018c0328017003226ec099803f0002000c38d86e30e3a1c44370871902ca01ec6a786571cfa0b9c16f85df0a12176418580051589019600d801900c626ec099803f0002000c371871d0dc21c646c98e1108ce11542308e071bf237c432b82e705be04140b2830b1afe35740eb8115002a383c2d481730c6e27a200dc01900061b8c38e86e10e32194c03280691b26015400d865680d301940318019007e0004045845b02ca005c0998d4f00d237b429c8d568117018c0328653026600fc23580010e361c44af0803b02ca353a032c06300320004227844900ca022c00180691b0e1a7c6c8408b8006371c34f8dee80d31b8c370852b0bfa32fa032c00300ca373a031c03f00c60102032c69f1c0d01566d58e110d861b043708df90c9a0152020c00102e20102031c03f0002018c233816b005a00ec69d4063807e0004001871b0e3a1c4438c816b1a76350413f850a80b3000403d803f02ca05c4001871d0e221b847978ca505d901060b58d48807f00040018dc3007e012c6ef804d08ca0102026c04b1bbe000c6e180011bb600ec13c83f11b11012e00084611baa11a46ed84551bae119c6ec80031b861c6c38e87110e3235dc89d85c100da14ac1c0815f1aaa004429c831518d500fe01f80010e361c440258ddf08d2177a025c0031b8600fc020c69f1bb100fe00086e30d861b043708467089e377c096800108ce377c0018dc30c0e09fc6c4403989ea4a2a016c71b0e22492a000c03900961854016800100061b8c38e8719007e09341718041009a34646838d0d1a1201a402c8d1f00c6022c2028d19020610ac269826708da20940b4903519fa075c68040639a3e1b8c4bb8d112c8a11747548f011a2a346c68b84992bce20944208c1f1a01013638c80030e3a1b8c12689d1003e0b8c4bb949316020a0c13b8da91b5a18540268da32c861d9441082671b4a18d434e8dae809b1b8c2238ea91e0236946d380af2442052c415804d1a79010601c871900061c74371802d007e09344e8801f05c625dca49804b0c2a00046e68d0b1b66367458080591ba201046e38f511d523c046e580af2442052c4158d41009b1db491740418c2a000c020804d00c63722026c6e32926000c31a8dd309ae))) (q (ReplayFast.packedGroup 6 0xcc586805318aa005402d4017802e05540128b0d17d632fc09f837c802f2fac00b80550232080c6194055813600cc6768beb161a3c4c65f813f19a605542a18ea0802f026c0198beb18aa005c5868f131dae32fa00bcc5501362fac02c8017045a47543f187eb22e2213c65f8155016100ce02c8aab072e00cc1db8055033a002c5cc40558e8e00cc04d8beb1e7e230c46d916522e232fc28b95fb1f3a0244619909f161900ce3a38c55006633b4061820901362c34029c05317d500ce5f58c55067a00cc0128b0d06be32fa019cbeb18aa1d1c04d8033161a014e65f8009041500e67ce959a8067315479f8beb0e8e019464d85b90012029c34380332a1100d601a80d7051d009601c8c55004a320c02983a3018602f46698beb1e7e06a465f815511ee238454781331102202c064805480a72fac01c8c55004a320c79f858d067a44641a580610e1e47143f6837513ba0ac41cd8b82807302f42c68199072a046401c877f00e500e602983bf077a2aac05e8119186600e45f5405395560e5405e8119186606645f592a307161b4cac58ab5032600e62d980ed014a2604072402580b20094104803926a22fac62a8ced00a6334a01cc199130500962c68beb15563cfc64d8025010e31540cc8ab5198a32bc277875b00722e62043c58d11b61c3c8e287ed041233b41cc87470012029c4e089dc804b08246768c9b0732163455586cb197e334c0aa8a8f11de00a443e88b10b2e04cc012950913c23bbc4ca961880bf32fc2dc80c300120dbc79f805f1906230c470884b10da082407f8a2d01361d1404f85970b5e16c412d9167010d027e2c885b9284656a412983fb123d021e1cc859104b63ae40be85492c021dfc48c405f9e7e0f0c02f808680cf16e4061809b0e8a01947ce8066810f2fac2c881a9010e2504468408799064e045c14067997e3cfc75940618dbe236a02fcc83073e30ca02ccbeb17062864619400b8e8e1fdc00583fc80ab2fac47b8141027214542c68c83067a3cfc55280fb170625049a88441193605f447788d10e0e4ebc992859d0742084c20382c880a704cc47b8cbe8073066431c92388067055477c402b9e7e287478990d880431a0c2c78058800b04c446440018abe00048bb84592242078c000917708b22f2c2308005224224740af40058002111c8bb4001a2ee00142268bcb22421bcc3a482cf146a00840f180010066057441940058e920b3c01c91770cde0004329846d09f200143439107073a203c01c8a9d22ee0cbc3a482cf233a000423680550cde14240028687296a44843188e5b0b9a16c4621814b14d205849ac815d040e0e94015801d0a5606ac170903900a64092002c46d09f22a748bb8653000a54d445887e500be08dc43c954f001e2fea02fd5351162222402f8be7028a2e5a02fc6db0472527c5a98bae800b001458a8b47168a2d8459440058d4222c4459888b00be2c4c0028b3280bf003c59085231645003e36f910c800345dc22a917708ce2a7401c832f0e922624ae687230b22175c00080bd006621cc02f80310b5e00e486f912103c61bcc0b59003001e08540b480a880bf00e486f9121153a45dc03a80550ca616e4337816500c1000654e8039139e175c2d785972b9a16443a4898921be44848bb81e300ea015432980bd01361bcc2dc956f02ba05ac0008035001e2bd408f8abf00be0b3c04f8061158611dc08e856b067221a48b2888306aa2b54a4b8ad2801f1d2402a9177007216e407a8ee71d26240c689866f059e463c0074001a24257340b585d7153a45dc0f1815d2ade164401c87491312437c03a80550ca602f437985b910e619bc167806101ea3b9c74989031a260004007d61b085e019c007852b16320172033c0f704ba019a030c32f157e017c04f8061207e41440438f9a813f0cbc81c904d1f32021e29c8b4080c32afc5618f1715e22bac0ea8ad080bf413c78c905320ae134c0c4405580723b241264053863a2b2456040398e9202cc2af8a9d224245dc01c8053010e042402a40538166157c89091771d92524c02f94b5220e07cc05e8039277e014c0ae89af077a3e2454e8fcb00c1017e76480b3292625dc05e86f300be44b404f405f8166157c890917700be16c4a49815d00a62a74030405f8abe45dc01c84eb00a602cc8908a9d0de61d24a4186b50bb24b5438f872307ce32a476492fd0a1e4b1c030403980be157c05991771d9225dc08580392969042e3a4834480bf157c029846d0166017c2af91770c12094405e86f30229014e05980bd0de6014c08a8ec904a102ce2af80b30222043c085832b01aa1bcc3a4912122ee23f44c482cf025228d40af4129a2ee4484019912502e5044605982db0abe2a7419a40b38de602cc16e816f022204a42af8fcc825302f42d88262822302cc0b787490abe46dc28781110167156c8bb9121153a02cc38f872305be16442c78f210212078c09481710b5e41aca5a41298ab62a748908f21016645dc08481e30e3e163c39182df0b222b1461480bd01ae05ec0bc819b29fa0574018812919d5066e79080b30b1e1644562855b18522a748909177021205ec0304179a2ee448454e817900c105ee2eb912103c645dc56291252532057a0bcd12103c645dc3a48ed106a2057a0b8c0ed0d22140a084c5910b1e2b1437981090c861734a4194b524ca) (q (ReplayFast.packedGroup 6 0x4a220f1c1e30162217c40580970a4e05820f1c00b02be02c40a380210306058412d870e834b158c2ca419d8ac612520ccc5630349063e2b191908137160404d415b8b06026a0a8c585013505262c3809a828716d404d412f8b66026a090c199013503f62c6809a81cb162404d40e187220d7206fc39305a90336104818e806b08d4070401f803e00d2065ce2105e9028614880ca80d70abc097406383d64742022c3331341002e1c9800b01fa025c022812102c2051403180b103fe55fca0740638726002c07e8045028a4c8409981a902c600a2022c09b028a53141c9800b01fa025c0d481630b320304058822910fa170c27c822526a211dc09991728017002c0d4806b012e011400b8193028a0844426400b81421bdc0c9806b012e011479f80710726077c23b847d0136058c0058161094e02c4645815b198a4f842c680cd0e5e1b4c03182cd0542037c0a480e4817b07fc55940a1832601c402280171e7e0124050815080d7011400b819300e202f404d806b009202843448e23028901ae0c98071017a026c23e8045002e09640388045032602f404d8f3f2a1606a42cb9246808b064c038806b0092050c343819d012e02f4022950b013645c40d4859721890676035804902861a1c0c985b90d0209ac37b801302c217c434081df101622c412f82c30ca617d475295d10c9246543e341438286226c022414380d60124340819300e20e4c0a18097017a022c11a8803013612540b081e3298a11f4882836d23060a3485a839d23da048a0a1c06b00921bdc0c981df09fa09bc3a383b72bba2e641fe85970fee0aac0ce8867028509be0c984fd0b7201ac024868103c61a9c458826b9092041212fc1610a4e02c2082c1a9028a058c12f406b832601c434485e70d020e4c0aa806b1ede034c0b0809b020a025a131d0ed0351097e74593fa84b71ffc03fced902a9006e0af807100fe1a1c34480490dee006c3a3873b02aa0e741a19515238a0116a6288da803701fc038868d0d160abc10b815f012e12640ed8161063e531438790ff12aa204c0229381037647cc1d18201003501fe157821700e2057ca628145063a097c03f8017032619fc87f916322ea08b43298ea50091095e27e819284a7058c3ec42518dbe01f469841518d120542127c1570446025a125c6df10be202c29381fc849330340cd400b87221d1c0ce83b700160f6a121c183036908f619e833b021108ee82a90310c46417211cc515035103f634180fc845744640bd422780da0e94aa0809c80a706b48628178803300640294223803258fa01cc0190071005e00c8016807f006401f403b803200ea001c0190005088600c8f6a81e30064078407d803201f20c5c0190315049600c812482af00640ab41438032050a097c019025d014600c8050843b00648e9421b803239ba024c0190091086600c91e0842f00649ec42158032449a108c0191635083e00c8f82841b006457b420780323b4a102c0191eb907f600c8f8483e70064b0e41e780322d9a0f1c01921e1078600c8a3c83bf00644d241db8032267a0eac0191251074e00c892e839b00644ad41c380322a6a0dfc01914c506e600c8caa836f006461041b5803231220d6c019199d06a600c8bd4834f006461e41a1803231f20cfc0191919066e00c8c08832f00645ab419380322eea0c4c019192105ee00c8c5c82f3006464a4173803228da0b8c01915e505be00c8b0882d30064565416180322eca0afc0191741055600c8b9a828b00645e4413180322ffa096c019182904a600c8b64823b00645be411580322d2a089c01912c1044600c8c2c821f006461f410b80322cea084c01917e9040e00c8c4481f7006459b40f780322bba064c01915d1030e00c8b6c8167006459340b180322b62057c0191609029e00c8ae6813b006457d407380322972038c019047e01c458886df1872330c3f3909e80e300640388c87047e01cc1d3809c80e3006400480af19e202c4650823f00e6316436f80a70d0e54242cb807111dd02c600c874700e6316411f915f00ca02c2051c0a326a502c65c48017048647548b291f1047d01ce03980af8e8a02bc15380b0815f00645c4823f143230e2039c01900e600240578ca119e213f411f86df0166321c1db873b0d0e0ab2059c019047e1b7c678885f1162202c0398009015e328427e80a9970e475a039c01900e6026c6788119047e1c540308c3922e20cec89a8133015101ce00c8395157a02f40cc858d023202cc4c1877f039a2b5c01b8073014a123c2da872f2b3203b2059c019157a02f408c8395020616344ce80af15ae16340cc83950efe073401b80a5059a123c22140b18032005c473823e815302a40be8440815347e466c409f8032520c47a8cd8813b006462c86df270201843878b89238a1fb41cd82b50e3e2772048c1970135006e00d809c810f570c135830d2c49019e1ca875722a5017e089809a80b315fc04d40558632215a029c23d15b100e659393d915b22eec18e8e86800b00144f140338cce198c00b40258786016a00bc0171936014c676803317d6320c65f84fd004a01545864025802e014c6768f3f004a026c46d917100710156a348cd280a7014c5868beb197e04fc6068c3280a716443a2801700a604b434280670b2e4d3a029c05f18a9005e00b8745177e005c05e809b0e8a) (ReplayFast.packedGroup 6 0x393c01b812f02861cbc3958727100a0e2c1c4828d053e1b4c19c86d101da054405284772a5a56e40e7963105f604cc024822d06b2179c7a3403781fa04841ca806b0122026c04686cf07fe00da022c689127e054a020c06f00160104024865d001e05ec3a383b71732011c004830512b9010602285f100de078400586df0d02194c2fa8127043e182c38081950081011637b85f100de07840058395001e05ec3a38013008a1a4c1a7834d25b201ec37d4041872a0e2403b86f7008101de1ce806f0d9601140bd8323045500de34080371de640f4308406b824203f40ad404b80ee00ec3408371041201e403f8a490a1e0e5c3a6804b00d6026436695dc81330e5ca9280f301c20b14544406b80f200ec3408397009601aa03fc0790a1e00ec3408077072e1d345de807f0b9a0a4a03fc3971c9d01ee1da81ed0236323c1c540798bba051c01d81e70b2e0dc40348049217e01c203bc5070b5e1772035c74d00120d2439c873d06220eec2a285dc80d30024010814704121d340b8819f122e082c087403b802e00ec0248005067e0082031c68900e100ee0028017009258640d1867101e209340318b5b01660c74822816b0075018e338961903460fca023c0090e7500ee5b580492c3200ec023855d08e6068c506823a808f485c9da922902b215741a3403ba42e4ed49149279007605642ae847480772dacb0c804900e2068c344905c806303ec04c819a80430824a628032803b165c0028147173211f400c87e322e200742b78243015d0076002814717324314a738019847a0d5a008c0a722020422002c01d0266157400c817500f62dac0088005037e00845b487230e9a00242d787ef126203b2010cb6b000a0074023809d028a1d34500819f0b9a09bc10e81e9003d0076099855d003205d403d8b6b000a06fc00e401996d600140df80191d1a00762ee850700fd006600c89170032011c008935902662dac002809d047e00740f289028033011c5b58005028a1d34500819f013a0064137812880332dac00281032bca00642cb80e50e46011c092809d298a06fc01081b903ce17846b640218e9a00242d783dd00823b441ed401f91ce005a00cc00516d605143a68a01033e1574023809d037e2cc42ec802104de040c10e80c5002e06bc5c08070802300145b581bf01d203542d8807e800b011c5b581250032087400280b116f656ea002cb6b008e004400c86dd027e077c031800503e200840188b690b5e01ec01d4005808e1b7400c8b6b002204fc03181df003a0e442ae813302ea01ec03c801f16d2273c2d7803b03da454c00281a3120500ee07683910e9a0ecc01d401f96d6011c03d813f03be006410e874d140201ac008801d0722141c233844f05ee03b400f83eb1cba192c024865d0319018e5b581df072215743a682250bba176417b839d0a8a00eeb0b812280630064008801d0e9a0e4409981f102ba4d64018909d1cba39aa010c1f107221d34283850f0a8a1d6c1ed82ff26b20e2a00ec74d1402011c47c8b988023011c3a68a010aba00640998011237a02dc47c80b902ea3a141ed801d2ce90046023801916d60874010813f0aba1d34500812500c6057c0358133007600440ba406380c606640a340638aba1d340f685d90e46018a008c55d026603d42958e932bc2112422d80e51e1a177477381830b2e3b847728f1b0752004201dc04716d600642ae874d1402008401d8125027e057c0ed8193043a01ac09e813302ca4b9c70f80f50a563a4c0a38009030601a418e8ee51dda03e491483cf00ee28ac77887691dee0ea41d58479053500ee023813302ee450497389868043011c5b58019043a02c414380c880331b745b58047006600841cb8b6b008e1d3409f817100320c4c1ed8125067603bc1ce804716d604942ae817103a604cc0a383cd10061fbc2ee807b0b2e00ec0ba8071029a29441b387f310d100665b58047004204fc0b8801901df2dac0248047028e097c0924019803221a45b58047004204fc0b881d3028e0f342ee859700eb29440384019827e45945b580470aba04cc138822d00320d4c00b86811f72012432e81250fe61f1412e86ef05120da403a80ee84e3553c092426f813240a4092426b8092097e7b78070808f011c2ae8e6884b7197402440478266011c2e7859116d1094e277819c820f08243a6839907b60cc408380fe847f051411b8128820f00245164047aabe32b42c88399039607b4104850921be4cc400e8f06801b0f7c023810705ae003211ac145025a2864094407f8fde01fa112c03f02c205540a3874d0162077c03f8145076e0ee41dd815f03060ddc3fe886d045208940c942298b1e176a112c51721f608fa01fc033016600fc9c0421189f2177201fc03f073a01fe0049482807f00cc05980b10376025a019c0b10016057c019816110be202c01f88db238a051c0c1807e807f149c04b403383c600fc46188c510be212c445875f10fa064c0a38097001207aca84868702aa18b411f82110066051c34081048423349402441eb828e025c2cb8252807f078c0c9800b02be02c40c1803f028a002411f83970e8e002c0af81df08fa556c435886f11421ffc4da804910060f741ed839d06ee055201fc00b11b645c401f41e38016057c05888db22e2078c3a380e3005a051400481832716165c39e8155073a)))) (q (q (ReplayFast.packedGroup 6 0x274ac88405081a012411689b3002d00ae01b8147049e002c36f870f0fda2384440884f001202f412581fd043613f404e809b2b2208b4015805901b20522015c00b067600dc04e86df11c2213c28989c7015e27dc024826527f600ac2028fae81b30e4c38f871505a21cf4189838305bd02f6005806b80d64d0c4fa81b680d727d40964041801600dc038804100d611f4045406b806e002c36f88c5114206941c980d9002e393c045806b0d0e1cb433b91050d720a34ab395da80d700dc127800b0dbe02f42cb88c5114200241c98741073a0ef4113841902fa01ac8828153051a01241c6866b020101ae00586df11c220ec0358405094616ecab8406b8d0201aa06dc689009102f6470886d25a2093c1d280bd013903662fc801e808300dc00586df00e2010434080170116022623e8088811702fc124408984b21d14004873903ce0c1a020c39300e2022c044847d00161b7c1c988e110da0364343804081b31d14004873903ce584a044c0890335035601680e281a304cc0b180772776081a063c3fd25b103164d980488113163c04440bf833e04fc0b840318062029a05cc23701f502b63a387390d2622b2031c1470d0e02b400280630092542c4de8597073a01c423e833d22fa0d5c14887e31d6a030a056c14709321a1c3a286df06de01c423e868900921bdca8589bd04aa094c1ce832f009e44648538291022900962fc802481571bdc024401b828a17e4059836f03be006c2c781470e8a02ac0b080050076200c1f08b351caa262411481a90a92165c9ee884722e206040be81830bd202c2055c0b30db61c3c3ff8155287e01c2054c0b306de006c05480490dee1d14a628071042e095405581610e1e05543ff943e815717c437b867f028e163c1b781df07c2457c0028e5501620bf40cc81831e9902a61b794c500e2085c05640a5828a53144708881093200240f5809f02c655ec00b80a501664e041e88b52814b126404f94c51186212c340810504b652fa03cc49903be531438788130012029401b802f023201e4a418a57077a1512052caa702bd02660b080b1007e165c05e4089a98a008c07280990326058401f81e70b2e022204cc0e5014a026400b40a58676008c05280a906be05c2054c0a5081a0394a6288c5111a20e4038847d1ae6128c34c80da814b0cec07294c500461c8c38f809d074a01cc0cf88db03de552c4629135113608741168245107204d403883c70bca11f49ed87cf051a102411982e48133564411694c511b6226c38f8071014a067c23e89b50131029619d8517138e026204dc16f0b2e27dc2e14091819204fc0814075a5a215bc0c1809c80471644a62870f102623143af87150012026c01183a5015201b2011c0fd0122531446d9171004601d2051d3bb008604cc0bf89e68137164407e94c511b645c4011809100ea026a04fc257012d026e27e806c8123531438787ed0e3e00bc2c987230e2a064c087817b069608b40048091056a0e7439d86871c5a003c00b865d01333ee402440918b26064c38f802f021e023610c834a80471c542cb80090e7a0e74a62859101fa1c7c0178723004602342cc81a103ba0ad404b408d8e3e00bc39181a9036a0ad40a540238e1e1fb446d91c5011a16640d08023038a04741589118811b06a40a580c3063e1872044d11100e1021e0cb8193106e043a03cc0d5032227fa033c77f0b225804998942280c300dc5e24007806e001c0cb839500ee01e4522805a800f021c0248499006e01e408a80770b220c8c19780b300b60db4033817d0242018430e9171073a200c37b809f033a001a033c39500ce02341a6808922b646c41c5408d871a570c044c66b1ec9021e01b80fb0c2a01e412e8087037901e603c804900ee00ec038803701fe19fc0cb818b01f6164405994c50676179c377852f04ba19747b7847711760484289815080f300dc03b80ff072a2f1403c83b700ff1d341ed82610146041a03cc3b7006e01dc3a68591018e044c1ca83db02b226f203bc037023100be01b8395005e0462026c8e110da098a01bc00b006e007a022c19b23fa0622020c47d0dbe230c47088db22ca21b444d8677220a1ae435d828d21f60d540be822d071647d448440378d0200dc02680fd00120104aee403786da01141ca8681001601c401b91c705be0a347e983af009100de02283950d0200dc03f82e6806f1a0401b8041008a01e41ca8077015602940768191077e1bfc20e811e80ff0e543408045006e010403c8909054201bc0ce8077005e002c0388313274201fc046839d071202240ca86c90df5023636f822b0c3a11f40fb81a081131a043a08fb9100101fe1508045072a00dc02080770da20d3c37d4079872a00bc06b958b077a0b7c06f83050d9a1d02022c037072a1a04017806f00e2002c02280eb00f101161ca80370d0200bc005807100de011406c8079833a08b41b69591033604c408884fd08fa0c8c86693a12169011612380370d0201bc038800b00f20124134836d008a02fc0cd40798dee0cd41b691af054a19ac72840778d02022406880dd21ce54cc19a4041872a1a0402084050b2e00bc00586df00e201bc03b819f040a55c203bc47d26de274c036404180e20104340800b139a0116022804880830e54340802f00e20104035c689139a012201bc00b00e201bc1ca812101fa) (q (ReplayFast.packedGroup 6 0x531446d9171226a04cc017802b037247e48c0924902fa008c4fb402b8006531400388c322ca002c8ea822d003a13f446288a1107200aa017c003298a001c461916500164754116801d09fa23144508839074a00ae0388021894611f4202840d136a031400b401d8006002c00394c511b6230c425916500420e948ea822d029609942a593fb002e101400e4021800e53143878813004200ac293809c80570084001800b067a5314003870f1026236c8e288c322ca231441c802f00564a4c146803103fe08040fc81d5226a475402a861d2702050409c8be3045a084c18982150f3e1e8c8d682dd050a1f4c067808f053211fc9894031a98a0fdc015c021000e13f40058003298a16e446191650056436449c89f6805f000c0058007004213f4a6285b90e1e1ebc46d91c51f4a00ac86c81b313ed00ae1ce80070b7253144708881118a1d7c00481ff078a026c0414021800e13f400580030b725314470888111b64714462875f1072002401085970fb200ac0688043014612a40be808f1f4a053c5c3402b8006531400385b90042165c55988e111021f6427e800b11b64714462875f10720024068802302fa3e949928b87078a053c353808f00e219cc98940238046531400388c50ebe002422081cb02521c5c05a40218046001c27e800300160cf42dc94c511b647144619165118a1d7c41c8009226a4754099822d004205f47d29325073a2e1c14687410d0e2d4c3538313078a2de411090d88043056c23b817f2625002e00385b9032605840a2800b04720292005c00b000e5314026400b832611dc005847d00e1002e00385b9298a002c01181610326238444081eb014a144c02c401d936601c40428048800f01c4003802b004200bc0348009041200140a38003003a02740398092803b051c00187470416012c401820903a60f7400e8e8d015900be0158007005e000c0388179006201240d687470d12179c036868100420cf436f85150dda0f2444b87e3113e054c02f893902dd00c6003802f00562cd437b81c303d21a04001802100e20dbc0368111035a14547dc866b139a08b48c991a5080a47544e485310fc605bc8b880fd1f1a2b74029402f8006001c015802100e204ac00b402b800e00ac038802f002e3cfc0188089028d00c6001812b032500be3a28003054e00bc0c980bf277500be3a282a7000601c40178049298a00cc3408ffe805f051c23e80030d1226d44509335118a02c43578a7a8057000c0038097069608b40158653005e005c3408ea5041d00be04b8601000500ae04b800306960684003807111ce08b400b8681001e3ee406d400780060dbc0158051000601c4018802f032e4cd49dd88390266051c23e86df03ce0854aed817d038e023c003402f8062051c3a2807100060a4436f9335151e4c947ab870f03922284405839d0fda00bc882867b02e605ec24083a10d6247cc12091ba806305840a38071032611f4001836f042e02cc3a294c5261e4e041ce802e805701c4001802b012e20dc08e402f8d0e1a24055873a8057000c038814700560a440178193006202c40c18e9e806301c40018291028e0dbc2c880cd063a00c445287e1057e023c01b4031828e01c4017819308fa000c148874706de19e488280490d0e1bdc40189bd04aa067485583cf214d00be0018291000a051c1b787f522fa1fa41ce88a10cf201244de8687220a021a015c005028e000c0598197039a018c3fa847d0fd21f8c04988a122e205a433b83990b221ae42b585710b2e05f40334025804a0582010c021012d002e04c8192800f443c25285970421000e005802b0006064c0cb8a190335000e001802f008200c401e8007009d00f636f82371c4e01aa017d44d076e032c5cc83910e8e00bc03b807f007a4bac023406b9432029a027c6df2a9603ea003c0b9046e0cec003816906be04a2018c003173248a402080b3006201dc04b93a1013e23e405882512056263411681f3080a4ccc32e80c48063000c0aa944d076e032c5cc8147007a09aa001c0410006001c03b839500e2051c01894c500ee051c0d4851902c201c488881550b2e01e2018c6df23e208dc470916506aa43fc43686bd067230aa001c041065e0db46e0870f0fda204c02d804f000601f4035954f006101ae05c8237181a04540b481b10795013e8de80b71276554c06b89b304da3ada01ec3b70dee2cd401a803d25b60252020c3131732013a015c00b005500deb008b8f031d00ae085815f14320422005c0710016043c0af86df0056069c01b81dd11c22314427875f11ce0b0c00b865d0d02012408189cd036a081c4eb403782be1b7c0a3847d11b6226c4da80490e8a057c47380170d023ee4153822d019210ec081402b8016057c384810f00e21d1c1cb802b0412012c37b880307ba0f6c3f7801d1d1900ae038800b021e00ac0ee84fd072e1d1c0da80370206005c1068f5e806f06d40ee8e4f01fa081caf4402b82be040c048820706f9002e038800b0dbe00ac5cc8329008200dc0248c070d9a02ec8324037801600dca268b9906560edc06586f7015a004c99a8687132a22840f6814324720a3488280be808300ac00586df11c23034427812d036e245c9a18156805700dc00586df00e201040a3870f0fda2384427808b049e00ac23b806b006e002c36f88c51142092c10d89d3136a) (ReplayFast.packedGroup 6 0x3e8c8049099026e075c27d82c880af000404b800d00690116443888f1126220429186870d3a439402240558ca6014a005c1650015011e0b5800a802f005c00540038006011a026c00b08da005c237403d809a2002005c03d0015000e16d800280a72d8c001405182da000a002c00506f1013e0b38002809b00148e3404ba31a000a024c00523d9011e0029480808b52d40014043a20e000a020c00512e100fe002896a807b1584001403b8e86000a01cc005190100de0028bfc806b00141d24033800a2e8a018c00518b500be0028ace805b0014576402b800a31ea014c005175d00960028bac8047001463f40218cda000a00fc005171500760028bfa8037001419740198cde000a00bc703000500560028b14802700145a2401199aa000a007d19d00050036002854b0295002e89080028003000400140078bce1a240694005a7d6000e0078005028a02cca628003000e0024008815f0026018434381a90162002c04b8163018200b4006867f00e2005c9a6867c802302a400d8016801f0014001800701c653142c981e2800b1b7c3f380050022003c048801880231b7c462888d000600541c8801100e2001c0048747076e1a0c06a95dd018e53bc073807b002e3ee46034015802a004436f811d2656007200ac015143204b200ac00f021a04fc035401180062be400340058dbe0cf4008870f0fda0d5c0078003000a088a008c00f0dbe236c8b880110b2e000c003801501aa01d438787ed11c2213c2dc836f0786079c760856d013a075405789f7030a061c9a193fb07ae47fc154814107ca1ed4142822f003d00760078129043a4d0c0614015801e008c00786df0e1e1fb419e836f003e0d7c11f40118006003c36f885f0fe2236c8e2800900221c3c3f6833d06de007c11f835f00d605a2008c7470e7a0e74949828d1f4a001c1b780d526be060c00881d3133202b4024400f8006001c8af801700e204ac001800722be01843a38065021601c400b820d2b79000e0018007298a003c0a280330042057c0d48515002a25340178162802b00a4001800f01620514a62803303521454059803f0b2e217c40581bb23e6025c0d58b4f028d003e00194c500e200a438787ed10be202c003801d0bc21ae435d85e50bce17b42f78017009219fc007802b03aa44d41aa8141027208b41638ea50c221edc3298405297e4ebca0691d703b24a32007c00700e200742f280170cfe179c02485ef0bda1aec00194c500521c3c3f6885f101601cc04e8015068200941aa813b050a08b47528653001e52fc8c1940d03ea0c6a00ec003003a027400a8031049601b2018c01d298a230c0a381e7037229dc096401580060274a62802910be202c0038e652776040c11f8527002a01b200ec01d0d7a145489a8003027e02ba00ec003003a04fca6288c3015e29dc10d401da98a1c3c3f689f5036e531400188e1109e1c3c3f68007268600c400e8745140100c600194c511c2213c9a1824f005f001c00a83ad00b500a6001816101ee0e94014802b8d760d7a014d4c511860e940a581610a2a29dc0984025864e07ec1e54021804a02a400b400380420dbc00140218042001c01486df11b61c3c8e287ed005600bc0408114805f00a414380208057008436f8029118a072442f880b00e200ac55380fb052208dc874402b800e01bc00b88e7004100a601081090052286408540298406001a010c02102be0084001c061000500860b08155073e5314944817d0042260c003402182c20554a62839f270202ca00ac7450029007e8ea809106b5007611182e8801b1d1c02b400b800e163c3a28057006a19fc01d4007800e000ca62800d06de00cc01c400780064eec00385b90006007c006801d09fa531442f887d0052165c2e38021013a236c8e288c50ebe002c3a381ab1f4a0e7402386870d4e0c4c1ed8397046900a6014800d0042027400380030b72007c00e833d298a230c3f9800900161d1c39e812d073a1bc494493bb035607045594029801a008404e8007000616e400f801d298a236c8e288c322ca0024005874711de43642cb873d073a0b4a010c007000616e400f800d003a13f419e94c510be21f4461884b0012002c3a3854b0a2a09944f8801701361ce439e8687073a01c401793a902d100760cf8413017e00a2006c003003a0034046800d0016000c00394c5003a0e6400f80090e8e08d446d91c50a9614544a6918111de04cc07e859703960d8c39e400d80165314003800306de007442f887d0732007c004874703260514a5380b302aa46047ba8515129a0d0c07e81eb0ca604cc0e8873d122201c4006839d079e028200ec071000e007c00587470b7200740c9809f028a529caf4805f0d02005c9a68e70803b001c00f94c500161d1c00185b911b645c4461884b22ca2a3c42a88e72aa24eec1a58017045e28e407e81e70b3215b487690c5022e120c0b98413008a007416089510bce4eac4118266803f002c01594c5000e1d1c00181b90352062427e88c322ca01c499a88a110720cf48ea835f045a02bc010805f0d02007a017c00709fa1a040058003298a2a3c458839700121d1c1b793d10d4e194c18985f506121d2c16f402b800606a414380c280470a1c0b4401d833e104c9fd81888017002ca62870f102605ec0018aa70335002e00e800709fa000c005833d0b72))) (q (ReplayFast.packedGroup 3 0x472c0018011063a194c36f8055001600da009c0170026005459940138c2a003c00d8011002e006400a80128033097432983230019005e473800380220054329800306464564028400d9b360142005c6891169001601080108007004400f8653002a00940108029000a178c00586ef000610ac315888b1166285c3514003806a000404b800d002a00940088035004200a40058005001e005c329804120da01240278003009a1014885401580320042005c6150022178c00b831d002a19741928317062600fc01a8001001e025c00f800500ae01142ff934514ea102c208822d046200cc72d804b008e002c233802f1ef6) (q (ReplayFast.packedGroup 2 0x3601d82d08017005c00380050045001e000803b002a005c0058013001a007403280310056001c01c400d802a005c0058003001a00d4016813f091200e2006c017002a0074005c015002e000c30a86df0022194c007800d0646002c618400d84ba004432986150646009c006839d007a010a009c0030026) (ReplayFast.packedGroup 1 0x14003800311ce005402e8015001630bc0008ce900060044191880d1616194c0049159001a014c64b804b16fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39958 : (runProg 6 (evenMask 217) (s39958,get4 s39958 0) p39958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h61 h64 h76 h80 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39958 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R (R Z7413 u28 28) u80 80),(R u1 Z3 1)⟩,⟨Z778,(R Z4408 u117 117),Z778,Z778⟩,⟨(R u65 Z1704 65),(R (R Z5454 u91 91) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2582 u54 54),Z6654,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z986 20),Z4642,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1885,(R Z5639 u117 117),Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z6809,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4059 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5023 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u36 36),(R Z5970 u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6932 u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z605,(R Z4281 u90 90),Z605,Z605⟩,⟨Z1485,(R Z5299 u117 117),Z1485,Z1485⟩,⟨(R Z2344 u125 125),(R Z6338 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,Z7146,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3642,Z7490,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4455 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1750 100),(R (R Z5479 u91 91) u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2630,Z6717,Z2630,Z2630⟩⟩,⟨⟨Z271,Z3806,Z7630,Z271⟩,⟨Z1054,Z4676,Z1054,Z1054⟩,⟨Z1937,(R Z5748 u117 117),Z1937,Z1937⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6835,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4098,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1199 20),(R Z5202 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2102 57),Z6026,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3208 126),Z6962,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z646,(R Z4306 u90 90),Z646,Z646⟩,⟨Z1555,(R Z5338 u90 90),Z1555,Z1555⟩,⟨(R Z2422 u63 63),(R Z6410 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3446,Z7220,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7518,(R u1 Z39 1)⟩,⟨Z881,(R (R Z4554 u106 106) u107 107),Z881,Z881⟩,⟨(R Z1817 u107 107),(R (R Z5542 u106 106) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2656,Z6753,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),Z3839,Z7727,(R u7 Z306 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4922 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1968,(R Z5781 u106 106),Z1968,Z1968⟩,⟨(R u121 Z2949 121),Z6885,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z460,(R Z4213 u106 106),Z460,Z460⟩,⟨(R u57 Z1245 57),(R Z5238 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2209,Z6126,Z2209,Z2209⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7032,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z687,(R (R Z4336 u91 91) u107 107),Z687,Z687⟩,⟨(R Z1600 u91 91),(R (R Z5375 u90 90) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2472,(R Z6493 u28 28),Z2472,Z2472⟩,⟨Z3505,(R Z7298 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3729,(R Z7568 u28 28),Z87⟩,⟨Z935,(R Z4583 u106 106),Z935,Z935⟩,⟨(R u100 Z1860 100),(R Z5610 u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2677 56),(R Z6791 u80 80),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z327 71),Z3876,Z7844,(R u71 Z327 71)⟩,⟨Z1125,(R Z4958 u91 91),Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z5826,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6901,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4248,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1358,(R Z5272 u106 106),Z1358,Z1358⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6226,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3337,(R (R Z7072 u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),(R Z4364 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5398 u90 90),Z1659,Z1659⟩,⟨Z2507,(R Z6566 u28 28),Z2507,Z2507⟩,⟨Z3534,Z7332,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R Z7419 u80 80),(R u1 Z7 1)⟩,⟨Z782,Z4425,Z782,Z782⟩,⟨Z1718,(R Z5462 u91 91),Z1718,Z1718⟩,⟨Z2602,Z6678,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,Z7604,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u20 Z995 20) u28 28),Z4651,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1897,(R (R Z5708 u106 106) u107 107),Z1897,Z1897⟩,⟨(R u56 Z2826 56),Z6814,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4066,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z5040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2067 100),Z5982,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3120,(R Z6937 u80 80),Z3120,Z3120⟩⟩,⟨⟨Z620,(R Z4286 u90 90),Z620,Z620⟩,⟨(R Z1496 u125 125),(R Z5308 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2377 126),(R Z6362 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,Z7174,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,Z7495,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4522,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u106 106),(R Z5488 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,Z6722,Z2635,Z2635⟩⟩,⟨⟨Z289,Z3823,Z7641,Z289⟩,⟨(R Z1073 u117 117),Z4687,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6846 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4113,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,(R Z5209 u91 91),Z1210,Z1210⟩,⟨Z2145,Z6046,Z2145,Z2145⟩,⟨(R u127 Z3244 127),Z6970,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z652,(R Z4316 u91 91),Z652,Z652⟩,⟨Z1564,(R Z5344 u90 90),Z1564,Z1564⟩,⟨(R Z2427 u63 63),Z6430,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3454,(R Z7228 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R Z7529 u28 28),(R u1 Z43 1)⟩,⟨Z909,(R Z4561 u106 106),Z909,Z909⟩,⟨(R u100 Z1848 100),(R Z5557 u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2661,Z6762,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z314 7),Z3858,(R Z7739 u28 28),(R u7 Z314 7)⟩,⟨Z1106,Z4932,Z1106,Z1106⟩,⟨Z1974,(R Z5796 u107 107),Z1974,Z1974⟩,⟨(R u121 Z2955 121),Z6889,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4220 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1253 57),(R Z5243 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,Z6154,Z2242,Z2242⟩,⟨(R u126 Z3302 126),Z7054,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4342 u91 91),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5380 u90 90) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6506,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3515,(R Z7302 u80 80),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,Z7582,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R Z4598 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1864 100),(R Z5615 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2694,(R Z6796 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),Z3881,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z4977,Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z5838,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),Z6919,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4260 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1365 u28 28),(R Z5279 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z6269,Z2313,Z2313⟩,⟨Z3353,(R Z7076 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),(R Z4382 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1669 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2521 57),Z6586,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,Z7337,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3618,(R (R Z7424 u28 28) u80 80),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4434 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1732,(R (R Z5467 u91 91) u106 106),Z1732,Z1732⟩,⟨Z2611,Z6694,Z2611,Z2611⟩⟩,⟨⟨Z261,Z3783,Z7615,Z261⟩,⟨Z1032,(R Z4659 u117 117),Z1032,Z1032⟩,⟨Z1919,(R Z5723 u107 107),Z1919,Z1919⟩,⟨(R Z2851 u63 63),Z6818,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4082 u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1175 71),(R Z5052 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),Z5998,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3200 126),(R Z6941 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z628,(R Z4294 u90 90),Z628,Z628⟩,⟨(R u126 Z1530 126),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),Z6382,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z7189 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z7499,(R u65 Z31 65)⟩,⟨(R u20 Z868 20),Z4535,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1787 u36 36),(R (R Z5495 u91 91) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2643,Z6734,Z2643,Z2643⟩⟩,⟨⟨Z294,Z3827,(R Z7689 u28 28),Z294⟩,⟨Z1077,Z4701,Z1077,Z1077⟩,⟨Z1954,(R Z5766 u106 106),Z1954,Z1954⟩,⟨(R u57 Z2937 57),Z6850,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z436,(R Z4190 u90 90),Z436,Z436⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5215 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2161 u46 46),Z6081,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 Z3254 127),(R Z6982 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z663,(R Z4326 u91 91),Z663,Z663⟩,⟨(R Z1579 u63 63),(R (R Z5348 u90 90) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2437 127),Z6449,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3469,(R Z7250 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,Z7547,(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4566 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1852 100),(R Z5568 u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2665,Z6770,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R Z7768 u28 28),(R u71 Z318 71)⟩,⟨Z1114,(R Z4941 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z5802 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z509,Z4228,Z509,Z509⟩,⟨(R (R Z1282 u90 90) u91 91),Z5261,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2254,Z6182,Z2254,Z2254⟩,⟨Z3319,Z7059,Z3319,Z3319⟩⟩,⟨⟨(R Z704 u80 80),(R Z4350 u91 91),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1643,(R (R Z5385 u90 90) u107 107),Z1643,Z1643⟩,⟨Z2486,Z6526,Z2486,Z2486⟩,⟨Z3522,Z7309,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,Z7586,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z971 20),(R Z4614 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1868 100),(R (R Z5621 u107 107) u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6800,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3915 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5006,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z5848 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6923,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4264 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1461,Z5286,Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6294 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3373,Z7084,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),Z4390,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6614,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7344,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R (R Z7447 u28 28) u80 80),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4447,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1738 u36 36),(R (R Z5474 u91 91) u107 107),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2620,Z6713,Z2620,Z2620⟩⟩,⟨⟨Z267,Z3789,Z7623,Z267⟩,⟨Z1046,Z4667,Z1046,Z1046⟩,⟨Z1924,(R Z5739 u117 117),Z1924,Z1924⟩,⟨(R u56 Z2884 56),Z6830,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u1 Z395 1),Z4090,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u56 Z1191 56),(R (R Z5198 u90 90) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2095 57),Z6010,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z6955,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z635,(R (R Z4298 u90 90) u117 117),Z635,Z635⟩,⟨(R u126 Z1542 126),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2402,Z6398,Z2402,Z2402⟩,⟨Z3430,Z7207,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7514,Z35⟩,⟨(R u20 Z877 20),Z4546,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1791,(R (R Z5504 u91 91) u117 117),Z1791,Z1791⟩,⟨Z2647,Z6743,Z2647,Z2647⟩⟩,⟨⟨Z298,Z3831,(R Z7694 u28 28),Z298⟩,⟨(R Z1097 u30 30),(R Z4714 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1960,(R Z5772 u106 106),Z1960,Z1960⟩,⟨(R u57 Z2945 57),Z6876,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z450,(R Z4196 u91 91),Z450,Z450⟩,⟨Z1235,Z5228,Z1235,Z1235⟩,⟨Z2198,Z6098,Z2198,Z2198⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7016,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z683,(R (R Z4331 u91 91) u106 106),Z683,Z683⟩,⟨(R u127 Z1588 127),(R (R Z5369 u90 90) u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2454,Z6482,Z2454,Z2454⟩,⟨Z3475,(R Z7293 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,Z7559,(R u65 Z68 65)⟩,⟨(R u20 Z919 20),(R (R Z4575 u106 106) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z1856 100),(R Z5582 u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u20 Z2670 20),(R Z6782 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z322 71),Z3868,Z7833,(R u71 Z322 71)⟩,⟨Z1119,(R Z4950 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6897,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4239 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1312 u28 28),(R (R Z5268 u106 106) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6206,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3327,Z7064,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4355 u91 91) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1655 u80 80),(R Z5392 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2503 u80 80),(R Z6550 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3528,Z7323,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3756,(R Z7590 u28 28),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u20 Z977 20),Z4627,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1873,Z5630,Z1873,Z1873⟩,⟨(R (R Z2741 u54 54) u61 61),Z6804,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4054,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5014 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨Z3071,Z6927,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4275 u90 90) u106 106),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5292,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2334,(R Z6318 u80 80),Z2334,Z2334⟩,⟨Z3382,Z7100,Z3382,Z3382⟩⟩,⟨⟨Z768,Z4399,Z768,Z768⟩,⟨(R u65 Z1698 65),(R Z5435 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6638,Z2560,Z2560⟩,⟨Z3593,(R Z7400 u80 80),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,(R Z7416 u80 80),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),Z4414,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1706,(R Z5457 u91 91),Z1706,Z1706⟩,⟨(R Z2585 u54 54),Z6658,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,(R Z7595 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z989 20),Z4643,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1888,Z5641,Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6811,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4060 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5024 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2057 100),Z5974,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3117,(R Z6933 u80 80),Z3117,Z3117⟩⟩,⟨⟨Z609,(R Z4282 u90 90),Z609,Z609⟩,⟨Z1487,Z5301,Z1487,Z1487⟩,⟨(R Z2345 u125 125),(R Z6342 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,Z7147,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7491 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4462,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1751 100),(R Z5482 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2632,Z6718,Z2632,Z2632⟩⟩,⟨⟨Z284,Z3808,Z7632,Z284⟩,⟨Z1060,(R Z4679 u117 117),Z1060,Z1060⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5754 u106 106) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6836,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4103,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5203 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2126 121),Z6029,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z6964,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z647,(R Z4307 u90 90),Z647,Z647⟩,⟨Z1556,(R Z5341 u90 90),Z1556,Z1556⟩,⟨Z2423,Z6418,Z2423,Z2423⟩,⟨Z3447,Z7223,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,Z7519,(R u1 Z40 1)⟩,⟨Z882,(R (R Z4555 u106 106) u107 107),Z882,Z882⟩,⟨(R u100 Z1845 100),(R Z5544 u106 106),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2657,Z6755,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z308 7),Z3840,Z7728,(R u7 Z308 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4926,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1971,(R (R Z5784 u106 106) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2951 121),(R Z6886 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4214 u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),Z5239,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z6130 u28 28),Z2210,Z2210⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7036,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z695,(R Z4338 u91 91),Z695,Z695⟩,⟨Z1606,(R (R Z5376 u90 90) u106 106),Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6494 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3509,(R Z7299 u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z88,Z3732,(R Z7578 u28 28),Z88⟩,⟨Z943,(R Z4584 u106 106),Z943,Z943⟩,⟨(R u100 Z1861 100),(R Z5611 u106 106),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6793,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u71 Z328 71),Z3877,Z7846,(R u71 Z328 71)⟩,⟨Z1126,(R Z4961 u91 91),Z1126,Z1126⟩,⟨(R u7 Z1997 7),(R Z5828 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6902 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4254 u90 90) u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1360,(R (R Z5273 u106 106) u117 117),Z1360,Z1360⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨Z3341,(R Z7073 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),Z4378,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R Z5399 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6570,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z7333 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z7420 u80 80),(R u1 Z9 1)⟩,⟨(R Z783 u12 12),Z4427,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1720,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1720,Z1720⟩,⟨Z2607,Z6682,Z2607,Z2607⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3778,Z7608,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),Z4654,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1899,(R Z5710 u106 106),Z1899,Z1899⟩,⟨(R u56 Z2828 56),Z6815,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4068,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5042,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2069 100),Z5986,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3121,(R Z6938 u80 80),Z3121,Z3121⟩⟩,⟨⟨Z621,(R Z4288 u90 90),Z621,Z621⟩,⟨(R Z1497 u125 125),(R (R Z5314 u90 90) u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2382 126),Z6370,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,Z7175,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7496,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4524,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R (R Z5490 u91 91) u117 117),Z1765,Z1765⟩,⟨Z2637,Z6731,Z2637,Z2637⟩⟩,⟨⟨Z290,Z3824,(R Z7646 u28 28),Z290⟩,⟨(R Z1074 u117 117),Z4688,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,(R (R Z5759 u106 106) u107 107),Z1951,Z1951⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6847 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4114,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R Z5211 u91 91),Z1222,Z1222⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨(R u127 Z3245 127),(R Z6972 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z653,(R Z4318 u91 91),Z653,Z653⟩,⟨Z1565,(R Z5345 u90 90),Z1565,Z1565⟩,⟨(R u127 Z2430 127),Z6434,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3455,Z7239,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,Z7535,(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4562 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1849 100),Z5564,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2662,(R Z6764 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z315 7),Z3859,(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨Z1108,Z4935,Z1108,Z1108⟩,⟨Z1975,(R Z5797 u107 107),Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z6890,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4223,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u57 Z1254 57),Z5245,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2243,Z6162,Z2243,Z2243⟩,⟨(R u126 Z3303 126),Z7055,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4343 u91 91),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5382 u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2481,Z6510,Z2481,Z2481⟩,⟨Z3517,(R Z7303 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3738,Z7583,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4602 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u100 Z1865 100),(R Z5618 u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u100 Z2695 100),Z6797,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z332 71),Z3898,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z4980,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5839 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),Z6920,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4261 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),(R (R Z5281 u107 107) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6278,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,(R Z7077 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),(R Z4383 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5406 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z6594,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,Z7338,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R (R Z7434 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4438,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u36 36),(R (R (R Z5469 u91 91) u106 106) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2612,Z6698,Z2612,Z2612⟩⟩,⟨⟨Z262,Z3784,Z7616,Z262⟩,⟨Z1038,(R Z4660 u117 117),Z1038,Z1038⟩,⟨(R Z1920 u117 117),Z5730,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u127 Z2868 127),Z6820,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z387,(R Z4083 u106 106),Z387,Z387⟩,⟨Z1182,(R (R Z5193 u90 90) u91 91),Z1182,Z1182⟩,⟨Z2083,Z6001,Z2083,Z2083⟩,⟨(R u126 Z3201 126),(R Z6942 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z629,(R Z4295 u90 90),Z629,Z629⟩,⟨(R u126 Z1535 126),(R (R Z5319 u90 90) u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2394 126),Z6386,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,(R Z7201 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7502 u28 28),(R u65 Z32 65)⟩,⟨Z869,(R Z4539 u117 117),Z869,Z869⟩,⟨(R Z1788 u36 36),(R Z5497 u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2644,Z6735,Z2644,Z2644⟩⟩,⟨⟨Z295,Z3828,(R Z7690 u28 28),Z295⟩,⟨Z1079,Z4702,Z1079,Z1079⟩,⟨Z1955,(R Z5768 u106 106),Z1955,Z1955⟩,⟨(R u57 Z2939 57),Z6851,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,(R Z4191 u90 90),Z440,Z440⟩,⟨(R Z1232 u120 120),(R Z5216 u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2194,Z6082,Z2194,Z2194⟩,⟨(R u127 Z3255 127),Z6990,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4327 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1581,(R Z5350 u90 90),Z1581,Z1581⟩,⟨(R u127 Z2441 127),Z6450,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3470,Z7286,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z7548,(R u65 Z64 65)⟩,⟨(R Z915 u90 90),(R Z4567 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1853 100),Z5570,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2666,Z6772,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z319 71),Z3863,Z7821,(R u71 Z319 71)⟩,⟨Z1115,(R Z4946 u90 90),Z1115,Z1115⟩,⟨(R u7 Z1984 7),(R Z5805 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z512,Z4230,Z512,Z512⟩,⟨Z1296,Z5263,Z1296,Z1296⟩,⟨(R (R Z2264 u12 12) u36 36),Z6190,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3321,Z7060,Z3321,Z3321⟩⟩,⟨⟨Z705,(R Z4352 u91 91),Z705,Z705⟩,⟨Z1650,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1650,Z1650⟩,⟨Z2488,Z6530,Z2488,Z2488⟩,⟨Z3524,Z7315,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3752,Z7587,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z973 20),(R Z4615 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z1869 100),(R Z5623 u107 107),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2735,Z6801,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),Z3923,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5010,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z5855,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6924,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4270 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1464,Z5287,Z1464,Z1464⟩,⟨Z2323,(R Z6302 u80 80),Z2323,Z2323⟩,⟨Z3375,Z7093,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),Z4391,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5424 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6622,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7353 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7481 u80 80),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4450,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1739 100),(R (R Z5475 u91 91) u107 107),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2623,Z6714,Z2623,Z2623⟩⟩,⟨⟨Z268,Z3801,Z7625,Z268⟩,⟨Z1047,Z4668,Z1047,Z1047⟩,⟨Z1925,Z5741,Z1925,Z1925⟩,⟨(R u56 Z2885 56),Z6832,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4091,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),(R (R Z5199 u90 90) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2097 57),Z6014,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3205 126),Z6957,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z637,(R (R Z4299 u90 90) u117 117),Z637,Z637⟩,⟨(R u126 Z1546 126),(R (R Z5325 u90 90) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2405,Z6405,Z2405,Z2405⟩,⟨Z3441,Z7210,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,Z7515,(R u1 Z36 1)⟩,⟨(R u20 Z878 20),Z4547,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u100 Z1792 100),Z5514,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2648,(R Z6749 u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z302 7),Z3833,(R Z7695 u28 28),(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4715 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,(R Z5774 u106 106),Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z6878,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z457,Z4200,Z457,Z457⟩,⟨(R u57 Z1239 57),Z5233,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2200,Z6114,Z2200,Z2200⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7020,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z684,(R (R Z4332 u91 91) u106 106),Z684,Z684⟩,⟨(R u127 Z1589 127),(R Z5371 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2459,Z6485,Z2459,Z2459⟩,⟨Z3500,(R Z7294 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,Z7564,(R u65 Z69 65)⟩,⟨(R u20 Z924 20),(R (R Z4576 u106 106) u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1857 100),Z5602,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2671 56),(R (R Z6783 u28 28) u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z324 71),Z3873,Z7834,(R u71 Z324 71)⟩,⟨Z1121,(R Z4955 u91 91),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6898,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z519,Z4245,Z519,Z519⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5269 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u100 Z2285 100),Z6214,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3328,(R Z7068 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4356 u91 91) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1656 u80 80),(R (R Z5393 u90 90) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2504 u80 80),(R Z6554 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3530,Z7325,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3757,(R Z7591 u28 28),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u20 Z980 20),Z4631,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1874,Z5632,Z1874,Z1874⟩,⟨(R (R Z2743 u54 54) u61 61),Z6806,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4055,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5019 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2038 56),Z5958,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3092 u64 64),Z6928,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4276 u90 90) u106 106),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5294 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,(R Z6322 u80 80),Z2336,Z2336⟩,⟨Z3384,Z7103,Z3384,Z3384⟩⟩,⟨⟨Z772,Z4400,Z772,Z772⟩,⟨(R u65 Z1700 65),(R Z5437 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,Z6642,Z2570,Z2570⟩,⟨Z3594,(R Z7409 u80 80),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R Z7417 u80 80),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),Z4415,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,(R Z5458 u91 91),Z1712,Z1712⟩,⟨(R Z2586 u54 54),Z6666,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3764,(R Z7596 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z4644,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1893,Z5645,Z1893,Z1893⟩,⟨(R (R Z2821 u117 117) u120 120),Z6812,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4062 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5027 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z5977,Z2058,Z2058⟩,⟨Z3118,(R Z6934 u80 80),Z3118,Z3118⟩⟩,⟨⟨Z615,(R Z4283 u90 90),Z615,Z615⟩,⟨Z1490,(R Z5303 u117 117),Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z6350,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3412,Z7158,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,Z7493,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4463,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),(R (R Z5484 u91 91) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2633,Z6719,Z2633,Z2633⟩⟩,⟨⟨Z287,Z3809,Z7634,Z287⟩,⟨Z1070,Z4685,Z1070,Z1070⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5755 u106 106) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u56 (R Z2901 u54 54) 56),Z6837,(R u56 (R Z2901 u54 54) 56),(R u56 (R Z2901 u54 54) 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4107 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5204 u90 90) u117 117),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 Z2128 121),Z6030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6965,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z649,(R Z4308 u90 90),Z649,Z649⟩,⟨Z1558,(R (R Z5342 u90 90) u106 106),Z1558,Z1558⟩,⟨(R Z2425 u63 63),Z6422,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3449,Z7224,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,Z7520,(R u1 Z41 1)⟩,⟨Z884,(R Z4558 u106 106),Z884,Z884⟩,⟨(R u100 Z1846 100),(R Z5549 u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2658,Z6757,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z309 7),Z3841,(R Z7734 u28 28),(R u7 Z309 7)⟩,⟨Z1103,(R Z4927 u106 106),Z1103,Z1103⟩,⟨Z1972,(R Z5789 u107 107),Z1972,Z1972⟩,⟨(R u121 Z2952 121),Z6887,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4215 u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1250 57),Z5241,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,Z6142,Z2212,Z2212⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7037,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z696,(R Z4339 u91 91),Z696,Z696⟩,⟨Z1614,(R (R Z5377 u90 90) u106 106),Z1614,Z1614⟩,⟨(R (R Z2477 u46 46) u64 64),Z6497,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3510,(R Z7300 u80 80),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,Z7579,(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R Z4590 u107 107),Z956,Z956⟩,⟨(R u100 Z1862 100),(R Z5612 u106 106),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u20 Z2681 20),Z6794,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z329 71),Z3878,Z7849,(R u71 Z329 71)⟩,⟨Z1127,(R (R Z4962 u91 91) u117 117),Z1127,Z1127⟩,⟨(R u71 Z2007 71),Z5830,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,(R Z6917 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4255 u90 90) u91 91),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1363 u28 28),(R Z5275 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,Z6245,Z2308,Z2308⟩,⟨Z3351,(R Z7074 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4379,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5401 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6574,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z7334,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z7421 u80 80),(R u1 Z12 1)⟩,⟨(R Z784 u12 12),(R Z4430 u106 106),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1729,(R (R Z5465 u91 91) u106 106),Z1729,Z1729⟩,⟨Z2608,Z6686,Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3780,Z7612,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z4655,Z1023,Z1023⟩,⟨Z1902,(R Z5715 u106 106),Z1902,Z1902⟩,⟨(R u56 Z2829 56),Z6816,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4071,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5045,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,(R Z5990 u28 28),Z2071,Z2071⟩,⟨Z3123,(R Z6939 u80 80),Z3123,Z3123⟩⟩,⟨⟨Z623,(R Z4290 u90 90),Z623,Z623⟩,⟨(R Z1498 u125 125),(R (R Z5316 u90 90) u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2384 126),Z6374,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,Z7176,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7497,(R u65 Z29 65)⟩,⟨Z864,Z4528,Z864,Z864⟩,⟨Z1779,(R Z5492 u91 91),Z1779,Z1779⟩,⟨Z2640,Z6732,Z2640,Z2640⟩⟩,⟨⟨Z291,Z3825,(R Z7647 u28 28),Z291⟩,⟨(R Z1075 u117 117),(R Z4695 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1952,(R Z5761 u106 106),Z1952,Z1952⟩,⟨(R u57 Z2935 57),Z6848,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4115,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),(R (R Z5212 u91 91) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2157 u46 46),Z6054,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 Z3246 127),Z6976,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z654,(R Z4319 u91 91),Z654,Z654⟩,⟨Z1574,(R Z5346 u90 90),Z1574,Z1574⟩,⟨Z2431,Z6442,Z2431,Z2431⟩,⟨Z3456,Z7242,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,Z7539,(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4563 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1850 100),Z5566,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2663,Z6765,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z316 7),Z3860,(R Z7754 u28 28),(R u7 Z316 7)⟩,⟨Z1112,(R (R Z4937 u90 90) u91 91),Z1112,Z1112⟩,⟨Z1976,(R (R Z5798 u107 107) u117 117),Z1976,Z1976⟩,⟨(R u121 Z2957 121),(R Z6891 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4224,Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5258 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z6174 u80 80),Z2245,Z2245⟩,⟨(R u126 Z3306 126),Z7056,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4344 u91 91),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1633,(R (R Z5383 u90 90) u107 107),Z1633,Z1633⟩,⟨Z2482,Z6514,Z2482,Z2482⟩,⟨Z3519,(R Z7306 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,Z7584,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4603 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u100 Z1866 100),(R Z5619 u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2700 100),Z6798,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3911 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z4985,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z5841,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6921,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4262 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5283 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6281,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3359,(R Z7078 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),(R Z4386 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),(R (R Z5408 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2524 57),Z6602,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3570,Z7340,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R Z7442 u80 80),(R u1 Z16 1)⟩,⟨(R u1 Z821 1),Z4442,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1735 u36 36),(R (R Z5471 u91 91) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2613,Z6702,Z2613,Z2613⟩⟩,⟨⟨Z264,Z3786,Z7621,Z264⟩,⟨Z1041,Z4665,Z1041,Z1041⟩,⟨(R Z1921 u117 117),Z5736,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u127 Z2869 127),Z6822,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4084 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1187 20),(R Z5195 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2086 57),Z6002,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),(R Z6949 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z631,(R Z4296 u90 90),Z631,Z631⟩,⟨(R u126 Z1536 126),(R (R Z5320 u90 90) u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2396 u106 106),Z6390,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3427,Z7202,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,Z7510,(R u65 Z33 65)⟩,⟨Z873,(R Z4540 u117 117),Z873,Z873⟩,⟨(R Z1789 u36 36),(R (R Z5499 u91 91) u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,Z6737,Z2645,Z2645⟩⟩,⟨⟨Z296,Z3829,(R Z7691 u28 28),Z296⟩,⟨Z1082,Z4703,Z1082,Z1082⟩,⟨Z1957,(R Z5769 u106 106),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6852,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z446,(R Z4192 u90 90),Z446,Z446⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5218 u91 91) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2195,Z6086,Z2195,Z2195⟩,⟨(R u127 Z3256 127),(R Z6993 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4328 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1582,(R (R Z5363 u90 90) u106 106),Z1582,Z1582⟩,⟨(R u127 Z2443 127),Z6462,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3471,Z7289,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,Z7550,(R u65 Z66 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4570 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1854 100),Z5575,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2667 56),(R Z6779 u80 80),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z320 71),Z3864,Z7822,(R u71 Z320 71)⟩,⟨Z1116,(R Z4947 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1986 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6895,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),Z4231,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5264 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6194 u28 28),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3323,Z7061,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4353 u91 91) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1653 u80 80),(R (R Z5388 u90 90) u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2501,(R Z6538 u28 28),Z2501,Z2501⟩,⟨Z3525,Z7320,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3753,(R Z7588 u28 28),Z141⟩,⟨(R u20 Z974 20),(R Z4616 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z1870 100),Z5626,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2738,Z6802,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),Z3966,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5012 u106 106) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5858 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z6925,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4271 u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5288 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2325,(R Z6306 u80 80),Z2325,Z2325⟩,⟨Z3376,Z7096,Z3376,Z3376⟩⟩,⟨⟨Z761,Z4396,Z761,Z761⟩,⟨(R u65 Z1694 65),(R Z5429 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6626,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z7356 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7484 u80 80),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4451,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1741 100),(R (R Z5476 u91 91) u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2625,Z6715,Z2625,Z2625⟩⟩,⟨⟨Z269,Z3803,Z7627,Z269⟩,⟨Z1049,Z4674,Z1049,Z1049⟩,⟨Z1928,(R Z5743 u117 117),Z1928,Z1928⟩,⟨(R u56 Z2888 56),Z6833,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z402 1),Z4092,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5200 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2099 57),Z6018,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3206 126),Z6959,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z641,(R (R Z4300 u90 90) u117 117),Z641,Z641⟩,⟨Z1553,(R Z5333 u90 90),Z1553,Z1553⟩,⟨Z2406,Z6406,Z2406,Z2406⟩,⟨Z3443,Z7216,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,Z7516,(R u1 Z37 1)⟩,⟨(R u20 Z879 20),Z4548,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1794 100),Z5519,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2649,Z6750,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z304 7),Z3835,(R Z7696 u28 28),(R u7 Z304 7)⟩,⟨(R Z1099 u54 54),(R Z4716 u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1965,(R (R Z5775 u106 106) u117 117),Z1965,Z1965⟩,⟨(R u57 Z2947 57),Z6881,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z458,Z4203,Z458,Z458⟩,⟨(R u57 Z1242 57),Z5236,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z6118,Z2204,Z2204⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7023,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z685,(R (R Z4334 u91 91) u107 107),Z685,Z685⟩,⟨(R u127 Z1594 127),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2461,Z6486,Z2461,Z2461⟩,⟨Z3501,(R Z7295 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,Z7566,(R u65 Z70 65)⟩,⟨(R u20 Z926 20),(R Z4581 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1858 100),Z5606,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6784 u80 80),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u71 Z325 71),Z3874,Z7838,(R u71 Z325 71)⟩,⟨Z1123,(R (R Z4956 u91 91) u106 106),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z5823,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6899,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4246,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1353,(R Z5270 u106 106),Z1353,Z1353⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6218,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3333,(R Z7069 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),(R Z4362 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1657 u80 80),(R Z5395 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2505 u80 80),(R Z6558 u28 28),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3531,Z7326,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z194,Z3759,(R Z7592 u28 28),Z194⟩,⟨(R u20 Z982 20),(R Z4635 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1879,Z5636,Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),Z6807,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4056,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5021 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2044 56),Z5962,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6930,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4278 u90 90) u107 107),Z599,Z599⟩,⟨Z1475,Z5296,Z1475,Z1475⟩,⟨Z2339,(R Z6330 u80 80),Z2339,Z2339⟩,⟨Z3385,Z7105,Z3385,Z3385⟩⟩,⟨⟨Z773,Z4403,Z773,Z773⟩,⟨(R u65 Z1701 65),(R (R Z5439 u91 91) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6646,Z2576,Z2576⟩,⟨Z3595,(R Z7411 u80 80),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7418 u80 80),(R u1 Z6 1)⟩,⟨(R Z781 u12 12),Z4416,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1717,(R (R Z5460 u91 91) u117 117),Z1717,Z1717⟩,⟨Z2596,Z6674,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3775,Z7603,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),Z4650,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1894,(R Z5648 u117 117),Z1894,Z1894⟩,⟨Z2825,Z6813,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R Z4064 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5034,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2061 100),Z5978,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3119,(R (R Z6936 u28 28) u80 80),Z3119,Z3119⟩⟩,⟨⟨Z618,(R Z4284 u90 90),Z618,Z618⟩,⟨(R Z1495 u125 125),Z5305,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2347 u125 125),Z6358,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3413,(R Z7173 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7494,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4464,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,(R Z5486 u91 91),Z1757,Z1757⟩,⟨Z2634,Z6720,Z2634,Z2634⟩⟩,⟨⟨Z288,Z3821,Z7637,Z288⟩,⟨(R Z1072 u117 117),Z4686,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5756 u106 106) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6841 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4108 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1202 56),(R Z5206 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6042 u80 80),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3243 127),Z6969,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z651,(R Z4314 u91 91),Z651,Z651⟩,⟨Z1559,(R (R Z5343 u90 90) u107 107),Z1559,Z1559⟩,⟨(R Z2426 u63 63),Z6426,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3451,Z7225,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R Z7525 u28 28),(R u1 Z42 1)⟩,⟨Z897,(R Z4559 u106 106),Z897,Z897⟩,⟨(R u100 Z1847 100),(R Z5552 u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2660,Z6759,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z310 7),Z3854,(R Z7735 u28 28),(R u7 Z310 7)⟩,⟨Z1105,Z4931,Z1105,Z1105⟩,⟨Z1973,(R Z5794 u107 107),Z1973,Z1973⟩,⟨(R u121 Z2953 121),Z6888,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4216 u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1251 57),Z5242,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2215,Z6150,Z2215,Z2215⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7038 u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4340 u91 91),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6502,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3512,(R Z7301 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,Z7581,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4594 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u100 Z1863 100),(R (R Z5613 u106 106) u117 117),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6795,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z330 71),Z3879,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R Z4964 u91 91),Z1128,Z1128⟩,⟨(R u71 Z2010 71),(R Z5833 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),Z6918,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4256 u90 90) u91 91),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1364 u28 28),(R Z5278 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R Z6254 u28 28),Z2310,Z2310⟩,⟨Z3352,(R Z7075 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),Z4380,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),(R Z5403 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z6582,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7336,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3617,(R Z7422 u80 80),(R u1 Z13 1)⟩,⟨Z811,(R Z4431 u106 106),Z811,Z811⟩,⟨Z1730,(R (R Z5466 u91 91) u106 106),Z1730,Z1730⟩,⟨Z2610,Z6690,Z2610,Z2610⟩⟩,⟨⟨Z247,Z3782,Z7614,Z247⟩,⟨Z1025,(R Z4658 u117 117),Z1025,Z1025⟩,⟨Z1908,(R Z5718 u107 107),Z1908,Z1908⟩,⟨(R u56 Z2832 56),Z6817,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4080,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5049,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2074 100),Z5994,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6940 u80 80),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z625,(R Z4291 u90 90),Z625,Z625⟩,⟨(R Z1499 u125 125),(R (R (R Z5317 u90 90) u91 91) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z6378,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,Z7187,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z7498,(R u65 Z30 65)⟩,⟨(R u20 Z866 20),Z4531,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1782,(R Z5494 u91 91),Z1782,Z1782⟩,⟨Z2642,(R Z6733 u80 80),Z2642,Z2642⟩⟩,⟨⟨Z293,Z3826,(R Z7650 u28 28),Z293⟩,⟨Z1076,(R Z4696 u117 117),Z1076,Z1076⟩,⟨Z1953,(R Z5762 u106 106),Z1953,Z1953⟩,⟨(R u57 Z2936 57),Z6849,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4116,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5213 u91 91) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2159 u46 46),Z6058,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 Z3247 127),Z6980,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z657,(R Z4325 u91 91),Z657,Z657⟩,⟨(R Z1578 u63 63),(R Z5347 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2435 127),Z6446,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3458,(R Z7248 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7542,(R u65 Z62 65)⟩,⟨(R Z913 u84 84),(R Z4564 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1851 100),Z5567,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2664,Z6766,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R Z7757 u28 28),(R u7 Z317 7)⟩,⟨Z1113,(R Z4939 u90 90),Z1113,Z1113⟩,⟨Z1977,(R Z5800 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z506,Z4227,Z506,Z506⟩,⟨(R u121 Z1280 121),Z5260,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,Z6178,Z2248,Z2248⟩,⟨Z3317,(R Z7058 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z703,(R Z4346 u91 91),Z703,Z703⟩,⟨Z1637,(R (R Z5384 u90 90) u107 107),Z1637,Z1637⟩,⟨Z2485,Z6518,Z2485,Z2485⟩,⟨Z3521,Z7307,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3741,Z7585,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u91 91),(R (R Z4608 u107 107) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u100 Z1867 100),(R Z5620 u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2706 100),Z6799,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z334,(R Z3914 u91 91),Z334,Z334⟩,⟨(R u7 Z1137 7),Z4989,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z5845,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z6922 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4263 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1447,Z5285,Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),Z6286,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3372,Z7082,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),(R Z4388 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),(R Z5410 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2525 57),Z6610,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3572,Z7342,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R Z7446 u28 28) u80 80),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4446,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1736 u36 36),(R (R Z5473 u91 91) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2619,Z6710,Z2619,Z2619⟩⟩,⟨⟨Z265,Z3787,Z7622,Z265⟩,⟨Z1044,Z4666,Z1044,Z1044⟩,⟨(R Z1923 u117 117),Z5738,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6829 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4086 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5197 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u57 Z2089 57),Z6006,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),Z6953,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z632,(R (R Z4297 u90 90) u117 117),Z632,Z632⟩,⟨(R u126 Z1541 126),(R (R Z5321 u90 90) u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6394,Z2401,Z2401⟩,⟨Z3428,Z7204,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R Z7512 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z875 20),Z4545,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1790 u36 36),(R Z5501 u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2646,Z6739,Z2646,Z2646⟩⟩,⟨⟨Z297,Z3830,(R Z7692 u28 28),Z297⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨Z1959,(R (R Z5770 u106 106) u117 117),Z1959,Z1959⟩,⟨(R u57 Z2941 57),Z6867,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z447,(R Z4194 u91 91),Z447,Z447⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5220 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2196,Z6094,Z2196,Z2196⟩,⟨(R u127 Z3257 127),(R Z7000 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4330 u91 91) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1583 127),(R Z5366 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2449 u107 107),Z6466,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3472,Z7292,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7557,(R u65 Z67 65)⟩,⟨Z917,(R Z4571 u106 106),Z917,Z917⟩,⟨(R u100 Z1855 100),Z5579,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2668,(R Z6780 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),Z3866,Z7829,(R u71 Z321 71)⟩,⟨Z1118,(R (R Z4948 u90 90) u117 117),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z5809 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2965,Z6896,Z2965,Z2965⟩⟩,⟨⟨(R Z515 u12 12),Z4235,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5266,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6202,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3326,Z7063,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4354 u91 91) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1654,(R Z5391 u90 90),Z1654,Z1654⟩,⟨(R Z2502 u80 80),(R Z6542 u28 28),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3527,(R Z7322 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3754,(R Z7589 u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨(R u20 Z976 20),Z4624,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1871,Z5627,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6803,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z3967,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5013 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z5864 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6926,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4274 u90 90) u106 106),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5290,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,(R (R Z6310 u28 28) u80 80),Z2332,Z2332⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z762,Z4398,Z762,Z762⟩,⟨(R u65 Z1695 65),(R (R Z5433 u91 91) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6634,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7398 u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7486 u80 80),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z4454 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1744,Z1744⟩,⟨Z2629,(R Z6716 u80 80),Z2629,Z2629⟩⟩,⟨⟨Z270,Z3805,Z7629,Z270⟩,⟨Z1051,Z4675,Z1051,Z1051⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨(R u56 Z2897 56),Z6834,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4096,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1197 56),(R Z5201 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2100 57),Z6022,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3207 126),(R Z6961 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z644,(R Z4305 u90 90),Z644,Z644⟩,⟨Z1554,(R (R Z5336 u90 90) u117 117),Z1554,Z1554⟩,⟨Z2408,(R Z6409 u28 28),Z2408,Z2408⟩,⟨Z3445,(R Z7217 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,Z7517,(R u1 Z38 1)⟩,⟨(R u20 Z880 20),(R (R Z4553 u106 106) u107 107),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u100 Z1797 100),Z5540,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2651,Z6751,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),Z3837,Z7699,(R u7 Z305 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4921 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1966,(R Z5777 u106 106),Z1966,Z1966⟩,⟨(R (R u57 Z2948 57) u61 61),Z6884,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z459,Z4211,Z459,Z459⟩,⟨(R u57 Z1244 57),(R Z5237 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z6122,Z2207,Z2207⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7026,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z686,(R (R Z4335 u91 91) u107 107),Z686,Z686⟩,⟨(R u127 Z1595 127),(R (R Z5374 u90 90) u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2463,Z6490,Z2463,Z2463⟩,⟨Z3503,(R (R Z7297 u28 28) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,Z7567,(R u65 Z71 65)⟩,⟨Z932,(R Z4582 u106 106),Z932,Z932⟩,⟨(R u100 Z1859 100),(R (R Z5608 u106 106) u107 107),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u20 Z2675 20),(R Z6788 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z326 71),Z3875,Z7842,(R u71 Z326 71)⟩,⟨Z1124,(R (R Z4957 u91 91) u107 107),Z1124,Z1124⟩,⟨(R u7 Z1995 7),(R Z5824 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6900,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4247,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1355,(R Z5271 u106 106),Z1355,Z1355⟩,⟨(R u76 Z2287 76),Z6222,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3335,(R Z7070 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),(R Z4363 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u80 80),(R Z5397 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2506 u80 80),(R Z6562 u28 28),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3533,Z7331,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,(R Z7593 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z983 20),(R Z4636 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1883,Z5638,Z1883,Z1883⟩,⟨(R u126 Z2815 126),(R Z6808 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4058 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5022 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2050 56),Z5966,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6931,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4279 u90 90) u107 107),Z602,Z602⟩,⟨Z1484,Z5298,Z1484,Z1484⟩,⟨(R Z2342 u125 125),(R Z6334 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,Z7106,Z3386,Z3386⟩⟩,⟨⟨Z774,Z4404,Z774,Z774⟩,⟨(R u65 Z1703 65),(R Z5441 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u54 54),Z6650,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3596,(R Z7412 u80 80),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39958 ok39958)
