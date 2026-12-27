import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s20322 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123152013983755) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 5460866824533992112136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308434414017740820) (lf 1044949473765949476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178773)) (node (node (lf 900799099506311300) (lf 128655746220096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638307680295) (lf 8560036922513145774088) (lf 34638307680295) (lf 34638307680295)) (lf 15101321423) (lf 3162439)) (node (node (lf 10134659219) (lf 1117002666804314152) (lf 10134659219) (lf 10134659219)) (node (lf 12953567408) (lf 738667307521572876) (lf 12953567408) (lf 12953567408)) (lf 7047028777) (lf 3187075)) (node (node (lf 6375858207) (lf 123152013983796) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 882806692101259286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859795) (lf 6711214091))) (node (node (node (lf 1138823) (lf 105563585773596) (lf 1138823) (lf 1138823)) (node (lf 96768634421388) (lf 828743704423596040) (lf 96768634421388) (lf 96768634421388)) (node (lf 122060287918230) (lf 114361021022256) (lf 122060287918230) (lf 122060287918230)) (lf 3490077)) (node (node (lf 95118293049477) (lf 136354475212896) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617327796375) (lf 999900281473581064) (lf 100617327796375) (lf 100617327796375)) (lf 6778806307) (lf 3490133)) (node (node (lf 116558702747794) (lf 954857684640104492) (lf 116558702747794) (lf 116558702747794)) (node (lf 55531042054213) (lf 792714901499150356) (lf 55531042054213) (lf 55531042054213)) (lf 131407411962059) (lf 1105931)) (node (node (lf 6644097059) (lf 9150566945342316298294) (lf 6644097059) (lf 6644097059)) (node (lf 114912724082829) (lf 6493992588950267789338) (lf 114912724082829) (lf 114912724082829)) (lf 2040055) (lf 105562444922932))) (node (node (node (lf 1409392645) (lf 15033172008) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 6051225685288554807304) (lf 16040452263) (lf 16040452263)) (node (lf 136903762026697) (lf 1044949475510779966) (lf 136903762026697) (lf 136903762026697)) (lf 3195179)) (node (node (lf 1187975) (lf 954848889621086236) (lf 1187975) (lf 1187975)) (node (lf 1414164371814563866) (lf 1071971069651173384) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 57731273252903) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 8634031084182186917932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736542807803314182) (lf 7969732111551181389844) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1957999) (lf 12483387450)) (node (node (lf 11544076450) (lf 8634085138372831739968) (lf 11544076450) (lf 11544076450)) (node (lf 14966989007) (lf 114360349671456) (lf 14966989007) (lf 14966989007)) (lf 25502318700) (lf 981886979388424203))) (node (node (node (lf 1105927) (lf 14630469684) (lf 1105927) (lf 1105927)) (node (lf 105564995944592) (lf 6493992579054663139336) (lf 105564995944592) (lf 105564995944592)) (lf 1843419) (lf 3424567)) (node (node (lf 2214731789) (lf 1053936877918584872) (lf 2214731789) (lf 2214731789)) (node (lf 106115691405487) (lf 8559955859918876213260) (lf 106115691405487) (lf 106115691405487)) (lf 1908841) (lf 3408241)) (node (node (lf 1279039888305635348) (lf 954868679756480564) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 128107132035269) (lf 7969876226739257507860) (lf 128107132035269) (lf 128107132035269)) (lf 202317522370664) (lf 15435874315)) (node (node (lf 1035927981061849222) (lf 1053958868151599188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 936839992964333604) (lf 1728595) (lf 1728595)) (lf 3178761) (lf 112156897542155)))) (node (node (node (node (lf 155659) (lf 126453166162020) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 828739306377019400) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 114361558679590) (lf 117112149942421) (lf 117112149942421)) (lf 3227927)) (node (node (lf 106507) (lf 13422592072) (lf 106507) (lf 106507)) (node (lf 65424633159703) (lf 114358336438280) (lf 65424633159703) (lf 65424633159703)) (lf 53332690018337) (lf 3293511)) (node (node (lf 10403111059) (lf 116554944118824) (lf 10403111059) (lf 10403111059)) (node (lf 5570617411) (lf 1044936278015803404) (lf 5570617411) (lf 5570617411)) (lf 15638249672) (lf 3416479)) (node (node (lf 12819095703) (lf 1117019159478976564) (lf 12819095703) (lf 12819095703)) (node (lf 8634004080183119200394) (lf 7969876227838769135638) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 991349) (lf 136348502523944))) (node (node (node (lf 1204363) (lf 10469802012) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 936830095480487944) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 114362364133444) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 7526974222789667537028) (lf 136354877866086) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 882780298453483528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007331) (lf 3359067)) (node (node (lf 1237015) (lf 1053936877918650412) (lf 1237015) (lf 1237015)) (node (lf 117111747289283) (lf 114359141662740) (lf 117111747289283) (lf 117111747289283)) (lf 15772434634) (lf 10469212171)) (node (node (lf 15235063971) (lf 1035927976699265078) (lf 15235063971) (lf 15235063971)) (node (lf 14027432133) (lf 936845489851465754) (lf 14027432133) (lf 14027432133)) (lf 2023607) (lf 128649974415367))) (node (node (node (lf 4630683653) (lf 16643981352) (lf 4630683653) (lf 4630683653)) (node (lf 3288703017) (lf 7231817306008113594376) (lf 3288703017) (lf 3288703017)) (node (lf 52232909840411) (lf 972891881875374148) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 1302667) (lf 1035913683048103964) (lf 1302667) (lf 1302667)) (node (lf 12752216242) (lf 6051198665889813790732) (lf 12752216242) (lf 12752216242)) (lf 131407277777123) (lf 3457381)) (node (node (lf 120409073885339) (lf 8634058105779951190060) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933166964805) (lf 7010510426915794632724) (lf 48933166964805) (lf 48933166964805)) (lf 909415) (lf 13691314252)) (node (node (lf 11544076420) (lf 1117002666804543560) (lf 11544076420) (lf 11544076420)) (node (lf 16040845519) (lf 107764488110112) (lf 16040845519) (lf 16040845519)) (lf 210014640521278) (lf 1116994970222805003))) (node (node (node (lf 581639) (lf 15704342580) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 936838891573641224) (lf 3959873587) (lf 3959873587)) (lf 1843413) (lf 3506491)) (node (node (lf 3288604689) (lf 119852807651368) (lf 3288604689) (lf 3288604689)) (node (lf 7084410014100092207262) (lf 693631311247785996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8121032807) (lf 3506545)) (node (node (lf 10537361549) (lf 981894675969933364) (lf 10537361549) (lf 10537361549)) (node (lf 128107668971721) (lf 972858889278636052) (lf 128107668971721) (lf 128107668971721)) (lf 202317388120112) (lf 1053928081825431563)) (node (node (lf 22542605918217) (lf 9150593986731289870426) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 828759099465662500) (lf 14295916739) (lf 14295916739)) (lf 3293449) (lf 981901273039798283)))) (node (node (node (node (lf 548883) (lf 136348770959460) (lf 548883) (lf 548883)) (node (lf 11068532859376786292772) (lf 936825697433911304) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295802005) (lf 114360349933606) (lf 14295802005) (lf 14295802005)) (lf 3195163)) (node (node (lf 1155211) (lf 119860995244116) (lf 1155211) (lf 1155211)) (node (lf 105015777091763) (lf 936845488643506184) (lf 105015777091763) (lf 105015777091763)) (lf 15101321425) (lf 3195211)) (node (node (lf 14161240211) (lf 123152013983784) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 6051225691885624573972) (lf 15235326147) (lf 15235326147)) (lf 1925227) (lf 3539325)) (node (node (lf 10625612834976808796176) (lf 8265042165009354391606) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1679437) (lf 738675003700281370) (lf 1679437) (lf 1679437)) (lf 2023543) (lf 864785690750451723))) (node (node (node (lf 1597587) (lf 426024) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 828744803935240200) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 111063023042630) (lf 66526963769417) (lf 66526963769417)) (lf 3211559)) (node (node (lf 647185) (lf 85768618180636) (lf 647185) (lf 647185)) (node (lf 136902151184567) (lf 8781532959386884407304) (lf 136902151184567) (lf 136902151184567)) (lf 57731139018789) (lf 3490139)) (node (node (lf 10256632915856606773254) (lf 8043645201829859950636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7822338331541218279556) (lf 6125057704176870785044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315742797) (lf 327691)) (node (node (lf 55528894275619) (lf 954865382295502906) (lf 55528894275619) (lf 55528894275619)) (node (lf 1695823) (lf 114359544627226) (lf 1695823) (lf 1695823)) (lf 1693419988264583256) (lf 837769590141796363))) (node (node (node (lf 11074084997) (lf 11543543852) (lf 11074084997) (lf 11074084997)) (node (lf 4362477585) (lf 792708304429383688) (lf 4362477585) (lf 4362477585)) (node (lf 1558295504352788506) (lf 122059750096966) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 1433735) (lf 837764092583575592) (lf 1433735) (lf 1433735)) (node (lf 104466155454618) (lf 828743704692031500) (lf 104466155454618) (lf 104466155454618)) (lf 135805324288167) (lf 3424615)) (node (node (lf 8043618172539944263818) (lf 9150593961442522431532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 48933166964745) (lf 936845489448812564) (lf 48933166964745) (lf 48933166964745)) (lf 131407411994831) (lf 14630838362)) (node (node (lf 88859811084653856798556166) (lf 1008918473428697164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724066449) (lf 127555697704992) (lf 114912724066449) (lf 114912724066449)) (lf 3227907) (lf 105559827677195))) (node (node (node (lf 1122313) (lf 119858981978166) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 6494001586253917896712) (lf 12282388627) (lf 12282388627)) (lf 1745053) (lf 3309887)) (node (node (lf 11879456905) (lf 1008908577555300392) (lf 11879456905) (lf 11879456905)) (node (lf 1581121) (lf 7453178237092054122508) (lf 1581121) (lf 1581121)) (lf 8121032805) (lf 3252619)) (node (node (lf 2214846487) (lf 981901273039798324) (lf 2214846487) (lf 2214846487)) (node (lf 972891882211803272) (lf 999913476418420756) (lf 972891882211803272) (lf 972891882211803272)) (lf 974899) (lf 102263909990440)) (node (node (lf 57727112241161) (lf 1117015860944076896) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728659) (lf 936845490522554404) (lf 1728659) (lf 1728659)) (lf 3244301) (lf 1117009264881107028)))) (node (node (node (node (lf 1138821) (lf 1117021358502264843) (lf 1138821) (lf 1138821)) (node (lf 11812577444) (lf 6051198663690790535176) (lf 11812577444) (lf 11812577444)) (node (lf 14967054487) (lf 96761721258026) (lf 14967054487) (lf 14967054487)) (lf 3375389)) (node (node (lf 80999653353768227677749252) (lf 136353669906516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091735) (lf 101164197134344) (lf 105015777091735) (lf 105015777091735)) (lf 1859683) (lf 3490125)) (node (node (lf 46732801187861) (lf 1117019159478976552) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 693635711173345300) (lf 1613893) (lf 1613893)) (lf 13355938164705535475786) (lf 3441023)) (node (node (lf 2617548835) (lf 954863183272247350) (lf 2617548835) (lf 2617548835)) (node (lf 12249124496039062568972) (lf 855768595756744730) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 974951) (lf 1053936877918584839))) (node (node (node (lf 872488965) (lf 13422362664) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 936831194992132104) (lf 11879702695) (lf 11879702695)) (node (lf 16711885013) (lf 118761215950936) (lf 16711885013) (lf 16711885013)) (lf 3326247)) (node (node (lf 647199) (lf 85768618278940) (lf 647199) (lf 647199)) (node (lf 16644571321) (lf 1071931485487415304) (lf 16644571321) (lf 16644571321)) (lf 107598678076771388835266596) (lf 3375457)) (node (node (lf 12282224791) (lf 8633995055385167888428) (lf 12282224791) (lf 12282224791)) (node (lf 954875284611965060) (lf 7010501419716539875348) (lf 954875284611965060) (lf 954875284611965060)) (lf 892973) (lf 12214919222)) (node (node (lf 55528894341157) (lf 918839883811356736) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 114360215437344) (lf 6375989319) (lf 6375989319)) (lf 136904835801273) (lf 1116992772206690358))) (node (node (node (lf 13221601413) (lf 12214255668) (lf 13221601413) (lf 13221601413)) (node (lf 864788446912544912) (lf 114358336356360) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066907) (lf 1044953874765250648) (lf 122610245066907) (lf 122610245066907)) (lf 3473717)) (node (node (lf 1695919) (lf 981879282806915112) (lf 1695919) (lf 1695919)) (node (lf 4362592311) (lf 7453151215494289850380) (lf 4362592311) (lf 4362592311)) (lf 1071984270166999206) (lf 3457387)) (node (node (lf 18143888236565) (lf 1008906378532012084) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729259970569) (lf 114361558532116) (lf 57729259970569) (lf 57729259970569)) (lf 131407344681134) (lf 819207)) (node (node (lf 127005875298467) (lf 9150566961834990714964) (lf 127005875298467) (lf 127005875298467)) (node (lf 941365585509941392) (lf 13959217184) (lf 941365585509941392) (lf 941365585509941392)) (lf 3350935) (lf 1117002668079775816))) (node (node (node (lf 79791760605864921497911300) (lf 12483067962) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387172460461703188) (lf 747672309632122888) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 6510338139) (lf 3440961)) (node (node (lf 1204243) (lf 1116998268757737512) (lf 1204243) (lf 1204243)) (node (lf 175926222913568) (lf 101164465258508) (lf 175926222913568) (lf 175926222913568)) (lf 66527500738601) (lf 3449251)) (node (node (lf 4228112411) (lf 1117009263874179124) (lf 4228112411) (lf 4228112411)) (node (lf 8560262142083443753096) (lf 693636808805924886) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13651122103079349665842) (lf 109960491499560)) (node (node (lf 57727649128457) (lf 1117021358502264932) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933972254741) (lf 936856485638996004) (lf 48933972254741) (lf 48933972254741)) (lf 3244303) (lf 119853479051275))))) (node (node (node (node (node (lf 155653) (lf 1053965465221333003) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 5534653800828964536328) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486509076) (lf 1071971071530221604) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195157)) (node (node (lf 109960357789828) (lf 136352327729216) (lf 109960357789828) (lf 109960357789828)) (node (lf 30239992635415) (lf 8781397851398063046664) (lf 30239992635415) (lf 30239992635415)) (lf 15101321375) (lf 3211591)) (node (node (lf 10403094675) (lf 1117004865827602472) (lf 10403094675) (lf 10403094675)) (node (lf 12953518256) (lf 6493992581253686394892) (lf 12953518256) (lf 12953518256)) (lf 136904835915977) (lf 3219847)) (node (node (lf 10671579287) (lf 1053965465221333044) (lf 10671579287) (lf 10671579287)) (node (lf 129206375243971) (lf 114361558548502) (lf 129206375243971) (lf 129206375243971)) (lf 1859763) (lf 9328951336))) (node (node (node (lf 1204359) (lf 112160655638556) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 7010429355525432049672) (lf 1433647) (lf 1433647)) (node (lf 135254427451542) (lf 1044949474571255856) (lf 135254427451542) (lf 135254427451542)) (lf 3522845)) (node (node (lf 112711552835717) (lf 15435874404) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642742935) (lf 1071957875511640072) (lf 105015642742935) (lf 105015642742935)) (lf 6913024035) (lf 3539285)) (node (node (lf 116558232961156) (lf 981879282806980652) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042086981) (lf 101165002129428) (lf 55531042086981) (lf 55531042086981)) (lf 130857656139978) (lf 100064618266635)) (node (node (lf 3422904355) (lf 1008906378800791606) (lf 3422904355) (lf 3422904355)) (node (lf 13758980293) (lf 7969732114849716273178) (lf 13758980293) (lf 13758980293)) (lf 16712130743) (lf 112155286732811))) (node (node (node (lf 2483134469) (lf 819240) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 6125012661583527231496) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930377) (lf 114362363199556) (lf 136904298930377) (lf 136904298930377)) (lf 3244331)) (node (node (lf 1302673) (lf 981870487385358364) (lf 1302673) (lf 1302673)) (node (lf 1414162721943142426) (lf 5534689831825006821388) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61029808136231) (lf 3375461)) (node (node (lf 85232590957989897410068490) (lf 9150539918246993887276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736546106405347334) (lf 8191093040436098662420) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7449960551) (lf 12886007872)) (node (node (lf 94569074278532) (lf 9150593972437638709312) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040730831) (lf 972868784883023904) (lf 16040730831) (lf 16040730831)) (lf 7449862207) (lf 102261292744715))) (node (node (node (lf 73735) (lf 15033172020) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 7010501413119470108680) (lf 1466419) (lf 1466419)) (lf 1794261) (lf 3359035)) (node (node (lf 3288473613) (lf 1116987273641295912) (lf 3288473613) (lf 3288473613)) (node (lf 106115691405471) (lf 8781316788803793485836) (lf 106115691405471) (lf 106115691405471)) (lf 7047274597) (lf 3441009)) (node (node (lf 1279039888305635340) (lf 981890277923356724) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 114912455598217) (lf 8191237155624174780436) (lf 114912455598217) (lf 114912455598217)) (lf 1657385143260479536) (lf 16644104312)) (node (node (lf 1035927981531652230) (lf 1117009263874310228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 8560036937906308562980) (lf 6107603027) (lf 6107603027)) (lf 3211529) (lf 1053954470104891403)))) (node (node (node (node (lf 286731) (lf 128649974808587) (lf 286731) (lf 286731)) (node (lf 59926672416811) (lf 7010393326728413020168) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564368581) (lf 972878685722574886) (lf 14564368581) (lf 14564368581)) (lf 3277079)) (node (node (lf 221195) (lf 116561923440716) (lf 221195) (lf 221195)) (node (lf 11437512784544503578662) (lf 972852292208640008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 193520556818520) (lf 3342663)) (node (node (lf 12013723795) (lf 1035947767908483112) (lf 12013723795) (lf 12013723795)) (node (lf 6644359235) (lf 114358605103116) (lf 6644359235) (lf 6644359235)) (lf 136355080093896) (lf 3441021)) (node (node (lf 14966579351) (lf 1117021358502264884) (lf 14966579351) (lf 14966579351)) (node (lf 8634058124478226456714) (lf 114359276191766) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 958565) (lf 136348770959400))) (node (node (node (lf 1335435) (lf 126454307012636) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 7969660047360073564168) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332425) (lf 972885284000301124) (lf 53332287332425) (lf 53332287332425)) (lf 3277089)) (node (node (lf 7527046286980976582794) (lf 136355146301546) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653869361651925142) (lf 7453367386077380771848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15772442819) (lf 3391835)) (node (node (lf 10256632915856606773254) (lf 8264961094718503436332) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747322053) (lf 972858889278324756) (lf 117111747322053) (lf 117111747322053)) (lf 130857656139978) (lf 10470121500)) (node (node (lf 12013854883) (lf 1053942375477182518) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 882806692369694746) (lf 114912724033677) (lf 114912724033677)) (lf 2039929) (lf 128649974415371))) (node (node (node (lf 4630814725) (lf 11543150636) (lf 4630814725) (lf 4630814725)) (node (lf 4362477613) (lf 693629114103578632) (lf 4362477613) (lf 4362477613)) (node (lf 1558297154224275530) (lf 1044949475913433156) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522861)) (node (node (lf 1433739) (lf 1116978477548732444) (lf 1433739) (lf 1433739)) (node (lf 104466155454618) (lf 6124985642184786214924) (lf 104466155454618) (lf 104466155454618)) (lf 128108608643239) (lf 3506533)) (node (node (lf 120409073901723) (lf 9150566939844758159404) (lf 120409073901723) (lf 120409073901723)) (node (lf 57729259987013) (lf 936839991890591764) (lf 57729259987013) (lf 57729259987013)) (lf 7449927759) (lf 13690830859)) (node (node (lf 56628540153895) (lf 8634112164368642523208) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912858317001) (lf 12348604448) (lf 114912858317001) (lf 114912858317001)) (lf 210014103650366) (lf 918839882200645643))) (node (node (node (lf 1122439) (lf 16643981364) (lf 1122439) (lf 1122439)) (node (lf 3959840803) (lf 7969732104954111623176) (lf 3959840803) (lf 3959840803)) (lf 1843405) (lf 3522875)) (node (node (lf 9731940489) (lf 123151745187880) (lf 9731940489) (lf 9731940489)) (node (lf 864796144299262110) (lf 828747003226963980) (lf 864796144299262110) (lf 864796144299262110)) (lf 7047274569) (lf 3359091)) (node (node (lf 86321998758028) (lf 109957874253876) (lf 86321998758028) (lf 86321998758028)) (node (lf 119311039013001) (lf 999880487445512212) (lf 119311039013001) (lf 119311039013001)) (lf 958547) (lf 1116978477548142603)) (node (node (lf 57727112241189) (lf 1053962166686482522) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916691) (lf 7010555471708161441828) (lf 14295916691) (lf 14295916691)) (lf 3326217) (lf 1008922873824018516)))) (node (node (node (node (lf 548899) (lf 1053968765970890854) (lf 548899) (lf 548899)) (node (lf 11068532859376786292748) (lf 7969624018563054534664) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 972894631594852500) (lf 972891879862108198) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244315)) (node (node (lf 1269899) (lf 123159530176596) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 7969786148149640167432) (lf 101717107957927) (lf 101717107957927)) (lf 123710025179345) (lf 3375437)) (node (node (lf 7748434236364146507923) (lf 1053965465221333032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161633475) (lf 6125012668180596998164) (lf 14161633475) (lf 14161633475)) (lf 61030076801099) (lf 3359103)) (node (node (lf 10625756950164884652048) (lf 918834386253217846) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336231399437) (lf 747682203089240090) (lf 42336231399437) (lf 42336231399437)) (lf 991351) (lf 981879282806915083))) (node (node (node (lf 1597603) (lf 12214255656) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 7231799291609604079624) (lf 4228243495) (lf 4228243495)) (node (lf 1549304248486494280) (lf 13960151110) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3227943)) (node (node (lf 90119) (lf 774704901304713244) (lf 90119) (lf 90119)) (node (lf 12886417590) (lf 909801896486158344) (lf 12886417590) (lf 12886417590)) (lf 107598678076773038304280644) (lf 3539291)) (node (node (lf 100615985488019) (lf 864785693166534700) (lf 100615985488019) (lf 100615985488019)) (node (lf 918844288368394372) (lf 738671705568083988) (lf 918844288368394372) (lf 918844288368394372)) (lf 7315742765) (lf 1138728)) (node (node (lf 29140078370853) (lf 1008908577824047162) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302214727) (lf 747687700647411744) (lf 5302214727) (lf 5302214727)) (lf 1693419988130267224) (lf 981884780365135883))) (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (node (lf 91880723694654925561987088) (lf 101164196823048) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967070923) (lf 127557308317766) (lf 14967070923) (lf 14967070923)) (lf 3375413)) (node (node (lf 1695879) (lf 864785690750451752) (lf 1695879) (lf 1695879)) (node (lf 1564735) (lf 7010429357724455305228) (lf 1564735) (lf 1564735)) (lf 131407143526567) (lf 3359083)) (node (node (lf 8043618171440365453450) (lf 1053936877919043628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 882806691967041556) (lf 57729259986953) (lf 57729259986953)) (lf 131407411994799) (lf 14630469643)) (node (node (lf 88859811120685952419553286) (lf 1053954470105088076) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 123709085556881) (lf 104458302767136) (lf 123709085556881) (lf 123709085556881)) (lf 3252619) (lf 105562445217856))) (node (node (node (lf 40134926016521) (lf 12214632502) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550824099) (lf 828753600028393480) (lf 12550824099) (lf 12550824099)) (lf 1679517) (lf 3350935)) (node (node (lf 14026940553) (lf 954868679756480552) (lf 14026940553) (lf 14026940553)) (node (lf 35738356162593) (lf 936833394283855884) (lf 35738356162593) (lf 35738356162593)) (lf 7047258185) (lf 3375481)) (node (node (lf 4228128799) (lf 1008922871206674484) (lf 4228128799) (lf 4228128799)) (node (lf 1044949476249731208) (lf 1044949472692207636) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 811091) (lf 105557411561483)) (node (node (lf 26940786647049) (lf 9150639026026098540640) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698569875) (lf 8560081973902582349860) (lf 14698569875) (lf 14698569875)) (lf 3293453) (lf 1117009263874179083)))) (node (node (node (node (lf 1204357) (lf 1117021359777448042) (lf 1204357) (lf 1204357)) (node (lf 96768634421388) (lf 6124985639985762959368) (lf 96768634421388) (lf 96768634421388)) (node (lf 16577667223) (lf 114361020842026) (lf 16577667223) (lf 16577667223)) (lf 3391773)) (node (node (lf 81000833945388945089052676) (lf 14630551642) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107859607) (lf 909828288926007304) (lf 101717107859607) (lf 101717107859607)) (lf 6913040483) (lf 3375445)) (node (node (lf 10182981046450943836164) (lf 1117021358502264872) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 42336097181763) (lf 936833394820726804) (lf 42336097181763) (lf 42336097181763)) (lf 13355938164705535475754) (lf 3473791)) (node (node (lf 2885984291) (lf 8634031089679745056822) (lf 2885984291) (lf 2885984291)) (node (lf 1495254455082844172) (lf 84667093221402) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 974903) (lf 1053936877918584843))) (node (node (node (lf 1409359877) (lf 13690830888) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 7969669054559328321544) (lf 12819243183) (lf 12819243183)) (node (lf 15101272265) (lf 127557308973160) (lf 15101272265) (lf 15101272265)) (lf 3408169)) (node (node (lf 647215) (lf 1035913683047710748) (lf 647215) (lf 647215)) (node (lf 1531963) (lf 7969903241739952013320) (lf 1531963) (lf 1531963)) (lf 107598678076773038304034852) (lf 3408225)) (node (node (lf 819742003734659206) (lf 8043735273822407524396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 56630151028807) (lf 738671707447132180) (lf 56630151028807) (lf 56630151028807)) (lf 7315693645) (lf 12214951990)) (node (node (lf 55528894275589) (lf 954868680830386240) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731143) (lf 972867685371379744) (lf 7449731143) (lf 7449731143)) (lf 136905708339416) (lf 1116992771199516683))) (node (node (node (lf 11074183301) (lf 13422362676) (lf 11074183301) (lf 11074183301)) (node (lf 105564995961004) (lf 972852292208558088) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245001371) (lf 1071984268622545000) (lf 122610245001371) (lf 122610245001371)) (lf 3506485)) (node (node (lf 7600842271574581133446) (lf 1008900880973791272) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228341815) (lf 936830095748923404) (lf 4228341815) (lf 4228341815)) (lf 1108013067185963174) (lf 3506539)) (node (node (lf 18143888236557) (lf 100062269456436) (lf 18143888236557) (lf 18143888236557)) (node (lf 57730333745161) (lf 936853186030321684) (lf 57730333745161) (lf 57730333745161)) (lf 131407076245678) (lf 1106020)) (node (node (lf 127005875364007) (lf 1008922871475208276) (lf 127005875364007) (lf 127005875364007)) (node (lf 1008921229322190992) (lf 118761215164448) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3449251) (lf 954875276826345483))) (node (node (node (lf 9740205152083120300038) (lf 126456320278586) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11363716796102272647188) (lf 7453232278088559411208) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6376087631) (lf 3506497)) (node (node (lf 1543675923) (lf 109957874253864) (lf 1543675923) (lf 1543675923)) (node (lf 106115691389105) (lf 855760899175350284) (lf 106115691389105) (lf 106115691389105)) (lf 57731139051561) (lf 3473785)) (node (node (lf 6375596059) (lf 119853479051316) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 82468069965846) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 119852807553035)) (node (node (lf 10920940892388331929636) (lf 666609718516678668) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12544308436063486623812) (lf 114360215715876) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260687) (lf 1053962166686400523))))) (node (node (node (node (node (lf 286725) (lf 1117015861950873696) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 5682227753418909384712) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 936845490656772134) (lf 119311307530437) (lf 119311307530437)) (lf 3162391)) (node (node (lf 109960827576454) (lf 112163608428616) (lf 109960827576454) (lf 109960827576454)) (node (lf 34638307581975) (lf 855758700152176648) (lf 34638307581975) (lf 34638307581975)) (lf 1008928926708908190) (lf 3227975)) (node (node (lf 12013707411) (lf 981901273039798312) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 909804095509184524) (lf 4765294659) (lf 4765294659)) (lf 136355080093896) (lf 3375485)) (node (node (lf 12819095707) (lf 1117015860944044084) (lf 12819095707) (lf 12819095707)) (node (lf 129206509461699) (lf 972878684648833046) (lf 129206509461699) (lf 129206509461699)) (lf 1728691) (lf 126453166161960))) (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 7231790284410349322248) (lf 3288719403) (lf 3288719403)) (node (lf 135254830153878) (lf 107764488126532) (lf 135254830153878) (lf 135254830153878)) (lf 3178785)) (node (node (lf 112711552966797) (lf 15704342628) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322647) (lf 936853185225015304) (lf 135802505322647) (lf 135802505322647)) (lf 15772475619) (lf 3178841)) (node (node (lf 954848892909928580) (lf 1008900880973856812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042021381) (lf 855765297221861396) (lf 55531042021381) (lf 55531042021381)) (lf 15973834978) (lf 10469212167)) (node (node (lf 11208532131) (lf 8634085132875273601078) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 882790193923702810) (lf 112713566560397) (lf 112713566560397)) (lf 2023655) (lf 119852807651339))) (node (node (node (lf 4630618117) (lf 15435874344) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 6493947543058389352456) (lf 1450033) (lf 1450033)) (node (lf 1117015867454554312) (lf 999906875724578884) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309867)) (node (node (lf 1433745) (lf 9150566931048665137180) (lf 1433745) (lf 1433745)) (node (lf 11584834533905444192282) (lf 5682263784414951669772) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 108203214782563847118798886) (lf 3391845)) (node (node (lf 102815008792731) (lf 8265123224305089069100) (lf 102815008792731) (lf 102815008792731)) (node (lf 12027736546106338197510) (lf 747678904822841364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 909419) (lf 12885426187)) (node (node (lf 11074289796) (lf 1035933474257403968) (lf 11074289796) (lf 11074289796)) (node (lf 14966972619) (lf 4697964576) (lf 14966972619) (lf 14966972619)) (lf 210014640652382) (lf 102263910334522))) (node (node (node (lf 188423) (lf 819252) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 738665110377365512) (lf 3691421747) (lf 3691421747)) (lf 1794253) (lf 3391803)) (node (node (lf 2214731785) (lf 105557411659816) (lf 2214731785) (lf 2214731785)) (node (lf 105015911309487) (lf 6051225687487578062860) (lf 105015911309487) (lf 105015911309487)) (lf 57731273498697) (lf 3457393)) (node (node (lf 1279038238836817932) (lf 1008911876090232884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 119310502109321) (lf 8560172037099036901396) (lf 119310502109321) (lf 119310502109321)) (lf 202317522370608) (lf 16643981323)) (node (node (lf 8486322024707295297670) (lf 9150639019429028773972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933395) (lf 792723697592254500) (lf 5704933395) (lf 5704933395)) (lf 3227913) (lf 1117004865827602443)))) (node (node (node (node (lf 548875) (lf 128652189450340) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 7231754255613330292744) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368533) (lf 882796791127900198) (lf 14564368533) (lf 14564368533)) (lf 3293463)) (node (node (lf 352267) (lf 13691027532) (lf 352267) (lf 352267)) (node (lf 11437512784544503578646) (lf 7010555456314998652936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 193520556818464) (lf 3457353)) (node (node (lf 14161207443) (lf 1053962166686400552) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 1044949472155336716) (lf 13624713411) (lf 13624713411)) (lf 136355080093896) (lf 3473789)) (node (node (lf 14966841503) (lf 837769592960401462) (lf 14966841503) (lf 14966841503)) (node (lf 8634058123378647646346) (lf 972891878788366358) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 958549) (lf 819749693805658123))) (node (node (node (lf 1597579) (lf 136349911810076) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 8191020976244990836744) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 999906881764573252) (lf 66526963769429) (lf 66526963769429)) (lf 3195173)) (node (node (lf 139275) (lf 774704900767809564) (lf 139275) (lf 139275)) (node (lf 9076626847213796245654) (lf 936856483759947784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15772442787) (lf 3440987)) (node (node (lf 1252017190627065862) (lf 819749696892747820) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 117111478853765) (lf 1044916484389994516) (lf 117111478853765) (lf 117111478853765)) (lf 893035) (lf 327687)) (node (node (lf 15235080355) (lf 1116992771199893558) (lf 15235080355) (lf 15235080355)) (node (lf 14027432077) (lf 101165405093914) (lf 14027432077) (lf 14027432077)) (lf 13872496543863466164312) (lf 136348502523956))) (node (node (node (lf 9463472261) (lf 105564659515436) (lf 9463472261) (lf 9463472261)) (node (lf 4362477609) (lf 738665108095631368) (lf 4362477609) (lf 4362477609)) (node (lf 1558297154224275482) (lf 8191327254005001420868) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178801)) (node (node (lf 1695883) (lf 9150638988642703196188) (lf 1695883) (lf 1695883)) (node (lf 12752216218) (lf 666609713483513868) (lf 12752216218) (lf 12752216218)) (lf 135805726957799) (lf 3539301)) (node (node (lf 6862900449933387776138) (lf 1008900881242652716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 40136939708425) (lf 8191102047635353419796) (lf 40136939708425) (lf 40136939708425)) (lf 909359) (lf 14228185172)) (node (node (lf 30239724199971) (lf 9150620998433449492552) (lf 30239724199971) (lf 30239724199971)) (node (lf 123709085573325) (lf 13960151072) (lf 123709085573325) (lf 123709085573325)) (lf 3187075) (lf 981890277923356683))) (node (node (node (lf 1237127) (lf 112162400469046) (lf 1237127) (lf 1237127)) (node (lf 12550856883) (lf 8560027915313891016712) (lf 12550856883) (lf 12550856883)) (lf 1843357) (lf 3162431)) (node (node (lf 11879456909) (lf 6711312424) (lf 11879456909) (lf 11879456909)) (node (lf 864796144030826654) (lf 7010456379322219577356) (lf 864796144030826654) (lf 864796144030826654)) (lf 7047274537) (lf 3391859)) (node (node (lf 1302559) (lf 112156897542196) (lf 1302559) (lf 1302559)) (node (lf 128107132035209) (lf 936859783100186644) (lf 128107132035209) (lf 128107132035209)) (lf 974947) (lf 94567328481320)) (node (node (lf 26940786663433) (lf 1117012562409193562) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794259) (lf 792723699068698660) (lf 1794259) (lf 1794259)) (lf 3178765) (lf 116554944118795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019160485757030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 5682263782215928414216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14967054547) (lf 999913477626380326) (lf 14967054547) (lf 14967054547)) (lf 3277083)) (node (node (lf 1663115) (lf 14227898452) (lf 1663115) (lf 1663115)) (node (lf 101717107957911) (lf 8560081958509419560968) (lf 101717107957911) (lf 101717107957911)) (lf 15101272273) (lf 3391821)) (node (node (lf 1220629) (lf 126450683117608) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 828747003763834900) (lf 15235375299) (lf 15235375299)) (lf 61030076604459) (lf 3383707)) (node (node (lf 10625756967207516225552) (lf 9150503894947532996662) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1495254455082893380) (lf 84665214173210) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 8121147495) (lf 1008900880973791243))) (node (node (node (lf 7158066364012550996100) (lf 12482723880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 675614715594063880) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 122058139484230) (lf 15101272277) (lf 15101272277)) (lf 3260711)) (node (node (lf 253963) (lf 774704904525938716) (lf 253963) (lf 253963)) (node (lf 16644513974) (lf 114358336667656) (lf 16644513974) (lf 16644513974)) (lf 107598678076773038304280612) (lf 3318163)) (node (node (lf 10671546515) (lf 9150449846254446313516) (lf 10671546515) (lf 10671546515)) (node (lf 954873085387358340) (lf 6493992585651732906004) (lf 954873085387358340) (lf 954873085387358340)) (lf 893029) (lf 11543085067)) (node (node (lf 55528357437477) (lf 1035930175722520634) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989323) (lf 792723697592205344) (lf 6375989323) (lf 6375989323)) (lf 136905775456441) (lf 1008906378532012043))) (node (node (node (lf 10000375941) (lf 128654404042796) (lf 10000375941) (lf 10000375941)) (node (lf 106114751783085) (lf 882780298318970888) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070875) (lf 999917870841004102) (lf 14967070875) (lf 14967070875)) (lf 3391797)) (node (node (lf 1433759) (lf 900814488306286632) (lf 1433759) (lf 1433759)) (node (lf 35738356244511) (lf 7231790286609372577804) (lf 35738356244511) (lf 35738356244511)) (lf 135805726941351) (lf 3391851)) (node (node (lf 8043618172539877081226) (lf 1116987273641754668) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57730333745221) (lf 101165002440724) (lf 57730333745221) (lf 57730333745221)) (lf 131407344877774) (lf 15033491552)) (node (node (lf 88859811120685952352403462) (lf 981901273710936148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1008921229322191048) (lf 107756837699616) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3260675) (lf 1035933476740448320))) (node (node (node (lf 9740061023700435124228) (lf 126456051843126) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550824083) (lf 7010510420318724866056) (lf 12550824083) (lf 12550824083)) (lf 1008926177527169180) (lf 3375425)) (node (node (lf 14027202705) (lf 1008911876090232872) (lf 14027202705) (lf 14027202705)) (node (lf 175926223028272) (lf 738667307118886924) (lf 175926223028272) (lf 175926223028272)) (lf 7047258153) (lf 3408249)) (node (node (lf 6375612447) (lf 116554944118836) (lf 6375612447) (lf 6375612447)) (node (lf 1044953874296242312) (lf 1071971070456479764) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 811059) (lf 105562444922920)) (node (node (lf 57727649128485) (lf 1053968763756265572) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 114361558663204) (lf 1744981) (lf 1744981)) (lf 3162383) (lf 1117009265149542484)))) (node (node (node (node (lf 1335429) (lf 10469310492) (lf 1335429) (lf 1335429)) (node (lf 11812577420) (lf 666607514460258312) (lf 11812577420) (lf 11812577420)) (node (lf 14967005335) (lf 13959217194) (lf 14967005335) (lf 14967005335)) (lf 3440925)) (node (node (lf 81000834017446539126980612) (lf 136354072559706) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 114361558433800) (lf 135802102669479) (lf 135802102669479)) (lf 7181475939) (lf 3391829)) (node (node (lf 85771907383428) (lf 819749693805723692) (lf 85771907383428) (lf 85771907383428)) (node (lf 46734412161093) (lf 738671705165398036) (lf 46734412161093) (lf 46734412161093)) (lf 13355938164705535279146) (lf 3506559)) (node (node (lf 2886000675) (lf 9150539923744552026166) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 114359544315930) (lf 114912724082885) (lf 114912724082885)) (lf 7986798647) (lf 100059182432267))) (node (node (node (lf 2483101701) (lf 14227767336) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 8191029983444245594120) (lf 16040468655) (lf 16040468655)) (node (lf 16711950553) (lf 1071984267011932264) (lf 16711950553) (lf 16711950553)) (lf 3522857)) (node (node (lf 81605370723245044590002182) (lf 819740900799725596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 972891877848842248) (lf 34638576050203) (lf 34638576050203)) (lf 1892455) (lf 3440993)) (node (node (lf 1269787) (lf 8265096202707324796972) (lf 1269787) (lf 1269787)) (node (lf 12027628456416746422278) (lf 7453223277486374420500) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 7315693613) (lf 12483354682)) (node (node (lf 88255274378863047984037892) (lf 981890278594658368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449862223) (lf 792724797103849504) (lf 7449862223) (lf 7449862223)) (lf 136905708339384) (lf 864793387331960843))) (node (node (node (lf 13221666949) (lf 13690830900) (lf 13221666949) (lf 13221666949)) (node (lf 97318457409680) (lf 6125057697579801018376) (lf 97318457409680) (lf 97318457409680)) (lf 120410684874907) (lf 3522869)) (node (node (lf 1187857) (lf 94564711235624) (lf 1187857) (lf 1187857)) (node (lf 96111964126363120197550110) (lf 7969660049559096819724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1108016365787996326) (lf 3285391)) (node (node (lf 15944730714125) (lf 1053942375476805684) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101532535098123534404) (lf 882786895523250196) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 7449976881) (lf 1138788)) (node (node (lf 819750800901554310) (lf 9150593983432754987092) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1008921229322158224) (lf 127557308317728) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3482023) (lf 981896874993221643))) (node (node (node (lf 79174032212100) (lf 116561118134336) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387172460461588500) (lf 936839991085285384) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 12913153249393756454942) (lf 3522881)) (node (node (lf 1812111379) (lf 1035937872303685672) (lf 1812111379) (lf 1812111379)) (node (lf 106115624272048) (lf 76970511826956) (lf 106115624272048) (lf 106115624272048)) (lf 8121032777) (lf 3506553)) (node (node (lf 4228112407) (lf 1053962166686400564) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 6493992586751244533782) (lf 58829979623499) (lf 58829979623499)) (lf 2023635) (lf 123154362794024)) (node (node (lf 10920940892388331913224) (lf 114359142359060) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12544308436063486623764) (lf 972891879727890468) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293455) (lf 1117012562409111563))))) (node (node (node (node (node (lf 548869) (lf 1117015862219309152) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 630578716770140168) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530389) (lf 8560081975002093977638) (lf 119311307530389) (lf 119311307530389)) (lf 3211543)) (node (node (lf 1138699) (lf 116561655005256) (lf 1138699) (lf 1138699)) (node (lf 65425170161703) (lf 74771488653320) (lf 65425170161703) (lf 65425170161703)) (lf 1843297) (lf 3260743)) (node (node (lf 14161191059) (lf 1008922871206674472) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 114358604873740) (lf 5033746499) (lf 5033746499)) (lf 16644907238) (lf 3391869)) (node (node (lf 14966579355) (lf 128649974808628) (lf 14966579355) (lf 14966579355)) (node (lf 8043708269824413548682) (lf 936856484699471894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 135255098540210) (lf 128652189450280))) (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 666607516339306504) (lf 3288719399) (lf 3288719399)) (node (lf 135254830104726) (lf 909834889216999492) (lf 135254830104726) (lf 135254830104726)) (lf 3211553)) (node (node (lf 6346382602072256233604) (lf 16643981412) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968320663) (lf 7969849198544423469064) (lf 135801968320663) (lf 135801968320663)) (lf 15504007363) (lf 3277145)) (node (node (lf 116558702747780) (lf 94564711301164) (lf 116558702747780) (lf 116558702747780)) (node (lf 117111478853827) (lf 81368558338068) (lf 117111478853827) (lf 117111478853827)) (lf 15973834954) (lf 10470088732)) (node (node (lf 12013838499) (lf 9150593966940080570422) (lf 12013838499) (lf 12013838499)) (node (lf 13758980237) (lf 114359544397850) (lf 13758980237) (lf 13758980237)) (lf 16577781943) (lf 6711312395))) (node (node (node (lf 2483200005) (lf 15704342568) (lf 2483200005) (lf 2483200005)) (node (lf 35737416605737) (lf 828747002958528520) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 1044942872669372484) (lf 1794139) (lf 1794139)) (lf 3391789)) (node (node (lf 1695889) (lf 1008892085149630492) (lf 1695889) (lf 1695889)) (node (lf 105015911276699) (lf 666609712812425228) (lf 105015911276699) (lf 105015911276699)) (lf 108203214755541699262988326) (lf 3424613)) (node (node (lf 102814874558611) (lf 981879283478380588) (lf 102814874558611) (lf 102814874558611)) (node (lf 1646665) (lf 6494001592850987663380) (lf 1646665) (lf 1646665)) (lf 7449960527) (lf 13422878792)) (node (node (lf 94569074278532) (lf 1053947873035321408) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 96761721258016) (lf 16040714443) (lf 16040714443)) (lf 210014640652350) (lf 1035930178205564986))) (node (node (node (lf 319495) (lf 15435874356) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 7453223270889304653832) (lf 3959857203) (lf 3959857203)) (lf 1794205) (lf 3473723)) (node (node (lf 3288473609) (lf 116553870114856) (lf 3288473609) (lf 3288473609)) (node (lf 105015911309471) (lf 6125012663782550487052) (lf 105015911309471) (lf 105015911309471)) (lf 57731273498665) (lf 3482023)) (node (node (lf 86322065875085) (lf 105559827677236) (lf 86322065875085) (lf 86322065875085)) (node (lf 128106595131529) (lf 114359141974036) (lf 128106595131529) (lf 128106595131529)) (lf 202317522337840) (lf 85768618082315)) (node (node (lf 26940786663461) (lf 1008926170010091610) (lf 26940786663461) (lf 26940786663461)) (node (lf 1745107) (lf 855774093314965540) (lf 1745107) (lf 1745107)) (lf 3260681) (lf 1117004867103031372)))) (node (node (node (node (lf 286739) (lf 136347495727115) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 630578719320277000) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 936856485773213734) (lf 119311307415701) (lf 119311307415701)) (lf 3326231)) (node (node (lf 614411) (lf 126457528238156) (lf 614411) (lf 614411)) (node (lf 11437512780695877238806) (lf 792708305905909768) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 193520556769312) (lf 3490121)) (node (node (lf 12013756563) (lf 1117012562409111592) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 6051207677487115059220) (lf 14161584323) (lf 14161584323)) (lf 16644907208) (lf 3506557)) (node (node (lf 53330676293661) (lf 8486340043499488362550) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634058124478159274122) (lf 1044949472826425366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 958517) (lf 837764092583575563))) (node (node (node (lf 1335443) (lf 11543085096) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 5682272789415183171592) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 1044942878038360132) (lf 66526426865737) (lf 66526426865737)) (lf 3162407)) (node (node (lf 253969) (lf 85765396955164) (lf 253969) (lf 253969)) (node (lf 9076653868811560468630) (lf 7969876220142187741192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1053968771877191842) (lf 3473755)) (node (node (lf 1252030385236402182) (lf 8633895976193365557292) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 954875284611965122) (lf 1071938082556870676) (lf 954875284611965122) (lf 954875284611965122)) (lf 7315742821) (lf 1105960)) (node (node (lf 1351717) (lf 9150639002936354357302) (lf 1351717) (lf 1351717)) (node (lf 13758931085) (lf 1044936278955327514) (lf 13758931085) (lf 13758931085)) (lf 1693419988264583272) (lf 136347495333899))) (node (node (node (lf 10000343173) (lf 123156845821996) (lf 10000343173) (lf 10000343173)) (node (lf 3288670225) (lf 747672307484590088) (lf 3288670225) (lf 3288670225)) (node (lf 1558297154224209946) (lf 118761215164486) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244337)) (node (node (lf 1302663) (lf 819749693805658152) (lf 1302663) (lf 1302663)) (node (lf 12550815898) (lf 6493920523659648335884) (lf 12550815898) (lf 12550815898)) (lf 131407277777063) (lf 3359079)) (node (node (lf 8043492070650799079562) (lf 8634085127377715462188) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57730333745223) (lf 114359141744660) (lf 57730333745223) (lf 57730333745223)) (lf 7449927759) (lf 14227767307)) (node (node (lf 88858040197222780681601030) (lf 954875277900152908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123709085556937) (lf 118759604551712) (lf 123709085556937) (lf 123709085556937)) (lf 3195139) (lf 1008911876090232843))) (node (node (node (lf 1368199) (lf 116560447045686) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 747672307753074696) (lf 12282388643) (lf 12282388643)) (lf 1745101) (lf 3244351)) (node (node (lf 14026940557) (lf 128649974415400) (lf 14026940557) (lf 14026940557)) (node (lf 860289795624386718) (lf 693631313126834188) (lf 860289795624386718) (lf 860289795624386718)) (lf 66527500755017) (lf 3424627)) (node (node (lf 2214846491) (lf 1117004865827602484) (lf 2214846491) (lf 2214846491)) (node (lf 1044953874766045380) (lf 972891878654148628) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 974931) (lf 102258474024971)) (node (node (lf 57727649128487) (lf 1053965465221365856) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728707) (lf 7453277329477995986980) (lf 1728707) (lf 1728707)) (lf 3195149) (lf 1053958868151468043)))) (node (node (node (node (lf 1106053) (lf 1117019160754192486) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 666607513789169672) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564352151) (lf 1044949473900167206) (lf 14564352151) (lf 14564352151)) (lf 3293467)) (node (node (lf 1155085) (lf 126458065109076) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 882806691161735176) (lf 105015777091751) (lf 105015777091751)) (lf 123709958062288) (lf 3457357)) (node (node (lf 46732801122323) (lf 136347495727144) (lf 46732801122323) (lf 46732801122323)) (node (lf 1017928978064244931) (lf 7010456383720266088468) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 58830516477995) (lf 3408255)) (node (node (lf 1335331) (lf 8265096208204882935862) (lf 1335331) (lf 1335331)) (node (lf 1495254455082893324) (lf 101165404782618) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 8121147447) (lf 94564711235595))) (node (node (node (lf 1089541) (lf 12885426216) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 7453160220494521352200) (lf 7449600047) (lf 7449600047)) (node (lf 14564368585) (lf 972888582535184458) (lf 14564368585) (lf 14564368585)) (lf 3309863)) (node (node (lf 385035) (lf 819740897712701468) (lf 385035) (lf 385035)) (node (lf 136352328261814) (lf 972852292208869384) (lf 136352328261814) (lf 136352328261814)) (lf 107598678058756990325784612) (lf 3342687)) (node (node (lf 12282159251) (lf 918828888695078956) (lf 12282159251) (lf 12282159251)) (node (lf 954875284410613892) (lf 828752501322055700) (lf 954875284410613892) (lf 954875284410613892)) (lf 893005) (lf 1105972)) (node (node (lf 55528894308389) (lf 8043681241621995257920) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731147) (lf 90164651393056) (lf 7449731147) (lf 7449731147)) (lf 136905775325369) (lf 100062269456395))) (node (node (node (lf 11074117765) (lf 136350985551916) (lf 11074117765) (lf 11074117765)) (node (lf 106114751766673) (lf 74771488571400) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066955) (lf 1044949476316086346) (lf 122610245066955) (lf 122610245066955)) (lf 3424565)) (node (node (lf 1695903) (lf 954857684640038952) (lf 1695903) (lf 1695903)) (node (lf 4362592315) (lf 666609715362562060) (lf 4362592315) (lf 4362592315)) (lf 1108016365787996386) (lf 3441003)) (node (node (lf 1286173) (lf 9150638997438796218412) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 909828289731313684) (lf 48933166948361) (lf 48933166948361)) (lf 131407344877742) (lf 15033171979)) (node (node (lf 127005338427555) (lf 8634058127770183745620) (lf 127005338427555) (lf 127005338427555)) (node (lf 8265082710607389065360) (lf 114362363183136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3318163) (lf 1035937874786959432))) (node (node (node (lf 9740205138888510980100) (lf 128655075131446) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387172460461703204) (lf 7231871349203642138632) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1826911) (lf 3408193)) (node (node (lf 936845489248239752) (lf 105559827677224) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 175926223028256) (lf 747674506507845644) (lf 175926223028256) (lf 175926223028256)) (lf 66527500738633) (lf 3424633)) (node (node (lf 2080595991) (lf 1053958868151468084) (lf 2080595991) (lf 2080595991)) (node (lf 1044953874766045320) (lf 8560262109091584475156) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 679987) (lf 109960223064104)) (node (node (lf 57727112224777) (lf 1117019159478976612) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933972369477) (lf 936853187104063524) (lf 48933972369477) (lf 48933972369477)) (lf 3211535) (lf 1008926169741606923)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (node (lf 11611177100) (lf 6493920521460625080328) (lf 11611177100) (lf 11611177100)) (node (lf 135254830153938) (lf 936853187909369904) (lf 135254830153938) (lf 135254830153938)) (lf 3473693)) (node (node (lf 95118293082253) (lf 15033204832) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015642841239) (lf 972878683709308936) (lf 105015642841239) (lf 105015642841239)) (lf 6778806339) (lf 3424597)) (node (node (lf 954848892909928580) (lf 864785690750517292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505183301) (lf 747678904554356756) (lf 55530505183301) (lf 55530505183301)) (lf 13355929156955920744490) (lf 3539327)) (node (node (lf 3422871587) (lf 981884781036519478) (lf 3422871587) (lf 3422871587)) (node (lf 14027432139) (lf 6125057707475405668378) (lf 14027432139) (lf 14027432139)) (lf 16712130791) (lf 105557411659787))) (node (node (node (lf 4630585349) (lf 14630469672) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 693629111553441800) (lf 12819226791) (lf 12819226791)) (node (lf 16711885001) (lf 114361960546366) (lf 16711885001) (lf 16711885001)) (lf 3162411)) (node (node (lf 1187979) (lf 9150503880653881835548) (lf 1187979) (lf 1187979)) (node (lf 1414164371814629402) (lf 1044949471886901256) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 61029942616135) (lf 3490145)) (node (node (lf 50031738724379) (lf 954857685714108460) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217785703672605851654) (lf 936838892378947604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315497005) (lf 12482723851)) (node (node (lf 94569074278532) (lf 8634058116775067467840) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448523) (lf 91264163037216) (lf 14027448523) (lf 14027448523)) (lf 136905708208312) (lf 918836583665713163))) (node (node (node (lf 13221798021) (lf 14227767348) (lf 13221798021) (lf 13221798021)) (node (lf 105564995960976) (lf 738665108498317320) (lf 105564995960976) (lf 105564995960976)) (lf 999919527894007962) (lf 3359031)) (node (node (lf 1140957193) (lf 1035922479140667432) (lf 1140957193) (lf 1140957193)) (node (lf 106115691405495) (lf 8191020978444014092300) (lf 106115691405495) (lf 106115691405495)) (lf 1108016365720846502) (lf 3375473)) (node (node (lf 18143888187405) (lf 1008908577555300404) (lf 18143888187405) (lf 18143888187405)) (node (lf 12101532535098123517960) (lf 936856484565254164) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 7449944113) (lf 15436144742)) (node (node (lf 1035923583015338118) (lf 1035944469373681748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229187940496) (lf 6494001601647080685604) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3383707) (lf 1008918473160097803))) (node (node (node (lf 900799099506311300) (lf 12885721152) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 7969741112153366380552) (lf 1499191) (lf 1499191)) (lf 15101321435) (lf 3547567)) (node (node (lf 1812127763) (lf 1053952271081603112) (lf 1812127763) (lf 1812127763)) (node (lf 12953567416) (lf 114358604791820) (lf 12953567416) (lf 12953567416)) (lf 8121032745) (lf 3539321)) (node (node (lf 6375596055) (lf 1117012562409111604) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 936838892513165334) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023603) (lf 123151745089547)) (node (node (lf 90067113590792198824411146) (lf 114360350318630) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974708232082422267924) (lf 999913477492162596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3326223) (lf 1117012563684425818))))))
set_option maxRecDepth 524288 in
private def p20322 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32e60338cb899ab03fc0328cd49ae305bc6b84d1780de345a684c58f1a1132a62cf8ca8995b16846564c9180b632421c3c095070d077603781dc871302541c4438d812a0e320f2c06f03c9078603781e083bf01bc0ef41e380de078a09dc06d0275021603580848153024405440a78122029a055c09101550206035808087d7024c1f5414f8126053a0a6c0930299054e049815298e301446384ce981e633a26bac2431a0918fe31f8200838f31fc0e34d2d9a5a01d26b9c205037d35c604580fd02b205026b7c4ab006935b61d583d88c931b9c3244cf981ce33e26b5c43f18f535a611480e905e6094a35ac0c50ab519c635a8670841f0224071820f008602626b3c0fb02553596076825e9ac706dc6324d3d84720972649c051192517ee06b8d3c817b17ec05e4cc7809a01ac6634d4581ea18261e080da80fb009400e807c8bf3018c05e80630bf21bc43048d45025535860468cfa9abf1a042f04d5d8c221a0a68ecd1d0329351e1838d468c5f18bc05e4cb9845a32e2348c6830d0b1c0c348438b812a0e2a2fac0bd0bea17e438086f10bc21a1403b800706790e3e04a838e9ab701bc11c80da9aaf05e40458d569ab3031c06c825c8dab1b5438487170b8918de14286369aaf03fc6aac28519f5319e2898c66813b00e404e4d53818e097a6a8c5e50c85350e07383b31a85353e05e85f90bca01e22ffc5ff01793536102825c9a97103c222412d80c604b26a4c0c301aa09726a3c5150701351613f81dc9a8707e41a985d380c6174a6a0c5d7068534fe2fa80bc839307240e84d3d81aa1562376c7090dda15e269dc06303d200f403a464f8bca193a69cc0e503da089c31b4cc580c600fc1ac80768c6f018c67586b50c6e073c0078005198933ae03185e90c1a33aa317c62f03a534de031812e9a6b030c06a825e9a67081412c4d3199c6184a322c6b50c891a2e339868a9a5f0bec12f45f78bee02f2696ccff032134ae0d28cd89a53018c06f809900ee349e2f285f083ff0af40ff4cb380de32ca692c23b05d5348e04681fe9a2316246884d2185ae0bd2332c7090cc9347e03180e502e206440958d1d99c618a268dc05b0389334e02d8cd28c9b01ac3264d198c8a1ad42f94cef812203b410b8cee9a2f08e40ee4d158b5e344e2e086f50e121c1a659c239196534462c985ae9a1f00bc00d81c49a1b1c5c355c7090d55342e12682f48def1be437b45fd8bfa02f234ec7090d39339e2c7826704f119360788ce68c7f18fc32682529a13099c13b4d0787921562682c3c301b5333e1e48484997701b40c48cba8a9f019c2fd8635017a153c0ea4641840202f466786409a071c0431f4d018926108a319c6f10c6533fe31485e58de2179267cc06703da33e267ec065025933ee03281308cc71c543314cf9807601d22f7c7030bdd319e2bc85c118ce1baa67bc5df0b9133be02b80a699bf18c466ec7030c8118be66f86328bb3019c67745d78d1602f42ec85fe8b9b18bc31b85cd0bae17843448cdc99eb17e405e45d3817a17d42fc85cd0ba617843428cdd99ba01e2679c6f10d0933c631b86b50d1133be0ce81d099db0c1c1a24ceb80ea000c0954ce980a231d2673c04f00f9339604a83bf01b5338667080bc99c71bc43044ce18c12337e37885f8826302f42fc85d30c1204c2328c5d70ca13376003833e8c0b1c043024ccb80ca332a66dc065007a039465bc075017a32dc2f04cd9847e01bc14b81dc8c2b1b7430a4cd785e2064266ac1770255334e0d281c499a31c0431746118e061842340c7010d01333e38185f6999b03a40c880bd196e18920a8c09302a1332e07f8cc9817a17e42e986090259331e075807c8c17182c36e8634998b04ac03a8cc38c0a1c042f04cc18c4e180e381860298fb025463e4cbf8bae18da65ec7090da932ee14c813a839318dc05e85d70bf907060e0801d03910d961b2808282ab024c0aa4cb9833a073a0aac10902a932de38085f4996b01bc11f8cb3834a0772041c06b010532c620781228dcb158c2eec5dd0dc9317e2c985c70e27317c2d6407f80a601fa2efc7130bbe1c1638285c0995f024c0aa4c9b9936198a656c4390b7d32ae0d581ad0b0d32a62208ca78a0616ea652c5930b91195638486549947091417a4ca18b460ac42df4c9f98fe00d264ec59b0b91197e38a865e99371c543294c8184f2195e2e08c810cad16c62c485b08ddf1bbc2bc469f8df21a7a0e1c05b0385326635886c10cd11aa634d85db8e2a1aa2146c5db0cc20a3264bc6f90cad1b7e0178031095d1af62e285610e261c5436f43df89161bdc37c86bc87ab0f5406383de992b166c16c828a992701ac078807c9923041408e4c8f957a2afc1a78ab4991b047401781c48c9b1c043264c8b8186031c242466d8e0219b2644c687190f1b743054c858b1612ec641c5c10d8e320637c870a98ff069c0d4858698fb0f141c74c7b8b4216ea63cc5b9088931de035807c98eb01ac1b6808098e70f041ee4c7180d603c40404425847a156a210c4250afa1082636c095061a31b2637c3c1090901fe03580f306c601fa636c39d077e0e1a635c5c105ea1c1c384867698d317043548c678e2a1c12632c5890b5e12d4631c6f50d8b1c243624c6186fa114262fc6f318bb1c5438943eb8222053a1f4c3e907d600d2108c24b0a7208422d6c5890b59) (ReplayFast.packedGroup 6 0x175472acc9704ed394e06680cb012a362a728c43f0b7d393e0658e4d80560772725c43d0b7d392635083fa9c8f2c8c58a815b15a10cae19583dc9c8b024457d821a8cb31b2432c4e4389e21d72720c26504f138fe2d284229c7b2c740ad8ac89c77195c6844e378b1238da71cc49d096938de68984ff0b5d1cae6d0872a95db13d425a473b87c60ff2395c73b0e561d040148019023a032c06482ef05b62bb271ac3fd1c6709e4718c65d0d45368604880290032024c6d0816a9c5f097c10d44c98992161a712c6eb0bba1582372c6e50dd536f637586c909652e6606580bf04bd2c961d98dbc95f7006401581c48acb1bac2ee8564901b14d4296880c95db02440498aed1c4a2c940ae8afa851b0a3438c4aed95da2e62716c267190138ae23c844c9c5300e403b8d27013916fe2d085be9c4f057c0ac8af29ba337442ea4b179bce0fea576cb1702be2bb2712c15902b62b4a662ccc51c47330c0954e218472387e0d281de87030ecc18383450d220e021dbc3b7060e130c1a24e1d89860d0a70dc5990b8d37d629a8df49c3301b42104e17893a12e270ac093059d357e1258c6a88b3116419e4d199abe0d0a104c2091a31384e02d81229a33026468c8d229c231afc3854e0f98da2b62706c23f03b9382e07d80ff1589382611d82ec821f043c6574cc980ca33226a8cd511a45381e0ce8d229c0b017c0e24e0380be00d2700c4a70b4e161a6ffc2250336081c1004ce182e233840974dfd8d621c7435786d30a8a1464130c56d0b89096e13080c504b519e664b86789bf70b7c6fcc26d059137de2a484ed0ac537d624d84b49be71314093c6b70d850486093801b024137c62c686ea9bdf03bc1ed4ded8a1216ea36bc4b30d8e1b5a19cc58f0dd50cbe197801f067137ae37585dd0ad137a6132865d04ed379e350870a9bcb1a5c1cc4de38d3a1b14259857307f5378619183988a3b14b428e4ddf85ae0b026e4c5371b9137762d484269bb716a41554dd987ce104a28fc6eb0da6147a28ec5450a39375e16982ca9bab188438546cf8d9e1a4a6e9c6bb0915113e23c844e8d5b022c0478dc507c61ab46e8c69f07f9373e37a85b0872f14dc1cb4dcd8496084a6e5c11902c9114635884508587099c1614dc9811e02241cb46f78dee1b5a6e3cd130b61058e0458089031e058a162c6ad0dee16c2134c26905b60b126e2c3e308a1370e033868919e632fc67a800b03a1370604783b70cfd189e0c88627013136fe02c80a89b7b0c1c1a98dbb867e357e6af80789b7301941da8c89025536de020806501c236dc37786050bd936de0af80989b6b08a417982dc9b6712942914db184520bcc2fe867105b936be01f834d067e11666af807687d711641f54dad894a15626d5c183027536a60be828502550dae1b580849b4f03d412e4d6f895a35ba6d2c4af0b0d368e11d82fb1b3d368623881229b3f03d412f4d9d85760bba6cdc06d0312036a6ccc18b0275365e00d8c7685d3062411d82fb05320ba26cac23d04b9364e13682ce9b230b8c06d4d8f835207126c6c23b031a35126c5c55b0ab2362625285289aeb06240368d748c4f17bc3134d79879235e263ac0f318e9361e1b380829b0b103c19a4d83806607126c0cc7f038935fe2dc850e9a7f34fc2f04d7d80660cca6bdc6390d160d026bcc2430ab5323e64786009acf00940df4d5785760ba26a3c5350d81350e3058cd499af00ec0b780770bce18ac66b82b29a7f1814096463f811a081c0cd863e9a7317c46718cfc8623170433e82f6861f0c4418785869a5301d46618cd499db090c1764cdb80ea1784647c60519f932360278c768e2b1afc24547118c6a321c095470f99e20cfa2fcc06f0bf118fe112863e8393019c0e4462f80ce18ba2a7c2350a9d1c360478d428b9b01a42e6470982e2336a0ffc08d03fd1c1e0478d468e0708cc6ab43b5876a33b2380c0891a511be62708c8e8de3016c64646ef82e2359a096c17102591b9e0b88d38813b022404e46dd80b6049a03cc06300f101d6031807480ef018c03b407b80c601ea25bc58b096d12e62c584b88283022c0a041cf80ce073a100c08d0401050e0458142868301a41a0433f80d20cfa04cc08901310cf6034833c868b01a41a2434380d20d0a0eac06703a9074603381d083a7019c0e9412f80ca04ba095c06502550dfe047837e8137022404d427b8b1e09ea13cc58f04f109f62c7827c87ff16341ff44038b1a100a200c58d08010ff62c683fc84ef163c13b4203811a080a1c0c08f070116be2c485ae8b6716242d943fb8b1a0fea25dc58b097512ce2c584b2896b162c25a46d98df21bba368c6f90da1198637c86608d8f1be436346c18e121c1a34ac7090d29191e38486468c371c2430d45d18de2174233fc7011a7d19f633f867c8cd719fc335465d8cfe1972325c67f0c9518f633f863c8c4719fc31146bf8d821afa358c6c10d611a8636086a08d331b0434c468f8d821a3a310c6c10c411b4e37386d88d2f1b9c34b468d8dce1a32364c6e70d9115e638a85788d9f1c5436946b78e2a1b3a339c6730d6d1a9e36e86a68c571b7431545cf8e06173a316c7030c59170638885c08e171c3c2e047078e0e1702375c70d0b81175638585c08af31bac2bc40158baa00522e8c5d10029173e2e780149a5b03940318d2c9aef0af40bc822f05b9)) (q (ReplayFast.packedGroup 6 0x16a415a4a258df2008c00b8cb10b222c9c58a83470df228941a98c5f01a6030475e4a2580d6034c0608a24964f30fc5938b6698bf16e43be4c5585f63a7a593cb270df131460368c458b0215ec2134c3f8df22d8e24a8b9a96af197413e4b15962a311435c4b15987e0d1c0138017188a0cc41ce81a101a603045ab83dd08c22d8c3a884491629311661f834701a6030423483dc987f1be45938b5896d316142bf842696bb0d441a48a968df306841d5c4771c310d6e33f8cc90bc2000c03a42838506317a0d0c34703420eac5ae86f906b60d341a88d4b189a12446244b61833a07221adc1a116ba1be45b0835b068e2da22ecc22d0bb12d8637c83ab03422d74248834718aa0d5c6228b6118a11be65ae81a1187e01ac37c8347157e2da65b486b89a97009c00b841108d60cc21bfc39306fd31660f38e8e987f0eac5ae8b6b892238625b4cebf1d4614125b0c027002e0ea4208833096bb068458c83aa964f103c35c4b19886a1ae2540c3470a191df61a3850e87bf0a1461f435b989e0d6c62943ab87be1d520d0c1a116ce01ac0d08a2716d60d1c5cd849316d20d5c5ae8b27004e005c234847f06622d8c1d58b1902d62a0456b41a183420f7c1a38b611d2a1df47348b3e8efb01bc5a581e90ef92d861a381a1069a0d445b04b63819e008c236814e96c311a45b08ea916c52d862348b611d522d7a5b0c4931d522d82540c15b0e4d06860358a2d07be0682512c3dd1451068603581a106922894515c7550b230d1c144c4691d5106860358a2b0342124c51441a180d62a020cfc1a1033e15e2141c4c3046a33d4679834500220c2c1848cfb05120a0c2d685790de50f7e035848707be1644540cb9b145120563438cf3190e33d40048cfc8b23121c1ef834701a60304035859107ba2ad23dcc34b15591eb63b185b309ee1d6a2c8c3df068e034c06083dd0b211cf62c0857b08451ce639e8a808b23172406980d100de01ac53e8591157a10c476088150986156c560459180d60d1c2e48d4b155a0d2c2878abe89bb116c24243df868e172403784dd07be352c2c887ad069a3a5439c8c0e8f5b034c060806f07ba304439cc1e90e5d164626e8347004a16441a68d1b01a603041ee8bfa8b2313741ef83470b92352c06980c10b2213740128d1a8b230f745fc43df98b213842c8835107be1ce23c4c49b096518de11986368e7316441a884dd068e172406980c100de00941ee8c131a362ff40f487888b2317247618eb9086210ac40a87f11ba61eb42c885a90f72390439c86529d730d1c75c4ec3868e172475c8ec1886210ac3f88ebf8b4a374a75cc0d301823b0262cc4dd068e034c0608c591d720d6c1ac8ebf1d830f746274ebf8b92034c0608d4b07ba310a75cc34701a603041ee8c5298b30d1c06980c1069a0d4c62c83dd189531661a8835309ba0d1c2e480d30182352c1ee8c5889bb0d1c06980c11d7213741a98ebd87ba2dca75dc65504f91a46348834489bb0d1c06980c11d75136626e857b09b13aee1ee8b669d730d1c2e4850e87bf0f7c2d94eb798663ad61a68c2897370d1c74a4aef95de2e6c0ae8afc95df057c0ac8aee9d67164c2e24eb1850a08cc6704eaf8bae0d12348c69106fd332e0bb8cca947f033c0118473029d1c8e030828504661c8c6704a158caa09da503ca05142e28040ad8a14940b2814503815d147d28160af815914093ab600980051b753aae2f0868106793aa6013801706693a9e2d182b10b7936be1828dae9d4b37d432c82769d4716846e9c06d1b5b0f9c2114a9589b636b426e45c98b92386406980cf00da12142d083ed08451c4638881d48d73008c00b81228b93172421487550b321ae22e4c5c90b7210a43af8503195a374a2e4c5c90e8716842de46b989161ae439ccc5d0e2b15242e245c98eaa16dc21485c9152a1d0c15887390b363a8c38a85c49d4701bc2a084dd0a921d7a38ac7150e392a561788e9e8e3f0b6464e867585ea19f438f45c98e5e1cdc2e4874305621ce4132859b00d619d464e87170e3219543308277051607a40f5873d83ce2a5233ac2d306011726397806f00da0bc415985c905a60b5c157826d0e791726037824d05ea19d462e85c90b9616642a084dd0ebd3a8621c83349d3f0344060825e9d3b38c46734e9b80de01ac74d8e9d17c207c45344e9d80de01ac0f581f714f93a6e037806b157e305c0f48c009d33072474bc0130689374e3a387550eb6374c3a64e69802e00940e24dd39cd2374a74ac0d301820f72749cc77003a07726dac1731b693a46661812e9d1f089c0e445cd8b9a0742746c26d05953a2e182834906793a2611a81d09d0f048c075c4710239013602680ea86cb014c1b24e85861a0e1a741c449028508261128208862b0fbc18a85869d03007408e4e7f845a075273ec17d025503ae07580809cf70f1c2908315071139e637586d30a3139de43288290232225273ac06f03be00ac06d4e7387ce16a42c34e71809e020a737c5a31bd939b62ba827a9cd712742594e358ade15c471a46d58a5a11e473585730ade1b5428c4e6b88f214b46fe8e629cd314d421584f30642378a733c6990d953996375869707351b5e29a8545093a1b5c28c4e6388f2112a730c0a50439362604a8d889cbf09142b14e3b8b1e38ea72ec6c70dc5396e3c584f5102139662cf85bc9caf) (q (ReplayFast.packedGroup 6 0x189a024c131023e012404d834d00760d4407d806f00c21c841d5828908d211fc3a687510b1a0f8c1fd869b0bb6112c22683b3060e05dc67e86070c1e18442e7868b068a1664251819f0af22f0c1358d7085130d1c04d8351069a0a246264131868e034c06083dd0092026c1a68351068e3124754806d0842034c067831a8093026c0358049069204c455682dd039b0d1c06980cf00da009c00b8421039a0cc418dc46309090b7604d8049069201ac0988591155904c608f80490262026a0e6c06d084211bc23b85c906ba10ac217880482630d2407d834700da01ac2108477063611a423f82dd14aa05c467e86070c1e338c2f7868b0c5204c40e642dd804e005c2f982dd147e0cc218dc7550b9210c43b142dd822a01ac502816b0e4d07361a4834701a60344037806b14ee07343af84c30ab62ac20e6c0d3018201ac25e834507b2001c1838391080e2aac1d08a0c826301b42108349068e033c0358027002e02c419d875f1d7e16943a684230856064c0ab815907d60cd45244049823e03ec04d834700d6296c0b8813106760ecc55e875f19fa2aec75f860706361d342f78aaf063a01243a484070742284a098c06b023e1c8452d806f14fe010404d8131050a2a9c0e6806b157907360b8806f00d629fc07d8da31526089c0748cc882631c840b8806b00de29fc07d834700c21bbc30381cd0262038455e8a130be62abc18280490c022a2a0e6c06f00d629fc1138233152631545534041839a01ac54e806b039a01bc539809b00822d7454b8a9f060a0b743078b9b09261ae455042dd80d6073408f806d146203ec529817119f9010616e8391023e01ac0e683470be62824020806d146203ec52981711a72101a16ec34701a60304013801705b917ce06980c11ad907360e680730e5d073603781cd0be6302469d8e6917e917ce04d834d06a20d1c06980c10c0617cc6154603868e0f7e06980c107520f620e6c3df0bc218142f1811f0076026c1a8834700de01b403087210c062d8c5e78b8518160c6c377817101f630dc1d983070399180e08f806d0bc218145e68b8302e203ec67e41cd839a173a2f9c49507b907360e6867e87bf1784302809b069a047c0368b8101f604b45e4431b804e005c1ce8c6d08c60cc216ec3d708d20cc20d0cc4306b2314a04dc1a1023e0f7c5e587eb178e026c16e80c1002e02a41a380d308da0f5c5ec42dd875a2f6204dc06d16f603ec0378bbf00760d1c0308027002e2bf404480df05ba17cc2f88099013608141c88723176e34ec0cc85e30b9e180c18d811b17aa0fd419845f380da2dec07d806f177e338c6d48bd31b462f6216ecafd00da2dec07d806f177e00ec06880cf0182008c0ab8aef029a0aec3218bd302fa08cc1428da90c1a19c416e82f10be5190e01180cf029a0aec06880c105f617ce5e28d3300de2efc0ce822d01be02241a38061004e005c69186430c8a17442f9809d07220c6c1998bd48fd706841ef806f177e07b439746f98a6a17021efc6f907be068408f806f00da30445c58c2101f61fc21efc7eb0df2068408f806f00da30cc6088b8b01f63a7c17882fb07be347a3f5c6f90342047c07280cf018201bc011801702ae057c0ac8c1116162ec4053814d040a0aec3f58cef17f6307469d8199045a35423f5c023019e053415d806f182230843f58cf90bc2340c7038c1c8fe334fc67c47eb844e08b460c46f9868e034c06083dd08da1be43934723802e359a37cc0cf02ae008c08f86f915de11840a746f982ae030400b846b01510686035811f03422adc37c849515691be603583471d2a2ad2203c15f080d1806046819d0b9d101e070809a834306841fa806b07f22aa41a38ea8834301ac0678023080e06845078601149605a40a746018c0201ac52b81590e4d1806238874c834301ac0368a3501f618045258177191e0682300c04100d601b451a80fb019e008c0a78157023618043028cfd02e2295a203c42900da118c210847708fe17241aec7eb08621fc20d0c04102ba046a08fc34701a6030408f83dd06ba01ac54e8a2506ba06840358ab507cb1ee455f41a1834211dc036835d07ca1be408f83470b7231e42038b148d7301ac54c83b901a603443458345097a130c2ad8aa2823f0d7408f86f888fb01bc2d284da823f008c00b849508d211b408f83e580d628a21aec6f906ba12545cd835d86ba0d641f286f9034211dc1a38c3316ce11f46294673850a1b9a23ec5b900da008c00b8123080e14341ffc5a5084d0d7651283e500de30341ae81f10e5d0d7651283e50df230942148c4706ba16e434687630df616ca1f2c72306a60d340d08a250df20d1c06980c1164e0ffc75b83dd07720f921ffc1a1068e1be4512834d06a61c8c59383b901a603041f283dd16be28941a6835301a603041a381a10df20ee43918b2707ca0f7462584770d722a021f2c17f0852121c21e84350ec61d342d986f50d3a0ffc1f283e319fa11f4339860e8d7301b42d28427080e1ae2593c0d3018201b45c38b1988d60f72391c34d144a0d1c39180d301820f645af4723834211dc5b2834d144a1be41a3806d164e30a42dc8b19088a101c21385a515010a0e03080e50e421d8c3918282950316e45404b1996321be2593c0d301822c9a5b2c353069a289437c834701a603045b28c4b164f2c641eb4b15884e) (ReplayFast.packedGroup 6 0x30762ed844c983300740178122982315142cd85c4981b092c2a28564971711e42a28b8a828309940c940158282185400a4c0b87c638aa604c4790d790a262cd828897ab091c17a4bd393d20f8c4ee4747804a1d1a5e7c47912f92f1e2c486c08e9316243a44bc581260b32139c27304ea00d20c9c58f1901046e08d8cc103252f0e38285db18c12efe1868388976f0df45b14bb186fa1b525cdc56f05a62adc2264b8d8a5a14fa5c5c5df1d652e2613182768da706cc13b451986fa1bac38286d318ba0b24169851896c71c142ed8479089e398c09e856f16c633da28cc5450a3215b42e34a0987da2822486c4f512192e1e0d9851e9503165c54042f98d8219dc17c4b8592a6253c4f78b83837213c45c0c593146126861f389a092a714e429a89529463344463286f50aea28524d0c4391461252e4a5869913412dee64b8e6c96d706e449c44a98b4e12a42c34b65837223625b1c2d305992d762c182c8919f22cc4674911836624425abc1b511d52c9e652813d1bad24e62c78938962f0b646354b159c921b2a469c1b9036e234a585c26515fb1bb46e74aef836a3192576c42d15452aee3418e8a956f04f41664ab1837229fa554ce3308050aa62d182b105512a9e1698ca28cb3196413e4aa38b262a0233ac675147d2a7e2c68b168d3306e428fc26504ed125619185310b1a1c2c2ea851f0d321b1c1cc820d09292a665ab85c093a714bc54c49399bd2170229fc53f0a7a14ec49c453f92a614fc4e94a998a6614c449b4a9780ae02a2188c18f06212a4e16c831095171b2c366865d0d422a2c13d47519c6a1d42545c57708012a062c78dc691df261c27c88ee86df0dbc029837694ff12742978a77990612d2539c0a30439296e24e852f1cf1295e2d2858694ab063c44f4a4b8062007c0914a498a0215821e8c3d101b528fe2cd82d90b8d28ee2d2841e946b10f4518c5a1083d27362c78e2c858b164c21682c5139928ae0c18109029d1d462d886f50caa1a743a84a258aee0ff2509cde70801283637085608e2b166438a46b98d72158c0f384c49413168421f841e940b0c4c01885a1084e0c54136813a939b0f8c73149cb806a09d44e4c3f10b0d1aa61f18dc50d520fea47ec581084d23ee1f881371bb922e609b88b587e2044a459c4f91ac522c600f81c4915f095c11042c38586326c68443e58a8a13c41f248ad81a200d2413c5491c35201627887f18d821bd468847eb80ca33823dcc119104d1eb629a85931c6d1df61268dea8ebf1bd42d646f78dee14723aac58b0a3d05860c781608a3f14bc28f475187fa15dc13c451f893a147a3a6c5931b8d1d2668985b28413138c75241cd89c60732071c0e304111c9e07281928e4705fc6dc45cd8a6a173224ac52f0929180603386008e430d4c3dc46d58a8a1b52389c17b1d051c1e2968dfc8e030eec70e41ff845e07fa37ec3b30e0d0ed603483b48df700e4380457b835615ea1aec18706b904c60c381308ddf14bc70b46e981e234f235cc4e31be91a6e16c8c9c8d1b06346764643821236aa04ec0df0139047e265811e8c4f10e475143eb830e0faa301c4c309d517d6045808d058508560dc82148be706940ee45cd836e2bb22dbc6990dd1164611c81e288b317d4000800d08b115ee14981e08aaf06940f045558b06136a27ec0e709d513de182834089df081c6b444eb9d5a173226ec3c9031a1212251c19d1cfd049602d8124892b0c8c70b447f8a5a14dc29a89d2885f13cc217447d89e613ac27e89f688bb15242a289ca8897112c27484ff11f9112e48084ed13991116078825e886310bc4e484ff11f510be28084fd122d101e254803487cb164c38985c487bf0b3c17743ab82221174657435d878a1372195c32b06ba22cc0db88b486bb06cc0da88b8865722b445881b9115d0c6e2d284d685bb155406c8556851315242e387190cc21b4414585750989073624d8df50a9237ca08fc57b0b0232ac069c23903bd026e6988142809314ec259404189863a22012c06d0082009404d804906a20d1c5c6834d07be2e22024c06d00d628ec1a48a3914662dac0e64041809201b4012804101360d1c06983531d2a35fc5c740d380d600940368049173628e2024c49500da00940358a3901360094036804106a62e3c2dc802501360d4c036877d171d009602480410136047c1a68353004a034c62f8c4a81a70d1c06980c107ba1254024411f804a0124020809b023e0d1c144831b05ba111218dc0cf018201ac011801708e211bc2318727029e02a450242dd868e01ac2dc8e9507c90a260248289087a1d8a144c049085213f42d986fb0d1a11a43a6835f06421d6a012c0490082317c012428387c60fea012c049050610e40208049050616dc0128319085201b43a6843d0eaa172423b842707c20fec34e86bb091d0a0e1a38027002e0cd40128049085211a43aa87ad0dfa1afc247402586320124214811f01f60d1c06980c1002e00940b88a2b090e0a2422287630f5a1bec67e868d190e179c141875b09ee0d7c01d80e500ea07141958e9a850728ac024842905121eb437e86bf0df61a343b18589090e0d1c222840502e20c6404d80d3018201bc03683d7091611dc1dc8c51084e11f42d4875f09de0d7c1418c1685130d1c0248027002e3a82135c19918b1067e708848e8263116c0a7406181c2)))) (q (q (ReplayFast.packedGroup 6 0x317428b851304c10c964ba8a8113310a0e4a38533133e2a044bd42118b960054108892b0506162444d846f176e2232141c53310a108462e5801512560844299893f128e10b41f1859308f21bba108cc2101fb10b444a4015802a03f44c185190ac903f6238821101fa0054226826d0506005442742838a5e0fe45b589968423084400a844d04da24944ac8597092903f63638210802b11c41f2844d04da084400a842d12ee194c4cd8b6b12810056226826d04220f942c9858b02ae0aec07e8467113a25243cd8799128224bc1f184790cea16c424f84a10dea1bcc34e86ab18ba0a0c1fe8c0b194a0c9408b801481fb113410883e50b26098c2c5815705761eac3d4892912ee14f4233897d179e0f8c47785b30dea1bcc34e86ab0dda378c62e83fd1816127c2508325194a03f400ac17900290f9623883e50b961274297864b085a1a642c988b311ad1a662978b828c970f942e5844d04da098c32586d910a9192e297869887cb11c42e583e5085a1d3449043e588ce172c22682630c960f94491464b893a162c2c9864b11d2239c1f18afc90ab12742978593119d1d362c988ec8db314bc54046c78a5e1d3234cc58b1899172e23882108acb2e144f9444d88e21132203c5a50b0e129c203444d8aca11342e5894f037214f41088593146213e448945cb8b96127429782110aca11342c988b30d32236c1fcc52f0b1606e42ea8c970d8e0fe234cc8b3120d172e2b282110a5e2a8a2b2c44d1306113449285650b26125624a88ea8acb113428c8984889b159434c86d90b9611e442a85930b1614f40dc8cf70baa1c2c1698c970d620b2c13b813d0aee1132377c6ef0b6123b624a88e68ddf1bd437986ab18ba2c9c226464b8a5e06d432543e588f20f9224ac49d0a5e125236cc8690b9714bc2e5869988e2159449586d90d32164c29e889d085a1bbc4eb489d8a7a1d362c5874c8ddf127445989048db3162c49189710a7a10b43a64699929224ec2978aec8acb159428c89270b161c2c358890c8acb146416781491139071e02f81c6892b13e457742118a3208444f8895513c627e4299858d092a098c13689ad0b36119c4f683e316c6319c2b24495842214644f889e313f22554299892b173627b2108c519124e12544a88985042206e41368939134d08461088519092a26144f9849d124e162c4958bd30baa1a646fd89a68423146424a8951130a06e44f989271222162c4e1892b13d21c142ed82108d3309942cd86d8892b146442b84670a322444493858b0b821974377826d0d32162c2e0865d08e61252377c5191222249c233858b0e0a176c167813d1816227224ac8ed092a1bba108c2cf027a08446e2492b82920b3a493c53d0a5e255a488c51913ca194c4ee89110b962762488c51912f205244a181b90ca624e46c9899c91eb160c18d469993161a644d748ed8a7a162c4bf865712951bbe4b786991329192e27c864a8ceb165c58543f98dde0fe413e46538a7a14bc4a0464b8b5a318c71c453f9c62100228dcc1d0ca5146628d853f13de2534299847313a2192c136846713ce26042c785188c9714fc28d89a30c9611c44ed464b8a7e146c4a689ef0a6616342ea8c971302244428f456385b2151433a453f8a3614fc4c185631bf626944a781b90a7a09942c58e568ac7146c29f89c1129e260c0dc853d0b1624e432589a48a7f119c24e858b0a36158c6fd847111da24944a2892b127a166c13283e30af21b0c29f48ed90c606e4297858b0baa2ac472a84e109e609946b589908ac7146c4768925093a14bc2c5856291db146c47a88ed03722d5a476c54511d923d62c58965156213d447a48ed8a5e162c1088a5a8ac71bac364853f8b9a236a28dc53f114a14fc28d8dfb124e119c23885630b1e1b0438b889b08f22e6c60889988ac725ec23c856290e30b84166453f8a3637ec233893110e214fc2c58dfb0baa325c62348718a5e162c2ea85cb11da395413288709263119c2c5851b1bf624c44be8bcf12ba14fc2cd8cf705a6258c238897692c71c142ed8ab7181524c629784670b1611c437586c90b96248c4b88931036a23a2498c49d0a5e162c53f84b909c20c846b58968924f11cc4e948ed836e2d9229fc4730a7d158e493898712b61514608871b0bba23b41248a490ac625ac2708d6a91b3140c6b5451b88ce11cc5c688d91262258c23c896d1762261c2c786c10e0a1c5c2ed869b0a3626aa4b6c47912da163c36087050e2e176c34d89930a3709b4486426184c2146a4b1cb8d128e27ac4bd858f181924c64e389b9137a2edc2c78966892b0df424a48d988e62e3446c85cb10aa162c2e087050cba176c43481b91712243623c82c9059e0b4c09e8cf70ade113246cc46708e624c45c6858b11b2162c1258963121a37aa4b1c58b181924c65c689310b962202498c9bf12c624c427084f31ad626da5cdc5450acb16342b245cb8b161b0438287170bb611e42a285cb1736171246cc9231292127437586c90b9a2362325c26d05920b4c6af456588f21b0438287170bb6172c60582d3156d08462c585c10c96084428a856492a714b44a94c51836a20c2498c58f12622ac44de43d1839613121e5c3cb07a131360dc8e56988f215434c8876987f0acc7284c37863a3122615c0550245309606b83d6862f0fbc18b4c218b121d322b2c24b0ac9) (ReplayFast.packedGroup 6 0x32c064802b10221f1475382eb0fa60b5c0ef8a7486ef08341bac0931b25083601684db041a13041ba8816841b032c066855b019600ac0f2809514f6083454184bf0a4e204a1bac4c1101213846b587d709f61e12106ca6f0a2a2a0a016c0cb0192024c106802d0afe169c1ef402d805a0dd41bb812909c2394c47e84d6805b083423084e1005a136c06680cb017e025423285a50dda0f6c6c5872109b2135c3ec85830eda16f2016c463005a0064232833686ef12f426d86910f060dd42318447012a28dc18383b30122280c0168019068a119434183370d0a0dfc51943758f06136c06680c9005a006427084850e82169421a83750876124c19a87210fb10dd6408837706e910d61f3843508451e0e06680c909c2169420c87a1090a1d043c187fe86ef138427987d9079e0dda1bac7f51022136c016801909c20cdc3f3837506461f641a78aae8f0711ac2348d890f06206a3d0c0cd017e00b400c846308c2119419b85bb06ea1fd440387e70fb20f5c2158c368d231a44270820d019200a409d80cd0196169c1518a948d2312f426d8095012613845178a3d146e11241dc83070d2228f404a8a37012628bc2248091140600b400c8391072628e451987a106661bb43ff47a1812a28dc0488a03019a02fc016801907220e4c519833305060f6a106c20d1cb51d0606680c910aa1212106c4e1041a167c06680cb1c9e2a52106c0931d1a1384753820d0e821dd600c802b038a024c16b87d30f421dd40db8974841b006401581c50122282c5428a63041a244453180cb017e07d412f8a8c9223032c05f825f122125d652082bd14bd0ed61da8d5d0e251e0e3fa8811012a00b400c87e7066e0c8c1be8aaa8ddb033405f802d00321184231846507b60cdc1b944db8f06136c6c486ed10351db606580c901260a5c1ef46ed950e02545598515157203340658d8a89b7024406580bf003200ac27084db1d4e07145328e2f0122283c543820d0dda1db40fa8a8e89b7167c065802b012613840ee84db0b060b3c395478392ea138c276878292eb1e1406580190056077c53c81eb038a299227cc4f912e921be10c821f01db03b40544859823e14922bac85910de046440f44b7942a15d425b45b780be360c19a439b8b6e0e6a4bfc53b0736399c25d497d8aea09da352c6810d491eb641887ad10c925ee11381d092f321ac0dc88a687a316741e843138626115c1c7475f9bc61d7a4bbc01d1af925d60db8b8092e30fb433a473992e21ce4536497192e207b40f48bf292e32f8c0f98c068c9f2fec1dd8c028237252c0f9864e81f703ec0b8811a92b716342c7885e922b25c448a895a8d7b138c2a485990d7925c60af895a92df057c0ac8ae68c070eec301496d863e01224b5c58d0d8125a656589659626056c58f470f95aa2b2c56b83bb03320c141a4870e92b72be40ac8aea922b05745cb44e989d2259448b84e3123113a627f84f109d2245248ec91d12b606cc496491d836e06d448e496589ea13b44fb49639c9a036a4a5c03d129525760fc807a92b300f403b400583da00124abc1e303be0a74655495598fe346a4a9c3c51d09236e0b788da92a305c446d494f86a20d4c5bb464f8c9e094a4a6c4cb0b0d252e0f98074929308cc33f49478186035c1ec4945877e2efa4a0c01b1281250e046808b15d118fe5678ac90c7e2b324a0c031066524fe0b88d1d02550dae079836a927b01440e2493b831631ba498c91303c6043406a813a8247013c091492f9b860cfc0e4c00d00260722495c23d1aa61092494c3bd0915249e12081e2924b0fc421147f18b121fc2491c3a11bdd110e22185ba89fb089c27e428d8b360a3464e492180c6353a489ccab03c12446048821b0ed924361dc8e8a8c1303cc035818d0c1124161d9830706791c9e24481750e4d23be0bf812a91db039c03c4209836e0822475c4a50a4923a61bd852291cf046472048db81ca064467f80768e370d346254719887e386235cc49b0a6a1c5c38c871b0d8a1b442ee86b891af2d7429241cd8b32073242ac5a110a914be2978e6a919f056466b48b380ce3ac2457c1731b6120560328814915b130c1db8cf103a51c3e261870f0081001631a85e700ea00140e8489d84ae095406d4855887a16ea427c24d18d5201623c8c9c8f57027c45747a980a6020a2bec57d0afe044a3ccc0cb11591dde26a85868e9b0efc1eb46e58dca121238fc5a513911b1e04a86c68ddf12141ae818d05950afe16b82be8ddb02fc06582588dcb030c61246d9830a32ba363c30d00691a6628a82008ceb0c4c1c34653847e077a325c1711991177e0c684208b97031406182ea8b670a54211456584de15922d8c2950b0d164e20b85868acb09c401a4025804a1dda299c24103bd116603484588a3301740914517849a1c7a289c5870216108a250c2bd1751127629b85c0892b3aec370444d8a6e37aa1fcc24d0dc90f962c68dc50a6e31a2013c2e11b21005e00b802700d60cdc1b843d38b1620121e6c4231b32107a1b7c37706de31da071c0c501860bb2022c04501c50bd616c82f4864b0acc2de42c58d8a2832141c59f0886329a130c2d90bbe209a108c3d3079a036a00ac015113e005445284710422254c13682630b96162400a846704c210b45c589d484c30a0c192847907c6164c2c485b1058a1bd43798cbd0dda)) (q (ReplayFast.packedGroup 6 0xbec0d5c1ab158d01ce56b8ae3097a05b413f812f0c1e1a2c1a1834500e600340088709935a33ea07fca0101aa07dc5648ad10be60a6c14b80fe8d0f03540ef84cf15c22b5c0ee827f097a05b40618709128a28041a9895915be0ee44068ac30d0e0d0a4acc18b031a03fe56180ff158d25165708c7706ca014410688428e132b5c06a81df099e2b8456e834f03ba09fc25e80c30bbe1c2456f818b15862b1c07f86ed18ee183c029868b09ee2b52384cad701aa07741dc870902722b0a2efc1890bbd1ce6500816d034a2b2401e8739128a2b4c0c48185158e2b0c70580e519b525165638acd1402069439c8ac9007a039403a85e90ca217e627785f8924f0ee456b4739959207cc2fcc5f9159d1c260b680d503be077425e84cf04fe2b5c570812f069e183c3458342866309fc5668231011a03540ee81a5159206b400e81e30a82030c1988081080b2b6c1b6831a86632804384831387762b5a0d5c0ff15c228040728ad302da035c06180d500c60c4c13f85f303ba078c564801d006606b40d58acd097a1344267858715ae2b8c1dd89451b5e179456a8959068e0d4456e8adb080a2c641984313940203945698313159207cc56785f915c60fcc56b45f98186087c6ca43f3846e0eec3ff87ea862703fc5708a0101ca03540d28e1f15ae12f42678ae3077636bc7028ad481ff28040728ad302da035406780c901fe2b8c4d7831303ee2b2456881a50be6388414e829304fe12f42698ad70b0e0d4c2fc8adf030e2b147058cd5198a183c6438ad50d16179c47e807707e6001c19f8adb0766383a189c9af01fe2b8c50080e515a605b406b80d500c626c413f8cb3159200f449381dd00ea12f426a8197159a17842f28cab15ae08bc4a28d03164a0ee456c8adf0626061c2888739158926c650080e515a62b5c1a985f900f62b7c2f081870c0a335456249af94020394569816d01aa2b3c0fc822904fe33ac3388db5159a0af456b8ac50bf2061c56f422994022b4c179822901ca205e2f98ac9102e046a07fca0101ca03fc562818715be2b4c56b85f981ca05b41a983b908b208bc56640ff935a05b4500808b15ae12fc1dd83530ba603fc0fb81a5159103fe07f808b02da03542fc49ad84622b324d5c27f03b9269e11289a5930e2b3a4cac021159a08941188acf15c603d41e18d5a86ab03c411c81df06aa31da343c9950d0d0d56561835515b5267e4a28acc86ab014c56a84bd158e2b8413f836b15ba0d5456b86ed191213da4cec6390d1613da388c17d00ca0a140058cf519f618cc00781d4801700240058710933712f41a38ad700d235024cbc223047208ec5658ad3033a0a146a181d4932b321c09748d58436081c0f988d493230bcc33f86250bfa19c413f829b1b6a35dc56182bb158a33ec3a080f90299262e0b8817305472b0c1518ad2837b06f4500862d81e62b6a0dec19b035e2b5c2678ae1097a0374063803d06a607dc03c8b250bc2178c56c8d03130e18b456782071bfe06f4288820d061a2b6c1ce8388930f03d456d498582762b0a4c1c175158d26065688d2b159125d603580f101b5258e1a88adb09262b724a9c2bb029b055c0a64945811a08bc67a4915845a2b32488c1e915a20a6c56548fd861e380a472c06f129601d45648037034a00fc01a830f15a92156568829b1585206e20c8adc902f081c5664813959a2b24567821b040e07d446e46098772182456f481186da0212406c29b15a1202614b8ad0900f02345b047ff811a2b323facce90fcf157c57047d983de079c0f68ae1159228046748ada8faf130c1dd8cf30c660cfc00980408fab0e744a2460987662b6456d80950c111f4e1ce8ad48f8f06040bc8adf08b62b123e2c1890276106400d8add06a20d3c56d8a0118ea2b823d0cac702de190c56247858f0a2b843c5c1eb19262b223c2c0f10f0702141b68ada899b130c18283bb0689132626684c88da72f5433c86d28eeb31241a68abc8edb2454723474393760b5c4d8474181ca06421c9cb6d07262b6a39cc2bd04051cce3998be504522f9a399c225045e2faa376c171025d1a4606f8e288baf20c441e81191039155615c8dda8a63332440a80110679114e1678185059110d64208837031e20721bfc73908a60dfc21a873908a60dfc53044fb91ca234c47b44db8b4210e42dd44538e7207d40fb81eb14e110d60f78a5c874703c404242598746114c4a941bf8a622f0a0d0c3e714ad033608c81928197362440640219c860082016c0951b6500ae27083530341008601680cb017e396c010802b04be3912015c733019a008405f80cb04b207dc0fc8063012a024404380190056024c0df843517d22fbc5d08bed16062f940ef829b052e0ecc183835301be12f45be8beb067e05dc11785d6896338f4588443b95ea2e440ae8b1c819b008415980cc886b032c05f8019005609640df837e819b13843a1402189c23a9c39580210192033405f80cb09c23a9c4b180190056024c5e283df0afe16f417d8e45037e1ccc1bfc1f103f207dc5ef437782ba2bda175c57f0aa9083656484b115a900b601680bf003231da016c20d005a032c06484e106ee0dfc40b87c71d4e0bac3ea82d70196006401581df0f0a071453a81eb14c50dfe1bb820d005a136c27084c106fe139c3c580cb019200ac75382eb03be1dc43ba8a7486ff) (q (ReplayFast.packedGroup 6 0x2b3c568829905f6038a152c2a507bd0a060bc8ad3037a2b2c084810b05021f645678ad1059e0ba2140cadb05022b341d880c702f22b4c0de8acb02122b1403980291aea0f0456b8ae315be130c0bd8806850305e456981bd15960424086830915b60f041df845f05020c2c1e4c13314010c2e5628adb077e2b641e08adf08922b8c56380e9159e0c2c27784d886172b2c56b84c312150a063ec8acf1b462b420bcc109158a03e4140830b0c2a05e41e483c715be2b6438982bd159905e6185861505020c240848ac5037a2b2c086810b005215e425e84c915ae2b842d68acd02f201cc07c8031033a0af440385d902860ecc318844715b233741c78511040516b600481ef03e22b3c4ba8a008af3156c140430b850204245628179011601cc0de8acb00ce0c2405e8029004600241d880db124e2b7c31a8adb1a8a03cc5678a0103da156c25e85d915990c26011802900120374143c5a701b50a06011802900122b8c14080dd01b62b6c1e085c285032b8c0848ac502f206f45658067011601cc4fd8601062617f467a8cbf19e62b5c26184cd0e020d1456a834700260c2c18481d5050e0a043d48ad10af22804379835106a616b456e8ae10b7222a2300c5a515c604245628179037a2b2c033808b021a042c03980f90062161c2528acd033a0af430082030a2a2b6418980bd0c2a050c2238c7d0b87170c56f4601811601cc66e83130bed06f640681bc8bf3134c57183bb097a022c2d2858709962b841a987a10ba5101656d80f501e62b3c500835312b906f601781dc80e701cc111802f03ba01cc0de8ae3046e10120dec1bd0b4f0f0c56d41bd80e6088c0118029005e002406d8acd045e2b4c0ef81bd1301134e26987768a9f367438945078a0e13a4570423382e203e40018e0b029a34b20c8c5e10d02178c1a38da306c22b4c56b8ad504660c14566819d0c0203e40c8823d15c60eec261833e83232b346d18ad30bce18ac2f08d030012367c6d382f1040a2b1c69181ff02e60aec562814d032113de0f688ec89df0db407a808487e708f4682436383ce07bc5648ce915c10d5618283bb069212f419f868b0bd600fc12fcac70313039403b416d84621a62097c8150679033e0798084819332fc251407d807e2b52004c00915b501ce48a8aca8013002456580cf1402097c57080c9159e1e2c563812f0c1e05b4561800915961bb4039807c82db032456780cf140205b412f8ae100122b2c0c48c9315a62b241198199066207420b6c639025f1a2c097825f15c2033c500800915960d1c1b18ad715aa130427b40c984be2b840678a01158e0024565816d03de089c074812f068e0d8c56b8ad509820c144978d7b01910cc62608ad6825f033c0978a0084bf033c500836d025f030c04240cf95ae033c5698185158a022c56380e5031a2b7c0c48ac300122b2c1dc89151995033e0678ae100122b2c0b680d701860354119812f1586060c0c58ac515be2b1c04580e506622b3c1f9825f0c4a0d5212fc0091596019c0b6825e87e70bc46cf4331825e2b0c56380e503162b7c0678ae102da035c06182f306620d560ca848709120f741b48adc866304bc5618ac701ca060c562808b03162b7c0048acb0466019c0b6862504bf249c33f41ab8a723892097c00915960a140b6812f00122b2c142816d01ae18346438cbf035607b45678ac7159a0394046819d0946153c25e842515c506ae0048acb050a32e456640cf819e04ce0728ac6819f033c0048acb03e205b456b84c106a624bc1198ad300e6330c03d40cf80122b2c0f880ce81ff0e741ec40cf8162033c4938ade819f0024565816d03160634561863715a5032605d8009159613041dc81d315be062c0c68ac300fb0a14569407581d22b1a039c16d031206140d58ac2801300240398a01101a03fa039c07d00122b1c0728183158a062456980730186035403a85e10bd2340c32880c903ba065c0d28acd159213bc0ff8d4d159d0326406800880fb002406a80cf019200f401f8ac915aa06940ef81dd0b4e0a8409988fc8013002456b825f01fe09fc563833115c62b0c03e8355159e03a41f9840590122b4a03ec0c300f900265618009158d0d0e1a88ad6866301cc34380c3003a31dc39c41ad959a2b24567821b040e2342004ca0100e603940048ae30d0e06945648acd007a01d42f085e90c0a19440d685f915a506b60b683428357382c67e400994020394039816d06260cc4004800100061c22004c073066203940b681ab00ea002471141ab80c601cc0b680e5066234a465b8ac5046e061456940ff818603547494073818603540398e9310aa06ac07f8072835703540ee8073034a2b240f181ab099e2b840fa81ad159d0d0e67e81851c1506b606a81dd034a087c37441ab81aa077400e80c300e602040d6840503c503fe07f81ab04bf030c3c141ab83b204a45708355159e07d449e8ac881ff030c06a807d03bd01ce06a8a0100e6387c0f18ac912222b0c5688297035501ce07f8ae11402018c0b680c301aa12f426784d115c62b5c1dd8073158606240c18ad3158a2b1c11b808b01ca36bc2fb8ad519ba097c0ee8197159a07fc102824904ba2b3a12fc0cf0192076448882a1026623f4564407381fe2b842678ae315ae0eec50080731402030c06a81dd034a2b240f98acf04be280456881f3159e) (ReplayFast.packedGroup 6 0x266c041411380822b1456b844708b61bf456c410d81c608e4567807500fa2b0c11f8ad302fa2b34046817881c7002c56f80d300fa2b0c011802900122b6c1e08ac701b605c40798a0100162b7c0208ac515ae01f4561807301f2332422c808f069a2b6456a845b18d9034e01180290012037406d83c115b5002e017800b1596038c11f89ab00162b2c071823f00fa2b0c0bf807301f2034c3ff8cfa81a700bc06940e380162b2c01780e3021a01d4567823901a7034c25e81de821b2b4c07c807d1586038c4778ce302fe01944cf40e380162b2c13f807d08ee01045628111005e0ffc0f0400b80fa2b0c005828502862b4a005c10d159e2b5c0718ae30986044c03e8ac302fe01cc07c80d3001633ea0a1c10d159e2b5c0718ae30986044c004827f05322b42089c07d158603e411d8acd15a60a140de88ee81c71ffc0868acf047a0c24071410d80fa2b0c0bf807301f201d43ff8cc88213130c3ec80bc81c701f4561807302fe03e466440bd9b8607241a2404182122b4c0148041159e038c0118009017a2b2c03e813d15ae2b0c018801b022618245008ac70dce09fc086411382122b4c0148041159e038c011800900fa04f4018801b022609fc17782731169044e045807d158605dc0208acf00ea05ea084c04102122b3a020c04115c6008c0148009047a044c4c380da822701042d38ae2821b0bbc13983de8213038c03a80bd159601f4561870300fa2b0c011802900120ec406d8adb01e628043398ac681c701d40208ae3017a2b2c03e813d0afa2b0c0bb8ad700e603e4004824315a62b3414282bd01c606b40a183b9088e2b7c56d8ccf07e23402020c0bd159601f4561817701162b5c03984c3077601040848acf00ea0a040868a01050a091c569410980822b5c05e8acb098601f456189971599010656b80bd1596130c03e8ac301f2008c01480090212010406e807501a6036c56d8acf050a0f041df8ad315a22b7c56c82fb1aae0ed2020cad7077602f456584c300fa2b0c0bb808b00ca01cc2fe85ff197e1a2c0898acf0fb20102089c07d158602f4565810d15a20a14569810900120a62086c22915ad042656b83bb017a2b2c261807d158605dc045807301f209fc67d80d395ae01f456180f9004600a400480dd01b62b6c1e083bf15be1c8c56c40bd805e02f4084807501a62b3a084c13d017a0424017810d0359042656b807d005e0eec57182410212079205ec02f017a08fc40481dc817b02f4570811300ea2b6c56784ef0791044e25e8ad3017a2b8426584cf02262b5c5718229877606b603e8ac3011605dc0bdc0f900e633ea089cad715c60eec03e8ac302ee022c032807301f200c4017827f035a2b3c03a81dd0bee17fc06c8acd0c221a2c15e8143088e14941c78ad9060e0d1205ec13d15ae01f4561802300520024270811304820c2405e83b101b62b6c20280f501e62b1c2f08acf0c0a335413f8228817b01f409e84e1022609041848ac302ee022c0328073017a321c0bd8cd4822715f447a84d70b02044a14cc2fb05d9091e11d8acf159a01d40f68806840701f45618023005200246c680f515a6356c1428aca83ff05c456341bd8c16128a0d6c23902f700bc4d5417980e603e40178cfb021b09fc0f0410984e222d2071c6170ce219143098633033a0a140ff81cf048e35da03ecad701c60434571824115962b340ce801b018a08f456781bd02122b141218ad3057a042c168817b01f200bc0d6807d0286185c322820280fb006c07180c5021a2b8c1208acb047a2b3c0de8acd02f2067403981d118ee2804033807502f60424562808b088e0a642f185f707660cec56c8adb09ee31b403e429981c60434571823d0486042c08482d1158a2b4c56682bd003603145678241159606f40d6819d005e3374101cd7303fd06f60f68c77140105e6071810d15c60904565806702122b141218ad3159a0af40ce823d159e01d40bd80d9011601cc07c80310c6218cc66e861119ea080c0a183b30a2205e2086c17b01c60424562808b00e604345678239159a2b2c0de8631053212f42ec878514022b5c5658067077604cc2fb429981c60434567823915960424562823b15a62b3415e810b05a22b5c261887a837b042456280e3021a2b3c11d8ad3159a0af411c8acb033a05ec06c807301f200c466e86110406050c288851502f3111c1c78ad8821b2b5c0bc8acb00ea06f4500802f0216043414c8ad102122b14085810d00e600bc14d85f903c10a660fc8ae115a20a6c0f084d1129906f607180c51b2d05e63ec807502f22b7c1de81bc850301d4261826b15921fd456d41bd82f6019c0848ac5011601cc67a8cf30bfa32fc56b84c300833a5c0204179862601d400d81791402157c5708c7515b505e60bd806702122b14045807319ea2b5c0bc87d682f704241748ac482f30d4440d40e395ae05e457180e30052008c004828101b603740de8acb02122b14045807309860eec563816f1b863a620bcc2810ab60024084810b021a05e45698299054a2b6425e817b15ad0a9629082a50b0d0a66140855882f7038c014802300120a0406d80dd02f22b4c0de8acb02122b1403980f9076605ec56f829905d305bc5634299811618bc497827f0f8905ee033808b02f618bc05e827f0c2a153a071c0290046002414080db02f22b4c0de8acb0fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8456d8ac700d628040728daf15aa0d841d483d508d20cba036c06500da2b2c56d802515c6130c56b406d897a019457082390b222b6c6cf85090a0e0da4650406580d62804010806d097a01fc05c8acb00ca38840648ac9007a2b5c25f835315c601e41e385e100e62b6205cc33100db2b4405c806d01a234ba036c06b140201bc56581f100da04cc5618ad302fa18da05cc02100d628040058009017207c40fb8acb15922b446ad8cb3034a0a741d88293026623f456a8daf15ad02e605c84e101c61364010806b140200246ad83b115ae2b6c1df83c1132a2b6456f810d19662b2409980f2821b01ac500808f06a602c409985d281c700840718acb00ca388456480c915ae03ce0358a0106a600f41d88d1881c702e4571806b140208d41e48ad70776034e1a984ea819301ac1e440b98042038a03fc06b140207c40fb8acb1c422b22035cad701722b840698acb098201ac56781ef15b601fc56a834b159a26742ec406b81922b8c05c8ae1004201ac071c00900462b6a069c0c915c602e4570802100d60024120862d050d032605c8ae1019212fc56b40c981722b8456d807f06d62b740648acb01a62b240f5870e81a72b6c56b83bb01722b8403f8ad506960c1419f8689197e032456587f5159e2b343c285d88193034c3b08ad7077602e45708adb00fe2b541a58305067e1a2c0348ac7159a08c4071898b0bfe01d45678e210191038e56680b915c216442ab8acf04362b240fa820711bd034e05c8ae10a820084035800b09b2034c02881a5006a129c18d40d38a8202e426c80c981722b8456d807f041a2b2456b83bb15aa0d2c182833f0d063374079802100122b34409819b1ab608e41df8ad904ba08140b640bb834a24f205ccadb06da033a029c0531b0d02c60bf81810545019600489871ab500165688065159e08bc04680e504fe0a6c5618adb0fd603d400483b1000a356a032c22f011a262c072827f00de018c0058009048a02c40f98ad1159226440d280b9019201dc05d8ad500be0192064c06f001600dc01f8ad500cb1b1c03240b985e6178405c866d057636d205dc34d15ad02e600580090bc2179c336862b1aee1d040a68ac48163262c13f8acf00ea002c004880915a60bcc05c80b115a20a6c14e8293158623941198e2281732b4c5668093158a3a3415e87708163262c13f807500160aec1368db50cde19c42f28ceb11ca0a9c56140af807a097a04dc3bb15ba08ac03a8351159a023404d8acb0fb2180a04dcadd06a234ac2ab8ad305362b0c0be853080f700f403a80790bc2340c6ff8acc808304ec20b841b0b6100965708ad1015e009456e83691afd00965708ad7097a00940798a0101362b3c1e18041159607b41138ac700ea15044fd834300f613f42f085e9124e334432880b915be074c17882f304fe1a3456940af804a0f0c35a4041818a133c2ad402587862b8400480b101362b3c1138ae1015e2b4456380750786009456e83690b720f742868493097a2b7c56b892702ea02f2012cae101362b3c05788111402089c0338ac700ea0f0c004834300f6179c2f4862b0ca200941b08ad5007e010439780db0176024c0b78ac481770f0c00480db0ffe001465b40b98356094a020c54113f6090c5698acd1ad2082c712402580ea0f0c00483dd0ef2009424380db04862b4c0b98040815f0f0c00480af159607b41b18a0081632b2c057c241099e39d204dcae1078603d404d807d099e2b2c2778a01068e0d8456a803f15a22b1c07281910311026e1e1842480fb2c641ec40738d022412020c2f30329008e07a83f28007000c56b83b315b203041d88491073e0f6a001c0050012000c11e8d44800b02540324003958e28045678023016202e41d880051596010456982f300e609fc03e8487092624fc0ca855b000618a426785e515ae253c0c4407d84fe2b1c1798a01017201f45628d370c1a19c46bb8acc80e72b4c1798a01004602c405d881680832b1c50080051596008c020807300fb0d7403240738012008c7058ac500e60aec40482ee808304a41d88009092608446bc84d515ae0ecc56c89710845001601180b1017202ec00486e70ce609fc569868d05de0bc415d80411c162b140398487032a35e431584bd000901ce05c84dd088e026c096404180160104032cad907662b5a020c35d08da04c2011c24104862b2c3398ad2801700240148023006201f45618ad700822b1400583b107760ee41d98ae315be2b6456d845b070e0d745638211079e090411e824315962b3c56980cf0ce62802005cac700ca1ffc0058adf01a601f4561807301f2192a032c06515962b5c03e8ac300e6038c057810d15c6130c3888ad304762b3c56687d90bb22b6c31c868b076e133456c8c6d15a902be06c80651596002c56f8ad700fa2b0c07c80af00ea2b6c5678203047a04ac5718acd0c1a130c064410d80ca2b2c03e8ac300e603e41218ad3159a05f41428d6081c70194565800b15be0104562807d158601cc07c845b15b2023c071810d15c6090c569817d1aa904360208ac500162b7c22d8ad9088e01945658ad709860e0428a8acc81c703640058adf00fa2b0c07c80af00ea2b6c5678203047a04ac5718acd0c0e1a140894065958e038c0868acd011a01cc11c8acf00ea01f45618065047e2b4c0be8cf519c603e400d812d1402) (ReplayFast.packedGroup 6 0x73e1ab8349144d07262788430837b14d403e413f827e146c67341ad8cea108a03cc34700f106ae74e873a833f2264416811910d5066e16b870519ee198c2b882be830714dc0c141958a1216f2094c47702520a320c8c5350a5a22920c1c535111901be01f806e830314d435e417f877e248a0bdc089128505560c1815482f303944674177878a1bba0b7c58d0cad053629e8214828709bc2544133843a0702098c05b193d04b6096877506a20d24556412d989e310c1ab8ab4825708fc0f1411f864610b43af41138a923892086ca7304e504262818e5881ff0fac21140f78a6e1582079c1db1a0d038e2a486b90e2903762d283e7083d034e24d83d081a3162c272849b0a76320c4b640c98352346a060c5350a8a0b1429740218a92008205fc40f00f502f60468640817301746c240b1884604041e640af836e19642e640ab88723282053c537033d026e2c68dd080ff162468a407d836e163c37585c10d9219744be84b4807b00f425786df1d0101ee02e8a4b066901d641588970232219a039c371077e0e1a037c3570e4e33fc0c4406d88fa112a035c06b00da29440f48bbc80db07cc0f38a4e80d72ed452681ed17650196028808280c7163c63540418a6a13e201ec031003e0472016c4a50a0900962d18ea719420aa415582fd023e164a010c53509c6126c2b08e5d0965004e07a8c72801f23ac10c85411cbd002e07780a6801306140b5400780b21b1a002c3a10155000e0018005134e2b32001c00915ae001c561806b07760ee456d800315c50026004800b1596003c404800500d6280465a8ac903e62692005c00b001f1ffc0038ac3000a2b1c0b880dd00d62804031835a8017001403580131401002600289a5001201ac500800f03e607b40058ac9034a2b2a007c00501ba01ac5008063000e2b0c569817d0ffe33d43198ce3004a2b2c1428021001e39f2012c00900d62804012803d1592069400280c503b900960038ac315a605f40358a0100c6001406e87ff196d008614281ce80170014062806b140207b40ee8aca80132b4c3ff827f000e2b0c0be800501ba01ac50080630cfe33d43128ce3000e2b0c0be800501ba01ac50080630016002456d80f5158e2b3c66a82f3115e2b144a98740802707b44d24007800a261c56b8acf005a2b2c113806b140207b400385e10d0233440128041004207440098340808301ac07b8004804b001c2f08acf005a2b2c113806b14020d4456d8add004210640128ade800f002c004813b00d62804567802d159607b400280dd018202fc00585a900822b7c20e841915ba0d440578079159200fc0038c7f11fa2b52020c22700d628040f683b91306001406e80bd00422b6a016c00b0012203409d402587721a0400280dd00d628040318345001a260c33f4005800a2b5a003c00b001204ec14a8ad0800b001c0058009000a09fc4c281ff0059001656d806b1402019403a80051596089c0f6802101a6009457184eb069a2b5457088ad15b20efc03f402189860082016c02d000f0ecc1dc8ad9000e2b7a016cadb00ca0014565822700d628040f68075017a0424010c4c1004a2b8a003cadb078201ac5008007068e0d344b187d307ad001e56d8065000a2b2c113806b140207b403a860315c600942608acd0bb218e4668868b0bc20d0400384f68007000c56f400595b6008411f8ad3159a0904571822300ca01d40358a01000a0d1c0168ac9008207e45708ad106d20d8456b8add15aa0d5404d4041868e0904571807500d628042af8ae106c22b5c56a83bb060a00fc7558078805b0234031803d03e6081c0cd80790bc217a468186511bfe348c12982d50a8e19fa002c02104822b8c03287e715ae0084566808d047e2b4c1208ae30446019403a806b1402018c1dd8005005a2b643ea830d073a31b428883330f8e017c2fe8ac90c8a37fa016c021159a09045718515000a08fc569806500ea0914020802d0c7e0bcc563404180d628040f98ac9005b0694702400580d6280456a834d005a2b340328245000a155c46a8ac8800b01ac5008021159a08fc5698005158d00b6010824115c60eec566808d047e2b4c11180d900ca01d40358a01097a132c0eb804115b201fc56a803f060a0d340168dba80832b8c566808d048a01ac500837b0a2a0c1c295802d11fe0d3456a8e051592086c10388e0805b12f41dd807500d62804031800b001207cc5648ad11c0a2b541a68355067e2b74679804119ea05f4561402180de019403a806b1402018c0048adb19ca2b640478ad700420ecc18381f903e600945648ad115c6387c69585f3053608ac25e8ad3158605f4757402195b601bc032806b140200240368adf0782036c5668021004a2b8c28a8073068e01ec5648e1f005a1e1a039c3c100d628041ee89630ef101b656d806500d62804005800900da0d4c0128ae300e608ac18383b3011e01d40358a0100c633d46798345045601d40358a0100c637042f084bd1c3e252c564406d8766023c56d806f00ca01d40358a0100da0094571822b1306174c49084bd007a387c5644073816205fc4c2406d80ca01ac50080090042036c1e18ae3097e08ac4c1870c80cb2b3c036806515c22b5c0398adb004a2b8c03e836115aa0c140358a0106c22b5401f834707760cfc34585eb04bd01fe1b080fe80e72b5c032806d0762)) (q (ReplayFast.packedGroup 6 0x13ac23580fc89d714d40c188950ea211cc73b44b192e6276c08f8906858b0194259423189d608c425882c489d7092c0e0825b05722fa426ec85110ca06cc42144b185aa08c612d81c1046212c415c8be8897329045cf81ed174100461a880770022178219ec03f031100463408605067a004467e43db8d4a10ca00bcafb002d0f1e08583cc86d7224c0c78824850327dc275898882ef13740bb852682df16340b740938592235c1408383059a0f1c212809285e7235c14083c707b61094179427b84f62a2c32d84b90d420daa275c11f1231067e73b8341033d139e5ec8a5906a22f6a0adc15b16110dde20e837689cb10b420d424b849623dc12489328923124437244d98566168c15c41b5836a13ec4b381b31265135e211842107da322a26ac05f081d134654d8aa10892291a266c2d50fe1132616785830a51131e279831f01ee397425d44c189ce126c26342c792ee3812087c2c7021d12fe124824d1099036606c8d5287770eec40f44b58b22086a19ac01b06690c5618a83868967331c0788084850f0a1c20944b192f2215a254c54900e9065672881948497093412588dc894f20bc125883689270f14242415d82ba2e740ae8e27163507260e48b8e88fb150c712445f84e222e221dc53d0875116e54f85730551116641d832310790ede0dc882f036e212a16fc3b71451009613682df0049115e18a838c866711bc199841286df14d41b741b98372314221dc1b90b1610ea225c5350ad110ee2ea8b7b079d005e2168016828b051410e42ab85561492216c0331161028e10f842d014609ca218c54111d510be00f841a88030c8c200442d85922a9c10c434185aa0b12173c54901a5046e2a6811a850b223444a831d111104361a0828481a7139c06940c7818e0b9a049c0930219107616a841c883f086410f87ab012202840a280270452160c0208147059d10760c187f0883714a41148386828b0a0416688d7078e05121cac0f7072a15044744419823214fc47344178a6e15a2078c0f10441103e02c821e880b2d2451181e9167108c620282308813337c1114405849a1012203cc7f1b491016124893487ff14dc29a89b886df13cc1b743f392ee0c3c25743ef90de0fa602a821e848f29641238bd687bb151445543d787ae20b2142c887050a22221e8ca5307a22f221c1c4ab07050f6e06280c70ab50f5e450818f11050f461a68bca879f162c53b4383870614a21e5c5390a6e14d449b43c99846305c0f38c008407356410143c385ba117461e43318662281a1bbc37712350f062d280b0854f129415343bb839620aa153c71f054e00d21dbcb5f069a2d9a0d0c4a503410ed650c81e714350cd6018833487430e8442343b184160c02198c15f03d20cc21acc3d506b10e86420883b176220fa1cec5250a4e0254020438f83960cc21c4cd171c1a0c02120c39f0e9900e601d8039000500ae015824086170c2c61d438198663ad454e437792060df448742ad8ca60ab21accc3b153a0d64614436f8b1a1bac3648321096615cc54f436b8ae61002115c53701ee123c2458569125208ac0ba8ccc86d3024410f42f586d221dc1b482d50b2e22042d786f30dfe317433e8a3f05ea15743f8436985aa14b43f843639cee2c8a0dac8d309f606d448f435b9052295443f42a18afe0a82024c42d0091038e2cc80e286131024184423f811608fa1aac58f0d810096158802481c713d4071411b81ce046a1a2c30f0687017419b434186420c7c445433f8b4a0f9c21b83cc8677165c2ca89a8866325a44b7837717250c6e01883ef07990c4e2ef8300861b0fac21042f385e60862066c265019900ae015872115690c2e54e835318650c260838518860b040415742fd83be08e410c42f3952e0872177c23912ad03f607e889e85cf10dc1b742e587ce0b9206ec43701b90b9621b841281b70b9417380da854316141508426844b0864112821c85db04dc08e42d589e20b52174cd090cf2348216ac4ff10850a9e1f782a685a30bec10c42c58a6a1fc2155c5510aa6036a154c58b1b7905160a282a2826331fc7024017802e04c2086c01702190a9e00b8406800f005c0034023802e008a152c01713950a8e00b889c853b005c3634027802e009a14cc0170ac90a3600b83ca84e7005c1394289802e351206dc01701b500d600b8034850f005c1f4428586462212053c18f014d047e27a81bc80930c8c08f856d0ade2c54024428196ba14a212fc587008335bc00bc01700821cba12ec1cb09da0a22020c75b0ec6010439b4253968e287c0f48b34848f0d345ec40178e8e10fc38c862708ee1724248846b002d047e29d811e84832afc38d8c5282df05bc13c85771425057e0af84b082bb09040ae815b16510906001815915fd057e21d815f02b22b920e4cbdd161a36dc5b9412f839210bc21884f512010036298800d025d08fe044808f15e108f622b83c50ce908ce1c883888463238c12588f8845f367c06c8202845b041c09242298a520f1c292422580ae0712111c19d045a080210ac49307a908462c781191531083606180d707b9082e0b584670db1081e046822519e9080e07a83dc82c337540b0407d89ea01f2057c49b015d07fe718873a83cb216c431842b10bd078e2c58d468223054c5158111084d076e0c3815083af326422741d385ae213a0e8c4370241) (q (ReplayFast.packedGroup 6 0x91409940ff83820edc0af40d39ad6138400788a30876214a023cca1001a048401d85a1008e034c049cbc501260c6c15283cd0b0a0fb41658a2b0619034e006803b0b7e04840238ca10b420bec17182e100d308646878cbb079a10842c283eb07bd011e65085bf008e16840e0806905f6094c663806b00eb000c0e080751662057c1dd4075865624740e5896480d332842d08069059601ae32180ff084101a62c282750799011e2bd812b059100ee11b8d6b09c2003465081150076376403a85751cee14d425482e70da21b8c2b0403b846e35ac270800d19420c6401d80750aea39dc29a84a901a500ee65085a1046e35ac1b08367001a0734270834707ea0f9c237832d13420f34211825901f2190c489803b008e07cc00781830b1e37aa023c04701da01ac1638159001e06dc4144047808e0454198823f02f2082c0348905060e1a0c0c48a7c84170eec53c41898332173a0bcc3bb14f500ee2df8ca1007629ac5d18179177500ee2d5803b14ca299c1ed8904807700ec21986a70bce06245dc41cd835e343c0e683e70799073603a85751cee072c0e640ef81de0eb454b41fb87e2144a0b5c2db103d00560db853b064609ea006c00f001a11cc0b580150b42249200ac1fb11b211c419785bf05160bec105846d055a070400a824f009a39c41d842ad91b211b41ea833c84170a2c0fd88d908e20cbc0db888908da0f54096804d1ce20b1400a820a8517236423882ad08da0f541978312849f0f54145816e82d72364238832f02ae16fc650864302d60d7c156830108da0a3c1ab83d51b3232cc096824f036e22221afc28f19750d5e650864302d616840fd828f027617ec26f424f87aa0cbc1278bb882d72364238832f194216041e0846d02d60f546638312851f042c38f41fb91b21684238846d07aa0cbc1ab81fb051e135c042428f83820a3a0fdc8d90b42129423683d506ae32840fd83c70b0d0d5e46c833d88e20cbc1628313825a05ba147c3d502de0edc145ca6917f20d5c5fe424f94d22ffc5fc806f17f90036006800f08e6228c650887508e2225c13281b70a6a16842dd84e1111e0c8c50a84bb0dc21b3432e8b8710a6105c4bf8245012e0872006c00d097a08de2d08dec83f70fc4650813b1a920c4a006cd6b09c20d1c00781fb001a16742a48473030611b4233889f1812226a0fdc1fb194221ca0fdc49b0b9a1b1437085350a921582006c1cb04ca167424d81b70b9a1b0c366865f0d6e18f4145828f098a13040fd817d046e152c127800c854b00bc00d86df054904ce0998220863b343c70942f78a6a0502010c02105010bce126887e84a7094c1da81f303da2cc2163c4b9148a079c52142a997e230140f583c881630f9c0584251914620a41c78872841f11bc1638dd883770dac43e41b9823e029a0d8c00f014e047c43c41a38a5a11f20cdc31d02dd03de07b800e82df029c4448117823e003a089c1b7001d03de0db80a6819b1b140db84b6814f210c066883b0a76029c1e98848814f210c05380cd01ee116441e883b0a76003c2c587310e5a321415481bb036205bc24f8119022e17442f88deb041e3992053c0a70852138463d40f7814e10a4066883b10860cf408988450b3e03dc27085ba81ef210c066883b067a044c422853b0b161bac234846319520e840cd8838814f0cf442180cd107614ec2c5870b0d7e168405384f305e620e4420848b08ee11e4504883e814f0cf442180cd1076162c2d080f7106e0e54234884108e2029c40e411b8d821c5c33b85d50cc20b6458b82f704a2068a07bc33d1086162c066883b0a76175464b836f01ee138427985bb087e20e207bc84303720cf417880cd107614ec2c586c10dc21c2c3478395022621146548839063e113407b811b06bd0e5642180cd107614ec41e845908b50dbe42180cd107614ec007851f06de20ca19ec3951091033619e80cd090e11cc21a881d106e210c2c5853506222a4c16982d7106637e441a436f801e00941b740cd872a2124232883f08e62074421846f08d620f42eb884107c611e41cd88330a6a03321cdc00f004a04fc41a43958682210a1b7ce3b10690cf6235884085e71384279844310710336066800e8227138c29d858b022507fe0ff8e4083b7155c25a400581de00120c2c3570679043e0c2810e8223076c08842bf8a723732156c3a3060109ae16a8d10837f343c0a741a384ca28fc34d8939192a0ef40ba826a8127024c179419b8a6e177434b86c912da0c7c24c8394817b1704335819b057e377c23d8577034606fc05e41e58b1e14e43854181897e129a093cb590b722dba071c9b312be047c47840c185720ab2007c00f01822192007c86510be038c42e83230042003c43340e389e2049c0718864824f049c23581e4824f217c432812706de216a093c86509e2038e418846b10c6236443380e308f2119443040c18182118c43084790302219c007846f10b903062348862801f20c443284f50722049c27d88650a760c7c0608869098e06bc1db821f012e0e6c00744c78a7610c426344fb91b2216a093c41d10d5034e06981270f11137608c816e86fb2334462837d117d056e5d7815b17a10ede1db84dc89f3169419f8437124913de09e82d31d19040e02a810302ce0472278c7ad10d513be5a18b4d03d228b2275c4eb0a6a2192275c5350306) (ReplayFast.packedGroup 6 0x8541ee8c5a803f008c285846f08d2008c00b806d07aa013400c80170b5239cc1f980191ce6005c2d483e708e200ac01d801f0085006e1ea801a809b0b7422e8c5a808f143c011c0230872006400b85a907ce11bc23884111ce60c3c02188d909aa0cca021c4af080e0074437402388720064238846f1bb239cc06483ee803311bc00c82710086008c21b82e508e2011c08e404388de00641388439008e3a1c6ec402388de11c4011826f038a015c03286f1003211a413f820502de010c14a850f025e0f540e44023803211a40b7821f009a008c02182930a1e04bc03040438a1e0d62011c26f04490066138826f002e135414e8019012200d41948327009a11a402180ab07aa143c011812f052a0a4c1488abf18ae31046298bdd171e305c072808f076622ca021c04309aa09bc1388019012200d42348327009a0ca400b82b900470f54287830b009e008a00cc4d504de09c400c8035085a087a00cc26f09aa0062027c2eb11ea03cc150404788e213546ec8c9107dd008e03685050785006e0978c3a803307141b440178032005c13880eb00350066237801b002e017402d858300aa118c110804f003e00641f38047086e01cc29185a908460dc409c8022808f006c02e8469009e05bc1ea840d0259006e00b85830036007c23784630835006e00b827104de160c00d829d0a51010e2d483e7087216cc656403b809a03c4040401b802e09bc138801b06d200d401b846f08d216a41f38463050e11c421c841d02de00ec0418043084e0a7c14a82fe80870ae41eb83d0807709b4138815304de0da401a8583083a0c5c1e28491191602a40ae882c806f0c9c172402d870205ba00dc01704de071200bce73095a12ac2348037002e38541678df908a6006c01a804711f5006e00d846308e2053a00bc02d002e10e421b803708d239cc0d085a908de11c4231840b0222363c02b82b90a1601b40ad8c2f17a20d6c0b7831f104500b600b8439006e06842d483e706d200b401d825e805b005c21c8437006e11a4237840f08e212cc20e816f07ae0f541234017806e005c2348e73095612b40d084711bb211bc02181371c0a0da420e8035065a0f5473783d7005a01b45ee40438e7a39ca01bc0171ce612b40218dd91c0a005c0218dd907ce11c42d4836900d200dc196825e808710dc03481af08de37ec0214069815611a40d08e7308de12b417e850b00da10741408061044201341bf88391206034448b406187460f546008abf182e07a40534059806a368408e40178b5201641f3801706d20fa412f40599ce604dc206873c808f011c2318176808f06346928224808706c400781831c7500de2d483f1026e109c01b804308aa117a021c5a907e204dc213803708be061c6fd8150806f04dc2d48037124900ee09b8271005e16a40608554806f074409b80310b5202e4492400d80be01441b8400b89da13d44514005814e003c002859f0b76140c0068ca1006e002c01d83a3010a39c40418065019e031400e8b3f03ba2d2c0f38b50807700ec021859f1b59010e00581210b3e16ec01d85031112328444a88731052390432d86a11c7e0f8420c81cf07f900ee005859f0b76328401d8121008611ac650859f0b76002c01d8503024222240238d991a1e0cd414782df0996004c12940478242222451d889f07e204ec10684e716de12245b840438a062224197804307aa04b2021c59f0a06010c6cc848103f60b7c68783d9099603d41294043892e251c09d83f1146900ee005859f0b76140c650831b0162118c234846f07ce32843218dd90666083c4bb894100b236641c4833109de231c23c88c28017167c2dd8503194204540058e76806f00142cf85bb09c206f2005c3e708de37644a083cc800b08dc0068ca10b4200ec00280b10015005600781b71119002e23783e71ad616841a385bf19420bc46ec8367065a244c03583cd1a1e01a417d80ed06621014001800b00860cac102801502e6018200acb1f03d2285a008c0671291002e50c8b1d162200e446d4005807616840068ca102420014321800b198e00544988010802b08dc6b5800b06da331c65080050c860034090803b09c2024a008c07501fe20aa005c5bf19421684002803b001a04844988643008e004417d800b19de101401b8015001d00de5898b45057a06c200ac015006e0b6c08f89a8806f099c0e5820910e5005600a89b505ee263a00ac1cb015e2632005c00f19421684498811f0015004618080691975002e321812104a1001665080470e560034090803b046e16841a382f101a6003c0d88005040a002c0ed800300d6108c210825107c20fb423b80111436281c1dd401184ce1a4437d8015027e2242005c5a10016108c21083ed01de086412a828909060eb423a400b8242002c216805706e20ebc19b400b812e16fc0078ce70cb61884650821905f61644202816b02ca0af45a28a1d03d22cca002c1c1076e28645a08b1d161e03940b8812b167e002c0028b3b006e2cf41d9801082572c741a3803912a201ac0af40d3801a048401d82371ad613842d08ca1198e0db40358093038203fc1958b3e8127076c5a5815d0256072c45b80af117901a60178d0f03c2094a023c00d007608dc02380d3194216fc2d0806b10e2024c17d82e300d1024e2d08ca1012504ae03888c9117606dc75d863b03fa)))) (q (q (ReplayFast.packedGroup 6 0x1c00082f1005d008600386ff0cfa1954011808700420e0c0518465035e09dc13182cf08a611cc0df40218012001c00082f10041002601480090fd900a6000841d011e022c3558dc508ca00243fc4023806e008c02687e300621bd434a802900761fba014c469006e008c02687e30002001c17882f505aa00a4401879b009200f2026c04d006d008e01b8023009b023c046875480470004003826b0dea186c011880302c611cc3b44023806e14d4000826b0dea25ac011403d80321fba003c001000e09aa01dc08f011214ec6f0402b8f4e17d43e14007805600ec37a803d009a00041a086f318ba1a543328087011e02243db880b0b2e017c3e1804f000e0b4c0a280a5072e1f82003c0070b8d017e045808d04d1013e3b386f50d56186c000808b011e02243d38dcb0fda11a420e880108ca113c3fc404d8a5a2f1c000403d80020d043cb853900020d0437a86470112023410982490f0100ee01586f503c61bd433287a70bea37ec3e1403790160004047808d0dee09aa003c827000d00c6135800080571f44004c341000300043ab800900561fe4004846b08d21f7401d87e8805700ac045808f006200dc23483e50fd900de01d84690e9d00c601b86b30c46022c044846b0062372c3d140378116023c6e2803188d611a43ed402388d21fba000c0010e52022c047802302c618642ed844f0c46002401887f8804700dc3a2400988ca008c01b87cb1b9214dc34b80088077023c044853b064637946f84023804600ac0b1861f0d2e188c0478089072e00c423287e08063162c37c402b80021ca2011c46508c21f7c400853b0b16023c04486eb0d2e0e6419184630961002619c879e800f10c43b040018eca00dc23680070046000400487950f6a003c16c82650da61dfa004c0010046119c00380090f261ecc3d2802b04ca1b4c3bd40098062022c047878d00121e72018c2d90116023c2278d0d100900ae16c87b2800f00040e0800704da00041678089011a05a41db8b008047008c23387cc80471f3c00087910f3e022c047800983ca1ac42274007800200240038734801300043c887bd011602340044007800e1cfa004c79f058606cc3b9400785ae022c04682c10cce192404482be80030004003803d00460024233800102f600c47308d35005500c6026817a805732bc0188473070d008e2338001011602242d080230186035c0c3818b047e11cc0d6843f04822bca011c4670002124c003400988e600ac0118467000200ec004817b021e00f418a821d0b46382201ec001011202341df8b0680770004233802b007600f41c6838b01ae281201ec21f11ae39ec272403b81160224046835d15d100ae00080078112023c00340238002023c044808d160a119c000802b01ae0f1401e821f070a016c011402b8716087c0158d1a800f02345824001814a081405680b3016a02dc045808f011a119c00080070f9e1f7c3fb80e30a6e377c05e86690ad61142003c08b011e0224046805e800305a423380a50116023c046803b0fbe1fdc29b8001009e200a000c0a50fbe027c0508157015a0004043808b011a0b3c264802b0b0609b413a800710020e741668ba504521ed400783230486366c5ca814101f62de201dc08b011a00ec264817f174d00ee047803b0fba1b543f1405f80be1a4c1cb87cb0f7e1f740eb8dde80bf022c046866300be1f346ef87c080bf176c045808f089d013e28e86db0d62371423884b08077013c01d87fa809f022c047844f0d5e1a5c6e4404d82aa16845b48427062a035c1d5403d940a0e3201bc037007a011e21e8004807b00f401b84690fe611843b5808b011e02243fe8dc50d66188c6e587ae807b11b401bc0370eae00f43d787fd0116023c22784790d661ac4335871d0bea1f2402388191bf61eec2cd88050b8a0b4c2a088d6808f023c383403d800a1d4c01e84390e9d010e21f8004807b003c047808b000a10a435486ad02321ca4239803c806f00dc02184670e51010e2318465001e1d3c00284290116022408c8dcb0c3a1a7c201803d887e066c3a5403b811e022404683970d9e147201bc7af0b1e00dc34b86eb08ca1f9429d880e806f023c044839708ca1f9201ac4cf0a6500862d58020805f16ac11840298a7a1332010c019004211c423482b700520f545e6402987ae0d041ad4021806a11bc00c802108e20374234843707ce0f042318c8b1b7e0cfc27c8135090a00dc46c802f02160cb401482a70c860c6415a876d083a232c231846f056a031c3b684e1119a0df436b4021807a0d0401e803b006a0c64010403d807611bc00c88a7111a0cec29b84e900fd00ee21b8019000a30fa01bc4f91276037201ac2e5006a11c4378403588de00d4172402b806612b420d4023838a06a420d401b84e60b3a00cc01b002e0064011802b0b520f9c098402b85ca11c402d8e73007a10dc1f382ed1c7d008e00d8023005611a402f805108de0f54287801e80570f9c2d48d810035007e015816e8037006c2378019002e16a41f3801f1ce600ec01b8471008500ee00b801f003239cc238803c803f006c21b83e71c7e04dc23780191c02050c00f803588e20fba00fc2e5065a0da401a401b8046006400b83e708d2007c023846f08c639cc00d85a908ae1074162803b07aa04bc0308c5706fe0dda01dc5a909a60a6c0978c450846) (ReplayFast.packedGroup 6 0xbc5a781a5169600cc00e805116da01b45a8806b040a006402984e1002227f40f6807316be0cdc1c883a5000600e404e8d27014901460368b51005e01445148057034a2d2c03cc1ed014d01ce0f680e7007e01cc03c4057800e014c017805114520dec0358205024e0714702805716be000c1c9809d0be217940c28b2880a300bc02881c5000e00640298b67076601fc66e806d16a200bc05d8b4b044e01ac1028503032e2d3c100816d0a220b745ba407f800e00640298b6706ce2d7c55d812680eb08f41d3813280e706742f08d0319a2088c0d1897a80db00bc0368c93145101b6017806b042e000c00c803901be01dc00280070032014c017842d0a0624ac5ba8e21169601ac5a7819d042e000c06c82050bc2178c68185ef044605b404e851104662db2017cb3f00da029c5a88007000a0064029806b040a140c007892b036e2dd401e851110b22d2c0f48a29088a2d9c11d84c3169e2d6c4e282d9005d01b60538245167e01ac0f98a29198e086a035c00504b62d440e08b3f014e0196002824d0369014e0038d6b0033001c00c8b73024e2d9c0478a2900a6001c00c8b73024e2d7c0438b66803313845b38019011602245b7836516bd013e00282b2809b004c460404980262092023c26d059604f46058048808711cc1a24041805a305c0fb81f514fa1934154402d83d607a40f38abf0c9a308a015c005056600960038e51004a30e4619808f010e2a743d48c28804b001c7258005179a00440158b59005a06ec0208025185101060088005014e003c2db835b036e2fd2016c02d002211cc197402d802230a42398094805702fc738802c804f14dc04b4021810614dc3be4013800a017c00980211332009c1698df90e85009e002895b0056342c33d867d0d7e12744e7846b0962063c2468073139e256c24e4021800a00ac12682d90a2e158c68589e10cf61afc01384b1031e0082013c00500560b64685867d12b6127423589ce8043001c002802b05b209744ef84a50b4211e403f8587091e098c214809e8027017c4844005800a004402f8894800b010c0038027001e004c0538011008e0464002842905e2010441187251cee0c8c27a80cd0d761b840104043800e009c00780130306029c0238119000a10a41788043113e1d64446833906aa177435d80930041010e0038011004e0134021810c809b001c00780a7036e13d4002842909761b2c350806d07f5009e009800f014e0044239811f1ced004e00380130562009c29c8535009a24b40038005001e10a40ff804f0795013600385350a6e00140078429009a07fc027888c809b001c00982b1001e0014214804d009e06ac39d86a30cba09e413e8263035e263416882c8809b001c00982b11325009e0038005085200a40074013800e004c03a4025809a39da009c0a70102001c0138109004a004c0038e5901220014214801117ea1b740934027800e04240128013004e001c72c8091000a10a40088121024d009e00781b7012201aa012c091001e01940db806b001e01940db8011004e2254003800f036e00940848091002202ac4d1846b065e264c090819b16a502ae003800f036e0424002842904ca07fc554819b011a013c4e8408d9c96001a013c007004a009c35d86550d3a001c0078005085200447208279144a2662013c007035e396427080050852122c1818245001e163c23c8deb0196013c23f83cb094a009a032c00701020424048801102422cdc2db806501190206048800f023e01ae0088e768027001c72583d50752004c1818c710966080a009c20d07aa02441cf804f06060204009806a812302442398011065e11b4048847307aa004404a8c288153004460c40a581be01e2049c04301050246021800680d701ac26880910125028e0908b2a814333cc103409f947604a471f4093986a2eb42248c30811b024c5a9405f8372003a00cca2916e602345b34011800e10e40028011056632b2008c01907ce11bc0038439195a136c270801107960edc2d483cf0932017a008c469000e10e4002847100320f9c2d4801106b6096c12583b71769026e20a8060812f020c2b44095821a0a12049ca2101222d52023c46908da011c0cf4077868e01da048c34d02dd023e1a8816e811b0d4c0b7408b869e05ba044c34b02dd021e1a4816e810b10ac0b740838a0205ba040c44702a101260a4804880ff0fb4024403b86ea00ea03ac5a10329009e10c8229083e009c217886e8063058427b8310800f00c4003403d8a9200f2039c479009d009e12b82a3004e052c1664031883a11ac20e82d5068211bc07e8030806f129401b80c501aa0aaa036c3e308ce0122035cc2d184e11245d540698b1e0fe2030c12d06e205ba02fc5b30b0d013e2328048807700ec10f4049801e0124053404d864205ba024c11f1135010625887b9001d00f62a289f48077027c0508df904da036c1678229028e0102011c58f04c2008a01bc0950a5100c62758748805f1024251402b937623cc08f89608053064c2bb809a802331fc0e381c30825000600080108047000408d4021800208aa00bc00119f500263cc81de800f229c007811f1091000600080070dea09aa003c031001e001c33285f50012195401180210f1e00a428f80170f6100a633285f5000e00ac0db876e804319943238089011a053401540078042)) (q (ReplayFast.packedGroup 5 0x5c0018009000a29f415d8025002a2a440f38a6900b6346c2168d0f15f60064092801b032e2ab40ab81671512011450840058002005c0018009004a00140198071005e1094560831d009e0484534803b022600f2002ca7d005a0c745344001802e000c004803f063a29a40208033004a0c745348a4b024229f40f38a91005e11cc1a18aad00960814038806f000a06640ab804f04fe10940338ac1154a003411a8a1114b203840b980990be217b431980010a96075201fc017000600940278c8d00a2048c080810500ba0aba00ec0531249005e0018017191a031400881231832041c0ef810100a638fa00bc0030012004400b8079006600fc02c8079004a0a4c019801d06e501e611c8c1903bd00160028b9880ef00141794075800a0602039c00509b101c600280d880df001469a406d800a08ba035c00506b5019e0028d2480cb001449540078886001a02ec0050b95016600380050649015e141800680ab16fc0034053887e001a028c5a3000d010e2d08006807f167c0034039800a21fa01ac005104100ce2818006805f001412d402b8b72001a00bccd314d22a440328cd30431005655f8a7d03de2a42004c00300e2005400480a7002e0014003802509b20c744aa844106120de200bc04117c207c4600400d800e01542d18a4b18560a641824009800e005400480710006009400b8239001a0bbc0ef8309183211041bc400d802a000c00480170056009403880070526003400ec007000a08e46b2825b03b2168c02e830f00b2343c10f40179846029c0fb8cd317e10056003800900060094281801700560054669857b052e00745f88c1b183e0edc164821b0362040c250401d847202a40ef4015800e00942dc8015182601c41848c0f0022026c0908c151782055c0374015800e009405389ff0b6a13844aa8be10022048422684730029005e00780a703d20024001849509c2112c00284e1003a15a400b83fe803b001c27085670a82140c13e86550cee342c169803d0a920ba446b89b4802f11bc2398120801301e400880031832001c001802f00ba00740738245004a029c0fc81f318022f842da8503006a33642bd81e10c9e2fdc399830f04fe0a6c0048b7f01f205f400b402f803a00bc053800701ce00940fc81f318022f845fc85030ca600fc0f08bf704fe0a6c5bf817d1d2201da017cc190005007618e80028033001c2da8d1b12aa069c021822c801b10fc1bc4003800e009400c80530b7200bc001800d0389000e003805116da01b45a8802f00d600640298025024e16d463f81a516962d3c033800314520d9c03a8b6716be2ca45b8890d01d205d41dc80a08007) (q (ReplayFast.packedGroup 4 0x3402f80a7049a00040c78003800a227a000c011001e013408c80010006028a004c05f0072017c0048829001e12f40538549001601a4239818280130044053824d02ae0484009800f0232017c25e800500d62c840328549165d001e0198001800e11cc00040078306003c053800700fa00e2003c011014e010c00481830002256c0078011049a018c375870503a6047c16985dd0bb606c44468895004e011c003889e8003004400b800f002a046400c812112b6029c08f803900ee1d74002806b165a2c8417c8083001601bc0c88037051a000200ac015014d006600b800f0306006c00c80350046207a00cc0110306256c007801909b9006e0088183002e256c0078051014e005408c84dd139a02540d8811f000e00e4018889e802b00540074019823200a41fb85d502821a7c439840110d9005e0088048800700ac0014015823e20a2004c04f0005001600980a7001e11ac0c1896b0422137437080f7012a015c6fb88a28007023400880a7001e000c08f801480070014001802507aa39840178008802b04840358362801b003c053811f007100260e083b700ea2fa2002c05300a9000e036802480030004001807b00020014012802b000639c400f400580060004738807b00c10006053801100060094000812300e6040400e40018002) (ReplayFast.packedGroup 1 0x1000e002405381171145000602f80a70002003c006858f004211cc4464001802a0044006805f014e09340268001010a004400140018022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20322 : (runProg 6 (evenMask 217) (s20322,get4 s20322 0) p20322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h63 h64 h76 h80 h84 h85 h90 h99 h107 h110 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20322 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4651 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z6713,Z1046,Z1046⟩,⟨(R Z2161 u46 46),(R Z7559 u40 40),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3412⟩,⟨⟨(R Z190 u84 84),(R (R Z4834 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1352,Z6816,Z1352,Z1352⟩,(R u107 Z2432 107),Z3642⟩,⟨⟨(R u65 Z415 65),(R Z5136 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6947 u85 85),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u56 Z2685 56),Z3866⟩,⟨⟨(R u7 Z725 7),(R (R Z5397 u90 90) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,(R Z7249 u28 28),Z1897,Z1897⟩,(R u121 Z2961 121),(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4738 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6738 u28 28),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R (R Z7713 u40 40) u99 99),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,Z3456⟩,⟨⟨Z290,(R (R Z4887 u12 12) u76 76),Z290,Z290⟩,⟨Z1381,(R Z6845 u28 28),Z1381,Z1381⟩,(R u57 Z2516 57),Z3713⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5198 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1726,(R Z7071 u80 80),Z1726,Z1726⟩,Z2757,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u1 Z827 1),Z5486,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1954,Z7309,Z1954,Z1954⟩,(R u121 (R u107 Z3047 107) 121),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),Z6765,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2282,(R Z7789 u40 40),Z2282,Z2282⟩,Z3519⟩,⟨⟨(R u71 Z319 71),(R Z5015 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6877 u40 40),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2623,Z3763⟩,⟨⟨Z620,Z5273,Z620,Z620⟩,⟨(R Z1789 u43 43),Z7091,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2825,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5634,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2012 71),(R (R Z7418 u40 40) u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z4391⟩⟩,⟨⟨⟨Z88,(R (R (R Z4791 u12 12) u76 76) u90 90),Z88,Z88⟩,⟨(R (R Z1234 u84 84) u120 120),Z6795,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u126 (R u110 Z2377 110) 126),Z3575⟩,⟨⟨(R u7 Z336 7),(R Z5069 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1581,Z6899,Z1581,Z1581⟩,Z2666,Z3827⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5342 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1856,Z7148,Z1856,Z1856⟩,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5775 u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,(R Z7496 u40 40),Z2083,Z2083⟩,Z3351,(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4676 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,(R Z6721 u28 28),Z1079,Z1079⟩,⟨Z2171,(R (R Z7592 u28 28) u40 40),Z2171,Z2171⟩,Z3425⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4843 u12 12) u76 76) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1361,(R (R Z6824 u40 40) u85 85),Z1361,Z1361⟩,Z2461,Z3649⟩,⟨⟨(R u65 Z424 65),(R (R Z5151 u84 84) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1674 1),(R Z6999 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z3875⟩,⟨⟨(R u71 Z748 71),(R Z5410 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1920,Z7268,Z1920,Z1920⟩,(R u62 (R u57 Z2966 57) 62),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R Z6743 u40 40),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R (R Z7743 u28 28) u40 40),Z2242,Z2242⟩,Z3471⟩,⟨⟨Z295,(R (R Z4896 u12 12) u76 76),Z295,Z295⟩,⟨Z1389,(R Z6856 u99 99),Z1389,Z1389⟩,(R u121 Z2548 121),Z3733⟩,⟨⟨Z493,(R Z5204 u90 90),Z493,Z493⟩,⟨Z1743,(R (R Z7077 u40 40) u80 80),Z1743,Z1743⟩,(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5494 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u110 Z1961 110),(R Z7348 u40 40),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4297 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 Z1195 56),Z6771,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2310,(R Z7808 u40 40),Z2310,Z2310⟩,Z3531⟩,⟨⟨(R u71 Z324 71),(R Z5042 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z6887,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,Z2640,Z3780⟩,⟨⟨Z635,Z5288,Z635,Z635⟩,⟨Z1820,Z7098,Z1820,Z1820⟩,(R u63 (R u56 Z2830 56) 63),(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5696 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2023 71),(R (R Z7445 u28 28) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R Z6801 u40 40),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 (R u110 Z2386 110) 126),Z3595⟩,⟨⟨(R u7 Z342 7),(R (R Z5080 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1600,(R Z6920 u85 85),Z1600,Z1600⟩,(R u56 Z2671 56),Z3831⟩,⟨⟨(R u110 Z687 110),(R Z5355 u90 90),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1861,(R Z7154 u99 99),Z1861,Z1861⟩,(R (R u56 (R Z2904 u40 40) 56) u64 64),Z4107⟩,⟨⟨Z973,Z5821,Z973,Z973⟩,⟨(R u121 Z2117 121),(R Z7512 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4688 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1098 u30 30),(R Z6726 u40 40),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u110 Z2180 110),(R (R Z7613 u40 40) u99 99),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3443⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4860 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1368,(R Z6834 u40 40),Z1368,Z1368⟩,(R u110 Z2482 110),Z3663⟩,⟨⟨(R u65 Z431 65),(R (R Z5172 u84 84) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),Z7054,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2719,Z3879⟩,⟨⟨(R Z779 u12 12),Z5447,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1924,(R Z7293 u80 80),Z1924,Z1924⟩,Z3018,Z4203⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z6754 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,(R (R Z7748 u28 28) u99 99),Z2259,Z2259⟩,Z3500⟩,⟨⟨(R u7 Z306 7),(R (R Z4915 u84 84) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1427,Z6862,Z1427,Z1427⟩,Z2576,Z3739⟩,⟨⟨(R Z519 u43 43),Z5239,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1760,Z7082,Z1760,Z1760⟩,(R u62 Z2780 62),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z873,(R Z5545 u114 114),Z873,Z873⟩,⟨Z1977,(R (R Z7378 u40 40) u99 99),Z1977,Z1977⟩,(R (R Z3094 u28 28) u64 64),Z4315⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1202 56),(R Z6782 u80 80),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7824 u40 40) u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u71 Z328 71),(R Z5059 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z6891 u28 28),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,Z2648,Z3787⟩,⟨⟨Z649,Z5296,Z649,Z649⟩,⟨Z1827,(R Z7123 u40 40),Z1827,Z1827⟩,Z2863,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨Z940,(R Z5732 u114 114),Z940,Z940⟩,⟨Z2069,(R (R Z7451 u28 28) u80 80),Z2069,Z2069⟩,Z3321,(R Z4447 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R Z4805 u12 12) u76 76),Z141,Z141⟩,⟨(R u121 Z1277 121),Z6807,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 (R u110 Z2393 110) 126),Z3611⟩,⟨⟨(R u71 Z366 71),(R Z5108 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1606,Z6926,Z1606,Z1606⟩,(R u56 Z2677 56),Z3854⟩,⟨⟨(R u7 Z710 7),(R Z5374 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1866 u99 99),(R Z7164 u40 40),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u57 Z2941 57),(R Z4136 u84 84)⟩,⟨⟨Z980,(R Z5841 u114 114),Z980,Z980⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7517 u40 40),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3375,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),Z6734,(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u107 Z2222 107),(R (R Z7636 u85 85) u99 99),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3451⟩,⟨⟨Z268,(R (R Z4866 u12 12) u76 76),Z268,Z268⟩,⟨Z1373,(R (R Z6841 u28 28) u99 99),Z1373,Z1373⟩,Z2507,Z3677⟩,⟨⟨Z459,(R Z5185 u84 84),Z459,Z459⟩,⟨Z1712,(R Z7061 u99 99),Z1712,Z1712⟩,(R Z2740 u61 61),Z3883⟩,⟨⟨(R u1 Z814 1),(R Z5467 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1949 u46 46),(R Z7298 u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u63 (R u57 Z3029 57) 63),Z4237⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),(R Z6759 u40 40),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2271 107),(R (R Z7759 u28 28) u40 40),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3506⟩,⟨⟨(R u7 Z315 7),(R (R Z4946 u90 90) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6868 u99 99),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2585,Z3758⟩,⟨⟨(R u107 Z538 107),Z5264,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1764 u114 114),Z7086,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z882,(R Z5602 u114 114),Z882,Z882⟩,⟨(R u7 Z1995 7),(R (R Z7406 u40 40) u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3117,Z4362⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1229 u84 84),(R (R Z6788 u40 40) u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2334,(R Z7844 u40 40),Z2334,Z2334⟩,Z3568⟩,⟨⟨(R u71 Z332 71),(R Z5065 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u63 Z1560 63),Z6895,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R Z2662 u99 99),Z3806⟩,⟨⟨Z653,(R Z5320 u90 90),Z653,Z653⟩,⟨Z1834,(R (R Z7132 u28 28) u40 40),Z1834,Z1834⟩,(R (R Z2875 u120 120) u127 127),(R (R (R Z4025 u12 12) u76 76) u114 114)⟩,⟨⟨Z958,Z5766,Z958,Z958⟩,⟨(R Z2079 u120 120),(R (R (R Z7469 u40 40) u80 80) u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3328,Z4508⟩⟩,⟨⟨⟨Z164,(R (R (R Z4820 u12 12) u76 76) u114 114),Z164,Z164⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6811 u99 99),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u63 Z2404 63),Z3616⟩,⟨⟨Z387,(R Z5125 u84 84),Z387,Z387⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6936 u28 28) u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2681,Z3861⟩,⟨⟨(R u7 Z719 7),(R Z5380 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1870,(R Z7176 u85 85),Z1870,Z1870⟩,(R (R u57 Z2948 57) u61 61),(R Z4144 u84 84)⟩,⟨⟨Z989,(R Z5858 u114 114),Z989,Z989⟩,⟨Z2151,(R Z7541 u40 40),Z2151,Z2151⟩,Z3385,(R Z4627 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4659,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1049,Z6714,Z1049,Z1049⟩,⟨(R Z2162 u46 46),(R Z7560 u40 40),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3413⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4836 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1355,Z6817,Z1355,Z1355⟩,(R u107 Z2434 107),Z3644⟩,⟨⟨(R u65 Z418 65),(R Z5146 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6948,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,Z2700,Z3868⟩,⟨⟨(R u71 Z742 71),(R Z5399 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1903,(R (R Z7252 u28 28) u40 40),Z1903,Z1903⟩,(R u121 Z2962 121),(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4740 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z6739,Z1129,Z1129⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z7725 u40 40),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3458⟩,⟨⟨Z292,(R (R (R Z4889 u12 12) u76 76) u114 114),Z292,Z292⟩,⟨Z1384,(R Z6847 u28 28),Z1384,Z1384⟩,(R u57 Z2522 57),Z3715⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5200 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1729,(R (R Z7072 u28 28) u80 80),Z1729,Z1729⟩,(R (R Z2766 u118 118) u125 125),Z3915⟩,⟨⟨(R u1 Z828 1),(R Z5488 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u110 Z1955 110),Z7316,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u121 Z3048 121),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),Z6766,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2285,(R (R Z7798 u40 40) u99 99),Z2285,Z2285⟩,Z3521⟩,⟨⟨(R u71 Z320 71),(R Z5030 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6884,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2632,Z3775⟩,⟨⟨Z625,Z5275,Z625,Z625⟩,⟨(R Z1790 u43 43),Z7092,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u56 Z2826 56),(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5636,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u71 Z2013 71),(R Z7419 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 Z3231 63),(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,Z6797,Z1235,Z1235⟩,(R u126 (R u110 Z2380 110) 126),Z3589⟩,⟨⟨(R u7 Z337 7),(R Z5071 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1582,Z6900,Z1582,Z1582⟩,(R u56 Z2667 56),Z3828⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5344 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1857,Z7149,Z1857,Z1857⟩,(R (R u56 Z2900 56) u64 64),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z5777 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),Z7499,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4679 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1080,Z6722,Z1080,Z1080⟩,⟨(R u110 Z2173 110),(R Z7593 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3427⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4849 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1363 u28 28),(R Z6825 u85 85),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3651⟩,⟨⟨(R u65 Z427 65),(R Z5167 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1675 1),(R (R Z7017 u40 40) u99 99),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R Z2716 u84 84) u114 114),Z3876⟩,⟨⟨(R u71 Z749 71),(R Z5413 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1921,(R (R Z7273 u40 40) u99 99),Z1921,Z1921⟩,(R u62 (R u57 Z2970 57) 62),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4746 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),Z6744,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2253,(R Z7744 u28 28),Z2253,Z2253⟩,Z3472⟩,⟨⟨Z297,(R (R Z4899 u12 12) u76 76),Z297,Z297⟩,⟨Z1390,Z6857,Z1390,Z1390⟩,(R u121 Z2550 121),Z3735⟩,⟨⟨(R Z514 u12 12),Z5215,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1749,(R Z7078 u80 80),Z1749,Z1749⟩,(R (R Z2771 u85 85) u125 125),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5495 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R Z7354 u28 28),Z1963,Z1963⟩,Z3071,(R Z4299 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u56 Z1197 56),(R Z6772 u99 99),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7810 u40 40),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3534⟩,⟨⟨(R u71 Z325 71),(R Z5045 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6888,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2643,Z3782⟩,⟨⟨Z641,Z5290,Z641,Z641⟩,⟨Z1821,(R Z7102 u40 40),Z1821,Z1821⟩,(R u56 Z2831 56),(R (R Z4007 u12 12) u76 76)⟩,⟨⟨Z926,Z5698,Z926,Z926⟩,⟨Z2057,(R (R (R Z7446 u28 28) u80 80) u99 99),Z2057,Z2057⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4427⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1253 57),Z6802,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u126 (R u110 Z2388 110) 126),Z3596⟩,⟨⟨(R u71 Z361 71),(R (R Z5081 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1603 u127 127),(R Z6922 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u56 Z2672 56),Z3833⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5357 u90 90) u114 114),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1862,(R Z7155 u99 99),Z1862,Z1862⟩,(R u57 Z2936 57),Z4115⟩,⟨⟨Z974,(R Z5824 u114 114),Z974,Z974⟩,⟨(R u121 Z2119 121),Z7513,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3359,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1100 u30 30),Z6727,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2186 u122 122),(R Z7623 u40 40),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3445⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4861 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1369,Z6835,Z1369,Z1369⟩,Z2485,Z3671⟩,⟨⟨Z436,(R Z5174 u84 84),Z436,Z436⟩,⟨(R u65 Z1703 65),Z7055,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2731,Z3880⟩,⟨⟨(R Z780 u12 12),(R Z5458 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1931,(R Z7294 u80 80),Z1931,Z1931⟩,(R u63 (R u57 Z3019 57) 63),Z4223⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),Z6756,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2266 u12 12) u43 43),(R (R (R Z7749 u28 28) u40 40) u99 99),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3501⟩,⟨⟨(R u7 Z307 7),(R Z4921 u90 90),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6863 u99 99),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2581,Z3741⟩,⟨⟨Z531,(R Z5241 u114 114),Z531,Z531⟩,⟨(R Z1761 u114 114),(R Z7083 u85 85),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u62 Z2781 62),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z875,(R Z5566 u114 114),Z875,Z875⟩,⟨(R u7 Z1990 7),(R Z7398 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3097 u28 28) u64 64),Z4339⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4779 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1203,(R (R Z6783 u28 28) u80 80),Z1203,Z1203⟩,⟨(R u110 Z2323 110),(R (R Z7825 u40 40) u99 99),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3563⟩,⟨⟨(R u71 Z329 71),(R Z5060 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1553,Z6892,Z1553,Z1553⟩,Z2652,Z3801⟩,⟨⟨Z650,(R Z5299 u114 114),Z650,Z650⟩,⟨Z1828,(R Z7129 u28 28),Z1828,Z1828⟩,Z2864,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨Z942,(R Z5739 u114 114),Z942,Z942⟩,⟨Z2071,(R (R Z7454 u80 80) u99 99),Z2071,Z2071⟩,Z3322,(R Z4448 u114 114)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4807 u12 12) u76 76) u114 114),Z160,Z160⟩,⟨(R u121 Z1279 121),(R Z6808 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 (R u110 Z2394 110) 126),Z3613⟩,⟨⟨(R u71 Z367 71),(R Z5117 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1614,(R Z6927 u40 40),Z1614,Z1614⟩,(R u56 Z2678 56),Z3858⟩,⟨⟨(R u7 Z713 7),(R Z5375 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1867 u99 99),(R Z7165 u40 40),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u57 Z2945 57),(R Z4139 u84 84)⟩,⟨⟨Z982,Z5848,Z982,Z982⟩,⟨(R u121 Z2128 121),Z7520,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3378,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1125 u85 85) u118 118),Z6735,(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R u107 Z2225 107),(R (R Z7638 u40 40) u85 85),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3452⟩,⟨⟨Z269,(R (R (R Z4877 u12 12) u76 76) u114 114),Z269,Z269⟩,⟨Z1375,(R Z6842 u28 28),Z1375,Z1375⟩,(R u57 Z2509 57),Z3707⟩,⟨⟨(R Z462 u12 12),(R Z5188 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1713,(R Z7063 u40 40),Z1713,Z1713⟩,(R Z2741 u61 61),Z3884⟩,⟨⟨(R u1 Z817 1),Z5469,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z7300 u80 80) u99 99),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u63 (R u57 Z3031 57) 63),Z4239⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),Z6760,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2273 107),(R (R Z7761 u28 28) u40 40),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3509⟩,⟨⟨(R u7 Z316 7),(R Z4947 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1447,Z6870,Z1447,Z1447⟩,Z2586,Z3759⟩,⟨⟨(R Z540 u76 76),Z5269,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1771,(R Z7088 u99 99),Z1771,Z1771⟩,(R u62 Z2789 62),(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z884,(R Z5611 u114 114),Z884,Z884⟩,⟨(R u7 Z1996 7),(R Z7407 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3118 u122 122) u128 128),Z4363⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6789 u80 80),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2336,(R Z7848 u40 40),Z2336,Z2336⟩,Z3569⟩,⟨⟨(R u71 Z333 71),(R Z5066 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u63 Z1566 63),(R Z6896 u40 40),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2663 u99 99),Z3808⟩,⟨⟨Z654,(R (R Z5321 u90 90) u114 114),Z654,Z654⟩,⟨Z1838,(R Z7140 u40 40),Z1838,Z1838⟩,(R (R Z2876 u120 120) u127 127),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩,⟨⟨Z961,(R Z5768 u114 114),Z961,Z961⟩,⟨(R Z2080 u120 120),(R (R Z7479 u40 40) u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3333,Z4515⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4821 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1312 u28 28),Z6812,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u63 Z2415 63),Z3618⟩,⟨⟨(R u1 Z389 1),(R (R Z5132 u84 84) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1637,(R Z6937 u80 80),Z1637,Z1637⟩,Z2682,Z3862⟩,⟨⟨(R u7 Z720 7),(R (R Z5391 u90 90) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R (R Z7195 u80 80) u99 99),Z1871,Z1871⟩,(R u121 Z2955 121),(R Z4159 u84 84)⟩,⟨⟨(R Z992 u28 28),Z6029,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2157 u46 46),(R (R Z7547 u40 40) u99 99),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3386,Z4635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z6715,Z1076,Z1076⟩,⟨Z2164,(R Z7583 u40 40),Z2164,Z2164⟩,Z3422⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4838 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1358,(R Z6820 u85 85),Z1358,Z1358⟩,(R Z2451 u127 127),Z3645⟩,⟨⟨(R u65 Z421 65),(R Z5149 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),(R Z6976 u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2713 u114 114) u120 120),Z3873⟩,⟨⟨(R u71 Z745 71),(R Z5401 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1909,(R Z7253 u28 28),Z1909,Z1909⟩,(R u121 Z2963 121),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4741 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),Z6740,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R (R Z7741 u28 28) u99 99),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,Z3469⟩,⟨⟨Z293,(R (R (R Z4890 u12 12) u76 76) u114 114),Z293,Z293⟩,⟨Z1386,(R Z6851 u40 40),Z1386,Z1386⟩,(R u121 Z2544 121),Z3725⟩,⟨⟨(R Z491 u90 90),(R Z5201 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1732,(R Z7073 u80 80),Z1732,Z1732⟩,(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R Z3973 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z5490,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R Z7335 u85 85),Z1957,Z1957⟩,(R u121 (R u107 Z3058 107) 121),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,Z6768,Z1182,Z1182⟩,⟨(R Z2294 u76 76),(R Z7800 u99 99),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3524⟩,⟨⟨(R u71 Z321 71),Z5034,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1473 u61 61),Z6885,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2635,Z3776⟩,⟨⟨Z628,Z5285,Z628,Z628⟩,⟨(R Z1791 u43 43),(R Z7095 u85 85),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u63 (R u56 Z2827 56) 63),(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5638 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2018 71),(R (R (R Z7427 u80 80) u85 85) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),(R Z6799 u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 (R u110 Z2382 110) 126),Z3591⟩,⟨⟨(R u7 Z339 7),(R (R Z5075 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1590,Z6918,Z1590,Z1590⟩,Z2669,Z3829⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5345 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1859,Z7150,Z1859,Z1859⟩,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z969,Z5784,Z969,Z969⟩,⟨(R u57 Z2093 57),(R Z7501 u85 85),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3353,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4680 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,Z6723,Z1082,Z1082⟩,⟨(R u110 Z2175 110),(R Z7605 u99 99),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3428⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1364 u28 28),Z6830,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3656⟩,⟨⟨(R u65 Z428 65),(R Z5168 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),(R Z7029 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2717 u84 84) u120 120),Z3877⟩,⟨⟨(R u71 Z751 71),(R Z5425 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1922,(R Z7283 u40 40),Z1922,Z1922⟩,(R u62 (R u57 Z2971 57) 62),Z4195⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4749 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),Z6745,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,(R Z7745 u28 28),Z2254,Z2254⟩,Z3489⟩,⟨⟨(R u7 Z302 7),(R Z4904 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1391,(R Z6858 u40 40),Z1391,Z1391⟩,(R u121 Z2551 121),Z3737⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5216 u114 114),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1753,(R Z7080 u80 80),Z1753,Z1753⟩,(R u62 (R u56 Z2774 56) 62),(R (R (R Z3977 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5497 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u110 Z1965 110),(R (R Z7355 u28 28) u99 99),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R Z3092 u64 64),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4771 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 Z1200 56),(R Z6779 u80 80),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7812,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R u71 Z326 71),Z5052,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R Z6889 u85 85),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,Z2644,Z3783⟩,⟨⟨Z646,(R Z5292 u114 114),Z646,Z646⟩,⟨Z1822,Z7104,Z1822,Z1822⟩,(R u63 (R u56 Z2834 56) 63),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z928,Z5700,Z928,Z928⟩,⟨Z2058,(R (R (R Z7448 u28 28) u40 40) u80 80),Z2058,Z2058⟩,Z3318,Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4802 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1274 121),Z6804,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 (R u110 Z2390 110) 126),Z3606⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1604 u127 127),Z6923,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u56 Z2673 56),Z3835⟩,⟨⟨Z705,(R (R Z5367 u90 90) u114 114),Z705,Z705⟩,⟨Z1863,(R Z7158 u40 40),Z1863,Z1863⟩,(R u57 Z2939 57),(R Z4124 u84 84)⟩,⟨⟨Z976,(R Z5826 u114 114),Z976,Z976⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7515 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3372,(R Z4567 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4702,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1101 u30 30),Z6732,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 Z2216 107),(R Z7624 u40 40),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3446⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1370,Z6837,Z1370,Z1370⟩,(R u110 Z2491 110),Z3672⟩,⟨⟨Z440,(R (R Z5178 u84 84) u114 114),Z440,Z440⟩,⟨(R u65 Z1704 65),(R Z7058 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2735,Z3881⟩,⟨⟨(R Z783 u12 12),Z5462,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z7295 u80 80) u85 85),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u57 Z3020 57),Z4227⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),(R Z6757 u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2269 107),(R (R Z7751 u28 28) u99 99),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3503⟩,⟨⟨(R u7 Z308 7),(R Z4931 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6864 u40 40) u99 99),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2582,Z3756⟩,⟨⟨(R u107 Z532 107),Z5245,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1762 u114 114),Z7084,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u62 (R u56 Z2783 56) 62),(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z877,(R Z5572 u114 114),Z877,Z877⟩,⟨(R u7 Z1992 7),(R Z7400 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3106,Z4343⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4780 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1210,(R Z6785 u80 80),Z1210,Z1210⟩,⟨(R u110 Z2325 110),(R Z7827 u99 99),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3564⟩,⟨⟨(R u71 Z330 71),(R Z5061 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1556,Z6893,Z1556,Z1556⟩,Z2657,Z3803⟩,⟨⟨Z651,(R Z5301 u114 114),Z651,Z651⟩,⟨Z1832,(R (R Z7130 u28 28) u99 99),Z1832,Z1832⟩,(R (R Z2872 u120 120) u127 127),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z943,(R Z5762 u114 114),Z943,Z943⟩,⟨(R Z2077 u120 120),(R (R Z7461 u80 80) u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3323,Z4452⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4808 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1280 121),Z6809,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u110 Z2396 110),Z3614⟩,⟨⟨(R u71 Z370 71),(R Z5120 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6932 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u56 Z2679 56),Z3859⟩,⟨⟨(R u7 Z714 7),(R (R Z5376 u90 90) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1868 u99 99),(R Z7166 u40 40),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u57 Z2946 57),(R Z4140 u84 84)⟩,⟨⟨Z983,(R Z5853 u114 114),Z983,Z983⟩,⟨Z2136,(R (R Z7526 u28 28) u40 40),Z2136,Z2136⟩,Z3382,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R Z6736 u85 85),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R u107 Z2228 107),(R (R (R Z7668 u40 40) u85 85) u99 99),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3454⟩,⟨⟨Z270,(R (R Z4881 u12 12) u76 76),Z270,Z270⟩,⟨Z1376,(R (R Z6843 u28 28) u40 40),Z1376,Z1376⟩,(R u57 Z2512 57),Z3708⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5193 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1723,(R Z7068 u80 80),Z1723,Z1723⟩,(R Z2743 u61 61),Z3885⟩,⟨⟨(R u1 Z823 1),Z5471,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R (R Z7302 u40 40) u80 80),Z1951,Z1951⟩,(R u57 Z3033 57),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1165 71),Z6761,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2274 107),(R Z7768 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3515⟩,⟨⟨(R u7 Z317 7),(R Z4960 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1461,(R Z6874 u40 40),Z1461,Z1461⟩,Z2613,Z3760⟩,⟨⟨Z599,Z5270,Z599,Z599⟩,⟨(R Z1787 u43 43),Z7089,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u62 Z2790 62),(R (R Z3994 u12 12) u76 76)⟩,⟨⟨Z887,(R Z5626 u114 114),Z887,Z887⟩,⟨(R u7 Z1997 7),(R Z7412 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3119 u122 122) u128 128),Z4371⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6793,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2339,Z3570⟩,⟨⟨Z334,(R (R Z5067 u84 84) u114 114),Z334,Z334⟩,⟨Z1574,Z6897,Z1574,Z1574⟩,(R Z2664 u99 99),Z3823⟩,⟨⟨Z657,(R Z5323 u90 90),Z657,Z657⟩,⟨(R Z1839 u40 40),(R Z7145 u99 99),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u56 Z2882 56),(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z964 u84 84),Z5772,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2081 u120 120),(R (R Z7481 u40 40) u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3335,Z4523⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4828 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6813 u40 40),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2423 u43 43),Z3619⟩,⟨⟨(R u1 Z392 1),(R Z5133 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z6939 u80 80) u99 99),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u56 Z2683 56),Z3863⟩,⟨⟨(R u7 Z722 7),(R Z5393 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,Z7204,Z1879,Z1879⟩,(R u121 Z2956 121),(R Z4162 u84 84)⟩,⟨⟨(R Z996 u28 28),(R Z6149 u40 40),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2159 u46 46),(R Z7557 u40 40),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3388,Z4643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4668,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R Z6716 u80 80),Z1077,Z1077⟩,⟨Z2166,Z7586,Z2166,Z2166⟩,Z3424⟩,⟨⟨Z194,(R (R Z4839 u12 12) u76 76),Z194,Z194⟩,⟨Z1359,(R (R Z6822 u85 85) u99 99),Z1359,Z1359⟩,Z2454,Z3647⟩,⟨⟨(R u65 Z422 65),(R Z5150 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R (R Z6977 u40 40) u85 85),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z3874⟩,⟨⟨(R u71 Z746 71),(R (R Z5404 u90 90) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1919,(R Z7267 u40 40),Z1919,Z1919⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4744 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R Z6741 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z7742 u28 28),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3470⟩,⟨⟨Z294,(R (R (R Z4892 u12 12) u76 76) u114 114),Z294,Z294⟩,⟨Z1387,Z6852,Z1387,Z1387⟩,(R u121 Z2547 121),Z3729⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5202 u90 90) u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1740,(R (R Z7075 u80 80) u99 99),Z1740,Z1740⟩,(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z5492,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u110 Z1959 110),(R (R Z7338 u40 40) u85 85),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u121 Z3059 121),(R (R Z4291 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R Z6769 u28 28),Z1193,Z1193⟩,⟨Z2295,(R Z7801 u99 99),Z2295,Z2295⟩,Z3528⟩,⟨⟨(R u71 Z322 71),(R Z5036 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1485,(R Z6886 u80 80),Z1485,Z1485⟩,Z2637,Z3778⟩,⟨⟨Z631,(R Z5286 u114 114),Z631,Z631⟩,⟨Z1818,Z7096,Z1818,Z1818⟩,(R u56 Z2828 56),(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5639 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u71 Z2019 71),(R (R Z7437 u80 80) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4404⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1242 57),Z6800,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 (R u110 Z2384 110) 126),Z3594⟩,⟨⟨(R u7 Z340 7),(R (R Z5078 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1591,Z6919,Z1591,Z1591⟩,Z2670,Z3830⟩,⟨⟨Z683,(R (R Z5346 u90 90) u114 114),Z683,Z683⟩,⟨Z1860,(R (R Z7153 u40 40) u99 99),Z1860,Z1860⟩,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z4099 u114 114)⟩,⟨⟨Z971,(R Z5817 u114 114),Z971,Z971⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7503 u85 85),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3355,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4687 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z6724 u99 99),Z1088,Z1088⟩,⟨Z2177,(R Z7607 u40 40),Z2177,Z2177⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4854 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1365 u28 28),(R Z6832 u99 99),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3658⟩,⟨⟨(R u65 Z430 65),(R Z5170 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),Z7039,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z3878⟩,⟨⟨Z774,Z5426,Z774,Z774⟩,⟨Z1923,(R Z7285 u40 40),Z1923,Z1923⟩,(R u62 (R u57 Z2972 57) 62),Z4199⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),Z6748,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,(R Z7746 u28 28),Z2256,Z2256⟩,Z3498⟩,⟨⟨(R u7 Z304 7),(R (R Z4905 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1393,Z6859,Z1393,Z1393⟩,(R Z2556 u114 114),Z3738⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5218,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1759 u114 114),(R Z7081 u80 80),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u62 Z2777 62),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨Z864,Z5504,Z864,Z864⟩,⟨(R u110 Z1968 110),(R Z7360 u28 28),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R (R Z3093 u28 28) u64 64),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4777 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1201 56),(R Z6780 u80 80),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7823 u40 40) u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u71 Z327 71),(R Z5058 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),Z6890,(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,Z2646,Z3784⟩,⟨⟨Z647,Z5294,Z647,Z647⟩,⟨Z1826,(R (R Z7113 u40 40) u85 85),Z1826,Z1826⟩,(R u63 Z2842 63),(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z938,(R Z5711 u114 114),Z938,Z938⟩,⟨Z2067,(R (R Z7449 u28 28) u80 80),Z2067,Z2067⟩,Z3319,Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4803 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R Z6806 u85 85),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 (R u110 Z2391 110) 126),Z3609⟩,⟨⟨(R u71 Z364 71),(R (R Z5084 u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1605 u127 127),(R Z6925 u99 99),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2674,Z3837⟩,⟨⟨(R u7 Z707 7),(R Z5371 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1865 u99 99),(R Z7163 u40 40),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u57 Z2940 57),(R Z4135 u84 84)⟩,⟨⟨Z977,(R Z5839 u114 114),Z977,Z977⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7516,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3373,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4704,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z6733 u80 80),Z1114,Z1114⟩,⟨(R u107 Z2219 107),(R Z7625 u40 40),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3447⟩,⟨⟨Z247,(R (R Z4863 u12 12) u76 76),Z247,Z247⟩,⟨Z1372,(R Z6840 u28 28),Z1372,Z1372⟩,(R (R Z2505 u80 80) u128 128),Z3675⟩,⟨⟨Z450,(R (R Z5181 u84 84) u114 114),Z450,Z450⟩,⟨(R Z1706 u99 99),Z7059,(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2738,Z3882⟩,⟨⟨Z811,Z5466,Z811,Z811⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z7297 u28 28) u80 80),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u57 Z3022 57),(R Z4231 u114 114)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4755 u12 12) u76 76) u84 84),Z35,Z35⟩,⟨(R u7 Z1149 7),Z6758,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2270 107),(R Z7755 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3505⟩,⟨⟨(R u7 Z309 7),(R Z4937 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6865 u99 99),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2584,Z3757⟩,⟨⟨(R u107 Z535 107),(R Z5262 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1763 u114 114),(R Z7085 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u62 (R u56 Z2786 56) 62),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩,⟨⟨Z879,Z5590,Z879,Z879⟩,⟨(R u7 Z1993 7),(R (R Z7404 u80 80) u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3107,(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4782 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1222,(R (R Z6786 u80 80) u99 99),Z1222,Z1222⟩,⟨Z2332,(R Z7835 u40 40),Z2332,Z2332⟩,Z3566⟩,⟨⟨(R u71 Z331 71),(R Z5063 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u63 Z1557 63),(R Z6894 u99 99),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R Z2660 u99 99),Z3805⟩,⟨⟨Z652,Z5308,Z652,Z652⟩,⟨Z1833,(R Z7131 u28 28),Z1833,Z1833⟩,(R (R Z2873 u120 120) u127 127),(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z956,Z5764,Z956,Z956⟩,⟨Z2078,(R (R Z7463 u40 40) u80 80),Z2078,Z2078⟩,Z3326,Z4496⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4809 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6810,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2401,Z3615⟩,⟨⟨(R Z386 u80 80),(R (R Z5121 u84 84) u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6933 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2680,Z3860⟩,⟨⟨(R u7 Z716 7),(R Z5378 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1869 u99 99),Z7168,(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u57 Z2947 57),(R Z4142 u84 84)⟩,⟨⟨Z986,(R Z5855 u114 114),Z986,Z986⟩,⟨Z2138,(R Z7534 u40 40),Z2138,Z2138⟩,Z3384,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4736 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),Z6737,(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z7700 u40 40),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,Z3455⟩,⟨⟨Z287,(R (R (R Z4883 u12 12) u76 76) u114 114),Z287,Z287⟩,⟨Z1379,(R Z6844 u28 28),Z1379,Z1379⟩,(R u57 Z2515 57),Z3710⟩,⟨⟨(R Z488 u76 76),(R Z5195 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1724,(R Z7069 u80 80),Z1724,Z1724⟩,(R Z2744 u61 61),Z3886⟩,⟨⟨(R u1 Z825 1),(R Z5482 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u110 Z1952 110),Z7307,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u121 Z3046 121),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),(R Z6764 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2276 107),(R (R Z7777 u40 40) u99 99),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3517⟩,⟨⟨(R u71 Z318 71),Z5010,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6876 u40 40),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2619,Z3762⟩,⟨⟨Z609,(R Z5271 u114 114),Z609,Z609⟩,⟨Z1788,(R Z7090 u40 40),Z1788,Z1788⟩,(R u62 Z2792 62),(R (R Z3995 u12 12) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5628,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R (R Z7416 u80 80) u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3120 u122 122) u128 128),Z4379⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6794 u85 85),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2347 u125 125),Z3572⟩,⟨⟨(R u7 Z335 7),(R Z5068 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1580,Z6898,Z1580,Z1580⟩,(R Z2665 u99 99),Z3826⟩,⟨⟨Z663,(R Z5333 u90 90),Z663,Z663⟩,⟨(R Z1844 u40 40),(R Z7147 u40 40),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u56 Z2885 56),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z5774 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2082 u120 120),Z7490,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3341,Z4527⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4832 u12 12) u76 76) u114 114),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1341,Z6814,Z1341,Z1341⟩,(R u107 Z2428 107),Z3620⟩,⟨⟨(R u1 Z398 1),(R Z5134 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z6941 u40 40) u80 80),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u56 Z2684 56),Z3864⟩,⟨⟨(R u7 Z723 7),(R Z5395 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,(R Z7210 u40 40),Z1893,Z1893⟩,(R u121 Z2957 121),(R Z4163 u84 84)⟩,⟨⟨Z1044,(R Z6429 u40 40),Z1044,Z1044⟩,⟨Z2160,(R Z7558 u40 40),Z2160,Z2160⟩,Z3390,Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20322 ok20322)
