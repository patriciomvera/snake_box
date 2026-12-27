import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s32219 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375481) (lf 1044957166320730200) (lf 286725)) (node (lf 88859811120685952352403462) (lf 12885426216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1103496267982045206) (lf 57729259987013) (lf 57729259987013)) (node (lf 16644907208) (lf 107762072190996) (lf 16644907208) (lf 16644907208))) (node (node (lf 106507) (lf 954857684640038923) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 864793387331960884) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 1103496271471706186) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 7305703369191469744150) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248239752) (lf 981896874993221643) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 6125057697579801018376) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 13960151120) (lf 3178761) (lf 3178761))) (node (node (lf 156132597514260) (lf 7822257242551085383708) (lf 156132597514260) (lf 156132597514260)) (node (lf 175926223028272) (lf 8265096220299510841420) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 6051198665889813790732) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 1044926379995103270) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 1117012562409111592) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 16443572328) (lf 57729796874249) (lf 57729796874249)) (node (lf 893005) (lf 738671708655091732) (lf 893005) (lf 893005))) (node (node (lf 112709673787525) (lf 119855827861556) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 1116998268757737524) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 7010393326728413020168) (lf 14966989007) (lf 14966989007)) (node (lf 2023655) (lf 114359544709146) (lf 2023655) (lf 2023655))) (node (node (lf 3557007381) (lf 1117012563684425818) (lf 3557007381) (lf 3557007381)) (node (lf 34638576050203) (lf 9150485882748046737466) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254830006422) (lf 7305658325498614562824) (lf 135254830006422) (lf 135254830006422)) (node (lf 3162391) (lf 13556711498) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 9150503880653881835548) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 136353669906516) (lf 5033746499) (lf 5033746499)) (node (lf 140752589652176) (lf 96766418878476) (lf 140752589652176) (lf 140752589652176)) (node (lf 3195205) (lf 8781541988576371720240) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 900805696441352220) (lf 9463472261) (lf 9463472261)) (node (lf 12550791339) (lf 102266124582956) (lf 12550791339) (lf 12550791339)) (node (lf 1044945627757707400) (lf 1103496269055787046) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449944145) (lf 855785094202769428) (lf 7449944145) (lf 7449944145))) (node (node (lf 253963) (lf 12214951990) (lf 253963) (lf 253963)) (node (lf 105564995960976) (lf 1008926169741606964) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912858317001) (lf 7305577260705321746440) (lf 114912858317001) (lf 114912858317001)) (node (lf 25502318700) (lf 91270471270436) (lf 25502318700) (lf 25502318700))) (node (node (lf 12282224791) (lf 819740897712603164) (lf 12282224791) (lf 12282224791)) (node (lf 12953559227) (lf 136351925076026) (lf 12953559227) (lf 12953559227)) (node (lf 1558297154224209946) (lf 8560081958509419560968) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 828755800930730020) (lf 3522845) (lf 3522845))) (node (node (lf 3422904355) (lf 864785690750451752) (lf 3422904355) (lf 3422904355)) (node (lf 112713432342723) (lf 1103489669972656136) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608643271) (lf 8560036924712169029644) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490125) (lf 122058139484248) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122439) (lf 116557561364520) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 119858310889516) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162635) (lf 104465953628222) (lf 59928820162635) (lf 59928820162635)) (node (lf 974899) (lf 7453178242589612261398) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 954868679756480523) (lf 1695903) (lf 1695903)) (node (lf 1387172460461588500) (lf 9150422830154240180278) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5704933395) (lf 7453178234893030866952) (lf 5704933395) (lf 5704933395)) (node (lf 210014103650366) (lf 114360350015526) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 87421711769747) (lf 900805692213329948) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405487) (lf 136352327729216) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853197) (lf 8191237149027105013768) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 7674728330355460833316) (lf 3309867) (lf 3309867))) (node (node (lf 94569074278532) (lf 837769590141796392) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217785703672605851654) (lf 1103464382010146836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 7453376395475658784780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 8560199085085080240196) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 1117002666804314152) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 16443015204) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906660523) (lf 9932832788) (lf 15906660523) (lf 15906660523))) (node (node (lf 1155211) (lf 11543085067) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 981886979388424244) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898083468) (lf 134704133767248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 891795195497594902) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 13691347020) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 7379562422871689527354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 7010501413119470108680) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326217) (lf 15973417070) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 9150422815860589019164) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744825) (lf 9150566957436944203852) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018385) (lf 675616915825278988) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506491) (lf 7231916403891613597738) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929636) (lf 15435874344) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128106595147973) (lf 1103489671851704356) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941677) (lf 7010510426915794632724) (lf 1941677) (lf 1941677))) (node (node (lf 95118293049477) (lf 126452897726516) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 1008916274136809524) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714443) (lf 7674476113383164837896) (lf 16040714443) (lf 16040714443)) (node (lf 13872496543863466164312) (lf 7453232287984164061210) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108525670547) (lf 1117015861950873696) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414162721943142426) (lf 9150503897146556252218) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288981) (lf 8560036922513145774088) (lf 6510288981) (lf 6510288981)) (node (lf 3424537) (lf 14898937944) (lf 3424537) (lf 3424537))) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 136354072559706) (lf 15235326147) (lf 15235326147)) (node (lf 1859779) (lf 108861046964236) (lf 1859779) (lf 1859779)) (node (lf 3211591) (lf 1044939579503476798) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 981870486713761803) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 8486367059599694495788) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1103509463463952426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315726385) (lf 1044936278552674324) (lf 7315726385) (lf 7315726385))) (node (node (lf 1187979) (lf 900822184887795723) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1035951066443415604) (lf 3959857203) (lf 3959857203)) (node (lf 114912724066449) (lf 8559955857719852957704) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105533) (lf 107763145932836) (lf 2105533) (lf 2105533))) (node (node (lf 5972877321) (lf 954848888546983964) (lf 5972877321) (lf 5972877321)) (node (lf 12953559197) (lf 7822338327135587500096) (lf 12953559197) (lf 12953559197)) (node (lf 121510733439131) (lf 936849886690279432) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309861) (lf 828759099465662500) (lf 3309861) (lf 3309861))) (node (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342661) (lf 134699301928968) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777063) (lf 828759097855049740) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 7305793463174249873470) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 1105960) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 126455380754476) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 16443179096) (lf 59928820162573) (lf 59928820162573)) (node (lf 13651122103079349665842) (lf 108861718052886) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1140957193) (lf 12886040640) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 105565330604086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 91268592222216) (lf 14295916691) (lf 14295916691)) (node (lf 141303889002688) (lf 130853024677926) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120407060603027) (lf 1008892084880834588) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 112163608428616) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304989) (lf 8560181037701221892104) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 828759099599880230) (lf 3244337) (lf 3244337))) (node (node (lf 94569074278532) (lf 1008906378532012072) (lf 94569074278532) (lf 94569074278532)) (node (lf 113812943986883) (lf 134702523645972) (lf 113812943986883) (lf 113812943986883)) (node (lf 7047274569) (lf 6124994653782087483412) (lf 7047274569) (lf 7047274569)) (node (lf 3359079) (lf 999906875724726340) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 1117004865827602472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 2007224) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040681643) (lf 6125057704176870785044) (lf 16040681643) (lf 16040681643))) (node (node (lf 1155085) (lf 100059182432267) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1116994970222805044) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 134706147213400) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 90170288537626) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 14227767307) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 8265006138411358617658) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005335) (lf 7674584199774221926408) (lf 14967005335) (lf 14967005335)) (node (lf 3260685) (lf 127556100358206) (lf 3260685) (lf 3260685))) (node (node (lf 103914386137229) (lf 8265006121918684200988) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118384) (lf 136353133035596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556769360) (lf 7305604284502109274124) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375425) (lf 936842186887659562) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 85770967089180) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 981879282806980652) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128106595147913) (lf 134701180977188) (lf 128106595147913) (lf 128106595147913)) (node (lf 909391) (lf 747678907909849108) (lf 909391) (lf 909391))) (node (node (lf 6346382602072256233604) (lf 954863182198259723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477585) (lf 954875276826345524) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 81372987424776) (lf 1712209) (lf 1712209)) (node (lf 141303956300009) (lf 909828290133966874) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 116558702747794) (lf 15436177510) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015911276715) (lf 9150539925943575281722) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769417) (lf 7674611221371986198536) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 130857453863016) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1103458883646619656) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 6125057699778824273932) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457353) (lf 107764488273988) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 94560953106443) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 7822338316140471222316) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410282221763) (lf 1103489672657010736) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657385143260479536) (lf 7674728321559367811092) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1695889) (lf 981886982677020730) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 1117019159478976564) (lf 12282388643) (lf 12282388643)) (node (lf 8265082710607389065360) (lf 7231799291609604079624) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941725) (lf 122056797306916) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 774704901304713244) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8265096213702441074752) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 7231979435594699227144) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 7453277329477995986980) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 105557411659816) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 1103473177566429196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 882806691430170636) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 936853182003937342) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605864921497911300) (lf 136348502523944) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 900819985864507444) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301387) (lf 1103496271069052996) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007219) (lf 127553416003606) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 954873077803057163) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 112162400469046) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 107761266884616) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 114361021104176) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 6863008536317934354460) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144299327646) (lf 9150539933640156676168) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826911) (lf 936823495189987336) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 855785095410728998) (lf 3424565) (lf 3424565))) (node (node (lf 56627600613411) (lf 981886979388424232) (lf 56627600613411) (lf 56627600613411)) (node (lf 15503794375) (lf 1103496267847827476) (lf 15503794375) (lf 15503794375)) (node (lf 8121032745) (lf 7453178241490100633620) (lf 8121032745) (lf 8121032745)) (node (lf 3375473) (lf 8191291226307494019142) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 1035944469373550632) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 16443375696) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857723052202) (lf 7010501419716539875348) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 81000833945388945089052676) (lf 112155286732811) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 981890277923356724) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 6051162634893771505672) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 104463939911706) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 1008926169741606923) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 7527172404258653405242) (lf 16644513974) (lf 16644513974)) (node (lf 135254830104774) (lf 6494001586253917896712) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211535) (lf 122058944790596) (lf 3211535) (lf 3211535))) (node (node (lf 990895282651873428) (lf 109961632350236) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231119024) (lf 123159530176596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709958095056) (lf 8781343810401557757964) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506497) (lf 101166881636400) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 837755301658050588) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 100067101294636) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 1103478676869480486) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407076245678) (lf 7231916391796985692180) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139275) (lf 1008906378532012043) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 1008922871206674484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223437) (lf 6493920521460625080328) (lf 6510223437) (lf 6510223437)) (node (lf 1153058410315284712) (lf 8560172040397571784730) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237015) (lf 1117019160485757030) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 123157785346106) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794139) (lf 7305703361494888349704) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 7674593222366639472676) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 126454307012636) (lf 1335331) (lf 1335331)) (node (lf 46734412128323) (lf 1103473177297993736) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798886) (lf 8560027917512914272268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 1071965575314260038) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 105562176487464) (lf 73735) (lf 73735)) (node (lf 59926403915789) (lf 8265096202707324796972) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698504387) (lf 1103496269726875696) (lf 14698504387) (lf 14698504387)) (node (lf 974965) (lf 936830092259754004) (lf 974965) (lf 974965))) (node (node (lf 1302663) (lf 12483387450) (lf 1302663) (lf 1302663)) (node (lf 837769598262853778) (lf 7822257256844736544822) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229187940496) (lf 84671522357256) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449862207) (lf 12349390886) (lf 7449862207) (lf 7449862207))) (node (node (lf 50029725442067) (lf 9150359765465805717532) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341815) (lf 119859653066816) (lf 4228341815) (lf 4228341815)) (node (lf 990912328639266970) (lf 7305793433487435923464) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 855785095276511268) (lf 3457321) (lf 3457321))) (node (node (lf 29140078370853) (lf 123151745187880) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284611965060) (lf 1103496267310956556) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9076870068535266394310) (lf 1044936278015803404) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539291) (lf 8191246189211708604484) (lf 3539291) (lf 3539291)))) (node (node (node (lf 109960357789828) (lf 837764092583575563) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707655931444491223180) (lf 1008906378532012084) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1103496271203270726) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 7674584207470803320854) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 13422362635) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 116560447045686) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308436063486623812) (lf 9127526408) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3482023) (lf 12752191550) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539877081226) (lf 100066027552796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 1044909887320686600) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 882796792335859750) (lf 3359031) (lf 3359031))) (node (node (lf 88858040197222780681601030) (lf 918839882200645672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 1103512760522489876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093896) (lf 93468420816916) (lf 136355080093896) (lf 136355080093896)) (node (lf 3482023) (lf 8560226109981379395658) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 1071984262045827160) (lf 548869)) (node (lf 100617059360931) (lf 1116998268757737512) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 1103509462121775126) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960227) (lf 108861583835156) (lf 16040960227) (lf 16040960227))) (node (node (lf 221195) (lf 981879282806915083) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 900822184887795764) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132676) (lf 134703731114058) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 991349) (lf 7674638250666331865110) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 1008918473160097803) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 9150593966940080570422) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 6272631650169745866760) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 1507416) (lf 3211529) (lf 3211529))) (node (node (lf 156132597514252) (lf 8043618171436002656284) (lf 156132597514252) (lf 156132597514252)) (node (lf 21475369008) (lf 116561923440716) (lf 21475369008) (lf 21475369008)) (node (lf 14967070879) (lf 6272559594774731063308) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 1071947978161979430) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 15033172008) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745161) (lf 1103473179177041956) (lf 57730333745161) (lf 57730333745161)) (node (lf 892973) (lf 8191093040436098662420) (lf 892973) (lf 892973))) (node (node (lf 95118293082253) (lf 119852807651339) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 918844280247222324) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 7231754255613330292744) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 10335485978) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704491029) (lf 15033491552) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371814629418) (lf 7822338323837052616762) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108007568218308758) (lf 7453232278088559411208) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227927) (lf 13959364688) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 8043735265026314502172) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 123159932829786) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 12349177868) (lf 1892579) (lf 1892579)) (node (lf 3227973) (lf 936845485422542896) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 918820090991050763) (lf 10000343173) (lf 10000343173)) (node (lf 12550758563) (lf 7527136367765052981292) (lf 12550758563) (lf 12550758563)) (node (lf 1044949476249747592) (lf 1103509463195516966) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449944113) (lf 891813891221798932) (lf 7449944113) (lf 7449944113))) (node (node (lf 385035) (lf 1116992772206690358) (lf 385035) (lf 385035)) (node (lf 105564995944592) (lf 14630469684) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573325) (lf 7674512142180183867400) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105589) (lf 96768029491236) (lf 2105589) (lf 2105589))) (node (node (lf 819742003734659206) (lf 837755296490520604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107373) (lf 9150620990736868098106) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 855785093397463048) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178789) (lf 7010528450110397169700) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 918828887084204072) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 1103490769484300296) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608643239) (lf 828755799320117260) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244369) (lf 127555697705048) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 119852807553035) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 9150566939844758159404) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 134703329247300) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 90170020102166) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 981890277923356683) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 7379562420672666271798) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 7674539163777948139528) (lf 1745107) (lf 1745107)) (node (lf 17249018081) (lf 11140792358) (lf 17249018081) (lf 17249018081))) (node (node (lf 102815008792731) (lf 918820090991247388) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 9150620994035402981440) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853149) (lf 8560172030501967134728) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 936838888352776228) (lf 3391789) (lf 3391789))) (node (node (lf 11544076450) (lf 864791188308672552) (lf 11544076450) (lf 11544076450)) (node (lf 12027736542807803314182) (lf 1103472078591655956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 8191264172823892541452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 936856480538820676) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 954875276826345512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 16443031590) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906463915) (lf 122055723565076) (lf 15906463915) (lf 15906463915))) (node (node (lf 1269899) (lf 11543863340) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1008908577555300404) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 1103509466014089296) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 8191246163922941165590) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 1035940073810214988) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 7527136375461634375738) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 7231862342004387381256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 114361960628286) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 7527136358968959959068) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197744817) (lf 123158993305676) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 6125012663782550487052) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 7674638261661448142890) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331913224) (lf 16643981352) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 110514274869385) (lf 1103490771363348516) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 7231871355800711905300) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479093893) (lf 136348502523956) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703017) (lf 13422362676) (lf 3288703017) (lf 3288703017)) (node (lf 14966972615) (lf 630578720528236552) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 7674611231267590848538) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108525670533) (lf 1117015862219309152) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834533905444192282) (lf 8265096210403906191418) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426865737) (lf 8781397851398063046664) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490073) (lf 15570108504) (lf 3490073) (lf 3490073))) (node (node (lf 6375858207) (lf 9150539909450900865052) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 126458870415456) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 111060070252556) (lf 1859747) (lf 1859747)) (node (lf 3227975) (lf 891820490707484740) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 10469212171) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 9150449846254446313516) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 101166881873968) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315529777) (lf 1071957876316946452) (lf 7315529777) (lf 7315529777))) (node (node (lf 1187975) (lf 918836583665713163) (lf 1187975) (lf 1187975)) (node (lf 3557187603) (lf 1117015860944044084) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 5682272789415183171592) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007277) (lf 111061680865316) (lf 2007277) (lf 2007277))) (node (node (lf 5972860937) (lf 1008892084880736284) (lf 5972860937) (lf 5972860937)) (node (lf 12684992669) (lf 8265060184905422045248) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 101164197281800) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 7010555471708161441828) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 1116987273641295912) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 1103509461182251016) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805324288199) (lf 7010555458514021908492) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473749) (lf 7674728344649111994430) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2751537157) (lf 327691) (lf 2751537157) (lf 2751537157)) (node (lf 130303739125925) (lf 136350985551916) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124497688531386436) (lf 134705745166440) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023669) (lf 114359276273686) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1035933476740448320) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 8486367065097252634678) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794259) (lf 96766150443016) (lf 1794259) (lf 1794259)) (node (lf 3162371) (lf 12349423658) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 10469408796) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 9150503904843137646664) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 7674755336560062316552) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 7305703377987562766374) (lf 3309873) (lf 3309873))) (node (node (lf 11544076420) (lf 12214255656) (lf 11544076420) (lf 11544076420)) (node (lf 13490512067) (lf 1103486372243030036) (lf 13490512067) (lf 13490512067)) (node (lf 7047274537) (lf 675621313871790100) (lf 7047274537) (lf 7047274537)) (node (lf 3408231) (lf 1044942872669519940) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 981901273039798312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 16443293766) (lf 57729796874309) (lf 57729796874309)) (node (lf 15235375275) (lf 6272631656766815633428) (lf 15235375275) (lf 15235375275))) (node (node (lf 42334217707533) (lf 100064886702132) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702699) (lf 900825483422728244) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1103512766159634536) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 91269800181786) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 14228217940) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 105565599039546) (lf 12886417590) (lf 12886417590)) (node (lf 14161600663) (lf 738665111585325064) (lf 14161600663) (lf 14161600663)) (node (lf 3293453) (lf 108864805060676) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 105563585773596) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545776) (lf 8265123246295321624660) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212113) (lf 7453178237092054122508) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408193) (lf 855785096081817648) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 85765396856843) (lf 1409359877) (lf 1409359877)) (node (lf 10994520700901422022666) (lf 11543150636) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107132035269) (lf 1103509463061299236) (lf 128107132035269) (lf 128107132035269)) (node (lf 909359) (lf 8191102047635353419796) (lf 909359) (lf 909359))) (node (node (lf 7526974222789667537028) (lf 954863185889493046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91880723694654925561987088) (lf 13690830900) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436465225) (lf 6051198663690790535176) (lf 5436465225) (lf 5436465225)) (node (lf 141303956299961) (lf 936849887898239002) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 116558232961156) (lf 16644104312) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 8265123232001670463546) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 765686709349597192) (lf 6510288969) (lf 6510288969)) (node (lf 3277083) (lf 6494001601647080685604) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 123155772080156) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 6493992581253686394892) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 936857586492899398) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 94567328481320) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 8265060173910305767468) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 1103490772168654896) (lf 13758980291) (lf 13758980291)) (node (lf 1657385143260282928) (lf 882786896731209748) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1302667) (lf 1008908580441292858) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 7084387493895012302902) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 7453160220494521352200) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941693) (lf 127554355527716) (lf 1941693) (lf 1941693))) (node (node (lf 32437673631771) (lf 7084324429206577840156) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 116561118134336) (lf 4362592315) (lf 4362592315)) (node (lf 999920078253867210) (lf 7305766411889671651336) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309863) (lf 7674638258362913259556) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 109955995041832) (lf 15235113123) (lf 15235113123)) (node (lf 918844288368394372) (lf 1103478675124649996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726941383) (lf 909828289194442764) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 1044939574134636606) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79174032212100) (lf 136348770959400) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 918834384642424884) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 134703328460868) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023651) (lf 130851950936086) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 1008916274136809483) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 9150503894947532996662) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 108860778528776) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 11811881008) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 7084369465202851627036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144299262110) (lf 119860189937736) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338139) (lf 8191291192222633558024) (lf 6510338139) (lf 6510338139)) (node (lf 3473717) (lf 101166210547750) (lf 3473717) (lf 3473717))) (node (node (lf 30239724216359) (lf 1008908577555300392) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165251) (lf 134700107235348) (lf 13893165251) (lf 13893165251)) (node (lf 7047028777) (lf 693635712381304852) (lf 7047028777) (lf 7047028777)) (node (lf 3408241) (lf 8560226107782356140102) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 1117009263874179112) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 958552) (lf 57729259970569) (lf 57729259970569)) (node (lf 129757540335786) (lf 7231862348601457147924) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 81000834017446539126980612) (lf 116557292929076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 1008911876090232884) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 6124949611188743929864) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 107762474844186) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 14630469643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 7822320309438543102010) (lf 136352328261814) (lf 136352328261814)) (node (lf 122059885166742) (lf 828753600028393480) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244303) (lf 114362497499206) (lf 3244303) (lf 3244303))) (node (node (lf 990895282651873420) (lf 9150485866255372320796) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620096901296) (lf 8486511196778003169364) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668572) (lf 90169349013516) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522881) (lf 1044936280431722544) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 837755296490422283) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 9150404810258172526636) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044949476249747652) (lf 1103489671985922086) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976937) (lf 7674638249566820237332) (lf 7449976937) (lf 7449976937))) (node (node (lf 385041) (lf 1008906381418037302) (lf 385041) (lf 385041)) (node (lf 105564995961004) (lf 14227767348) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223433) (lf 828743704423596040) (lf 6510223433) (lf 6510223433)) (node (lf 9445854497302812360888) (lf 7674755346455666966554) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691241495) (lf 1117019160754192486) (lf 3691241495) (lf 3691241495)) (node (lf 855787295844155546) (lf 8486511182484352008250) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909840411) (lf 7453277314084833198088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 747687704002871332) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 136349911810076) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 1103475376321282056) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214755541699262988326) (lf 6494001588452941152268) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375437) (lf 936859785516154954) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 105557411561483) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 116559775957036) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8043708269824413548682) (lf 134701986283568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958547) (lf 8560226080294565445652) (lf 958547) (lf 958547))) (node (node (lf 1433735) (lf 1035930178205564986) (lf 1433735) (lf 1433735)) (node (lf 1387172460461703204) (lf 8264979114614571089974) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728595) (lf 6125012661583527231496) (lf 1728595) (lf 1728595)) (node (lf 210014640652382) (lf 107763280150566) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50031738724379) (lf 819740897712701468) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 9150566950839874437184) (lf 4228341807) (lf 4228341807)) (node (lf 999919527894007962) (lf 7453367386077380771848) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195179) (lf 882806693040783396) (lf 3195179) (lf 3195179))) (node (node (lf 29139809902597) (lf 426024) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630279) (lf 134699570364428) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 7453340366678639755276) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960827576454) (lf 864785690750451723) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709976289488486540) (lf 12214255668) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 134703462678598) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859763) (lf 738672808166719510) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 13422911560) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 9150539923744552026166) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308436063486623764) (lf 122054918258696) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3514795) (lf 13154844740) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 9150404801462079504412) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 126457259802696) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 1071931485487562760) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 891803991590617126) (lf 3408183) (lf 3408183))) (node (node (lf 88859811084653856798556166) (lf 954868679756480552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 16442900502) (lf 1646665) (lf 1646665)) (node (lf 16644907238) (lf 96766955749396) (lf 16644907238) (lf 16644907238)) (node (lf 3506545) (lf 1044949469739286608) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 13422362664) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933703852103) (lf 765696606900404250) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960171) (lf 111060607123476) (lf 16040960171) (lf 16040960171))) (node (node (lf 352267) (lf 981879286095626284) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 918836583665713204) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 1103509465611436106) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 792716003695263766) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 13691314252) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 126456051843126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 6493992579054663139336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227913) (lf 14899675230) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 8264979100320919928860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691421881) (lf 9150539935839179931724) (lf 106115691421881) (lf 106115691421881)) (node (lf 1008928926708908190) (lf 6493920523659648335884) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 828759099868315690) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 1035951066443415592) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 1103478676735262756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315497005) (lf 8560027921910960783380) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479126669) (lf 425995) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 954873077803057204) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 7305541231908302716936) (lf 13893198023) (lf 13893198023)) (node (lf 2023607) (lf 6493992588950267789338) (lf 2023607) (lf 2023607))) (node (node (lf 5704687637) (lf 15033171979) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814629402) (lf 8265060181606887161914) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332425) (lf 7674593206973476683784) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 127557308317776) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 8265096193911231774748) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 9150593986731289870426) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 104463000387596) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 1044931877553242160) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 954848891969896476) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 8265006130714777223212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044949476249731208) (lf 1103512761730449446) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449747505) (lf 101165002588180) (lf 7449747505) (lf 7449747505))) (node (node (lf 647179) (lf 864793387331960843) (lf 647179) (lf 647179)) (node (lf 1466419) (lf 1117012562409111604) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 666607517547266056) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105581) (lf 12349374500) (lf 2105581) (lf 2105581))) (node (node (lf 1543675913) (lf 864776894657396764) (lf 1543675913) (lf 1543675913)) (node (lf 12685107357) (lf 8043681241621995257920) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350219) (lf 882806691161735176) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195173) (lf 7231889378995314442276) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 954857684640038952) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 1103492968507588616) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726957799) (lf 7010528436916257636364) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375445) (lf 130854232637528) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 123154362794024) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 123156845821996) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 134703463465030) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 91269531746326) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 1008911876090232843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 7822284278442500816950) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 8559982879317617229832) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 122056931524646) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194837147) (lf 954848888547082268) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372719) (lf 7822338331533634011208) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 7674737322161552801800) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 8560226089090658467876) (lf 3457325) (lf 3457325))) (node (node (lf 94569074278532) (lf 918834384642424872) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106405347334) (lf 1103473178103300116) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908841) (lf 8781559983183671934988) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 8191291225207982391364) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1008918473160097832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 11812118576) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040878283) (lf 127553281785876) (lf 16040878283) (lf 16040878283))) (node (node (lf 1400971) (lf 1035922481624170540) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 12482723892) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 1103512764549021776) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 936831191771381782) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1117004867103031372) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 7822284280641524072506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 7305649318299359805448) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195149) (lf 12751405118) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230805) (lf 7822284264148849655836) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557171377) (lf 9150593979034708475980) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818520) (lf 6272586616372495335436) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244351) (lf 101166478983210) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 837764092583641132) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 1103492970386636836) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 7305658332095684329492) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 837769590141796363) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 1035937872303685684) (lf 4362477613) (lf 4362477613)) (node (lf 16040714439) (lf 8559919828922833928200) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583256) (lf 7453277323980437848090) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85771907383428) (lf 15436144742) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648923) (lf 116560715481146) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385289) (lf 7010528434717234380808) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 15972810840) (lf 3522841) (lf 3522841))) (node (node (lf 10671579287) (lf 8265123215508996046876) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 136354475212896) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 114358605185036) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 909834889216999492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 1116978478555529244) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 7822320301741961707564) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 134702523875376) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047094321) (lf 855765298966937620) (lf 7047094321) (lf 7047094321))) (node (node (lf 1302673) (lf 954865381221548043) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 15435874356) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 82472499068936) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007261) (lf 114360215797796) (lf 2007261) (lf 2007261))) (node (node (lf 153937533648916) (lf 10469310492) (lf 153937533648916) (lf 153937533648916)) (node (lf 864795044787617948) (lf 112163071557696) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 122610245066907) (lf 1044936277747367944) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 7231916400593078714404) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 100059182432296) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1103512759717183496) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608413863) (lf 7674638245168773726220) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 882809986475393086) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2751602697) (lf 1138728) (lf 2751602697) (lf 2751602697)) (node (lf 130303739125901) (lf 837769590141796404) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531386380) (lf 1103496270666399806) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007267) (lf 10067050518) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 1116998270033264704) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 9150449851752004452406) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 12349145096) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 107763548586026) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 1035913683047710748) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084410014100092207262) (lf 8265096218100487585864) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832803997) (lf 909801897425715208) (lf 14832803997) (lf 14832803997)) (node (lf 3375413) (lf 792724799788285990) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 864793387331960872) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 1103489670777962516) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500754985) (lf 84672327663636) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424615) (lf 8560289157077627813956) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 1008922871206674472) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 13556949066) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857723248842) (lf 6493992585651732906004) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 42334217805837) (lf 102263909990452) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 918839882200645684) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 5534653800828964536328) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 93468823470106) (lf 974951) (lf 974951))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 8486367067296275890234) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577716423) (lf 8560027915313891016712) (lf 16577716423) (lf 16577716423)) (node (lf 3326221) (lf 114362363281476) (lf 3326221) (lf 3326221))) (node (node (lf 846763051944411276) (lf 9150449837458353291292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151800) (lf 119860995244116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 8191048000041778364428) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 882806693846089776) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 85771235524636) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 1116987273641361452) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912455598217) (lf 1103512761596231716) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911055) (lf 6494019607249497178132) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046280383705464964) (lf 981884780365135883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 1117004865827602484) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 6124985639985762959368) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456441) (lf 7674701303260138422298) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 954848892909928580) (lf 16643981323) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 119859250413626) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967257) (lf 828759097586614280) (lf 8120967257) (lf 8120967257)) (node (lf 3326235) (lf 828753601907441700) (lf 3326235) (lf 3326235))) (node (node (lf 14966579351) (lf 8486511165991677591580) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 16442785800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 828752500785184780) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 108863999901766) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7231862348606289805445) (lf 3489988619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 112161729380396) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698520779) (lf 1103492971191943216) (lf 14698520779) (lf 14698520779)) (node (lf 1657385142991847472) (lf 8560172037099036901396) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1433739) (lf 12483354682) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 7379535399074901999670) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 7674521149379438624776) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1810621) (lf 130852890460196) (lf 1810621) (lf 1810621))) (node (node (lf 50029859676187) (lf 7822194192156302082076) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362592311) (lf 9150539929242110165056) (lf 4362592311) (lf 4362592311)) (node (lf 999920078253867162) (lf 7674701293364533772296) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326247) (lf 792723700276658212) (lf 3326247) (lf 3326247))) (node (node (lf 8338730055520019054755) (lf 116553870114856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954873085387358340) (lf 1103490769752735756) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143297191) (lf 936849886958714892) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 7674737355146901635140) (lf 3440987) (lf 3440987)))) (node (node (node (lf 900799099506311300) (lf 94561490010123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 954863182198259764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 1103509465208782916) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 6493992586751244533782) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 13422362631) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 8043735279319965663286) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 111059801817096) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 127555160834096) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539944263818) (lf 7822239228152575868956) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144030826654) (lf 9150566955237920948296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087631) (lf 8560226073697495678984) (lf 6376087631) (lf 6376087631)) (node (lf 3506485) (lf 1044936279760633894) (lf 3506485) (lf 3506485))) (node (node (lf 56628003282983) (lf 12482723880) (lf 56628003282983) (lf 56628003282983)) (node (lf 15503777987) (lf 1103503964429336596) (lf 15503777987) (lf 15503777987)) (node (lf 66527500509225) (lf 90169885884436) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441009) (lf 999907975236354118) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 1008926169741606952) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333810761) (lf 2007128) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857051963562) (lf 7305649324896429572116) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 86321394720901) (lf 116553870114827) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819226795) (lf 12885426228) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 6272523563778688778248) (lf 14027448523) (lf 14027448523)) (node (lf 2040055) (lf 108861986488346) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 1117012562409111559) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 8265042167208377647162) (lf 16644571321) (lf 16644571321)) (node (lf 135254830104726) (lf 7010510420318724866056) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293455) (lf 13288276038) (lf 3293455) (lf 3293455))) (node (node (lf 8117414155484147122316) (lf 7822338307344378200092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942032) (lf 91268860657676) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3547567) (lf 1071957878195994672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 837755301926486044) (lf 2483200005) (lf 2483200005)) (node (lf 11611234467) (lf 7822257251347178405932) (lf 11611234467) (lf 11611234467)) (node (lf 936859236700815496) (lf 1103490771497566246) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976913) (lf 792714904183635988) (lf 7449976913) (lf 7449976913))) (node (node (lf 647185) (lf 12214919222) (lf 647185) (lf 647185)) (node (lf 97318457409680) (lf 1035944469373550644) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510223377) (lf 7010429355525432049672) (lf 6510223377) (lf 6510223377)) (node (lf 1153058410315284664) (lf 8560226083593100328986) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256632915856606773254) (lf 774704900767809564) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 846779546229620890) (lf 9150593969139103825978) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224275530) (lf 7674638242969750470664) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473693) (lf 8560036937906308562980) (lf 3473693) (lf 3473693))) (node (node (lf 2885984291) (lf 94561490010152) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 1103478674856214536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118569510) (lf 7453232280287582666764) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391821) (lf 114361558040656) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 112155286634507) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 9150539918246993887276) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1679437) (lf 1103509463866605616) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 8781587009179482718228) (lf 958515) (lf 958515))) (node (node (lf 1695879) (lf 1116994971229945914) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703188) (lf 102266795671606) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107603027) (lf 7231817306008113594376) (lf 6107603027) (lf 6107603027)) (node (lf 210014640652350) (lf 108862791794726) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85231410240267290920763402) (lf 837755296490618908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 123158187999296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305051) (lf 7674728314962298044424) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 101166076330020) (lf 3244331) (lf 3244331))) (node (node (lf 88253503491431971867082756) (lf 126450682724392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630151028807) (lf 1103509461450686476) (lf 56630151028807) (lf 56630151028807)) (node (lf 8781695141208057757862) (lf 7674728317161321299980) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375457) (lf 7674755369545411149892) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109960827576452) (lf 900814492802809900) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709974640019669132) (lf 1035927976698888244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 1103509465343000646) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 747680007421476886) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 1117002668079775816) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841239) (lf 119858981978166) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308434414017740820) (lf 127552476479496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3547567) (lf 13289062470) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 7084387479601361141788) (lf 15944730714125) (lf 15944730714125)) (node (lf 21475369022) (lf 136352864600136) (lf 21475369022) (lf 21475369022)) (node (lf 15101321423) (lf 8560289124092278980616) (lf 15101321423) (lf 15101321423)) (node (lf 3424567) (lf 909818390100131878) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120682653817520134) (lf 981890277923356712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 1103472078725873686) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638249672) (lf 12349243412) (lf 15638249672) (lf 15638249672)) (node (lf 3359091) (lf 1071971067906162768) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 1035937872303685672) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 909811794976522266) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906660555) (lf 114359142055956) (lf 15906660555) (lf 15906660555))) (node (node (lf 614411) (lf 1008900880973791243) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 954865381221548084) (lf 4228259887) (lf 4228259887)) (node (lf 8707854107422429315212) (lf 1103512764146368586) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 7674737329858134196246) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 13690830859) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 136351656640566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 828752500516749320) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293449) (lf 15570763880) (lf 3293449) (lf 3293449))) (node (node (lf 156132597465100) (lf 102265050841116) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691389105) (lf 119860458373196) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 7453160222693544607756) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 7010555475006696325162) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 1117015860944044072) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 134702523777060) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941709) (lf 6494001592850987663380) (lf 1941709) (lf 1941709))) (node (node (lf 112711552868493) (lf 1138740) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 981894675969933364) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 7453115184498247565320) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7453223280784909303834) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 15033524320) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814563866) (lf 112162668904506) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526963769429) (lf 747672310840082440) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408153) (lf 130855843250256) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 116558702215196) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 107761535320076) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 104465953390654) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 954848892238331932) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1103478677137915946) (lf 1663051) (lf 1663051)) (node (lf 7315726417) (lf 999900282278887444) (lf 7315726417) (lf 7315726417))) (node (node (lf 81605370723245044590002182) (lf 864793392365174842) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 15033172020) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 8191020976244990836744) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105565) (lf 104464611000356) (lf 2105565) (lf 2105565))) (node (node (lf 5972877333) (lf 918820090991149084) (lf 5972877333) (lf 5972877333)) (node (lf 12953559213) (lf 109964048269376) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350171) (lf 891813890416492552) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227941) (lf 7674611236765148987428) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 1008900880973791272) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 1103496267042521096) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777095) (lf 7453250294686092181516) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 1071984267011932264) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 123151745089547) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 9150593961442522431532) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 134704134553680) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 12349259798) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 12885426187) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 8265006136212335362102) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 90169080578056) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 127554489745446) (lf 17248821441) (lf 17248821441))) (node (node (lf 102814874558611) (lf 981870486713958428) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691372703) (lf 8265060189303468556360) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 891787498916200456) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 1071946878650351652) (lf 3506477) (lf 3506477))) (node (node (lf 11074289796) (lf 954863182198259752) (lf 11074289796) (lf 11074289796)) (node (lf 12027736546106338197510) (lf 1103478675661520916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032807) (lf 82473304375316) (lf 8121032807) (lf 8121032807)) (node (lf 3539297) (lf 8560226106682844512324) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 13690830888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 16443113520) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040878251) (lf 130851816718356) (lf 16040878251) (lf 16040878251))) (node (node (lf 1663115) (lf 100064618266676) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1035930175722176564) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 134705744511064) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 8781587010278994346006) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 981901276059746388) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8043645209526441345082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967005383) (lf 7453223270889304653832) (lf 14967005383) (lf 14967005383)) (node (lf 3244301) (lf 122058542137406) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 8043645193033766928412) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 126457528238156) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556818512) (lf 7010456379322219577356) (lf 193520556818512) (lf 193520556818512)) (node (lf 3350935) (lf 1044936280029069354) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 85771235426332) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 954857684640104492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 1103496268921569316) (lf 114912455614601) (lf 114912455614601)) (node (lf 909415) (lf 7674593213570546450452) (lf 909415) (lf 909415))) (node (node (lf 112711552966797) (lf 837769595577647158) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477609) (lf 1117002666804314164) (lf 4362477609) (lf 4362477609)) (node (lf 16040845519) (lf 5682263782215928414216) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988130267224) (lf 7674638252865355120666) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 954848892909928580) (lf 15435874315) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 8486457139288823463994) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901717) (lf 7305676339897124077576) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 127558247841886) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 119857237147676) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 136354877866086) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 9395961868) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 936856486981271620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 94567060045864) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 109962706092076) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 1103486374122078256) (lf 13893214411) (lf 13893214411)) (node (lf 1657385143260479568) (lf 7305793440084505690132) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1433745) (lf 981886979388424203) (lf 1433745) (lf 1433745)) (node (lf 12550856883) (lf 16643981364) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 6124994647185017716744) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007229) (lf 11006574628) (lf 2007229) (lf 2007229))) (node (node (lf 153937533632520) (lf 1116978477548240924) (lf 153937533632520) (lf 153937533632520)) (node (lf 1564735) (lf 9150503900445091135552) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1071957875511640072) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7305703376888051138596) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 102258474123304) (lf 15235080355) (lf 15235080355)) (node (lf 954875284611965122) (lf 1103472078054785036) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407143526599) (lf 8560081960708442816524) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 891817185730150462) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899282953) (lf 126453166161960) (lf 4899282953) (lf 4899282953)) (node (lf 97318390243469) (lf 864791188308672564) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1103490773510832196) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 122055857782806) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 918844280247222283) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 104462731952136) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 12349472816) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 1116978477548339228) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299327662) (lf 116561655005256) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832738461) (lf 8560199052099731406856) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 8560081975002093977638) (lf 3391797) (lf 3391797))) (node (node (lf 30239321546787) (lf 954865381221548072) (lf 30239321546787) (lf 30239321546787)) (node (lf 13893181639) (lf 1103490770289606676) (lf 13893181639) (lf 13893181639)) (node (lf 8121032777) (lf 6051225691885624573972) (lf 8121032777) (lf 8121032777)) (node (lf 3285391) (lf 936857580050448454) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 14227767336) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 16443326538) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857723248810) (lf 828752501322055700) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 80999653353768227677749252) (lf 105557411659787) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 954868679756480564) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 76974940848136) (lf 7449731147) (lf 7449731147)) (node (lf 974903) (lf 12349292570) (lf 974903) (lf 974903))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 9150449853951027707962) (lf 136352328261814) (lf 136352328261814)) (node (lf 14966907031) (lf 6272640657369000624136) (lf 14966907031) (lf 14966907031)) (node (lf 3162383) (lf 13154058308) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 7822320292945868685340) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151792) (lf 9150566961834990714964) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 8559982881516640485388) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473729) (lf 891813893100847152) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 819740897712504843) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 8043600165833586163756) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595131529) (lf 1103475378334548006) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 828759098391920660) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980976582794) (lf 981884783653765174) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 981901273039798324) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 6272559592575707807752) (lf 5436448841) (lf 5436448841)) (node (lf 141303956185273) (lf 7674728324857902694426) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 116558702747780) (lf 16644137080) (lf 116558702747780) (lf 116558702747780)) (node (lf 855787295844221098) (lf 9150566947541339553850) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120901705) (lf 7010555456314998652936) (lf 8120901705) (lf 8120901705)) (node (lf 3375389) (lf 7305658340891777351716) (lf 3375389) (lf 3375389))) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1103472077786349576) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 7010501415318493364236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244363) (lf 1044943977549987910) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 100059182333963) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 8043735273822407524396) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698537163) (lf 936845487368699952) (lf 14698537163) (lf 14698537163)) (node (lf 1657384043480219696) (lf 7674737328758622568468) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1695883) (lf 12482723851) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 7527109351664846848054) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 8191029983444245594120) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153055660864929980) (lf 96768163708966) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 32437539397651) (lf 94568469331996) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592287) (lf 8265123235300205346880) (lf 4362592287) (lf 4362592287)) (node (lf 999920078253801626) (lf 855758701897170952) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3424553) (lf 8560081973902582349860) (lf 3424553) (lf 3424553))) (node (node (lf 1351717) (lf 119852807651368) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 1103492968776024076) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805189808295) (lf 101164465717260) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 891820484265033796) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900799099506311300) (lf 819749693805658123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 981884780365135924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849541) (lf 1103512763743715396) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023603) (lf 828752501456273430) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 13422878792) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 8265096208204882935862) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 114358336749576) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 130853695766576) (lf 3449251) (lf 3449251))) (node (node (lf 8043618171440365453450) (lf 8264961085922410414108) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 860289795624386718) (lf 123158724870216) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321435) (lf 8781587002582412951560) (lf 15101321435) (lf 15101321435)) (node (lf 3522869) (lf 7674728331454972461094) (lf 3522869) (lf 3522869))) (node (node (lf 56628540153895) (lf 1035930175722176552) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503843527) (lf 1103509461987557396) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915977) (lf 91269397528596) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457393) (lf 1044943972181147718) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 14630469672) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 16443490398) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 116557561364532) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 1035933474257109044) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 6493884492663606050824) (lf 14027448519) (lf 14027448519)) (node (lf 16712130743) (lf 111061009776666) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 1117012563415990362) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 109963645616186) (lf 1531963) (lf 1531963)) (node (lf 135254024700054) (lf 7231871349203642138632) (lf 135254024700054) (lf 135254024700054)) (node (lf 3326223) (lf 114362765934666) (lf 3326223) (lf 3326223))) (node (node (lf 990895282651824268) (lf 112160655638556) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5033730115) (lf 126458065109076) (lf 5033730115) (lf 5033730115)) (node (lf 140752589668560) (lf 93467883945996) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178821) (lf 7674728336952530599984) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 864776894657298443) (lf 4630814725) (lf 4630814725)) (node (lf 12550774955) (lf 8043618180232095678508) (lf 12550774955) (lf 12550774955)) (node (lf 8560226109437932765320) (lf 1103492970520854566) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976881) (lf 8781442893991406600212) (lf 7449976881) (lf 7449976881))) (node (node (lf 90119) (lf 12214255627) (lf 90119) (lf 90119)) (node (lf 864788446912544912) (lf 1117009263874179124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553310987325458780586000) (lf 7231790284410349322248) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1121531563521933496) (lf 8781587012478017601562) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159251) (lf 85765396955164) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 126456320278586) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224275482) (lf 792708307113869320) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 6494019616045590200356) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 819749693805658152) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 134702523547656) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777123) (lf 747674509863337996) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457357) (lf 1044949475108126800) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 116553870016523) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 8265123224305089069100) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388921925) (lf 1103512762401538096) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 1044916484390453268) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 918839882200645643) (lf 1433759) (lf 1433759)) (node (lf 11363716796102272647188) (lf 8486340043499488362550) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5704933443) (lf 7305604282303086018568) (lf 5704933443) (lf 5704933443)) (node (lf 210014640521278) (lf 111061815083046) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85232590831888008332066826) (lf 864776894657495068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405495) (lf 126456722931776) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853205) (lf 882780299661443080) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 1044936279626416164) (lf 3260715) (lf 3260715))) (node (node (lf 10773096719422698307588) (lf 136347495333928) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027628456416746422278) (lf 1103512759985618956) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076843046387410583718) (lf 882782498684698636) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 909834882774548548) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 918828887084204043) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 1116992771199516724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1103512763877933126) (lf 114912724033677) (lf 114912724033677)) (node (lf 1108019663920054450) (lf 7674611229068567592982) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14027202705) (lf 954875276826345483) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 9150566945342316298294) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308436063486509076) (lf 130851011411976) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3383707) (lf 13557497930) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 7527109337371195686940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 9150620998433449492552) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321375) (lf 81373255860236) (lf 15101321375) (lf 15101321375)) (node (lf 3522871) (lf 936839987864404006) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952419553286) (lf 1008911876090232872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964805) (lf 1103478675795738646) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093896) (lf 104463537258516) (lf 136355080093896) (lf 136355080093896)) (node (lf 3252619) (lf 8560289163674697580624) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p32219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cce020806321a908d63998234a2b716143afc4eb0ab11cce3af873287331b1c36a839287230e6436483908f731e3c3dc5159810203ac1298039012d455e13e915581ee0b028a9c02907ad454604581b12285453e1f8851ea0ef011483b514d80c2011403b514b8956178a8a4c04100c243528a3c42b0a31451607f849f01c9450e07f91418942039238fc71f013501f6023807ca27f1e9c38050c78516431a89ec7a90f6b20443da513b811a0a4c072513981ee44de032829501c944d606880e3057944ce018809aa2630344160471b891601641d0840907c1031e38d80c6a19b4334063471b8e361c14038512f819a037c15e47178e2e031a0f5c1eb03f527861a989e08e63033406f82c08e471c8c3984719801a031c38c86ee8f471ffc3d1512d838a09ea895c10921911ebe3c787ae8e3f1c7c0635129809609a40e281e08e5f0c84063872f02b9449e88a8382a24b03dc15c50e183864382891c7050e1d08be190822ea18301948605121852e0dca88fc085045d44760d7830ea23708a43ac8808a2171a0c885511986a60dea3f7c8250f07205c3c1475f8fde1d7a88bc04f03cd436602790d8a207018488147618ec21f6c38947ad811203dc13787aca22b20143ca5113852a082a888c6ab221f1b044018817102944363b987598ff21d62356c68309ba14bc35650c1852a4302885c68f0d554426013801303cd441e41287d3902e1f4a84fc2af06f51e0684f8780900b201c402471d8e3a031a3e3c8170f8d441634382c905b9440e07d8072a2030dec851d0a30f0143fe16482daa1fb06bc1bb50fb859a0d6419250f98d060b2419287811046200435550f78946039287ac4af0b091bd607a86f4a1e31a1c87850c980c606cc86450f1859243c2879c0850c621d6e11880c70e321d6a3a7c7ff0e9d1c163ff87048de3016c37850f185b6425419250ef90461e02876c0e106ed1c36408870ca1cb1bfc36f50e38d061bfc85847ad809602c23a9c74d10221d6a3a5c05d21c91c7e38b880f0e151bd6044804101611bce3d780c70dea1c7a376c74b0ea61bb437987010f5a438a875c71b018d438e8718070a1d3031c1f0871b0f571ffc3d550e78ea61f6c3d650e5837e07ea039c04300e51c8e3ff87228de3031c38d86f10e4604f23b5c6f30ed5438e00183e083cb070c0f24721901e1c82870c2a100ca0bcc10550df8fde1cca86ec42707a54346868874aa1b7012c86cc1c303cd435e407874a8f4f203c3d3472f8e5e1c664088718a19b433438e4175811605d286ac0f500e5434e0848142a1a3203c38050cf885e1462866c1f921971bcc3a950c985ea050a0f5c753018e1bcc38e41e383c600540f54179811605e2863c1bf03f105e60888178a18b03340678376a187019415090c18386082a03cc06100f142fe41487f78ca21be637c87f680eb011c03a48218dba1bfe41086ff1027204c36050bd811605e280bc3db0a3d0dc6347901686df0dc406f836e8eff1a2c1e3856b0a091bf637e877ea12b42543c050bb8d161af285cc1cd039e19fa37dc6890bee1ae2356c4fb0f9a1ab437d880aa16f029424450b582b60602859c8010dfe2084858c68f0dbd42be401876f902e1dba37bc8050dee1e541bd50ad854e0dea84cc6c10b1e426440a50ab8d3e1a2437283110d7942a632f86dea14f1f8c37d879906f9429682d802ca1471bfc3c841e580960792850c6970dbd427e37f879106f91de64118778a13b162c84dc7c72133205c3ef47718ee20df437b8794a12f208484ac8230ed9424e16e905d8d8241743b8502f8d0640ba848c6830d59423e39d87c9900e1f22395c6fb0e55423602781e4a1171f5c3f287888f8b1f143e8c8230fa1422637b877d05d1421e39d9085900e1dc2814c66d2051420e1a486d6a1030a7412242b185620e0a375c3bd001a1e7c40786eaa0ff189c2b0845509051fc636d864f1042208c3f8507d8b16136640288070fc1133e26780d109b141ee34b835505cd41e60e381c5067941de03080fb00e540f61d5903ca0eb042409650739722179c5c75071a0e235c42038d66a0e341946ba840b1ac941be096802703cd41b61a1833ca0d703340688584a0d31a7435f5067868e1b5a832c41d080a35a2831c0670d420fe2392c7ef0e4941861fc85cb8b82172c33f505f81ae0374016505d900e206282dc1c7039219fa28dc6a10a36019c25283f8a0b31a7435c5057895e039282ac5670909414e33986790a39414634d86bea09f15cc2c7504d80c201ca825c567091141265258343162d411e31586d6a08b128426b504380c203ec03b504180c210dc03b503f853218e281ec08f094a116a290c5210cea146a81dc5950b261b5a81cc51d0a361a8481b5033811e0e948195037893e019c21383a307f140d6250858480eb018407e843500e940ce237849d08b540c6360837b102a205c3c9502f8d2614d4356502d8c5619bc815c56f06961b5a814c349204f15bc36b50258a7a408e36087d11046204a810c1cb0489096e12d901f8d821d943fc881aa03b18ac2b386d6a037043c08c8198898b131426680e4a0331a0c34785df0bc6179431690178d56405636e9013900240464118820a01f04640b9500d8d061a4c356500b89ce13a40165009859a0d44191500783960a6c109446b8c4211aa354c6830d51401625b84bb1719) (ReplayFast.packedGroup 6 0x447a932c5a50d4619fa931c2b7068e18ac053827aa4c3038c068820d002a01da923c4a5248d4206199908085870d3c116833685770b0c06782baa4bf42143ca525d86be0b3c19b525b8ade02bc0cf5259959e495e2f889daa32f0e6c8cb85a0a4ab1f6c41552538dca1b5a928c5650a0904de0858170826304dc0098130a49f08fc6c6524d853a0dd2925c4e50a09492607c84d4a48f0eac1fc52458bfa1ae2921c6290dad0f6634387fc879f0f3c00b83d8a4831ff437c8656a47f03e405a523d858e1ddc16d523b8f9a206291cc6e3246f15dc2cd52358ae61632919c55f09ca141a918c4e50a1548be1a98326a45b1884377522b8c424792914c6a50a45489e3528308a44b138c2845223858e48861aa82e8a43f159490ec4e30a0d486e22a91be8f0b1e148429104a43308fc83652178ac211542a952138ac6484a90ac73f1031484e0b58554a42315cc2a0520f8f9a202c848520d8106021c8f084dd24171f54904c7c909f5481e3479090a40b0a741b952038972188423652018256142a8ffc4b10b1547f60b591fb89d615528fcc3430dad47de88a837ca3eb0ab412e51f3824e06128f8c23f0c2d47be3eb8542a3db204c16490ef065147ae11f8336a3d30b2419451e5810e02048f251e7a21e42428f2c4b908d9478e041808103050cae16683590655478626e8542a1fb0a7419990fca3bf02240cd51dd8ac215628edc04d0165476638687a89b9b03c407480ef1b99475e11391d58742103c8e9c3e10e4344fc038470b8e421c2a8e8c03701de089c20d8070a39f168c30a51cd8ad2067a6f0cde50b6a37828e5c041016547262c084eb0aa5471e0d6811102e147163158486a3871534807459f81a2168c8b945998b3e1b1c2cc5041808e41028e0c1ad028546fe275855d0aee154a832c28b037e41928dec0ed0076119c04d51bb82e205d408c8552a19b020c02e828f034a43328dcc6d90ca51d9601a80708ba716ac3b245cf8b9e174c33f51b78ada1b5a1d6c3af075a19fa397c085051a1cba8dac49f07f146ce099856d033546c62718504a317462c0fe51af81fe0b028d6c42907f146ae03181b301c946a6013812ca34f0e3436b51a5836a050a8d1c05307ad4686313861aa3370dcc1ba83452335467e2b586d6a33b0dd48cdc2cf067946661b180e4a32f0a5c0db9142a0af06dc82b4747837a08c43a381dea32b18e48c9c5a30c354646271877ea31f0e741ef518d895e45ca82bc2a520ad462e87383e4a313168c2ef518785920c8a8c2c43700f1460e2b58506a30303f4826517f8056079a8bec2db0ede1e4c1bd4273893e1342138c27304e21b5a8bdc3890dad45e68778812a2ef07a48bac02b07a545ce1528638a2e301c486890c68e0b1c14038516f895a45b61d183f8a2d70114826516983f20b8c1895167873a0f828b2c62904ed09e60d990d284eb09e43698274a2c70a941b951618c4e1b5a8a2c429102144ce07c847f016943e61d183d4a0e304b4837c02703d141a6314827aa0cb025c3b08230a0c31b0482cc79b06f90e9e1d483a70cfd208e15283748ebb0b9c3bc876c8e8f1d1c3ae481f8086413240ec8190ea31f6c2c547258f82206209ec7510e4a04f240dc6a5061d0c363528306860b0c1433b830c902f041c09e471f81021c7a0f5c05d03d5205634990f89023019c83046ed80be1bb228dc51b0a3908d61468234845f0214117480f8d1241a2403c5e520e11ffe027906e8ff3019c8a247ed810244ca3f4c41f20c901c602c807082bb020c0ae41f980ba07e204dc081013508ce042823284630214118415f8106057a1f1c05f07c50f8602f83e0812f020404b444b810e112a1efc05f07bd0f9e02f83e687cb017c1f241fd80ba07f2100c05d040107ee02e81fa83ff01740ff413d80b604f2224c08708910266040809888d712e423542df8d0e0b7a16ec68705b90b8634382e089ff1a1427f44fd8d0a13f227dc68509f50b6e34382da8d571a0c35546af8d061aba27cc68509f11f96344905880e7018c03947e3900e1fb23bec8070ef91d5e40387568e53201c39447bd902e20523d9c8170f791d8e40b87628e73205c39c47478ffe1d1a38bc80f0e2d1e7640787b28f371e743cd478b8f3a1e2a3bbc79d0eed1d063ce87408e5b1e7439647db8fca1f8a3ebc7e50fad1f363f287cc8f831f943e0473f8fca1cfa3dfc7f90f7d1ec63fc87b08cd3208c33447a590461fa23c7c78f0f491d263ed8748801b204400647a190221e823a2c8110e891b0640f86c0903320743604815902a1b023fec81b0d811bbe40c86c08cd31ff4334400d8dde0032863c05d218d444e0329112a1ff1a1c87f515f8d361bea85dc69d217542060469080a0a31a24828445b811e116a05ac0890169082e032820a84270194109420f80ca083a106c065041908460328210848b02341225021811a408235cc6890d71141e345850687f3019c1fc414380c6050a03dc06100f502ce04480b28163022405840b7811202da286c68b0a19142634585088a0b1a2c282450b8d16142a03bc06100ed1aee34486ba8d7f1a2435f46bd8d121af2807c08b201d05ce045817282e3022c0b84177811605da821c0452085401e0329006a2bb416c0f450d380c6434a3b2c5a90059065e3fc8764832b065c36a8194a1ab18ac13b4235810a0694190823502b9)) (q (ReplayFast.packedGroup 6 0x18529c5c62b015e122289ed13d08914e261a990b0a70f0d141b9538590061dbc16d52dba5b61aba9c1ccb1192e05f466c5381a6fe351a8e9c77122090006005800123a54d361a2934c9c9f102420a8e4e998333041fe8cbea6ff102420a8faaa3b3476404c537d803e003c1ea52f58d3e0c4497a537b8d3a1aea9bcc12509fd45f6163917ca6ef1e4c9bac2af07053dae033806500c2348479bcf3704423daa9b9c8bd03ee24b29b8c215042e34fa9b3c0dd01b2019c0319366a6df1a749b5536d80ca3b8a6f4c06500c601849b68ccf029637a29b6c06500c205240a38cb4a6d7019c031936989c6147a9b3c51f09d616129b2d27f01ba036403380630b0a1a74275851ea6c7018c9af936180c233b29afcdfd028a399a09ec13d04014d7600d800f026533ee0308cfaa6b71a549ad47518ea21b7a9adc58b0fba4d6680893578c5e1b6a3a8c75110554d561aa90a126a70dec9a8c79b10594d3e10a8d40a4b70d2c92d534d8ac605ac0cc534b8ede0b729a4d0850fc14d1e06d80cb05814d162b186d6a6874b1488253418436085c7a4533f801e00740f3533d81ba032c26b533ba09a005410553398c22184c2ec41eb850a07aa376c6ed03f54cde33c867d03a94cd6167933386860ce23dbc563033d1e8e1ce83ff07bd12560dd829103f50efe24a853b073e119422487b70f460efa998c133025a4cbe2b685048e0b12fc38287c2a633010498c532d8916117c22483bd0f461eda256c4ad07f14cae047808d0c5a18bc46d85a30c394ca631a85a30bb14c9e23c9325874a116a2a6c54d21794c8e85c820aa04f0d14813527b850649ea40bc1a3102d0ece27683b30cfd4c8606580c9074a0144016531f8516080298ec05108860f4a98dc561089a472298cc0f500ed4c5e1a5819b239a042c85e525d8682497298ad315024204944d3531592d6048c55d489b913620c409288449137048c090889aa6270d0436b531189c64c3e352867ea0cf1b9c833530d808601e2985c69f24894b2632f8661259116762b4859ca613115424353078d4a1462982c5730a7911ae392846aa6070d2c31580af04f5454e0099152a6030d541be5193811e02348c94e998d0e3a62439c82f10e64c0434e8872a6031b9435e48738bf621b4498887301aa008c105882f11824be60fb8f7490e720bc2f292f926024bd4981893b0bd621ca980d2f926024c0e2f885e710dd4c0697c93010d3a21ca980c5e50bd624ec97fc6e50fc94be697c869b25f624da97ec3f10bbd4be697c92fb8be221b297cc82f0bca4bd449b52f78d364bd637286baa5e703a4018871e9b87094c6e152f1811e023430c80d701aa023c0469194a5df023c04585630aad4bb606a92eb8046082a974d2790b194b9e37292aaa5b3159c96c52e5898e168296cc08f01120094008862725b14b8e04480210022022c099819ca5c315bc24252df8c72187296ec62d0db94b6e401876f22094b662438485098e0f5296bc2dd25ab1ddc4069090a57f0224008808d00464afa969c089011a4aec13a52d1858e048416e52cf858e0b72457c3490112022c45752cd89c6453e350914ea28b1a0c1ac83709b9709341248dca9d33417487f4db7a32a1862469c8030ede43fa468cdb704963d2a417c82f063122ee45381d910d922de341910f116717c435548af8ad2066a417c82f069246ca44fc12505ba4b14449c52910c3137427d482f8046008416c86e5255a20bc0108011025a035c012868909c61a74912851f228a1ae2423c08f0116157c961482f8042004409680c9209a4ab441a882f115e224c45982c905ba1dd43e68de7259a023c26e88b7237e4b2c45d4835906a048c090889e906b20d40928846905f20bc0108011025a0354011820b255a21840648011209a234a417c021002204b406a80230416032482692ad11a220bc469cdf71962379c172821b1bfe0e1c6fd48d18042004409680c9209a4ab474c8895058e0b743ba87cd11a6023c6f391bf11a21374966c4fb029232c2469d2cb11a53a660108011025a0354069837706b23a62965c5291c114b2627d92c785ba4b163bb87cea36702240108011011646cc0ca52c389ca1562960c2c104e916fe2df867e8ffb1ff437c864ea57f079c13e47f78fee1ff295ec0d501920b028eac49323a94aee008802303cd194e3fe86f90ca53a66044808b1b4b3a646ff817d1b4942268448826a573188440c52a38eee4a8a95bc6fd10194ad626b8484a5670b2484952b18ae614fa957c08f01161d7a956c02101a6050a955c69d0d794aa637c87fca413482437752a7a47613e2952c6d507354a8e40686aaa54305f46d7529f8536072c106529d8d0e1dbc3de825905c1074e0e881d30cfd4a6e3e987df0b194a660e1820ca52f03fc26a51ad874646b294ac497074216d41f352938ac247ea948c0eb192d3c6678b85891e314a3e34a86dca51b0a4c15e451589ba14fa1d7c4ed0a2a0ebc33f527f80c649fa945d27701ca022c19e5289855a40c2943c6510df22022942c61d0c4e116a941c6e325031a7418986bca4ff019c2904721891a102439083e4a4f7092c93d527d809e04ca93dc0970ec2447a0aec1a3020e057293cc7db103149de046829d01c949d63138616a4e70a841055271852e0dd2937c117217949b63c9837ca4d7014c0f3526980a600b2933c1bd049a) (ReplayFast.packedGroup 6 0x4d3e0d88136a52303b4248871ea4f319fc1d392678b4e00b28d3c37706ea411e1a0833c9fef171c2564f378232154485e4e859e6e086c7424871894e21c27fac6270b52114c30a4ff1929a255c0ec896a9fd3005c1d293309fb7042417881428f871a842ec47a3847e09da3d0c62f0dba209c3be87e305ce19942dc44bf8822119c01d80ed091a0e743d187a90f561e843e183bd0a5212fa734c39d091a46f438787ab07bd007e031801f1cd23f6c2068e6c9fb7018c0308ccc9fb315bc0cf4fbd8ad6142a7b5c4dd09f13ca636d9013212107ae0dd81ea9e27047490f4ef3a4f21642744c54f02e5007e00f8145003e051c7444e9d87061644745c7db0f313a260308cf89d0f0ab41c14e819d02105420d8ff29d033f542108fda9cd3007c740811d1cd13a1610b8f4e9d03019c0308cf29cfb02140df800c9cf715b490e4d898ad61432694c4071a5135de129809a90cb0e3c8d341f9837607e242cc34502e5213e3bb82e08e2719f433b8522803f007c2b8927e8bc31aac85782dc8817102c20b8d588b2b1b9c2cd459388123ef223dc41f1f650e361c68fd708463f6a1c6c41908363fda15fc403081e10347f54057881a10242078ffa803f0fec43285e10e26165423d84090806103400f80570b420fec2048403081a007c789859501b6032c00d800f071a3a0436b83dd1aee0afa1c6cf1301ba036c0658fb1235e0e34269401f803e3fa42c98fe280af1c4c2f085950b421c4c23d840d08063c5c43285e10e2611ec2068e8900ca018c00e80571d0a39f488b821b1cf60f7474e8d8904a6213a1eec01b001e4df202bc71308f6103402b8ef282770a2c93340578e2611ec206936d0e2611ec43283dd027611fc123805682771c4c10d886502764a4442c43dd87f63a1a09dc21b109d015e206845d1b5e0a1410d80ef081a015c00e803101361c3c3a791171d9e06ec1ee813b03f13a261fd8403081a3c4c2ca8e8b1d113c4e9ac8c729d170fec06e80cb0dae189c2694e89881a103c201840907f63fec9cd8fe288f72194389847b00ce22ac1fd93608e970a2c3a5447b80ce11ec78e4e8781ba032c2694e8181ba032c9a7447b8e261064033847b1e250e361c69047057911ee06583fb01ba134c2f088650e2611ec2c98595003a4d6488b847d0dae3a049488e871d120d2c4278859855a2162744c8650036003c0964e87854e086c7b54e818dae006c0078d7700ce018c9a381491d0111ee2ca83fb00ce3fd420c841f1fb23fc423d859a8b2b3a1c204840d1e5216547914e879d0e019c0a48f1c9d0f019c0318e891d16107c2ca8e868e2721941fd806700c21c4c403939d26c235a29cec06700c2201c1fd939d26c235e29cec06700c2201c1fd840526c235d29cad0b322154d869ca935c803f007c00785030ace0f42389d36107f60374065871309a535066b483ff1ac5340e23284488e271784432927f0e26350468143dd850a06ec12983dc9d3b032c0078e9c87bb1c7c04d83dd0e1e1d3c0fd436d86da354a6a0c06700c22f245e183ff1781340e99f85950b26340c8b080611a26019469380db0036003c6a08d3f042a4a4442c82ad109e4df61a5812ca523006c0078d769a07019c0308d0319e535061c691ae9a0701841ff8cf083d708540f54c9d89c64942389d39d10ca178493f845d08fe11f41fd93590e264df49b7831c8e2716542c99313193a1c4c2c9801d20ce423264ec06700c240ec1c68d411a72102c69f471386f20a9c389834704fd1c4e64e80612522036c00e82451a064e84673806500c200e404d87130ed60acc9d1c21519d14e860328061050a0a0c68b4d0380c2325a64ec0db00c2007412382451a0632641248c9ca73f4a8c967539d87f64e6a681c24b04a6340a9cdd37d272b4e6c9b785f8a6b3007c007868b07a911ee00f800f08f6140c1e8534f88fa134a99ecd6b08ca32a296ac16b059e0ce272dd2d5220917862f08922997f198416e492990061dbc96748ab9156107c2108ff691573fbc2118ff290cb21940338e0290cb22ac2f083fb12524cf42048865267e387a432c0651c5e085c432492987f622ac201840d243e4df472948ab80c222ac9b28cc507fe396c65f48ab8bc2018445583ff197e396c29b89289cb70fec90f937c9157018466245e18b0e178425d83fb01ba032c03380611156135c6b24d77869204b2694c4011ab922ae2f083fb01ba032c26b88aa927319e4339851e91874d3c69448ab89764d9406e80db00ca01846928d710a624e7449c85b50c7235da438c54f0b09178672d85e5097622ac2069393115610342f084bb07f64d9406e80cb00ca007426b8f7f222e3d8c10b887091574d949cf93950a62149449c891526d622ac34686a511864b3c9ac876ca72b12ec1fd9394a73f12ec1fd9365272a4e762988525122a4e6e350936aa72b037406580672735396e25d83fb01ba032c0338e5b272a108c9cdc4d71fdd4e561fd80dd0196019c26b8ff29cb7103420784bb07f6037406584d71ff5178625d83fb01ba032c9ca85e1081e135c72d53998ede0b8289ed13d07cd178625d83fb01ba032c03393988bbb178433985dca733135c72b53978ad648729cac3fb26ca18029c9d07d0d5d3ede2068fb6a723100c7d74e9d832202c26d4ce9d02fa36a2734c06700c639a40a28e02a71f1a3c36d538d88aa))) (q (q (ReplayFast.packedGroup 6 0x53c625c84bb1545537e25c94dea9df12e432754ed868a0662887c683221d53ae19c833b011a53a2787c08b011a0cea785cf0f0b123c2aa74c2d505ae00b2849c6872125539e19b860f0cfd539625c881ca9c71a3c96b54e1a0be034c2c254df8a663bca99dd33b0a7d537635293b4a84b136c3339424a9b74d4c36e54d983b20b6aa6bd287221553562b691b0a9a718bc2f3864ea9a3506c1aa9352a84b509428554cf82a2150aa66c6872989532e0938180a9930764a3854c78d26515aa62c7bd29871e4c1c15279805a0b5493c54c189c65002a5fc15128d952f62b990e4a9771a1c90a54b982425012a5bc6a30b4e19faa5ac0f7016152ce037814ea95f19e433a94ae97eb1a0c5fa51e78d06479aa58c11d27ed52be10385e2a95b19ec19b54ab859e4c42a54c11d0309529e2af84e50a0a48cca52c3a5294701441e9532d8d064cb25fad4570dde19845fa54a183b2288aa4fc2cf06d20cdaa4ec55f09ca526e029804f0a1552661aa9030a92f1a24167869f0cfd525634387bc8def1bdc3555493859e0cfaa48c35522f9507ea0f8518a16f15bc85b548d8eee5232a47c05307a94a9e26e92a6a91b198416d548b824a502aa44c66b0cda17628cec173233a0ceaa43c1d9142d34a607d8d28a58f4b1c27f5485858e1a643345483869e42b2a40c68f28ad51fe2759306a8fb154433f52a78d0a4a9a9c2d385201951ee92f82e0a8f305440c0547783b20b82a3ac7cf0e5a0532a39c6a107e21462a38c2c705b54efe2b18345277d213e42786c0a47b48f4360546f89520392a36c341059e0d7c19c546b8a4e049ca055469809602caa2dc2c728b5519e1aa9060a8cb0a9c13b54638a4e502e964940aa8c313ac914540586aa50121bfc7410f360d0c836833702a20d3c0c1837f01220a9c13d545f81f202ca9cfc6910bda4e7aa2ec12725924fdaa2dc1d705b551660a891faa8af1a1c8f354558876011c2215453a0b220b28cec17323395146167836b066d513e3478695175d513619b81af02e54e161639384a89702b413d54498d4219faa23c49d09ad511688282dd058e2b72a21c15b13314fde9fb9090a883023c80585050a0e0e94094802ca87f1b6c31e858aa87b14d429b8b76a87703841ba52018ad60f349005439868e494aa1bc10b025950d63418acea86712ec2c84e4b86aa392aa18c29d285f06bc1b9542d9d160e0aa15c11d220950a60a891e8a84f00a400b8132a84b047416e44c989920392a11c12505b9508634486e30dad507e33c85d8a24f449c848541d824a1ab2a0dc69706aa1b72a0cc11d02a20672a0bc6a10a31505635085e2a5671a1c95950afa20a42bc88554138bce4d5c9d9d3b3104d504633c86730a31503e84b86dca81b06b40888172a8174244a04c80327831dbc3e393c0a80f199c27d54058ee24b3a65fc7bd0dde200c8428cbf0d5548ee91d84fca6af1a549ab5403842a16e2a00c69d0a314ffe34d85d8a7fb421417053fb8c9618fc72e53f9876200a4344869d0a460ecc1678142a7ef4e6440153f589ba4c129f9c02d05ae1fa6277867e80af015c3f453f18cf2148a9f7c1110a45046e09f84ef02354fb62b99394a7d7497c1c153e9870644543554f199e3238229f3c1230d594f9600b81e6a7c70adc13f52538d12494a26cc59109b21aba84ad1e9212a43fa9f0d0b321214f7e1a98b40a7bb036c01653dba0224f429ecc05309114f5e26493d587921222494c9292019392e8fb900c9c8f390472586d91c8d307e34b8355183d2fd684282dc97d72fd45f586d917f14f4e3418685157d4f46317928ea79f1ef4401910aa79b0d4c87853cb855e49029e4c69d0cfd210600f8840983f07dc3d047ef8fde1b7260ecc1d0b12307a9e0c4fb2677199c16e532d8d1e479a887d10f0d5d3c6699685891e3213dc705532d9e2a13dc703470581e21c1298bc569262d0efe01a83bea3af124c8eb472f834a1cba93dc39f2659372e075927a91a3372c46852f98bda4be2390c0f10e41281e2588a068f4718a43d14d77807235da73ec05d1cf934a614a933a871b103c69442bf857e0e32984c56126114c463459310845f0a3411743718d060dc29dcc56327814eb62af93b8839b07349d64871836221c2744c1b11d114e2e2b7938aa78f0d5485053c5836e208a8fec56323f9470608891c08fdb03a43f6454d836215329e1c6e32555470e0d891c2a0430a6c81040018b6a00029e0c16b0aad4efe0b585550cfa0cf29dbc083010a47a269dc4af053e0392687cd3b1a1e086c7a84d3b842a085c69d51e58972162a236c8a50d0e187c39280870102187c9db846d0962479449293bd8da21b142d053bb8106021c26d84e50a8624629dcc16b26b1407e80f825ca76f189c48353b5859e0c1a9d9c80522154ec614a8210a75f0424009802907aa4e5c1e953ad85de083a9d5c1c3041d4ea633d85dea50b4a1430b53a781de00029d2c67d06151bb61ce83e28003000437653a1895e4e760db8584a63f06fc98f52a1809e04d25bfc7c709f528269508ea28bd317a42f78bae940f10247404807900e179c2f88a06900f28242f58b7e80af015c403539b81f60b023f4c0571aea1fa46bc48ab95562dbc093899880af015c455537d8d4a145c185536da6c22df42f88a04a6c317cc2f78a2a8a9b04642a651cb81ea472a9acc4e50aa9) (ReplayFast.packedGroup 6 0x56122cec6e70b391e8e1a187a29aef03ac6bb53098c4e4c22a1ac55d2c114a562b195a0a497157c9254fe98d0e50d21d8c3b11fd1439e2da929521ce07fa94ed3eb2209095e12b929d298558e615b82b501c958de0218076ac6b0abc8185633824e44121e8c05107a158c685a9087a10e44128fbd1f70d5558be164962d82424b5a847c4dd024613ec84790b4aa7b54f4af050b3a1661abab15c573214158a61308396a7c7028c9f15627808e01e2b12c6172042178a8efc08b23bd588e045808f0ab1100615f8d5f080235e2b10c13f1271587e09f851f2bc61472ae3d0152b8d587633e9226ac3719dc7ef54f5868a022c04680d301aa466ca7a40b581ea02d2adbc5632b6d4f7606a93dcac3319ec3398308a39b0d248e656178ae2166ab0ac1b706e556deadb8559239206c407256138d46177ab08d205035e066ab07c19f0336042c93e560d85a642f27b8cf71042e350aa91c02d02ce53aaa8cc6a52a454fd6a8c93f4a81f0d4ca0790feac1714d45c056098aee47ea9afd35f19d9581e16495feab830764ae05605a022196436f4f8d8cc21b7a7c3c22d230d1fa635087e89f0b022c046833c9e870d4cae04f418d92067a6e1cf851b863d026e2cf8d1f32092c6eb487d90a601bc43e48d191a23e1c6e282531e852c760478b1cac0716144389601836e0ce2affc353064957f606480d5057157ee80a930eab4305a4ad0530f89d64c3aaf9c0e32be557e614982990c2d57de1498244aa5b0334a9655f59eba375c1298f98abe7034415c4f67835e42f258ec3a500592c6e58d8b1d0a562caa58dc527163535ee7b38d7b042e3e0aaf8ce092bdf39b40a28cf8abdb0ec422d55eb8ee20b6aaf4cd4b1f32086c7b953d38d0e4f4aaf3d36724fd5796150820cabc712ac1fc52238d2e488aaf0c35306f95706a7b925f21fd10062008d669f833e9c7e086d91f894d060b2855495db00d43904ad58d46405433f49edab822bb24f1c35315a927864f689e113c540068008d0726823cd2aefc1d904512c6e2988b1aabbb076487f55db96aa0d4c59855d9836e1482aebc0cf019a0dcaaeacf991eba09247c655d185e2147aae3c6a50fd140561689014ab4f019406d95a6a2670134899500389d656da800d5d12b8d3f4e8018fd30db2400280ac2d3005927b61aa835913d93ca6151820c96db14bc29a8b6c96c71a3c80a4b438db61b8434a8b4306a62d8a58bc68f1e512bb658b835915d953f67b98f5d042e352a5b8d4fd16e22e72ae9c1690ab1574611082151a35573e35284ef05a619faae6c56d201600b40948506ab9715c49d947ef815e4b82193c3530fde0c9a8f6c68723d957262938ad8ab8f3da49a08d34ab8b0b641d355c380a204ca572cb0d06b22b92ae0c35506a62b82914c141245156fe3be8826ab7b15a4a1055bb821a043c33f55b98d0a20728e2c56f238956de2b18552ab6b13b41da55b385920b1c56d55b191a6442aad7c2af26a956b6085819aab5719fc089851eab530d4c9e85595896a565262bcc572481569e03180d906e60c12ad2c6210d81568e051819aa62f03940519316ab4313cc2aa559f86a62a12acec353139d566e9cc87f2ab331884920559783ee29b2acac3bb0a4a3f8aac9c2af0fed408e34291e10c42408a9d9d3b3271d564618c8390a3330d848cc558f82c60ceaac6c6290ad2419aac5c34b01460adc13d4a4d8a5e14dc526447388e61b5aac4c6a10bb5561e28f91a50a3156160b58558ab07033c06683749b9700ec6e555818ae24f1aabfc3f1088155f61aa837aaaf70c4c35d55798aee47f2abbc015026555d62b485a0aae74d4436e46fb8d361b8c37d44cb8dc64b92261c4cb09860392ab8c56d0a0d55be163956aaadb0474a82556baaa6141aab4c2c52125559e350867f24cf169493355658a5e2962ab1c3c50a1545de0299176aac3199c29f53e18d1e4f828aec05322b9557e1a7837caabb13ac8ee555b89da1694a24555989da49923e1c67b0f85555e08e921caaab02ac7ec5553823a424aa11c2c7284555460a88198a0df013c837554f8a521632aa6c4b91de5501e29481250dde424c3e49406aa97049442755498f7a551e3c98e86aa8b4f1c84b9470aa871a1c87286612125550634a90e48f8b1f14449553f86fa54f692f82dcaa771dbc39344c983ee16e2260c4c109914b0e2b6816b258554e6a3881d9140954de0ec8a0eaa6b0494a824fdf8a3a147c25585849bbf0eec7f18fdf08c6377aa99c19903360124099553185464c8aa97c2c7113d405680a909096e314cc5b8552d81c21342a95c6850a523bcaa94c2ad055627eaa7dc6230bce18bca7d552789da0fac1da52dda0224b72a92c2ab0ca1548e276867eaa430ab43fb551f855a194aa8ec7d10a7d546e00a8027026554663ea87c91ed5545e3ed87faaa2b01340ce524d867a493419c5513aa1e291652282af138d543e156950eaa230494849550f855627faa86c7bd104a1b82a85c57123f9162e25885710b1554260928892a5fb1a8497e550787e2110aa82c2c72125540e297948aaa030fc43e1520f8a560eec9078f6aa0fb41f48484515a0461452a6ec35f29b953fe288867ea563137495854fd8a5214b45bc54fb8556535a3d0c6970f4153e6163869305cd53de154837aa56b022404780c901ae4ad2a7ac08b003253aaa79d4e9066d)) (q (ReplayFast.packedGroup 6 0x1612650c5e519421a6c97691889943022c04694930bca4bd465088d906a623a2650c0110046079c0468089194234b4684824d1a5e342406a80c904460b0469b4d2f81aa0324160964a99bf02340458ca586820cea429c08f0116155c1b6c0d701920094008855d108e158426a83d7087d04eeb8d813b126d08be06a80d3011a022c17991a68277179434d813b0d761b148c9413b811203540648011011a008c2f2813b25ea079c68692c1011232940468d2f049a57f442982231a7104ee34d85ad01aa0234011808b0bca082c2ef867b0276411c417413b81aa008c1058d2100225c640468d2f043204ec3a9874a8277023469781bf0116337c0448ca501aa034c126813b045e0c7c1b6571bae3617ac436455b89d6156ab8dc86f01aa0044011820d1a420864b8cc1e71a195a1601484f123ba5a142a957178686099414b833d035e0392b8ac16b2d2d113631582b52c72130c2269054ae2708fc1a187a304fa5c4607b80b2aae70d4cab995e0ac7f0d4cb1f95e0ae1b2f2cb868c8aadf7102420a96faae1f15c490b56fbadf631f2b86c40918f95c2e2f38accae1310c428f570781e203bc62c41fd8376085c0fe52a38d264a8ca385705a27e0f928bfc05322fe0f52a50d4a114c95c0e34485faadc310b43004bfb8d1218024efc9df0d9a1b3c3618689028e052cb70852f0a6a30445fd8c21176a0c7418c82f5072e03ec03d970308721682b81c68b17315bae0b5946cadc3052c08e96e10d9a1b3cb81819eadc35bacb705703a2922ed2b80d13f2c915bfe2b89098adfb08fc92e56eb8d1214bcb7556fb98ea014cb7156f985220a1462f56f783765bd614281fa9833307460c56f38f4e1e7ab78c47907ad5bbe23f91daa3b303b4b24846323b15bb634496eb959e049c4dd56e98afe166ab73c69323ed5b9602390f8adc71a2c87c56e18d121a2c55f812113555b6e4d5812512dd277eb6d852f2dc21a24b6d812513bd5b86b6d86890be2049456756df87e25b76344969eadb71a2434596db0be22e82b6dc68b142d5b66351830eadaf5624a0a96d587e21802b69c69706b22082b68c6292d9f168c30b56cd8ad6597a264c6990991443688695dea9cf0cd48e194e6a8cb0d44804837b045a5192b65c447239d46de345834b236d4c8e1509322ad9356ec01656c7a69e154ab62c23b20d95ad63168654a2eb00548ba560185f6082aae3d6b524394ee61f885d8a56f571c0164f6f88aa4ee27abc3590d2617b448a92b722153cf60d896009a2b13acaf6491583ee2452461cf3d1186345279ecf3d0436085c7ab4f3d9e7a08847b74fa1855e2712248c48d09223e82b61c02b0046007400a834529e55b06345855f0dad5afe2b9938ead7b15742b48172ad771b4436a827aacb715b4b2d40b5808202d2b5cc4e3243a14140289074ad6f487c2b296b580a21412a3ed47d06795ace34988b2ad4b5a946d1400b84a6002c001874d0e8a077ab58c10b021e155258ac56d0a152bae58a835915d5000624d8000ad5f03a403856ada0120d448804f699ed23d7c7cd82151ee93da6b56822304323da2b56cf49043a3cd29a8d35126015aae34287bc9d373a6c0be8da6ad53462431c56a582fa3a5ab4fd6a52d3e28aab53c1d9159d5a962f885e714515a8e53d81d914715a861ac8da4ad3f17ac5d7569d8c464902975d2eb01c95a6e10d8dc085f3084410682f921715a6682d9116ad2f0d240cd569583a609128ddc1af066646eab49c4a726495a46add812c8e2f0a3c38b568f8742124c1f0568d8c46293ab45c0cd01c2134ab44c5650b41571600995c4ad0f0b341925685836205c2b41c0fd0b415a0604280831b19571601483d28f1f00ac01495c48e2b1e3c38a567f808a079ab3ec34b0c5256f2b3dc0fd0872135c98c84cf093a121ab3cc6e30b4140d60da90349e173c2c786567783960a6c1055675819e413208ad64d0422045406f8142ace7010c0995353a7a20abc9a95671853244c481f566f88aa4772b36c2a3042159ae1a085550ab2129c1d2919929d559a602981e8accf1b8c3f245a58b4a0fd42ef5665845a1862b31c4a708b5598633e86770a39299e52e852914cd559629a9564a28b18bc2f39144acbf189c929565d96720d64580565ba0161412b2cc4590aa5595e277851ea79f1a0c9e7565580a62c72924c4752491594e37186b8a74f0a149d350898d2e422485056518c4e409ab27c18902e5031e02c80c6ac9b42e4107564b811a022413a8852a28303f403081b72281592624983a107bd58feb1f8792a6b3157c9ac4e6f81de01c2705c5a323e133ee0318cfb1c160514737446b8c4211aab23c73f0301425e84b9104ac8b4d44af0536382664d8ab21c345067159062238614ac7f1e0c93f535d824e4b3a93fc2c9064940be29a962c922b0b34173490588063f9a454c56d2105223e447869d1265223e35286a1122a22a444748bd8ad61412454c8a9003e23da454c6a501ba03648c8927f0b0a22f4482855f0cea1884ab7488f924622a4447902f1002404493f857126ad2456491891500c6018400d800f0a6a04ccaf849158d3a248c0318061122a4d7429495f0a0f7506cadf907aac7b051467e51eb868647aab1dd1f1047e52b2b04c5f10556188ca6b51f18c5247c2ad0c30f0cfa147aac2c5d51e51471605791c48997159c26554c38ac6) (q (ReplayFast.packedGroup 6 0x43de2a38172a1a3070c93550c1acee430413e5047806a40aeb8080708e93085c0dd80350e46077c3a4870683fb07f47bac0351d013d7e85c820c9ea3011c8264d0980ee49846844009852600227a7c1c32cfd3d2e21c82009e7f011c8c24f35891a0ff48b34dbb874636ea799c0ff235e219431582bc9d4b18a413f42e581fe0b922ebc117023217462e885d70cfd1bc610d8e6e85cb0a6487b420181fa01ea002c28f000904f61fe918e818f06ccaec400984c20af2003c0f1018d00160d4805b05ca001487586f10e9e00241004005800a001c09e4e81a1a201c273ac4310b9a49841fc4de780c203ec07241ffa1a207fa6efc3a724d1373e21c807a8e4703c403843e589360f922e2c78524fd057640b872302b916fe2e285be9b7710a47fb4db38696028c0cf4da9a9ee497ca6c4b7196e2357c2048fe296e30ff42018d7096db2dc429b8b6c9b0b14bc29a8b989b072d742938b529b035a946fe49ef86a627ba69bd3df16c134be5a98353165934b65758ae906b22c4a575c35506a62b7256fcaeb06aa0d4c56f4d2b9e0633b40a48e669a4727b4691835315b60d54ae44d2395ca149c573cae706b22c4268ec1490296379a650c34319412d565aa8995024e2a82533d56514cd346e24480550ade04c2517c14112ab1a9428e4951945e25540928950945f04840918a2e9a33158c9a04d178ade120a5e2cbc11a062f12684c01707f1341e02481349a0701343458d029a0b014409a4d03874a5bc2680c689063a2fa266dc9df191d16ce4ef8bee8b5f16bc2d885b318fd16be62285af1879335e336866b2771335618e922699a71a2418a8c6a99a30134b714ccf999e3d7c7ba82171a99333e667821f0432341a667cf35044a346a650d06d035e0cda64fcca1199e327c10e8c9a999f087c1138dba9943373cb4d8cac992b1374905853c95b70d4c1aa8ada9187045c0b847199186328438c8c951186328438c8d04999703f4b1b49e386aa278a650c8c30446089410c8d18992b0874680493ba85a1632495c40907fa358a2a2c0fb00f511de23b85452d2524861ea802b2cd1245e00a802b07a9244e2719448921b1a0c818490b8972164247ec127212523ae26e812309f5236e5048e08911b04845fa487d8c3e464a437c52f1225006697d8018906b1a3c41046f3a6a24f1a00cc019126d04be044808d20d1006606b80d5011e02342f280190fca1b1431c8618803300642f287e5020f1b1c36491de80331a6c37980d30bca006442384e30d723f7c36396b8803321bc06480d505820044010812f106a223400c802303ce004406480770112023413a8cb110fa214c083488d811a37e2437c5e525fd00661f8801890a709341258e148de71794b33893687c30d047c2436d8c52464a15cc62b20550a36311928882770b24a9e40938bca103c7404019812603540648937003204ec16092d2827721b409d80190192035415c8225044e0164047808900fe00440468023011607841b68f491ea23a947a78db31e7e083417b82f309260e8420780e90b5a39d47a583e103460a34379482f824237ea3dacd9b1d2205f46fa472f824237d209dc019062604ea1b6c0d50192004401182b903c21c6209dc5e526f6035c06a808f011a1b146db40198bca4bd400c882f25ee21ca00cc01901a6035c06480d50bca4bd4975808d0116337c8d3867b02760db238cc21f044e0894799415782a6055c38c45dd859e3e12268c08d01160f9e167906c845f05f46ce41e99b52380a09dc6772751041e044808d1b0636041248d848127024c06480112099024e049822f01aa034c2f28107027624ec46d92f506e623ac1a980d50022008c106886f03ce347410c8d088277041c049822f027617942d980d501a6008c49b88d925ea0dcc4748353041a3472083c093045e04ec06a8011011a008c04582cf20da07a449885b3111622ec1068d00812708bc09d80930b6624ec083808f011a186436283e6820f035406b86388127035406b863901aa008c109808f1a46124c0448c9b0116336c0468d1700be034c69585af0c32187431486270cf6223448591a7020e0254049872f1a390f9e2f287e4820f022c66d80d30042041c0a18cce86db035c06a808f011a4b7a117c0d501a602340458ca1045e19dc35191a6845f08bc48683e7027217941b693f10bb10db62f291891942035401196010f6908be047808b0ab6328442985e509a204ec06b80d501a60324047808d0116456c36886c70ac21a841b684d5232a0e342ee85d911fa19ec11786ba90a7023c04585e50aba156433a86790cfa17642ef87b5845e035c06a808f011a17948ca86c50d7624da268c847011e0094008808b2aba0f5a1f3c5ad0276214c268890d108e14e40478cd30742124c0448c95004a004404584eb07ce47743d483d70f6a340c668490d8bca2432268c5e50d421444268890d9a5a24da268c0d70192023c04480250022022c423875f286a477436383d70d72110448b892b121a23f426885251bbd214e42985e51942034c01081430d460c048c448538b5a04ec047808b0bca332c66b8cd30a7612641d0913d19ae023c669808b199614ec0448c95004a004422e846308ca33546688d2f07a6214c4904d2f811e334c0448c9501ae0324012801108ba119466883d30df61352650cca1126d34b606b80d32cce) (ReplayFast.packedGroup 6 0xc0e17f8303075911e602683a508f20f4a391c035044a1c8a7ebc1af24ed3f560d8810b031a43da5b8c675274907760ee8b71081a10141ff8d5c83bb07747ea8419082235927eacfd5083e35620eec1dd1fad3ece9c08fb2ae6b04ac0949266ae670a8410850dd87464372b98c6830ddd5cbeaf0911511a55cb625884471a2d5cae9be90baae5304c40918e0892770abc49d57278efa0b9ab92d2550b195c8e3159026a89718bc3fe49158d32245219ac62b066a512ca7457218ae61d4212fc19704bd5c7e3228f08ae3b470c28f54ef8c4253ba8cbc6e70ad20d248cb92eaa50f4a1c3555551823a5542a0fc6a107e2507ab8dc62f06e15c6631193ceae0315a42cd56f18c7e0deab71c62b23f14b7e31186ee9fdf4454af041dda5be3fba08fc1c9222d00e625184d6801708540dd805d04a600e4040874d00161c343a2800d22b235dc0ee82cb0c42047c84956c78d42147ab54c1b30602434ab52d5b708ae039468cc5831a315a6e3428b6eabf71a2434e8d150cfd57ae08982d8ab33186cabbc6152ad70a7c31c475b810a1d6aaacc51f0212561a0eac24303a90c26184830b05423d7aaa6c2a10425552e2b893589f370abc7cd54078d6e1b5a9e2c1212a094e1e310954ca4131a14904537d89c64874282805107a600a41d483a30a32147c0da81431fb64c429b2c69322231a0c8885337897256628a0c52914b53bb6275921689931fd43f184c88e2b0b24af5409980760ef438a80989a37437c33c966e92670b2436a956a91a714d490348298a6a52023b0c79b2bc1193e3de87932bc116fe343954a8b4b234c903459f905a1b7a17ec687280d0bee298920684670bec34586cb0ec20a940db96a5270e08cc1a4819f0216022c17e859f10e2570c243459f8d861a2c36584c325ca58b424442fd8b3e463417d866b0d861a2c365866f0ec20a940db96a5270e08cc1a4819f0216022c25782fd07e221c48ca85a52c7255dc84045a5873644ac28f459fa31a0bec33686710d121b2c3b0969b2d4a08cc1a4819f054a06dc9c3808b095e0bf443890f5099e46540b590fd0b3e040698681008b3f06dc1c396390c0240849be961285fb1a2c365810b036e0a942578577217a0cccb63919485f71d84b4d82a5036e5a949c38233069e18b42b882fb06ee05ac9d086e72bfa187c2d084b1099a1b8441486f90c9e17943f2936c85f70a940db96a5270e08cc1a4819f02160d7c7b387612d36022c35285bf231a167c98782fd05f60bb42d295fb008634aa2dfc6a5054a06dcb52938704660d7c2a6918d0b8e16fc17e851e8ec308cc4998d1b0bca0d3c31687609a37032c1a496a5095e494c9b286e3231a1bec31384d30b4124ce8c682a5095e019c03286a12d5108ce15281b72d4a4e1c9e28373068a059c0cf86a50466003c031806726d204ca3b0c371126508ce119918c8497346c22d4233ad364f140db82a506e61a9416796e30d96167c33f96a5054a06dc9c3808b278a0dcc0b5816706660d140cf93a12d365b8c16786cb2ab2189c36280e7063e05ec28884e30b42450407f84cd2b864cdc016802f009e08cc1798d2a84675bc41198ceb2c023bb2119c2331d8241941258ec2846709340de80970ec208cab78cceb2c02369a99bc20724fa4cdab71c2a5036e5a949c3837302d64e849e284af068a067c1998167059e022c2d193110c365b1c26195c309115b1ea13845aa70f066cb4b9386ad4b158c2b493a0ad3706dc15284af20ae49dc045919b2d2e22bc2b190f4ad270484092898cacff43fc170966d824204944c056698b9259b2b27d0b12ac32094192c7830fa65584192564b82e205dc0d88552ac6f35742318d5aac035804507562d80a2509c1ea560d8122092c6e15601942e0eec50255fd8dce4c4aaf3d03d2b9210f2aecc6d50d92166aae4c49d08b555960cd8049033155762be8599093e1482a9ec629287153deb63875ea42b485485a54d9821605caa2fc04928bd3c7e78f84651b5902ce02480b2a92754ec882529b8ae64a6c29f53a381c60a641499284a64f186c13e84a9264d201e2f488068af715ec68c538d8c4e4e3276bc02b048a0a7c7fa4ceba9264e8c67582171dad4e8e11093a2a9273b0c673821b1d8151be0228078a89318a411f834304f950b631093cea7e31a1c81853dfa8da49741af8111253e0c3a7dec3cd1f794ea62d18017002a178c105967701c64a129bdc6c709114d46090929c9f170d2c0cc4f898242424a42cc859066d3d4e014801702593d36091812512d12ade7a689a302422ada7a6c123024a259a7a3c08f00ca0a8ca374f459e8a092c1268f4d08ce3d4a7a2cf4504a63e242338f8a9e8b3d142338f46a683131c82552fb8c422e1a97bc1b121794bd6167960ca5db3ca430b52eb8dce0d241ca52df96e210546b352d386920d040b852c18b4617e2946c62b09a54a26163962ca4d30f1c6c45261a0ba5322905c629047e186a8efc02d0b56090c86fc455234102c607c80b08fdf15b405583cd090d145634285148f7318ac3f74735911e579a388c13126bd1126085964e82bf0d241cb4003891e03b4231853b02be1cd486f87b90e22112400180989e831b1c7a051dd809a2c728c7c6390952186a8c4c089068a462223ac0f704ca4a3205bc475016d46260559522a30b113c8b3c627239d44f601b84150e45))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac58885550ae20d1c1a183ad13e62c6c37f973a96371b542758b110aaa15c41d686830a6a4ba24f9c6d509d62c442aa857106860eb487193cf06a62c6c2f889f296370eb44144b11868e0d0c1a583ad09d605448e38b250ae24d3c5a586830f7a1f7c4128b11169e2d44a4093cf0a3e48cc58d83f1165e149c2f38b3a965f179c5974b51ae7616342939233150d2c461d68b4b0d060d1c1a1834b164a15c49a787bd104a2d44588973b265a149c9198a9696a32644996852724662632588c34706860eb41a58b25269e2d2c0a885710a9e2c4434187bd104a4e3c34786d32466479c3168527161a59948f64b1196220b2447e923316a12d2e1a1834b164a4d3c2b8815108760d1c1d68b4a969f0d4c40990e521de1984aff4b4ba4662d2a4b1cb3d12c62a425a5d3d30f7a1bbc4098819104a4214877873f1696262454894cb16612d2e594835316933e34aff4b2996aa44145504b2589d60d2c1a196468e171c2c04d4ab58d9e2d3a4d2d17921f526764ce8ae113da49fa4ced0fb2602412249dc3512d0d10ee1a5834308761a7427594350aee591a21dc6c90daa0d0c1a5843b133a0eb41a3893b134a2a0454396ab0f260e0c15789ce934b0d1c1a1834b075a10ec49d86c90daa26744d28ab50d0e0d2c1a186c90daa26741d686c10eee1d043cd8347161a1a7427586cf07060a9cb3681870302424c170809102a20b140eb827515ae1d7a591c62f29dd2ad649d82fd167126964c282fd130124ee36486d512762a741a995e120c21e4c3c886590cba1e0c80886df28b257fa49dc93b133b1a7427591b1243a1f9485d974329ee4df425283f1235924ee4ce915f134a26844d492b3131a24ec4a449a585921a1c4d2499d85921a1c4ce89a591fa2ad24cec687134226744d294df132d10ee34e86c908761ae255ad2b30d821e6c09095e113192686164951092c71a1c974493b92fe59b22ebce0d2c7a39c22c0c5811de2190c79345818c9a190477b44518cf60c2221dc343069610ec98d86d508a21a7427586cf0b02160cb3791c711865ce22c0c4eb2e811416342868713a910ee98d869d0d92457c2eb87e4875b0d2c1a183470d921884a5386a52e9616041d6843b22be1f942eb8a0f169a0abc593899f26a22aca21dd74b0aee15c41a1834b0a0a18841a3893b0876268455a8b2512c62d24ba38b22964b2d2cb9e8b2492c71794859946b12c5268655a898b8a5e582a21dc93b075a5d2c2c08577294e1a94282862109d60d2c1a186d50d9e10ec26a929701f203f44c591c70a2e1d7c220845907ae014c13a861326724c3c83982f11e0d262e1a586a50a3e0fc483981312e92347467e443b869614141d6893b2e96529c35284eb06861b5421d851f07e2262a21dd1c70a2e1d7ca2a843b08b20f5a4c5c93b0c4241cc1a3831d1e0d24ee367834706860d2ca53974b0b065d44275966f0d4a24ea2ebc4eb2cde11548e385d70a3d25fe1a993529277471c461831d0611175e36a86d3235a10b424143adae96160ca5386a509d60d2c1a183470d9e1b2449d91c7118605c428f930f075a578c2eb85c106161ae418e493b89d659bcba585770a0a188449d897f170214cc5b2497f8a5a14a45b3493b868e1884ba585710aee24ea4b1c97f1316258c4d082c916515d4627585a32cde230c987493b9716283c49d8b4c96531a3cb9e92d71646049c4bf4ab593422e1455a8127165142ce54a8a85156a0d4c859574f855e12ec74e574ba94e0d2c1a186d52e955d3636785d1061d5d2e27591fb238e2552ba4d31517222e0ca058ab2ae8f3fbc9035087a10e532aba0d7410aa542262b8813921115d16b2293c6a94f1414310834b06860d1c36a94a6ac8f471c28e54598ae25162a53d4a715e2267c5a68ab31706049ca0254a7a94e115427585530ab215c40a8974514f62be44bc964715b95d169e388250ede1e0c87d8a8d165a4d744c354a789d62d4c4c98b1315d22a74093966f02a21e1487d45058a0a4e5c36a834306961414275845529ed2d3e2e8830a96170d1c18e450586861b5436492370a0a1f943108347246604745948b4d164e5cbc5c54ad78c2619fa282c6d5068e0d0c1a586210bca13ac2829233023a53dca538429169e5d0c5948ad716155d0e34e96b90a3d2d3e91984eb0d4a147c084830296172a548578b0a95af2b5c5398a8506a65b9a56bd0af280a2b5a594cab5165204ec5a7574189d647ec8e3851aa12f425c9c4573f83ae4f32b9ec35327c15cee545938915355ce6408851eac8f581c09396470f115cde36a834b2e035ac418156ef951a2cb459c898728d62d02b25d64b0ab15a1608b8176a7bf0d64850492b85a64f7a203c4071255244e345891288a31144b4253e386924f8aa5bc569296d1c8e2108722ad6f03fc01c56af8dce5c0209ec48d0279558e2b59562a273022489c524980625aba24ec49d24914f5e01293d6ad030204b4041ad89c65ada0bcc1ad02f15aee07c96ee96874e3c5a14e6987fa39a2b01c4a72c05548e1a29522ab6f13acadb551f8c46547a9fcc3ab27f153d6342905ca1cf0a4487354b78d9248daa20c56d2881475e07791d6a7af0044a7a52e58ace4b929d2c2d1296d028605093d6a703078c0f381c52d7543de34186871589429602790a4860704b409880512495084e014802b0606050c06f83f50425) (ReplayFast.packedGroup 6 0x4f0c1a58343068e1b5436786d3048e2ad4564859b0afa22547a58b0b0a2e0ebc1698ad3026206b40964b0b8d4a0b8c58596b905ee04c47028df71c0632c46fc8e0f1bfe125c02e828f037e439c03683570eb52c2e9b4813115a7347465848958daa1b242cd857d0afe599c9e186a505c60bb417a912106e6575c15082811b9e0ebc9b4813111290ebe367850f085a0ebc4084ac98d921b542d04ab58b421a9417184a3232a033c14082990546373c44a8131035a3274b5c9369136a2c6a44ac82f196237e46fb821b037e431c3a9911e907b0d2c1a186d3011a0044010808f01aa035c41e8895025a048499591951c1d231e1a188d9118d23b630a88ed09860f724f9d3fb1c7618f471f49838c422c9a476c2392509231e58586a506960d0c1a386cf2b4e231c27181ad243e3d4c0968b1b202a0424b108ab50611231e02d83430696231c4c781311bf9231e4c0852f13110c5e352831687530d1c1a189f315920ea447686cf0daa0d2c1d68983243e04740d68247118e0b743b6877721de20345698b0d164a2652569d10b209123b616282c705924c4456948c7868e0d0c589834706860d2c1d689f3243e047436786d513062b241d481ad220a1db487788c711da2c965ad815b24fe27b458dd5cf025923b64f9921f023a0d1c56482c9212623b48c88b118c422d32476ca010bea2d1a463c34b068e264a1d4cac90d9e1b541a38343069627cc4c1921f0752047400c88c7215e23b21d4c5ab0b4627cc339936b193a0ea436486d5243e06b40168109127240dc2d04b0d8d1e1782568d5e312712b261a38a9c9307327490f81ad09c61a744c1966693e727ccaec4a7982b6049c8434a6f8c6e473a4f9c05b075a0d2c1a183470ae22d644f98b0d152e2634536c15b0242252a4f9c9930d922c4c26e815b0a7e1f543eb9085105627cc2978b2893e758cc2968a9322be4d5c54f49718c4223f22e7c15b2c9d0f7681e95ed0a3d0c5e28f961d05422dc20d1c127166105765368971024e2b6202dc34b02ba06b490f812d02163a8c0ae921f06960f741d68347048e487c0d6812d021a04240108c9d09c61b54364859b0b4215fc81980752d760c5c86e845d09860a047368f2119f236bc02d81a30b9e4bca18bd21f035a04b408484e32e864da435283171e0505761a183ad069657642bf817502620574704898f1d46056c55b498588c626124c7c12102462a1a2e7c6cf0926125c78e8f2d0b9e40da4c2c48b0e3d258e1fd80709297060439d8737210a1f4499d415d86960d0c1a3815d0d9225744af86d50d9e258c4b7869d2cce252c09884e324a206b44c1d7432d7226124a5c5a11306252a4b1c6d50d92258a4c1c95d12be0d4c9e1831305ea3c324a5c95d12be166caf8857101fa5cf44b78dcf2ccd05761a58343068e1b5436495d90ae205741a7836f2bae16844a593e11312263c4f9494b8daa1b24aec834b068e0d0c1d6815d2bae16841b7857113065cf44c7921f129627ceb3393c305ea373caf8498f8daa1b24aec857f06960d1c1a1815d0b420dcc14b92050262138c92896bb0ffe09d24c1c6d50d9257642bf834b068e0d0c1d6815d0b420dcc15292050da6263c2719251206618620aec343075a0d2caec857f02ea15f436786d5068e260c2719251035a487c08e812d0212057488287770ede20343c992072bc2265434e96672e8626d4add415d92fa3c34751815d1cd9260e2bf817502623c34704898306a65a4a4c1c983130259b44f984dd09f604e4a3a498f931e2634b4986fe93e725f4b368deb1c9a37cc0aec35502b926d62e091ac933b138c81c9250930b14747a98429025a12ac086881092c7585cb9e494b936210ec4d586ff131124ce2f7910e8dff4d0c430468da976532a21dd6db0246048455f43ad8d921b5491b834706860d2c21d83ad048e1bfc352894b0d1a1a0c69690608d1b091c1a3834306960eb421d86ff0d4a24cc4a586830d1a258c5408a6f06b2439491985712e6d258e27586d5163655bc569494b93da0dbc4a5896320c2265482482c91f11258e8308aa092970c5c63049338dfe1a94346843b068e0d0c1d6824712664f4c4b1894a92ef149c99649638daa1ef4409879321de25dc4b190e50ae247ec0a8899d24fe4cb42938b0c92974f4c4a58977a0c2258e4f68d232659252e550932d0a4e2a5a499c34308761bfc35086a512662b2c5648a8b228a29e2499c6ff0d4a0d0c1a583ad2b6624cc4c288fd165524ce37f86a5068656cc21d834b075a1a8449988fd136e26d44bb8f57129524ce37f86a508761a845ce8b9b15ee3d5c50a46ff8daa13ac58885550ae210ec1a3834306960eb412386ff13e62c944b18b2f246613ac18181090a3e24cc54886870a661ef484c8b210f2620941f883830c8a2d0a499c353126614cc55783f11fd255045684b2fa4660474565813b1679258e36a84eb0aaa15c421d834306960eb44b18353165e196434386df2e4a2b2a597d0e50cc24ba45658f89136d2c968248aa116371a1c3779085285648ca4f9c6d509d6155421d834706960eb412393d30dde42144f98b29209127ce1a3834306960eb421d857127a627cc59295db16365432592c34306960eb421d857113e64f4c3de87df2a9d2c6e9e990990c8a40c24f9d3d30dde42145ce8acb167a58cc4db46ff96360d1c5ae86830daa)) (q (ReplayFast.packedGroup 6 0x4747a983f72ad220424b9c9492e9e265a43ec6c906961b5436784e3243a46c4ba187e51ea601442e0887d15a925864b087df0f8e54224b0c5732a9d256e4b7915f12c224fc40bc5332e9d1aee36486cf0daa0d1c1a1834b00b6098c38a89730d7625bc4ae895b22be0d444b0837d0a661e643ed94328d771b241a383430696016c13189730d9e1b5438a86bb131225ec16483512a5e54fcaab89aa8d771b241a383430696016c13189730d9e1b5438a86a122be0c4c40b86ba92e74a044db4969824a1bfa40bc5e5129a0d2c1a1898712f20d441a58999055e12ecb56837b045a1e5cb6886f92d691c564be895f132a2644164871512e6257ca97898d062642ea38ac95f113e2634271921d23625d0c3f2864b80a22c6c1fb89b484cf1a4c2f0426384ce192c131813b102e098c32583ad068e0d2c4c9871516b1195e25c8656902f099c325826300b60eb41a589b32c622e8a385c683197d192e1a1805b0c962ce2234c14f029a06040c3859101e200d440b84690e15192e1a383430c962c4a4b3c80b0fb648d2325c26704c614d43258383224e1e4c3f0c6612695192e5fa864917ea1abc40587db0751099e02d83ad0686192c5458a890a6a099c3f0923484cf0d0c02d864b151614d41d68a8904c6201439487c92122053444982670d2204e454392cd151d192e325805b075a0d1c131896715362b0485a873f0f3257824b3c64b075a0d1c13187152e5e2a6238ac5350d0642d490a873b0e8220143f386af0c8e1642325c05b069625a429a834b075a259c02d8969068625741a3864a82ef01d4b3d417582ee0464014817484c728bc1d6834b04c629dc55b42638696016c38a8a2f14da098c1a3972f152d29de38a834b00b628bc536852904c60d1c091864b8c96257a536cf4d157105d6352968502ea503407081b1245206bcba683f893e7405401685ab26211c5638a834b068e27cc27a969293e727cc517c11d0daa48724f9c34716a61c560908714930b1a442f686aa92eb0d4c44a48c79eba3e6410a8f728e2b231c08e86d5243a098c1d6834b06a625d42938715129226142b989a2930b0d4c9c49395105a1e6c111911892eb016c1a589b2918f5d1c131464b8ae65cf226cc0ed1309060e04881828753192c2c84263823a1b5490e826284cf0d0c02d8a8b150612ec2f784d884c70d0c1a5805b0d4e5bba0d1c97d02422a0202dc34b075227cc02d81a304ce047490f93d312ea0d4413186d50d921ef42cd8571118e4d524e9c4a908b525d608e921f0875099e1d481a3075a1b2436a89f30696166c2b8826684c71b5436488252c2e4e220d1c05b06861b2436a826313e60ea40d189750b3615c41aa90b1104a1dbca228a8c92eb2a44967876d0b364044ac045cf86de0c5472041a386860ea44f9805b0696047490f93d306aa1a5c0d185cf0dba0dc4412882d0f7a1e6c324957c8b9f0d54aec857126aa190c9ca41a39522068c4c4405b8d921b542cd83a904c60d0c1a583ad00b627cc2e78ae10ae225d41a18aea92eb438c9ca90b1105a1e6c324837a8b9f0d4caec85710b9e25d484b897b15fe056c4e9960692eb0d4c2e7811d243e25d22e7ca7712b6173c53f4975945e25ec2978974945f049c57a8a1382b658fa4f9c263068e4a0a4e9c7890f161f5c41689a9a15214fa476c2af223123562bf8a2e918f19249ca489586fa20f688a910a8ffb083494f829504e91cbe321911884cf0d4c09d837d0f261e4439c901121622b1485a896e84c70d2c1d6805b0752098c13388950e5e10ecaec857106a61ff2397c26307520d2c1d6805b04ce225436a86c92c2e231c397852f107a2592397cac50e5e25ba463c353220a1db43b790110f261b8488c863f2a85225635284e3035a487c08e812d02124da428e857102760d4c41e896f0a6e4e544b085e707e22b3241ec3530e5e2b143fed64521611cbe1a9815b216a1cdc80890ef16910ebe310905c84cf0d2c36a86cf04ce06b490f8895004204b2133c34b075a1b2436a805b0b3615c413183a906a60ebc41e872f04ce1ff2397c72f0a5a274c9a98aac907b0ea436486d50b3615c413183532bc21e4c3c8878320221b8436f862d0cc20c8c11696d0875f1b248af835302621b542cd85712786599c1d7872f0ffb1ff45098a6d12911ff61a982af26a64d444d4472f93aa4d4c55e43af86a6099c4b5812315a60bd46ff4267824a04ea131c34b0686261c1a18a8d06860d2c36488c70d9e1b5402d883d112a263c2cd857d075e099c13188ed0b421a1c36486cf0daa22544c7859b0afe04c4b3385e5278612c47a5872f0c5a0a7c3fe862111aa130c593472f9c1e0b8c3978ad3105e32c470282f70a2e08846fb90e71c0523b61d6861104c60d2c46386cf0daa20f444a813127861a94369857f15922ad433e82c50cf6147c8498067075623b44f94ab5875a231c9e18ac9068e0d0c2bf9205156a1b2436a883d0d4a0c3c11c806509861682564c6a50d9e14441788ad6875f1b2446393c30d4a1b5436783af0b362b24585851105e219fc2d1930a96171b541a5805b118e1b3cb33883d112a04c4569c6d50d9216847a58ad295930eb49e186c90daa166c2be92e5156b1a9436783dd2cc60bc41d94895acce1a9427181ad243e32749b596b90a3a5d0c7a984290afa405440843af8752231cb3386c900b6) (q (ReplayFast.packedGroup 6 0x36437f890f106316142b98cfa8dff14a4092946311ba1bfc48f4067803a4d9c03340659656019403182cf06be0c3a3d0c01d111e006c007936b26c5078610a8bb880cf019c031946081b707dc2f587a0819718a430b401d96aa2d2c065801d1685032e59580d900365af42b2856928da21344188839108a226c2f8852f25b500765aa8b2b003a01940318061267e18a483386710cd60c3c1c38cea803b2d5459586e716ae00741a392430ad22d1200ec0db01960194030800f003a0af40f0900096af019403186710cd60c2a5aac06300c22d4618c8d2a96974cfc007801b02f604b45a88b4b1be92d460bd921f11352d2e007801b02f604b40328061169337dc10b8cb0968b0184031801b001e04b49af4b4381b6032c15e806500c2003c00e81e119d52cf67138cb9042e385259dc73f030d2cce0328de91c612cc60fb8df6965f157c9184b2ba67e4d1c434806500c233aa594c34525a92c9686b87010de12c6e29c845a963324e42ef4b0f9a3a33340a38cb084cf0b1c1334b0b869602bc315827e95eb3a2c1c04aeb8442349a569c67d15062b46121833c95930144a8a4905847e486419d867b059e06dc41191f0880f101c6ba89051fe51f0e33d86770cfa177ca9887c2940f185430d829f2d29101e50384071ad12b0625d84b916312af6a7a82dd0cce48ea55cc68b2b76140485247ed88c61fb255bd4a1158d05f66d6817d1c0d2ad63648198955b2aac55d83bb15652aa69b68c6a954f2ea42b98bac954b129468a4aa1849236d254dc42b2c4d2a6602d827e952f02040438d92867f4bd419f90bc952717c47cd4a9186860cda545c6a50a3e24e433e8a8889370e7424d4a89aa324ada24dc05f093643a2543c67f150713cc278802c95035c7c7774a779f8a19147cc4a6d8c564d02501c9cb055a280a52cd1af01c60fda517c10f254128762ae923893fb29bcacc49f1a41612a48f8428b8096079a118c1bf051608c24ecc6290b5608f430b49d782923cb24e6c1491dc50e261c495d6935b0d0c11f906890b31a1c093884e867f216419f49a3886239d42e6802b1a12033c1064997a0a656224cac08d1a75264620493a6931b033407084d68b1741fc2c5921693131a2c8cf497d86820cda4bdd00d2026506a4b9cad120a525a603080432d91214e275851c8f9f201c2fc8fc28f03214c6bf472d86de53a492640d781ae115c2ab855920ae19e430e446988d20652274c195033e158c7b344698f6e05e21fbc0ff09ad0eb68a08a58864b514c9e842638cee19ec2ed41a397221894535417589d204b202dc34b04c6016c4dd826300b60d0c5a0805b0346098c1d6832502ea2884157935082eb0c9450981a280b7068c192817506960d0c1a386d50d92091c1fb805b0f0225a40908a13026237f418982e3165a0bf4a8485290f9e1f1c39687410eee1f7c234967e92d30c941a586c90daa05d41fb805b026225a44d3478180b60eb41a586c90daa05d41fb83250f02268c0988969824a4b2a3c0c6c90daa0d2c0ba83f7075a2e5402d834b02ea0c9409386c90daa0fdc09892ca80b70eb402d834b0d921b541a1817507ee068c1928781166628744d68b932c661dbc9bb47819672284c4d941a380b60d1c5ae83ad068e2d641a3826316c21b2436a8347069605d40d183f716a5068e2948247068e0d0c1a5832512d2068c43087cf0f8e1cb43ef952f0d0e54243e787cd0e821ddc40c8125220a0b84234897c8d774b14430432582ea016c1d6834b06860d1c36a86c9064a0fdc35d8a971532257c54d897315011aee36486d506860d2c0ba832507ee016c1d687810d750fde1fb87e48f031e044ec89d7139e27544b9c529211d1e0654682af07061e4c39c878087ef138c90e91b12e860fdc7a984292bc51e06561931521691aee1a5893f06960d0c4ae817512fe25b21fbc69d09c61e02192c263159d05d6131805b075a05d435d8acb158a15cc131817506861aec54883f7075a2b140ad8347154225cc192926c92e72a441a98aa08d770d1c13181750d762d824b0d08b2421256e31696d090fb0b14420c5a312251aee35d826302ea0d0c09d8b408d7704841fb464b824258c20bac6bb07ee192c0ba963107ee04840ba464b80b60d0c1a386c90c962c4c59c915f163e5d3c4fa4781ad721472325c343068e2c4c02d834316721b248af834b06861b544fa93750f321f6c58f85250976168c596858f12265ae42b8966082eb0d0c54686bb07ee056c364915f0d42016c1d6834b06860d1c36a86cf0f022aa4549871514e205d442085290d722a94271921d2362192cba1484182b63a8a3c0c347153a016c563834306960eb402d83f70d92457c35d87810a662b1a40bc3532c691e06ba7815b0e2a27340ba8ea28e2b0d443c0893a8d770fdc02d83ad06860d1c36486bb161e2a645ab89fd22be2d1409091052a76205a35dc3f700b60eb41a186bb1746048438a48178a6652ca38ac8170e2a04ec4f848178d92457c5b947158a6601bc0a7949316691aee56089d70d92457c40b8aa687ef0eb41a589af00b60d2c4d986c90696098c1fb915f13750fde364834706860d2c02d82630d9e1b5438a83f713360d2c299974f129d0fde1a588410d920d1c1a1805b04c61b3c36a87150d76256c4b083f7132e14cc4b943f78d920d2c36a86cf09c64874ba187e510fa) (ReplayFast.packedGroup 6 0x4bb2848c1b71fbd423e352961ea11706bc8b15087a8d209ea17cc29505f12e761e18b9ca0ff157436b507d96be17b450050659466296ca358a64a0bb58747af4d1989d6346282bc45b0c31414eae196730889412633c8552a07313ac2c192288f6f0d243db50378d16139433f50138796404c222502fab8e00b280ac68b168a2b52809c0430a114036153828aa017154c366867e9fe74c7421f4fed809209fa7f0c36906d603927ebc05b04f90a2e13b828b04f53eee347857320f93e6e0d683d319393dce26285a09e43075ca584ddf8d4e5a7c353936d1ee61a9400c85e507e21a3c6ef8565236206b49b483c3027e00b46b48f889bbf3dcc7dd85f1143e377c9f38a16951704fc5454ddf8d4e5a7c353936d07e23dcc2f880190bca3c842b48f9b142e46c490e81ad0786377c7c48b9c9f371a3c7b983f11f7617c450f86a71f353eee2bb947e89070f042414faf827205327d6d0ff24be44627cdd41d24b13e362bc84570aa53dce7b98f269f13081cb094f738be21a9c7b989f524b214d416485f10d1e538c7c68065023a287c9198a169ee717c47b98f8906be2ca47cd8a1e9f1b1a3c2b98f8c9f371a3c2b985351f1b2c5c320907c9f133dcc2f88a010a6a17c434788d31f12449c400834f0c86404459496bf143d3e26903880d0f362d8c321837a9ee73c9c2f88f7312993a7632386491d393dce7b986a724b23e3492e8f890be2188c11f89c89f1b17c4353925928d6285c7c485f10d4e187c31186211392283c1a186e913113e2629a888c9ee73c9c2f8894d0be21a9c92c89f505923cb6347902e9e4f17c45114f218be22532786c2c911fa253277bc3432c7534ee2768d3a8ef70c647e1459da6da2bbc37b877b2216200c3b78aab0b3a54e4527459d9556442c401876f15de0b1c16d81d70b3a3b8e96889988b3b08fc2ce89051bfd167647d8629047e562c2ce8b7b1c1618d431b8ba301ca058c652459d9002404440486f926ae534c2b884b1277e1674731ce6316e51dee37b8aef1dc6201c7718b4715560d5431d82c70bca1a0c3bd463b8c9218eca684ee3968e0d548858371101a18b4317879b16f655f470582ad149d3ae63bc94f89d470d64b15857302b65582745c565246d39d62b2859a9ce3159c2d0451b8a42146c1fa92469cdb0d2c726c0af0ade066a032c52f00c91bde37b8b7c9c830d6480890ef214215c472096868e2b1bcc38a85711c8305449ac48158ae61bca37bd36d0dee390458f8aef15560d6440a939502a2552c72646f7a6da390437b8b1f069215b45778aab06b22054aa890ae8def39042b686f69cc715cc5bb49a582b6269272dc6e702bd39065be8b6f163e2bbc55583591cc6390472d4e63955604948574e5ba98e18ec5b14d93915e364cb5749238ade248a726d44316e539062978b6e8ef71a5c3de90e50ef620942b882e705d21b740f681390c5a265a584c2ad2af92b8e31a863701c9278e4f18ae313c60d6458444a58c6a4ca425291ce9c7f09ec82d828a91531a2c4544e2789c634ea702cb450a0d380e5be853516ed37fe3108b689bab058c6584dd399ce3b3c0a48e629ba307645554ca79baa329c231845f1ba1329e7d684671ba5006e00d933d08be119c6534dd59baa3eec2328fae9bb3376401880e920c924161a589048def2c7c5be8b4715de1bdc5554df98366148a6f9d15704ed37ae0d7819895a723dc1bd400f801e2b4a55cc00f1571265600789949517003c5454a87801e2a1a541c00f15052a260078a8893e7003c4f94de9801e429206bc00f01ad1cb6007872c9bbf003cb9a4dcf801e5a926dac00f1fad364e0079196866b003c19a4d69801e499a69dc00f2acd348e00791889a3b003c8ee4d09801e377a67ec00f2ca90b9600782e499f7003cb8b444d801e113256ac00f15a9333600793f2997f003cb2d4cb9801e53ca658c00f2c71328e007966a98c3003ca914bf5801e56da58ec00f16392e8e0079198973b003cae644c3801e130a5cdc00f20292e4e00793168983003c2604b81801e53a25bfc00f29d52dc6007927896cf003ca204b65801e44ea5adc00f24ed2d5e007928a96ab003c8a84b4b801e450a072c00f01c9131600784c4805b003c0164b45801e402a5a1c11d24b52cce09091d296570dec11682a726051bde1a886930592178440a86f7023a05441568f8b149d24b6315943892470d2c05791c5033a111ca67491f8b465892487c3490ade597a482c62b015e09f247bc2af140923767f68fe10a763ae2450c3431209226e11f94ad2415223e007834502d64b0c22c94ea909b2134199966e90d312bc8ad484d8c4e115486f86190b464632422d2171ede19e42b0845521be46ec2ab4839801e2a0cb2c802c9063003c1e9966f02de477a3d0c5d30cfd1cd616b812c8ba7003c2e946ff96fe1fca188c56122c10376a8b94ee80c7429c2c84061878a22f200fc00f0c5226b411f920b0c3219ec65082e4803b03fc89b401bac6e328a007c869003e23dc007801d0e6a1bec496400f801e007439a8b2b27860c442d69372801f003c00e801b26de04cc0318061166637a4af740d9873a0ef200ec01d10d1019e3738349073501960928e5a803b1e8400e888f0036003c18c936b0266019c03288a11246037406c883080cb007444787a10632019c032800f00364dac099892301ba)))) (q (q (ReplayFast.packedGroup 6 0x42f28e3c6a529fe489a88ec2ad1f41438e25d8fbaa18f0d2c0ca8265072d41fe68c93e30ac60d2c7f38dcf196208e413b46a9824e4b24a0486a88caf188432b4f7181f609fa12fc25f0ee5294e310862314a538a634992769c3346b40269448934b4a7c1018df2826f471c88e8136932f1b9c83f46fd8d1e3e6c88842cd8d061b0437e932d0d1e0d6487182cd10410ba634186c10dfa204c996868f13ea27ac4a689a506b25b4c50f90e31c820b362b8862d0bca0b3417382e903da16c409c89970a5e286265ece29197a085c70c4f6d9ee23d62525c21f1ed9289e11e91de9407292c5014a1b944e14a450d50778c464c74573852714b53aa62e089389a73174c06482c1025d343e6878ea8899b13349864753a29241dc13d4231a18e1d4c11844ada48e12b430c49cb929e284404a89ca9a433a1469082151a71292e1578a4aa6df113c0724ca1994205ca9b5d3b102bd4d9e89a9296971b18845c54a518c4618845284b85971a14a45c24a4b8556292a9b2c621141d4d8e31189c8899b133482640dd81ba242a4e1c6230c42270a9a7c6232a4148ee25b923a9e3f18b44104ae595ca2df274dcf1f1e2926ae52e8b85012a26aa700ce9b1c014d2e5d0852917594d1ea2f85a0a687185c30c85a908b54d068d6804928914cfe22283ef09a94cf63c08e129daf174c76b802ca657211c9955009895e566268dc5e7160924ee49d8d1b20114cee3118a4095cf188c5324adb95b62b9a99cc5a32a01346e11681511a35380e29b8e02a657174c81b457b8af603921bac33706ea4ca619b81af06794c9e923916f0c294c763118a6a9e2f3c5c791841519f1133626685a08c0716ac301531ba88e121a301c5d30c0602347db52efa5de2a0c2aa52cd99da4b3477d53178aee20e297ac16b0ac613c422c8558a5e7038ca1d52eda6ca2bda975c5a91daf3b5c8e452d7819e034431c46038ba6183c30180d520bd401634b86dd2e4e209a1f4c3ab07d25662572d00517412b66572835306aa2b62122c6272342091430a500587762e422c9d0050b254b563108b90a59b100c77e4407880e33b2962c0290abe1164b2552c3a38209e419c5035a06a10f26fcc6770cfa06dc6fc505f8b523edc82f8638a393114c8d05063816a066a7f3c45723913e6e311862114a93d5664e83a31f3532562b98c949adf464c72b4d418c4e4ad42e94d279eaa147268fcd1f1a4d04162d0859b01fe12842694003820a000a5b5c1b10a4108be1179382883b085c7bf44178746418a205c53b1add10067f38b6b0846105c20e8d5c857f100415f840b1a81395e2d18d3b8fd234ec0164e51a64a5662727ce4f1ca2100c72b4cc19982330a7fdccb3042a32d27f3cb6b1fce10642088d749fcf358c20f8fe6949b29342968a5c9eab03848694b7980520f52506c4bb096e2832274cf4109d20e5a5b5cf5516d6104c20a8d7896d735c420d8ffa8b272dac25c8b78845f1ed410b822e88f711ec2c952b78ad6121a945c56520cd347e68f8d2508323dda68fc41f0822347a2c9cfb50b26352a944d18f0c2d091614f82449fd73edc81f918f0b52417a7dbc6170c32023c2e94fb383ee08ba7aacfeb1fc610846af4f3ba22649cc1cb4aeb95d64dc4689821b1ea92bae7b68aeb1e753de602883d49a4f349c7bc84151efd101e9448f008127024c2034d41857e35026a6cfb71a9935267d9928b2722352223dc47b1a9210146a3447b881a11ea945d37f07fa3512876c0e321d94a2620a8efaa50b579418544c9899253ba941c5652cce138c90e869d236210a4aac4f6b90c2248e7b5811d124549e6046808904f93ae675c8800a4ef0b1c78985e0a4db2e0c25c8b98a4cf4c64986819e9ddf086c7774f9384363e4a92fd38b163a1ee2928c12525b548ee25d8b8aa473028c0725237868e568a8ddc3fb237548c63739574a14f1404853489b8686226a54bc083152d4856273956282af020c0ab51e78666539a8efd3270c2d47762b597149947588c65143b180520ec219ac69d2e550cb6196833499f7022467d4dcf89d6373a8e9c693251107f6153960c834f085c0fe4003834e000a8ddc4212df546b6314971280030a440004f0f8d0e521265ccf0f1971467e0908978a3330e9c8cbc05107ad462635083f109c6561a8bdc67f074e14041e8511f80520fd488f516387e21a8427195592449455e2b491cd02165a5a8a8c5f113d5248e1db892293f71b143648276938b271415689faa28b179c4dc5143824e54122adc4eb0ab52bde29a8af69d171b9c745455b87e21a842ad91c10a4544ee89f968e904706bc41151378f365192348c6930d222c1279ec16d226e155c33e8f3ca26f05b42ac47c38ce21f0a117cdf7045e3a4a57bc52f15ed449e014911f89da561a88ac349018e0e5a58cc6a107e22c62874cddf15f1421e8438276a1cf5aec13f4e278c5a5afa2cec6a70b39262631589889acb3c4c4944d5986324baa461c57f1ce90e363458e268127024c1c68d59082635922c1c4e30abe154c2ac90370b06230a872c68f0db943760988d7ea1671a4c16390b2a16b03940b69434a167049429792d68bb735a42ed50b181ee02ca852d29f214942a6025804f033d420e2b486e72105429e08795c2a14b083414a8276a133033c07184d4870b0e148bd508fa11e04b2848d1b10abe424428e5097a53e) (ReplayFast.packedGroup 6 0xd2c2b7925b2122066a8fdc5a315c654028f3c56f01564f5282ac62720aa18548d080a5132940268048614a35b114c0165157815e0d2c313856f120a2c2c92d819b047208f48d7810b05824b849908488a2a3448c9245145868a356433c844c9073158c94a88388783114c1e085a92a4d0fb623e908287d30fb41f450b582565552848c10b2b8541f68388de89bab37544d6502995c621a27b3c44f174531861a4867b1f0a16ac2d48d2318c23d9c0288fd89ecf16ac2d4867b0c4e15bc4be8d230c26121a6acc455298521a631392750c2a09049b7444d8ade11549c68f6f02d63cf443443778ade02bc31586e720525a5c8ab902d115e21f46ac81b106ee42f42268e5a9ab3485c7b38d5886ef06dc1bb829d054a49d2838c02b27c94126ac58ba29e3f4414aa8927e801f05ac2b192132aca003a786c56d09c65354ae383c312eb25d4630488f8ada05ac447812b15922cba138c2712c1d360e84896d6835f24ec9c6878b0c5a06ba418d21509ca2cbc7de88309adf0d0c11f87a32892139c04480ad170232e497988209a430b84650c2c5170f075c8e44b13a89247240568b8092eb090c65c487d8c56159c96c90670ce219b443e49718c5a382a44ad6bf1a424c12422c4552416226c33c884490fb08fc8f589f124c62e8a414c4e5271a485c31695ca8a1708fc705863706e9060e285804f20e1027e04f8ab31052377c020809f169a267c34793cf12ea4fa430f8b27059e060c52a82a9141d20a6020809f169a267c4148b8b15e251ac5c194050de604742b99233170d20a604f8ab30082027c5a6899f10fa2bc46ef910b1fde2c9c167880d0f36200c3b7882905c254dc8e48a5490fb20a4a82863b04cd20a608e8127243e2e0a2bcc5f1143d075616a81d4835f20b4a0d409f8af206bc31082cd013e21f441494b9160121f6341946712f106be04f8cfb035d15e62bc809f0c4221f40d7488d8aee1aa243ed21f023a1c2c90f811d0aca138cab7909310fa346a0d7d3cf1bbe06ba2bcc621013e0b349e785e50af206bc8a891430bce17bc5cf8b6f1e1a4ce20d7c5e50d0629ec349970b0bde06bc55545798bca1a0c4bc8693228a17bc4cc81af86aa3c7c99c409f80822a7404f8993024206bc5ae853523a6223457486251bbe291c96d8ca1162506be0208993153a048404f868b243e06b444a9341025a18a45898027021a35bc83e90ae813f15e4020899316a62a7409388e92816360c44a91ad289218a43d181af002e027c33d939113e257e485a48958082291c312870b1bbe541457445798082264c2bc8b12869b016c1a64579953a0b244b88b5283070d0c347910b112a4fa4401834f054e1ce4999827f02a2060a0d7d449235a48648f587a31042004c0d781732d7a27c42bc8457209147268f594830f4543a62d18ad4a12359dcb68507f8c5247e2786c62d06aa20d268dcddf1a353866a0590e899f718845594991a38247ea0eac5ab03a925de2b192ee8e8f086c3a344e78b524722030c4e700c124262719090916f1884a72432f865e479a426c569033120e69b88838908b21344224747891a2642127c24f0e8d035e06880d6865b022c196482181ee33ea354c55f2e0248ca2bdc2f9061d0ba6976910e80cf14ac35440418082019c6ef85e50d4e5a7c9b682e90d1e22dc2f884a5942e4d944bb40678082377c0ae86a7104218a42f2958d27c6019c337866b0cda5a7c15a928b094a15ec30d903d08b6177c01591129043057402086fd1042242470c85f126c938662f889f51e1a285a484c15d0082179435394491c32472cb4f957f26d901060208909272a442c401876f104250b45938fbba20a047473d490982ba18a49bf804122162004808868f116e50b44848b830a4e4f3c83f8b872d7e18f47dd48b794462e3445b5395808205749c7c6290f4651249f18089015237545d189f10cf6174c0b39218a6ff057437e8821279e3e363109503170515ee45785691f1a15ea020c82126fe010434793cf171a14d431089832c5e267a650c23f235a38649a08013002e2cbc9c8867b19424862020d37f0d1e4444410815d0d4e4d949c787a32dfa46b470c934128920c6400a801700822cbc8899391199e168c2fd5391a41627c422d538f971a18844cf946b17054dfe0ae86fd104250b44cf8b830a5e1aa2357c6af10161f6c48546fd8d161bf26eac23f1136329477b84a91ba94a2e2b4834704ca066c87e8d5880cf0c640335257869e18b477b4821a4ae2082923c62920fd2086a168ab28dfb18a494542cd9bbe4f3a0aec15d1bbe1bf20aed37f0dfa4e24353936d0bca0ba40ae868f0d4e168c9b685e50d061a841f88f9b26721f0c2ef92590c5a59dc410932d0d820d3c57b877712fa532416689f482bb1a9c9b685e51f36057499c86372d5e15fc923415d8d4e17949b6815d05d30fc43e1884082bb1a9c92c86831026404436087770d1e1a9c2d1936d0bca1a841f893390f86177c31696770dba0d3c4be82e9288a5324aee815ca71317c44e4537f8d4e5a7c37e537394723d5c52053718116023c2ab4e8586924d12184c13f061126964d290a49a4318b4b204d0d9d0a34846865277840e0c3a923c8af098a48c2228c67908a1489e2b6812b033d477e69d802d0cfa0fd4291508f89c64874ae38f53211d20d634188348407080c9444b6b96d6)) (q (ReplayFast.packedGroup 6 0x5bac98784eb0ba65a7c2fd95c7060610ec70640a18a8e497416783e12dfa0d7c1a080a1057a05b436586c3239e529c0f18ae300820e5c23a80ff090905b6b7e85a3057a02840b6854724ba090c0f180410c4e459c35182cf0cfe0f84a36835f068234ec0f180410d46152c243d5550156429c24342bda15602842d186a30a8e4974121822d059e0f84b7e946d057a1b14361867f0986429c2a88189090e05bc302c12b168915469888130898751b416785a30d460af4361867f01421b148e7816d06be130c2a5d40d23860c3c2ea8520898751b416785a30d86028436291cf0a8e497412183e10682058c571819f013a2a2215ec5a30d46151c92e90ab057a17949b684c3262618149dc44c3a1565bf4a4981e318110af61a0835f28da5bf4a5380a102da168c351925d04860b3c1f090ab057a50340b994d9201e0c3c00980290cfe4054365843b239e17245fb42bd86820d7cb7e94a70142168c16783e1057a189c8b3902902be029417292e0857b42ac2d1925d045a0b3cb7e824ba62205ba050d25d04825bf41af834101420af41cb844702da168c351946d02a20b3cb7e90ab0d861b9c33f84db0496130c6ef910b10061f4c2a1854b2e32297a2a5c543279e244c31193151462518c52b44c38b46244c21d854b0986150a2a5ca63158a26c4311812129760602261c7d90e821f54842818112de2564a3b894e849751b416785a324ba0f84b7e80a10c2242ac0b18869262208b40f1804102df068c9e98a2b292629ac155825a81434974308860b02da168c351854704820b3c1f096fd28da0d7c1a090ab019a03440b786c30dce19fc1d988712bda403c4ba80a1216a2db4300936d1fa505be06880cd24ba184416783e128da0d7c1a086d70cde1a2c0f1824b281a05cc0b780290b0a116c8a784c316f20e5c23a904a84970344066834102ce057c23a8de701fe067ca1381332b86092a0b7c0cd29b21a2c98a8bea82db168c351925d059e5bf4a36835f21565bac81b816f02da11543088e890aa219fc0f1809f087604c45f5416d89d651b40b686a3059e168c81b96eb0a8e497412083e12dfa0d7c1a090ab0aa619fc36586c303c604c41cb84751696121404f843b0a93524c5f14547a8da0b3c3fb85470a92152c71286a30b46402a712c6cd2dfa1fdcb75855f06821b1c18890ab0bf65a7c0f18131013e10eca498e248fef1b1c1af8341295a0e5c92e82412dfa0af407d86d10d9a420c89a9651252e0a9c45490ab27a60b3c0f18f9b00822b94a5886a30b4619fcaf691cf0c5a52cc2f287f6a96752cc2ea8442a9670fc4b0954b1a1565a7c2fd934b1e5552b61a0835f28da5bf436394a70d9a0b3c1f08173201e004c01490e90d4a24aaa53d12f072d524e51596a714d5523631195249cb71b04a469110820b041472d54878ada0cd2173c69705ce56fc85054858a52426aa40c1d7008144362f582ab03ee4434a64491586b22452a3fc34f24e951d6838939085870a34161825a9d433a84a3a52778d0e2aaa33ac67d0cea49daa3aca010556291aa32c6770cfa35241788522a8c30d0c11f919c95f70c4c34f831c8af719cc33d857b2c312bde57b8afb0a522c0aa2fc1c72bd533f633f905b022e33f2a2cc285042a07e2a2ac6a52b41514e38787ab1e6a16b42fd537b8d8a4deaa23c5e52ccd002e0dd800b042a5bd2a21c9eb2a5e287a9fdd3fb033d46d65008a9d03b2291a835c51f0a4213ac83551798dca057a82ac6c90d8a0aec3988b6504f93eb652d948715750afe20091b5057d2b2e56591449edf486433d920a9e7b0abc7d64d59a2f2581a565c3450ac6189c22a8d591ede3cf4337867920764152427c687109d0fde02d83f704fd2afe5658529157d285629a852f142916562bb855d0b29425e8ba926a88e7200c40087d320222252101d29f0406425a238c47108e52c3e58795f0a88308e413e4953855e254a898c0e3226150eeb3b93b104e92de60098b78a8730ecc22d542da2923dc403d542bad0601eaa04cb450a114feead69672a7eb128c31c52a58d8e4a923fcc7f90bc5452e257914a9e63377c1b84ea1855e0ab44e445818b023c9479886451de9129e253858482fb05f475053f3a53e579419b43098d4a2e6c184802ca13b15cc84e8860a7d31584496509ba13648d23f8c5710fe1426e84d886096d348ec25c8b68a12342449c5411b85a6046a9f3c62314694f962b084552c95409626e92a7103a40941db972ca72715cc9c952a98c4617ac31792a8a7c7188c954d2a92a49495692a9356a7b315cc5b953d58d0a1a1c55d4febabf23faa9d3d61d0a3d4e561db9308a6ff137494d5371a7161ee41db844727e94c6e2b88520a0bb136cb874e35a636133a182c69f0d12417418247819afe1e041298e34a6df056c93f4ae596da2b941e785931c9f133c7f14cc19c9e33029a0c4cf1cb14cce36286d307354c86990877e959315b40958ac916294c8609583cb16294c161a4836707290ed62d183f508a60f141da52efa3060f4c2845275859e47aa4b9c5a912e54026313921708aa4022934cae324e90366b7980d8a44f08f441c4cbf81fa1222276c4ed005929b611d96c2879302a491340ad815a0f245364b9d86be4ed23bfcb9d197d05d63bf817524d14bb61ea8f792aa94b66412928b8ede1e0c78f52138ade02ac9ec5091815e) (q (ReplayFast.packedGroup 6 0x24149818167140a29649a9938b2426496c5bd948f0a022dc21abd2770f7a1e4c9ba8a0484b72aac12d861f2d1a37fc1ab8b1f1e420d0c5aa8b7c86af37fcb4682b186a618ec599899884b749dc3de879304b6578458f425b84b60d3c55588f727e1096e7908b7d288e0b3c40b8f2116fa42ac5a382e311ea23e493a8a4f055a49dc555934f0dde1ef414686330c5e18c43ab879306ae0ac438e8a0521963744aef931f04b53c86167868f1bbe0d7c40b911086bf377c34786ab10024044341834f06be0dc49e88b470c5a2dec1468e0b149d205e8f5968c8a970d4c2a58a4f140a5704555454b8c02152c2b2969b102e28122a5c62900b65082033c06717310cb6196854a9e3b25c4a0d44f98f8e1f4c27c4f1ba17e506a3adc62d27c50ed634584e3076a43a22bac4e326410706360878b169e57fc917857503821d6a788c4fb175d3c3634388198c46206277ad58b0da248da62bc62318ad3b9e2eb82f51e21136602c84d89d4b44c439880ff235e2d94a4f4cbfa63201ecb138cbe95b71b9456d4e89863a4a1252eca35024a29724afd69312bd3936a498e989c670d1c9214e258f1e528a3f8d2312d5e12c43f84e238aca0cd270cd241096259e26e0d30909ca2cbc27f966e9b73159cb714d09abf24552663d677218609da656c1270a9d086610c8c9a98c336e46e0821719592fde34a94da965718943774ae39f26350a50ad6a313d5248ea498c2690df0184817482987e21a84b2b91888d5b2b8c705443b887643722e7c19b2aca162e07c8a1486c302d49fd4237868208dc1b0833a88e71374239452f89ca243441492010ba513fe024810b031204b227dc1f71db10f867118e33042e331a1bbc62306ee28cc1bb83e119f513e626e8f6a87c30ddc55d852f0d1e481c401880b0f8e1f6c1f093150d5a13ec27f8ac309b60edc90d858b158d0f86297920710061f4c3e3868f114e0d2c05783e11586206c984862d076e2c5c82e84f887c314bc35684dd12450dde7128f8d07c234241bb8e19023a4c542d2c5a5240e075c401878303390dde1f08d091c4a3e34353861f0a6e36142b385cf18c2419c4ef90af1bbe191c37b8377098e04c45f845cf9c4a016c7c68d850ace0f8468486a706f20d4c2a88b2b02624c542e743e19c4a3e341f085371b0a21bc43e8c6117ee02b4a818b6e97ef08fc2738343170232e41a78b2b1ade142c0eb8bf687c3389411f8f8d2a061a3c903880d0f360f844828f211c990f8698a83e127ee028416781d723923182726cf8d24b6389270cc9291c324b6a712c6232a06296a0cec56f069602bc0ce89049a13540c5964b2b9bbe2caa630ca9d2a062d4a5fbc69117ee4a8c3558b0527b620025fbc5e70c92346c8be8b5e827b345409e4bebae162b3a5cec0a904f52d562b39420968b353c10d8f9c967751bca164b2b9e62442c406879b2de1280e3439260939b2734674483d86aa536a243ca03090e0aec75081e3063a3d248da883d07052b962b38569013d121e50185f1140217c42434a038576078c5019493063a3d22545c021004e2a2a55ec9ed1df12a26189880e946310ac5874a1589024a3491f4811893e10b4408413da07a146206cc13d0076119c06c497ba57641f24b7c727029d256689191bc929f1eac1f2493b97ee1b5a1a8c351220224ea40dc0af2612243422a862b271a276430c86790cf619b433982392cde206c6848ea4833b067411694288fab05ac11f87d492572a0cae9802c921b05a4279966e90d318a41a5827f22ca02a49134835929204844ea4705883e1c12186cb9b0619206e2b787b916aa154a3fbd0850f320b8412a83828fab22849df478da742580c30c47818d8e36ca31dd25b023a44143b6876f21de1e4c59591868aa30d4c05785510f261dbc3c19105283249fa2a8d119054e393458581512e7d153e3428abc865b0d1c8f5823f1dee226c273833b095240fc196454b868e18a411f8ef7113612a496b903f210d130631584c123ce497a2a3c62923d608fc33d928884bf188c15594c903b2097a261c81902462cea243cddf13d60d5431d890d0c8620d2138c27103c50f864d38af923a62aea1aed19315c50af64bd863f2af9092e2a7966282df1e0499e416d802a46a2088c11102da33dc2028cf882db10242068f2282233c6c679841f1e3902860b68ddf01425bf485585fb03c63b4c050834124ba090c16793f306be206c352946d0a8e05b4b7e81e30082189c85580a10bf605bcafe83411bbe497412182cf27e60f841af831f06f22e744328ee71bbe3c440888ddf05c60a3c125835d03563cbc77a8511042a1e84ae38a151e55092e6ef82e30f1a1d3ca2c8ef482df05b46ef8c2082db0284b7e90ab02da5a7c2fd81e3292630ca0b6d25d059e08b4b7e90ab02da189c304824a82db51b41af834124ba090c16780a127e61a94187816d281a24aca6e854707c242acafe886502de184c33f93111512144c85482bd033e555424e84c2857b59cc2fd8719145505be1a0925d04860b3c05093f30a8e1b5cafe946d06be1a94187816d281a09041f090ab02de19fc9888a890c2a144c24393f509864fec7a090a70579130e8a4804d057b10f4572416fa8da0d7c1a0925d04860b3c05093f30d4a0c3ca0694dd0a8e08b41f096fd215631840b78f0d26f905b616780a10d4a24ac2a383e12156) (ReplayFast.packedGroup 6 0xd24855868927f60cc48bc4ab1869244bc89a80fb27f61edc81f8b650da2415a551c1e321562bac8979135161e4a5c0a18e7b22a610f253ac43107de2bac81f8d7a94e7078c8938b692ab2465c2779673087a4d9c5754a718dca1a7435c90ab0ad222bcb3e96af246215dc3fa85fd03c615fc7a5842d0f1a0fb4aac942715d619e49d147fb8852561a266c62f121e1b9434e86b90bca29c426687f5158e14a42648e7b15611fd61a490ab0ad248c40cc8f4b0b7b470458744cd921e29c40fb85ad16ee1b9434e86b9215616f42b488af2cfa5abc91884cd0bfa078c2bf84c51dd20a6467545bd8bca1a7456385330a5213245588aa316f65352264c1f70d3212e426494ef0cca1fd43fd877d0fc61f6c17585bd02720f6c98d858e94e31b9434e86b90bca42ac53986950c421fc456385330a5229c45be8a74973b3e0c5c2c1f714f52df6a6a84e32ae22dee2148b6896ef42acb9993b122f12dce884927c96e3386c71084111c3d2d6eacd948c86635ccc8b9856f0ac61b445ad90c503aa4d0c8408331032a50e405a80f9013a566421e85a907ad2d6e5ad934296df0c6498a8e48967b2cf47fd8221043638425a3cb472a252da62719558938f543c4e34b478a5254a48a049cd939a39924ebccff13ae39ca592cecf19ce052c6fa4b1f975626cc7d98b0095b73c5c56d8cf695df4e5c84b922495b7106478a40ed95b603c40768c9695b733dc0748dac88bf369c6d6845f1b552b4e6b8930d1cb1153e092854e955743fc59c4a8b8b9a4eaa527cdcd01e603ac654475d858e1d749674a4da396012409881752631289e1a59242940b076474c49998c46280a4c5c68727e23a6436082a703ae1e2c7c3827692e714cc2968b98906b20d40918125127d24ce90e86c721751aee35d92ce8e3b157438e43fd8dc62b6a06cc3fd01b124860098a8a92130d2c5ce48fb8246521247cc629288123de9d5943a87930d2c1e448f58b4625ca43ec6fd10f9223e1a2888e88a319cc22848c389ca4b1205bc0f9016d169e2d38f88915718d48c2481d8d42477a40bc5a320bd1e363738f72899b010c26647578c52289a38ed2af262d13262f584c889d30d242744715993a2422228c66d08a118c64c58b848c07188c8fa459d9b0a4d2a1f4c5a907d1152e2d186028a030fec52644ad80a624821f6c6e70d16327446196891b26434c1f683190d3a4a0c7aa936888fb188c49941058dca15a408243b5a43a1b1c3f2435f8c421a0c72d4351806a2c94a2c42b18d0e4b7c0ec93fc84b7377c88541afa21205ca032c1af168e096c577806521562df2032c68f05622dbc555835100ca2c7a1a8c25b1e422bba158c1af168e096c57790ab16fa1a3c6ef86ab10060ac4272927706a21ef42b892171bfd0ac65b982b10ae2096c57781af168e42ac5be835189c6096c57781af168e2aac93b88fb0d1e377c355941310062dec0508b1f215e1ef408e8dff1f7a0ed2158c25b15de06bc5a382b116fa1a3c6ef86ab10161f6c352835116ee380c91a435189c6487c0d696af20ea1472158c25b15de06bc8558b4684b706bc5a382e30b3a2df4372825b0ae20ac41af82b106a226642b6825b0ae22aac9d69359163e05441ac95570b890d7e9ec8e7516ed0d4655593c505620b8c2ce8b7d035e2d1cb468dff068e5b32158c2e30b3a2df40d78b4715560b1c5b7835105622c7c1af8999115623f42e2968d1bfe056c9f48b7286bf06bc5a38aab16de096c171859d16fa1b94344835f16ee4f64742861f2a690d7e0d78b4704b60d5e2b896ae85632dbc12d8571035e2d1c55582c705610d465b7825b0ae206bc5a38aab058e0d6458f82b1856223f44cc835f2d5e2dda158c1af168e0d0412d82e30b3a2df4b468dff06a24fa4731425b95560b1c34b825b13320ac45b7935d11fa1db4b46901127be428436d9257163d0ac60d78b4704b60b8c2ce8b7d24ee0ac458f834106ae1ddcb668dff0d810d5e7718aaa85632aac12d899927be20943b792d084b70b8c2ce8b7d035e2d1c555834904b62ddc2b482b106ae2c7c1ac92d927bd0d5e91885690dca1a24afe833508fa5352158c25b16ee06bc5a3834905c616745be8aab16de0d44a9a425b85c62aac93b825b163e4f7c412876f0f065114a38811d03ae1ef4b46819d1bfd096e2c381af168e0b8c2ce8b7d0dca1a24b288dff16d2096c294948716dd096e93b881c835f28141588b7704b62bbc0d783572b5e26641afc57123fa4f621abcaab02f61bcca0293d9023a48cc45542b184b616745be8aef06aa06bc158969b051a293c1a183512c6a28121a8c61f16aa37fa158caab0aca096c2ce8b7d0dc61a245778355035e0b1c5028da920fe293a12dc25b056106be0d78b1f06a212b44cc4351963e0d4c5998aaa835f2c7c37b8aef035e0d441af8b7686a30d4c379906127b21c54b4d41af8c3e5a346ff835113320d5c5bd85a3035e2dcc7518b7700b62d521a8cdff2d1a59f45bb8a05055e56bc1a893d8895b0d4c2568b7d0d1e377c355880d0f362b4a256c2b12cfa293c5028dd11e7a2aaa1afc54b2ccd0d5e1a9935314090ac655583570c3e5a346ff835f05622c7a1afc37911f60b3c1a1884524ea08fc90c93290f1a0da41af84e716fa1a2434f8501281a51848078523004e004c72b84ac8a0308fc2739275069e0b3c90c837911f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32d49c1826a80db470409887750f9a1dcc37c8d7f010217941fd806d1bee085c10d8157096210b421981a103ee25e40f485b50ca906868e089b9160a07a43da8e010caa07cc884849b0342050a0abcdf700da01ac02c84bf087a0edc0fa89b9173e2c140f4817d09fa07cc0f7815683eb01b4035805903ea07dc0f8897915f207a40be84fd02af123426f81571bd912fe21485170b322c7c78c8b9f16622be21f5c00902620fac5874469996e085c70943eb801204c401e86e509b61f9434e90ab22923cfc21c84311afe1324196833183c60fac25f432d9afe091c47b84e90b1609ae4dc81f712f108de0139109041e2cf202ac009007a136c02a82370dca1f94218832d21564b9c2348131070e2cf48848330846f42ac97383410d3a1a242648237065a0e1c1b1826b0f45162e0f48e011cd205f202ad0ab25ce11a409886e50fca1a740f18055070e2cf48a48f3f087210c46bf858b09920faa2c5c1e3097f3fc42c543eb83d2236c70084bf02f9015637290ab068204c466f8055067225f48e094a707d60e5a02accdf25ce1b940f18131215611a41a087e50d3a1a2433e82d700aa561c19d84310b7909ae88490c92b0e148433e84eb238641e48d3926b03ce09ac022843d094240ec9ce44c9a38213222c5ce211c3e386c25f8e1c89935c7429043eba26a0a4c6f38b0e80ab19f433d82d705aa561c218842907d62cf4666847500a911a680381cd2e6625f201ec009023a00f49129314807b002498a90ab0d3a136c37287e5085210cc21b800908d204741fd868909c6464490e83cb2982561c28f847702064704b2684c90b16052c01e8595ae2233aa01ec03d023a08bc54b8cf519e6017cb2483a10b761ea42ca8d248b77017cb2483a123b21ea464d8595837600322c5c03d15d65c44504858b042e32ac6b38d6d23b235c22c5cf7f1ef63df48ec8dbe899304745924469823a442498a84e30ff648921fcc4eb201d0fb627795aa85d73d4c09883f92bc6138c69342df96d204c2125ce2f1c621044715409dac4e4c3428640098012243c04e410582261fa204ec6e522be1a7435c94870b4602741a4810504962c3c98c807b24ce1edc368823320d5092e372869d0d72168c125834921561a248e082eb033219fc3688563022609c6119958684970d248d985a30dca1a7435c915f21561a242c58e330c52158c1199127161e47049c8834908d2028c125845b0c6a43b486396d0849718a42d191cf14de186c31a91ab218d08ce2d185c7207a1852082c6e522be521c2d1809d099e0474032923b00de0b7a04ec349215615a4b5792310afa5084082809d09a6173c862942701f2092c19982330c390026004827109b50b7e4b98ad284e3243c1f6827103b229a416f967d17550b7e37290ab0d3a1ae40c983ed121e2e7c5c78125097214a416f909d174d0b7e1f6890f04e2076453481d71262491a138c6e521561a7435c8193173e2e3c3108125160a0b1c16f87750f9a1f6c1388bab0a52224c74c91e5174e542c59f42718dca42ac34e86b9032624c41a486890ad25abc91887f50b2a1324138857f1e9610b4262942721a633ac49c93a2890345249fd43ed959a1b948af834900ca01bc2dd856f24ce0fb424092311ae212ec56343eda15614b42998abb158e0fb49cb4481a5ce0d242b7926700ca01bc37286890572494c0f18a330902344c1558cab1a7e093479982931a6516ee34e86b922be0194a438ab3079e2aec25b852d0776357c7a58fe28b17499c3688b3a801300242d684db8dca1a7492244c9ae664daa04ec57d069215a49189421239a134c04e858a85d713bc37290ab0a26050c89791148013002497f92e7099242ac0c989270d6a179452d8a3903ee16ec3b6890f14aa3e6c26d866305d5136e8558a390d32049426d45bba156064c4938a392846296a26dc62f0fe2299429486ff29dd0bae16386990ef21e9478782eb0b76136c09c9016924f1a1c95444e99c5e35fc7168e691c55132685592ff0326179400484e914e218bc34c8927170618843f884c91731249e06d834f14e20d642d681252a7a59f42b189270a5229d459a8a73164d29d666f8a74924f249c59c8a759baa151c0c7823694e712e484e4a718dca1a2415c44e98c5e42ac372868909d20ae457844e98d2a42ac31087f1160253bca4a87f2899b45248b5827e8663432458741938d3a2df2004c4cd0c5e243c2d68b770dca1a7435c83490bfa0cc4a9e86290ac615b40048193284e465c2748b7304fd13a631486e50d3a1ae48559103056a579c2749559087a19e455844e987de29d408f9598801354f42b186290dca1a7435c85fd121e29c41f78a75207a4aec88495990ba6012c27482b7056a00246db44e9935a13a2538d53d0ada158c31486e50d3a1ae42fe8a71121e42ac8938a7315462bac88491a32b0e10f4af3867921322ac69fa8614954729cc97390ab0d3a449ca9e856d0ac618a437286b90bfa243c1a48387056a2c3c2a391c108d2431c054928907ae40d4a084a73aa7a158c314834925ce42ac8a48a73070e03ec15a8195209a151c8e0801316d529ce13f804527010cc6372869d0d7216b42fe8b77099a29c4317890f069242ac0f18a75224e29cc5518f3f22925354558911527f606548bc83310da2470487e80e31272463c5ce43318dca1ae48a481e30bfa) (ReplayFast.packedGroup 6 0x34a40df8391001e0d240b6400f9a5206fc1c89333198e34a40df8f4f07361b9c0f692a507220d3c0f9800f007a46cc150933303de072cb3993fb06c2361401380f52baa5534810836311562d5a0e5cf4f03ea010c094877f039e072c1c6928883eb4c640fa403d949a00f40fad43d2be9003e0df8d290722003c0b6c16d24e5003e0f681bf1a520e441a7839b0dce0474004800f158e07d4581400f9a5206fc8d981ed254a0e441a7839b03e65aa408e8009043229fc311822f15fe424caa182c90ae2003c570422f8ae6550a10cc11d03da002434b875d27ce08641174235959605ac831422fa1420b9c412865d0f79086602185710ae614845628a9b09d65ac499841f3823a00240f98a3b146a07d634b875c83e71b9c51c8a6514663ae4469403d807a027a0f7cd29037e19dc338867d26460e420dfc0090631064ea2991bc82eb470cae394370a0d04165d18338816331840588c99043e36c2058c22504310266b3b93b104ed01b62408130807714cca194009801200ec036809921561b9434e86b901624e5c50b809921561b9434e86b901624e5c41a810527d227ac50f86bb2a5e14b451184cb00c904168559363020902c634e868902620b7c2719191117a0f340ab85c12d210266372869d0d7242ac05881bf0a6601948af9365013204747a9813105be07bc21884292496579c0fa84b903260474a5d818701223a6a04cc0b126ca42ac0ba822f0d3a1b9435c80b1037e14cc032915f26ca14a434385e5013214cc03293650d0e489421496ff298106fe05890ab03e606fa117c4b903eb54144f241f3a6ca12e44a393c513c906fe0df80b083df0b7c2168156837f1a1c9b28ef2832754144a04175824225320abc2eb05bd02c60588a232156055c9418a1682af1b947118a16816342ac9b289eb22862532036c03b001201b448780b121564d94082d53513d502c685586e501621a7435c8b9913ce282c3fa86212ad902c634e86b90326521a036c03b001201b448790ab0dca1a7435c819322be17949b280b10a52282c25c8a190d0e512a058c6e50d3a1ae49b290ab032602c425c8a0b2a6a2792058d36501621a7485595b90ae2510c2b1899110a502c6372869d0d724d94855819322be1a1c2f28099a8962862036c00900da243c03285330b0e1b94a4383cf2c02282c25a8e4e80db002401d890f00da049427a80650a6642ac4f282c72c024b1a036c12509ea019429985870dca1a7435c85e52156117425a83bb26f21f2c3d8842507b6449c03683d1268101b6032845d0b0e133caca403b93b6002601d86e50d361ae42fb80092156019403680990a8a589c03d930d00f251bc10080cf002a2dc4105824b042a38f471c84111c750266372869b0d7217dc03290ab223e1a2404c8ea90162138c28e8b0f020a01bcb488051009206b445e9663099e006c5c5923b0a6635c2082d5bb060502c604c8131161d026603686e50d361ae42fb806521561a248e080990262055c0ba8567125a078c738859b234a004c08280b10b8608bc0378ff1196505d6372869b0d7201b404c85f7026201944b98e0882af17dc03283cf02ae133c91d806f1985055e34d911f0bee1a240ab8517234a15f41f68cc12212134c2e180ff1679055e34485992d16050c27781131022500204cc06d0dca1a6c35c85f72156447cb5c86d10ad6157c04c823316d10266b5c855f0aca15ac36a84e321564704372922525de2bbc8ba95c5009a469479d822f07c226cc2b989ae80db1b9434d86b90bee42ac08e9315272e489490e923309c65714368827080ab56ec5c082d8807b04c402181748077136c00486e521561a743f2803d00aa46440ab8b6902da1ffc218820f00da42ac26d869d0dca1f9402a84e3007a055c5b484292362026401d415583b2295204cd1c11faa1472036c0490b2900ee26d805523221b943f2869d2156002401e815716d210a49258f5307de116c0b6820f085a10c43ff83fb034200ec7668ec908ce117a01dd2e70012136c1fd86e500aa42ac8c8869d007a055c5b487e5086210a4216816d041e492c7a983ef08b606843ff84f5152e3b040768ecd1d223b246758ecb1b36122c01d8387073e49ec76383bd01320554036879e834313d40d0899f037e056654b8cf119d2336467b8c9719ea00ec02e81bb24f60e7c0ac86ea837f085c76d8d9d1d263b7c4e683bf0a2e3b920d0c01b042e3b6c6ce84651dbd055e27186e50fca1a748558689244a10a421b964d2b0e44245a48df480db017438b4055807a136c37287e5001242ac09883eb238201548a48f3f087210c403684db0dca1f9402a843108723cfc8a490ab07d647040048131007a0cb2036c3311afd015697390ab07d6470402a8009026200f434e8689022a01b40f18b3d070e44bc65e8143004e004c08195f71bee11a40df8157046a52d41174157995e085c6f7406d8d124b9c855869d07d600f40048131022a470402a86e509b6016c0ab838700da11d43d68091197a37dc0f781a108d20c846f641ef83de07cc1ac8b0483e744143ba873f03ee061c4bc406da15604c4344869d022a01b46fb81ef967e07dc56e41a1ab2e2a3a036d2e721561b94098805b02ae0e1c344869d022a47040368df7170a25b4b508a7c80db42ac37286890d3a04543f2806d2209055e1cb8237219101b68e0813100da)) (q (ReplayFast.packedGroup 6 0xb40b7850307460f0c9be93070a3e04b42578141132a028c0d084cf020204dc0d2c47b00c90406314867b0c2a186c4ca8261020106862bb8b928203133c080416f8086006c16882d30c5219ec30d808d005a56d41f983f52aed0566314812f0c3602340168f53078a4712097c08f2359010e073862900a2013c02481ad008646442b592b70912113c1fb404381ce006c028804f0c5219ec024924b00b609fc352804323621b1c85d86b905e20bbc17694552cc240f411984ab207e1852021c0e70036014402786290cf60124925805b04fe06b402180170022138c09795e70c2a05641f883ef252e17ec80941598d4a147c21e814105c904be00d82cf01ce0144027867b0256492c04f81ad0086005c1028159207a04ba0acc4cf0c5218540ee8ff70801039e91980e681db18a4374859326da21943008fbe81cf03b400d80e7079219ec2718fbd243e18a402d903d0c2a18b49128053079601346dd809f04fe0ed496a8593054e3fa432940ed81ce03b4029922481db039c076804d244904beb3195c928c9044630b89d30c3503b627180e71f7a006c1e4809f01da0564314805b11f209fc9128011059e1a9427183cb008e0814983851f02820bc45a5847a81db006c0ac82cf01ce0f24008921f05a60b4433d86290d4a016c2af858320722cbcb608fe7293a347413f8cb10dd1039e00d82d305a219ec314805b09c6039c93c802d025e2c741d1861b047203b42b691b70f022fd47c582d3059e4bdc91490bc81db006c16882d300b618a40739279005a04bc1d181590cf62c7430a80ed242a487c167809f1186044410241598d4a138cae88932822318a40ac813702210566b5b90e6826f4c647b88076825f006c168805b0c52039c93c940881db0f0c91240e780360b440f3401b8036487c98885a90b562104314805b09c655c49129183243a1b1c076813f24d649e404f802d0796133c98592c1100e039a076c01b09c6487cab89225262216a42d586a512aa23d40b783cb037d039e2c98f2480bb00b48d9812c803706dc35293110b5616a40f7812f03962104314805b09c6091c345897b214a49e43d0802f00a2010c02495c7025622f447c8fd70d8e04dc307861303da42ec8d780e7225603b40ac801b19ee085c770401b89c622f400d8d1f1db636740d08e691db9006e02e8217192e33fc66c801b19de0a440d2929082b33a447638d9b19ce3b2c7608ecd034a0a3c26c40ed952e03b47488ec71d9e339c7658ec11d923b5476681a5051e106424b800681db03b4171815903ea0194038843d0e06145c3a281f91dca3b6c7498d9d077e3b7a0fcc1bb03bd07d678b841f15b505666748cff19ea336467781bb092e4332073c4e3117a1a9417184f50a3e23d41fd82c101ce374c0d089cd13ae0a440fc874d21ae1c343808071192e006c0ac809683db027c18e8ed91df63b146768eff1b46085c2328a10836f1a9498881ef215607b41b381f4825f016c271868b025e1e8409581b683eb16a42d588410c52016c271868b12f649e43d081f500a2010c2ff8219857e01920f6d0ab03de1a9498885ab0b52072c420862900b6138c34581ed028207d44bd930d0bfe49e43d08051025622f492582bf008208165ba8aaf1642192c4cd41f5908218a402d84e30d1625ec93c87a10aea0f2c02181b7196217ec1f7844083db1a9402d81ec83df4c442d588410c521a9402d813f025200f40f686a50e2907b618790d92149072e314805b09c61a2c7c29219047e042c27f8de91fad06fe34587a1265653820dbc629025e3d4c6f48fed025905be01e86a5027e28c4b2b403d89de04fc1698021004e1a940b79657229e10a401e88d52cce06dc3738131078e140c9a391090f1a01041b2830f0ffa524cb4f8ed2836f05bc09f86a52cae10a401e966709de453c09f82d3004e1a947448cd4807b05bc09f86a52cae10a421380210026009c01e84ef229e147408581310d16140c0e595cf027e1a94b2b81ed05a6009c22881b7037e0c3a0dbc1b7070a181c8ad41ed89de04fc01480130042009cae78309070e15ea0e5c68b027e008400986a5004e00f4277914f05a6573c0e581b71d121f94364918d22b61604309833d2241072e34595cf0d4a04fc277914f004e595c169830f0af606feac2858082df13bc014801300423de4ae2868b0ad643a4847416d842e3d82064cb970a522e9201ec3ef2cae13b428f400f807a072c0078d29037e3d3c0049677229243540b681ed03de3d4479f80c9019e03349528fd90f1a4c545b781f502de4e220f7c1bf229234a41c892a5266649cc2448015230107b68a4962704024dec1cd416d9b120f1cb13403d801e06fc694803d03da082c93980d5073205b20f6c00f246634a4b3b81bf002a00ac0e7904d01a2116c999861a807b34a47a79677229209d400481bf008207b40e5800f007a00540118205209a01e406692a506c21e340fa403d80123d3c69481bf001e59dc8a48275008207bc0e5820b24e6033c1c98f510dce286c01e8af70c622afc84c8f4504bd07d698a843b1c6e391470b825314cd07ce5f486d683df3914aea8a5c807b297401e41ed841e084400a967483970d1c1a486f5001e06fc7a781cb002a009c82680cd25a6050c6c08ff11eba385c0a38e76839734a40df9273072105b628680471c0900f65338e44801f) (ReplayFast.packedGroup 6 0x1b8c90e8c9d0322062c2d09033152d05d69db878702e7065c301415988da56f20abc9f10c5208fc824412fab1a19c48f541138f0a4eda083c009126904163e092b88203172479440f58d4e000a076c56f0c4e345c24480ab025d039e353848681a72fc45f3864517f102ce3118a328117478c41940558116023c0018061243606b490f8c9d0036016c271868b01661a842d1884102260152059cc9d0006022c2378021011e0184012921b035a487c00d805b0bf2201c2cc857f29b21cb4450831b1a5a3ea2045c0030c56487c01280210036022c04480a7016615f42bf80e513fa29bc33981568167000c64e847f0b31022e001862b00b61594345848520761594001862b090a06b464e80210036138c4ce93af0c56152c956861b047a21ba001c01b062a000a02bc1c903cd000e001802100ae019401094a5193a133c0458f0080af000c01080571e020194045c08b1dfa1014781408b9e0201dc77d84111e0501de1d194a280af008402b8efd1eaa133a02bc02100ae133c00180250042006c02d8c9d035a3c0cae2968b02e6332c676840d0dee1cd49264057a37e133a001d21f00ae0094010801b09c6489491995c500ee000c0b980d30a4202cc04540d380424894ae2923309c6006c02b921f00ee000c0a140b3a5e60e8c81e849f07a6014c04f80b3113627b2059cda51e1626da001c0e12a5a4c9404591c1063636046fe8f011e0a368c74b80031dfd022e29084170a3901de00d8077036a0c6c6fe8f03028e399a03bd21f2466138c283922508ee1b442c290f5095601dc49c861480ef006c01092252b8a469202bc0252396006c02b80b3019a01dc8698d2a80ef006c18d405780360c6c90f80250042006c8e5805700ca101c96680f904e5015e8e595c523b603340a1935e804b00942b6805b01160662012c05d0036009418c80ec804b006c012868b0042022c02e805b0ada138c5648077265e18a4094854b01a6015c35080e70f1e2ae492340ed80360084045805d00b615b42718ac900ee4cbc01286290252152c99386f70bd21f3c2fc8d4c81cf006c02d84e30d161a84420811305b1034e18d80d301ce278c29b8d4b00de2782073c36f06363be2069c31b0409015e27180d3108e22bc95688730d423f7a012c4e3265e04a402e805b01162b242b680210036039c91b8ca3004a2dfc09b827906c622bcb0d8f84804b138c997856d159201dc09480250746561c33b86a1258604142fc85210942015a073c05b27ae04dc1d195870cee590c063924c80ef01dc07a819a80bb53542b6921d0036138c34e9559074604a402d808b159200843458101020e017409b8de903a62414712408b8ada006c271868b0116470473d812b02520624076869d29aa147c1d18101005a37a436280e6825b03fc267862b1c69015e02b806481db006c096831901d904b673d8129011604ac2e98629003647043458c9d2aba04b411f823d05b200b40ac871d2ab63942096c01b238239ecaae86fd0252022c09585d300b618a40c4802109c641a430d8fb72bf22d9c28d88232d8615fc0d040ed9cf604a4045812b0ba61a2c02d856d248618a40c4801b2382138c37480ed20d2186c7eb8fb7056a21c48c786a120b62072076c68b00b615b492186e91cf604a4045812b0ba6008400d90fd047a0e440ac8261099e01040764113a0b616ac3ab41119c7e09da080c05b13120cd4010c1cb003604048c48829004e044c1e5868b0042395a080c12d03da072c1e583c32322006c2718629020255c409481110a9615d411e89d90c3612a481f91732b21040609686fd039607b47f483b72322006c27181b70abe1aa40ba875f088e06fc0808bac836f04b437e81cb07960f0c8c8801b00b6138c0db823f272232e433d867306c641b48e08fde836f072c0f683cb0786464427181f5036e027a0dfcfe90d22027c0eb81bf19f618840fc41f5959e26ec5d48b4103ea58c20f7d12d04fd04b60f7812d00b618a490f81cb07960f0c8c881290a9604442ba823d13b205bc30d84a9207e50d427f9068825b07bc90f81cb079604b4085810d003607b48c892191a5a08bc3ff809e845f2b3c5b089bb16662d02102c36f157907be0f691910036138c0f78acf25aa2c1c163909303eb04740909571137507be0f781f903ea1a445808bab058e179c2f0811d024255c44d941f58d2207d20fcd07315e2099c08e81212ae2267a0fac6210a6a515a0f7cac717d62acc29a86ae83db072c00d84e300121a7494086c7243a556421483130d7d072e91281cb29aa1ffa0e5d1b10d8e006c0fc92810036458c8d886d123224894a6a81f521623f5c80381f924963d4c0f6903d2cc6116caf381cb0a4107b6858809f03de07b407f881e83f307d48c8801b22c6489464e8009056e17ec40f933f088107d602d91b10da253548c892250d8e006c13f91cb016603348698d2b03ea00245a841f5a5020c6a0f7c315175e329c50884fb15e5072e0688072839300ac0b741bf8d8244443bb8d1b28e25c2a0b7c6290b5605ba088c6290046023406a8847102e04420dbc62903ce07240b7c23d022104de0168b812d8904062358b9081cf074c7eb4043958e4acc59c403d807a04b200dc04300360b4c07382d102022c74a6a812c8203006c33d82d105a6039c0218159059e18a4352805b09c6185430d808d0472))) (q (q (ReplayFast.packedGroup 6 0x21419e9451016a11246cf40b5803e0d141678337016a0bd40b79149161d02d60428eea8163007c0b58005159602fc1a28689016a1a7c1678b2901820cf41a782f304864d3484680c30162214442a885d0d0e189483040b18d12020c043808101261adc9a282bb0c16343a049c719012602c2061c563068a08d205ac01f000a2b2c05f807f018a02d45cc888711721a1452982ad293102d6061887510fe1a1c05a40c582d64bd41a284e5111e2b2468c872c8187021c04080850186188c30187670f82480c1ec8898818702040428172817f001400f887b11ca02fc4718acb11be189444b86870e4a48aa05fc8e5000a02fc43d40c1859e0d1403f8083010e158c0b58eb1067a090c3099565150d02fe44b8083010e02e678687d72421024e1499124803f0014041801f00ba21e4b1f8874803f001443d88c50106021400f405daa8e020404287630c05007e44b909503b2216a002c1050126030454b8081010e02146e3801f000a376caeb8db4800b021c0608081012600140618de4800b041402e801f0126030454b8179017e021c040908b1bb614840438081152e05e46c380851b8e55ac05c80c5010e02042d685d5000a36f2061c0bf0185041602e801f0126030405f8081010e02146e380e3152e038485e811924de1a24a178ddb020a183c9e44105810e020408240c1817e007c02e80c101c603842548373025a113c08b40c1817e007c02e809301825a040b093030e6205620b0c1172d01056685e80290216496c22d40c18d3a007c02e86110d120304902812d24de3cdc56b412d817e024c041808102b1030605f801f0c22024c1a58083010203042b79611025a05666ca8d990db2363a096c34b1fea2764049807f02c23f64016804f22ad030602e95ed207a500405fc05d01261a7405f80e1036206d454b8e6d07b902fe02e801f0126129c34e8689152e42f4937854d004e19fc2c28081010e038c25784ab0b460304497401f8126007c0418081010a058c927401f817e39b40498081010a007c1998d9e803f29b405f801f04824c0c14c8ef6803f059c04980bf0d12594400f938b24be01447a0401f80fe059c260801f0ade11bc09689ac803f189c03f801f25c102fe05f809302b20594049816f810202146cf4169973204945634165866606520acc09300ba0564a248ef70c1a51d20acc0930102021c042823f1b8d04166f280c38db2378a060cde1041a36f205fc05d012651240e4911680bb024c1a5856300ba05ac0cd405d80ba02fc04980c102ca05a4315834b00fe021c040808508aa4c2440d92e11b8e0a7c172823d098209fc83892ec8183115454b40bf8ac6024c1a5819b010e02fc04980811b5502fe438862902d201742b1809300fe03046e78239017d03068018563012618a40b4805d017e08f43098db30ac63f9c80195fb02d213ac0b282d9010225547ed8da2817f0d2c13e927d033d02d6082922a812702bc12380b9017e03040618083010e021405a809302b2239448189191672188491781c10f12196c8f741598106021c04080850315024e0498083010a08fc74a40b58126158c05a816f014602bc04180850faa05640cb81a11d563ad41348265053a585443441a180fe020c04284bb097223bc465922f0f1620b49e8892f1a3217dc8fd4197815e065c25c83531195065e1a586890106021c0428ebb1d5609b41328611268a3abc75f86431d661adc75e416f893a1d7a0acc083010a237c462862123da225a05ac093015202bc34489030c421f542b180b511ca01fc0418085167248bc3c5882d2b5224bc22c85a302b225dc541857115aa4f7c45c41598106021411e8c050d8102d6472807f0106021c60385590aae13cc2788571026e2d3c59c4093816a1b14049815902ca05a405180a90a96185430d823d132a20e20acc093015e091c0418087010202140ac816f0317062c3dd920311be232c4808961245d062e041808521de062c471922f119d062e3e88083010e48420b7c0b9017e03040618083010e239448189191672188460a81c082b3024c05a86c50152059c089c54b2415024e04980b510e21b1405480af02264a5441c84570a96071cafd411390e202bc0898871022f05e481e86890d3a1c4c291943901c23cda089c0af039202a403f816302ce4fe40164093816a1b1403f811301262492089c0a3015202bc3ea816302ce08fc3d186ad0392152c7f5409380fe02d4438849d0d8a028c05480af0696024c089849d0d8a00a41f48459074a42f40ac8265099a10f2049c0b5093a11e408b80290b5211641d590bd02f20564308816f263217f4049806482df4ffc35b93191a55056639889fa822f01fc05a8871093a1b1405480af0227044c4fd8117107244c422d4117814602bc0b789d902ca115c1ae903e8227063c054834b0d1208f413282390c2600b4a17901b022e19fc358869f0d361acc8038f6913c23c2a05ac18f0d12289a00bd67d020e11b40ac81132b7a05d400b818b016a2c3c21c9666816b0d14a5b8178802f0d1437d8197016a44cc91f8017034252dcaf341a18106021c74f4197925e020c04080851b1a2a5c81086111b1636642da85b11b2210b46cb41758ad259e20acc6e325ca044e4528159068a05d40928113119214b49068a1d119d05d61a28081010a065c470888102ea23320cbd4b70ad2) (ReplayFast.packedGroup 6 0x41bc93e40ab87f63a02045c52d00c9021e0a8875e810b20643e09202810715bc31384552322370448684e50fde0f146a09009071a24ac0e890de810308fc2d186ad02ae563a03fc11d033901768f5823f069e0dfc2cf401f89f24dc43ef91fe800b001400f880304b6020c002805d0102007c40186930d56179c497807f104a3c74444408380ba020400f87931611020642b8005003e200c2f8910a80ff007c401800500fe442c041808500ba00143478327003e1e4c397407f803e200c002805d115a442c412941b0f26190cabe401f80fe001412d808703ae03b408b94490f460204002805d06f202ac04f87d50152022c02e83790faa07241538343047e007c316829906ea19ec9058b67107a22c2055c05d06f235ba043c0870ede02fa045c7d3000a197c34980c0810f01fc12d8004810313d4076807f00ba0de40028081016a02c412d8d6e8103021c04187d323c203b43c180c480ff020403f80ab0e720094045408180fe1d8c02e8081010a180c43a407f8f0601fc05c40c382522e04568802c80ff01fc02e800506f2039a03fc05d101a1e6c3b7807f047e030c2738b130686211411f81d705c20b6c08e82c524324ca492d81ae818702ac02e800506f203d2055c911018603b43e9876f0e72020c043808123c204140eb8107023202ac8f982e11686212208cc845022f1e0c05c4107810e020c3e991e10f061ce402e83790102240444c93b723e6232c3ea8842820b021c04187d323c21e0c02e8379000a041404f89010faa232c9db8898820b021c04187d323c2246c05ac05d06f2115442288a5016a02bc585834b0f7223e48d740ed8ec60174040808501d9030e3b1805d0102021406180ed8c062222061c08701061f4c48891e108ba1e0c06281d70185031602e8379000a027c48d87d50171030e3b780bf114a00146ef835e803f01741bc8629047e3bdc3ea801e8183020c043854311690176002868f000a0174459886a816b1e0c39c808301024edc05a40bf917e51c445240b9914a4edc46b40b18fa61e0c0418087015602e49db80b081731f4c3c188cd276e02aa058d1e1119d02ae041808701550176473805d100602c4002880120221ecc3c1807f010e020445f86930182235c11f80bf01720d3c6ea812f015e2494901890681731b749e880b88183020c042832a817f212c40187d30ede1ce40028083010e020445291f328e224440eb86fd013e24944229211123502e631696d1125d02d68f9883a8163222431188030ec60204042825d055621aa055c89d23c2228a02ec05d11cd024e098868b2d2101764018783114a4edc05088d6800b041c055805d000a048444b40058156020c0408185020e017444b873f020e001402e8f0d10f50176002805d10ea0174055800501060204090817f0e7e1e649ba88508093428c88c4005800a012449a81070106021c055809311ca24640588b99016a1cec39b877d0fa215042a193bb0ae2197c333869d0036147445c8139244102d68f180aa816324640418087010247843ec874123e62b1a049c049123624d437180ab0d12020c043809300b6490c2b290231221024e05887d90e82016c3148935010602045aa809323e62262058c083010e478402d80938c5224d4371868924862d542b288fe803f4bcc9a14005809200140838083010e02c441f88492422024c3ec88370f361e2c00f82cf2abe47aa058c083010e478c39b87d12422246c024c10711ce020c04280490156478c39b90ef245e1cf43df80870102480c483884511ad02ae002884a809318a449a8689000a041c0418081009220fc47286e30aba47e44628897276e1e2439f91f311c252a491940498c5224d40248343124a1574a104049926a012450e8b388093020c042922f0f061e4c1a98935143a427c433401f800a041c0418085107648bc41f401782d639b2002c935020e005c00f80bf000a012444388b9158e0d541638da910cd012600280bf0162007c0558883116a228c02482c71b52218a055c0930106021c43b80b91121024e1aa8083010e4844883962a80930d5445a401f818a1a2400f82cf0d3e024c1d980b1016a02ac438824300fe00b402483452aaa40f4ae4852101821ccc68e81dd2bce0192060c01f068a001406180b50126031434482cf0d3e0ecc0588049048601fc0169555287257cc0408daf168e3682049c087010236ac05a801f0156030c2368049000a0d143448087031e1b5c77f80810d6e44a48a48b0f05ee024c42a886710be4d8c17e40ab8092007c1678083010e590c0558df1152e3ac417a91491cc2051467040ab809206540628689003e0b3c34f83b3016202d4121807f005a590c02480ab29da1b1c95582f501810316024801f02ce046a061c56d243a0126002801f016a090c024908d0482021c0408dab0106021c0c4912522923ab46708ea7044221aa024c01f016a090c167869f0d1201fc04083b30c2656ec01680491b46001400f80b5048601fc34482cf0d3e0ecc30995bb005a01440278049292e18144b4860b068a020443580c321920bdc19c8093031a501a061c689003e0b3c34f8005016a02c4121834501020304b2880ed0d6e580c15d84b10a42327c94f83f101860314b4640c38102030c062c9731b5d030e479952b11e1030634483b3207a598c29040b5803e0b3c05883450102)) (q (ReplayFast.packedGroup 6 0x31540a28bd68497092c6818c1684971a2c8a98bb50002040c11783fb00221b3c34486cb04fe092c682809f04ba2f4c5f396ed13550976000809f0d960044367827f0d120974a498bce84bb040c1138001013e1a244e5424d8d12094c535424b81d200440bd8235185a31545eb82230eca448c8ac42358d9a1b3c34583a5232e067a117c25d0205087eb6e8102840b088473741f986f2121a0f9cc330022317436786890d9609fc5ee84872926057422e8d768207040c2d6800103e607e41fd8205176e30cc6158c31086600fc614824b0022309434486f118460524613831905ee2ff2102cbb503e6304c0fc820508663082102c035020607cc0fc83fb0b5a0044220820518a2088407780710e021e9c86b96f7187617241f28c76840b08140088c0e840b0e7401a83fb0b5a088407780710e021e9c1f141f983e60004344806503f208143008c8e840b00045da806500221b3c344868b0d9610642068c6f18a60f3c23f827f17aa094c28041f9976e30ac2068c3083e7040c0f986892dc107ce5e58c8f07e21b3436786c30d960194117824d00a2057e4ef893a828b08848a88d7681d3004407780e917a5040eb818c20807f07e45e0803f176d000611a8000812f004410f821d1779000600085e503e619b4335809702be051410285df21b2040c5f04205adba00020a2c1f30002025c0af82050bca0fec336866b028a09945d9415f8bca0044336866b0d861a24345969f262a177c870815f0639051612f8269028a2fb2134c5e50cda19ac132d0d90bbe5b7212fc689063204e40a2825f00221a245f78be723a21c043d386ed04c316b4b4f425f9bbe1794336866b0ce21a2486c85df061e2ebc2d784a322e5025e00096df0409000610286cd0d9e1b0c34586cb000210b45e58c8f012e24ec93e81090292300a04bc205000210b466d4001840a0fec0f980110d9a1b3c36186cb04be098462e8c7518fa00dc1ce80971276051460181031886000438186f08207004436786cb03860bdcb3b80b18516078a000c01118ba03bc63e86cd0cda19ac367868b0bbe310c10d8001192602c462491711cfa0b8c08191c12a664c52058c4a32ad5025e0088c5d01de1a2c86c80b10262310c93e824702f61bc408187031cfa1c34624809704d22f72130c68903e617ec884820500221b3c361831d04c243241cb42618cde453a12fcbc90d16277c5b98bb2840b2fec032825d179608bc102425d8d124db20f9c1f3046a318a126c68b084e43e211ac05300221b3c34586cb03c641c40f383d708fe07ba0f9c1d700221a240f18c4d177e00dc11a8c6b0c0217ec21683fb0b5a319463481f31db21bc4125c7010f4e1bb20f9c6cd0d9e1b0c36590d9029607ca0ffc21b050a07fc3784235802231343448227046a092c6ef8a2a8497004462686490d124964b4f86710d9e3a6428589f4846b004436786c3073508be211841918e90816639841b191d07e601b8035185104fe6ef8318817b177cb4f4011827e00441178235049619ac126814105c607e42d6866d0d1219bc1029417229618041fd825d1812302c0dd8217034e02f48c58c1284bb4aec65881e2840b04fc0fc86892da904fe125866b049a07e4366866d0d861a2434592fd0bbe145c2cd8b6d0466323a008c24b0cd609340fc86cd0cda1b0c344868b00224bf409f85de802309340fc86cd0d861a24345801107e204fe28b85450b362db45e44011846a092c335824d028207e433686890cde5054a0b82992296180409f80fb209a00446f3413f849619b40fc9415053208d4126813f02821b34367868b1792277c5d981312b864b8c102843c849b092c11a822f03f219ac338830b070e5b62125c1f90cde092c2e696c7046a0c04367822f0d860bdc1ca424b98421a2411a824b05ee07e4337914f26d9092e0fc8235045e1b3433686cf0d861a2434586cb18d600646ef8237056e49649b68ba107e2540409281f30262509c9828f4705ca1ee40368ff2846f1a240f18922846b1a2418c8c10846719b434485e525fa4db2117c689063a3042102c66d0cd60b943fc41f98d1217ec0fc41fd8d9a1b0cb7441f98d125a7c61041eb99162f2c0f5806483eb1a240f1868b06322efc6138ed92926285410b8a172166276a0f6cacd14f6276c48a8a8c83d75c348b7841518e9074611c95f920d1007e294801e82c315a40b0401f8ae6007a051c0a3015249d41678fe1243227c40b385d2839753c456341c18d0e519a02ec57300b903ae0758253056506fea3581271602288c9cf8baa80cf2b1c03389b2811f096c401876f016643fc99d408d811a023c8d041b785aa2b420dacac7171a52520d8c62314b506be1bb910e834315a45134197854e075c434418f941a019205ccdc301722a846e4418d813e075c3b786830f7a33ec87f898283172adc5558ac6830b2b74968898682ff1a9c3bd41799dde33b20b9c35520b105be9a492d082cb1adc6bc4161868a50820acc34512e9055e3118a04825f424c3339208825b1a2c82d915d211a1422002c0050935001e0028006823700140f5400d800a003208cc00521d5045e5608b38820f4f741064099a7560262082d6cf175d03d6155969c81db42ec0048312818b2e544d781271619030609293c0817f188caa440b99b8607f41268f48816b02d410d82271f0102d65258fa48163) (q (ReplayFast.packedGroup 6 0x4436781e3051606e400a91090b5a026c38090d72dea0c7476c40b18d120fec30091ba81371a2c03880330266340204bc03f0d960044367800703c60a2c0dc827b0d1200dc01885ad000a00045e38bb90c9a1914b7a8bcb179a1d5430085c70f5e0fec0584037807e00c4002800100221b3c34486cb006e078c13d809b01d22f1c5dc8bbf1776025c5e5860107f616b4344831905c64c7c3aa87af0c8a2f342e380b081d3086c605409b8022001401b8bbd18b60044345814b16e62f9a01fc011007e07140f3804f01362ef45f3814b18b5026e04d803f038a079c027805303c6091c8948031000a000434480e9044e086c6208bd118762f9462191bd28a630f40a586450b8e3242074c001007e44a404d81c503ce014c0f18247006200143448bc717722ec45e0809701d5026e365803f22521b3400081c503ce014c244802f03c6091c018800500221a249b2809b149e03a45e38bb117821934075c645237a2f2c5e694530b8e2f0a074c6cb0d9a12242d6868b0d0203a46208c71050a58041fd807103fe1c1c3b59467056503a62d6864d0c8a03a463a8c3b18ee1d1c2e38c6e81d316b489e87010e061e9c3868f35237a2f745ef85c717a9026e0088c59177a2f4c6288959227900fe01880050022001c01f823318b900fe0088007184a001461c81bb177a00d4000970718b21a2401b80310b5a18041fd87650e02435c0fd96f90b8e1c8462940078d12001401b80310b5a000400886cf0d9600fc04d8bc71772193432296f717962f343aa8601000e171c3d783fb04fe02c65e1968f1e6a2f1204dc0310d12001401b803f0b5a000400886cf0d965c1c04d8c410c9a19146218c450c02001c2e383fb04fe30f43b287010f4e1c6c79a8c3f1a0630ea04dc0310d12001401b803f006a16b400096f70e9a435c38687010de20fec9b080eb0c02322c0f9913d19a231d201fc5ad000a00045db8c23185e1d1c3268645185630cc2e38c34806f00dc01f8bb70436308a01fc22103c100de0088bbd184a085c61c4007806216b4344860107f600dc2f28005000200449b18007177a309461c9707034e1d94a4986930e024a1c86b8494800f17942d68645000e2edc6118c350e8e171c615400781e61a24a49837127660a1c24781ab02362ee401a8006806f00140008011178e310462c8c2f2e0e086c7ba96f68063001400080110d1217ecb4f8bcb18ba322c6219707050a086c3228c9303d60fec0188611190a00dc61983510eca0b8c3838cd30ed60de4159824703e900de0f19129048e2f7492491230fd900c6344969f0bf6322c0088c5d04361914649803703ae078c51586890bf65a7c62480310cda19c4365918f22160a948f5880104621de417192a303d900de01887491865001600886cf0d121b2c00285fb2d3e4a7c5e58c5d006200dc61982770442272201bc0110d9e1b2c0e180b08063091c0f1801118ba30cc1248c48800b026c018800101d200c407880eb006e026c000803f000903ae000868907f61804b86403f83c616b401f85c9191631f4619822115d900fe344848706f2078c2d6803f0c8a30d411080350e4231fa01fcc8d18f230bc1448221006a081438087070f4e1dacb4780eb1902340c5ec40058d1203c401b81e3013600c42d6800102061724300803f07f6001463c4103ae1a10fc032403f807e16b4336866b0d12176430083fb0c8a31fc63b8c351e6a44fc10240f1813600c400085cd0baa322c3228c92806f026c0188001006e03a65e585c9179a19145e34037813600c4000803718f231f42e4864518fd00de04d80310b5a000400886cf0d9600dc2e48c8b2e1a019421f90d104fe30cc6818035040a03a46424037848e026c2d680010cda19ac34485d90c020fec0788005020631dc01b8f350f521ebc3868709237a08145ef90db1869040e322809a800b0044b838689191a31c4144800518ce0c6417982f718da06a460040f180221b3c36590d104fe340c0788c2f190200d489d820481e3191461a8c87006a0814074d13f0e35026e00880010b5a00c45de8c5d0b9a314c2e48c5f18b2026c5e984910cda1b2c62680e918a2340c30a40e980b203c400886891e6a1eac18c82f305ee18cc6278bff0352046204dc01118ba316407880e9184a00d420486cf0d121b2c048827f090e524c020845d013609649e7409b8136253c38740e980221a2486890db03c631445e98247032500c60088031177a000462c842100ca17942d6864118be1754629843f084200448688c250e461234b8240318bca16b400080310c86193464685d518f2103c032843f21a2089c00897070d9e1a243658c2f006a47546408d0317b209fc1299389292500c6000864d178d000611780010206179422083f1043d00060008031028a03a464141458022316c61886cf0d96340c237823504fe2f6c04f824c81d308bc0188bc90022316c0008c31006a109c63d810323ae16b410f40318022303c0008103045e109c345803122a605145da8225006a03a42d9868b2b850896213868b185603a401995c317c503a6344826123ad00c60a28bb50002040c117842707f6004422e847f01d200c46298c25044a411a018c0e9044e092c6158bcf006240aa125c035040a1c04381879d0e1a35dc5ea84930742112a0a2cbb5045e0fec000801104961174237847f185a) (ReplayFast.packedGroup 6 0x50f490388030f062014400855f012e047407480d3069206640a8816b0d0603940758e4116562bc2075cb2b164d03a608e8e8b287a481c40188471062018c745943d108e1dbc04180e91002481a074c1851c82467a072ca3921f62902069c4e50abe027c8bb8182817b438c0094097812e1a9ca1e936d0c0205fa04bc0012b1a025a058c0012b19025e00086e7068e019431486fd2486265c2b380130d1e025c4d3920f133d025e00086e7068e490c57281d70dfa018c3538065012e2be49b692a2812f14aca2e406393b61a9c30080650bea1a9c18c8f06806f352403240138026025c0048b5880272b0c0588013058e0d546d48a1e802702f401b8013004a018c058c0b115f903260519448818b14cc03240378002025c34e80bd14be2214009803705fa295c2b6921d09c6535408e80510252501409d8a37147e0b3c3d04063818a0d54343940506fa41843ca87910efa4044911941b028e18f403140c586aa2e643b89422817b298404b967d002502c60008013016229841a580970d3e0de450f80bd0c3e4bec2b780af0aa22cd48ab89ad047e49d48848ea522621cc414b82c1233636dc9c592131a7236cc8538cfc817b0abca6640b18c46004c50f81d91e7a2cd404dc345059e076415486870585025e04d8a1f15fa2ea4b59880d15fa025c0b98b588137025c04d8ba904b620343cd8b59143e0abc1bd834f24ea0d4c59a409b890e025e04b8b350136028457e8a61143e2ea434788b310061dbca648ac28137025c59a80a115fa2b0c5d4868f143e22cc401876f0026516c9c740979586287c5d4809714c207642f895b0812f287c5d485f11752004c88590af2b62200c08e81d70f06067497d949480e30d141678fe1066e590c120816301c901ae316862f0209011e25b8064806f188c53040298d06200c400880d0f7a40443cd96f121c9004e01b8b591586004c4d78b3506a62cca009c9af002600dc56194b916b1004e57e803716b2011c530800109a20d0c167803724ea486411f834f06d20dac8ce8325201e004c01490e9174d011e56186230d0e1ef43c98e87006e2d62022c0011b7100e61bb82cc806f00dc0508ac3001200e401b8ddf059a188c59a8a6100360b24062403f81821f7a01cc001008a1b9c01f8b3700720d1c4d88ac521ee048488287772b4a40745c44045958a00fc59b82c90072091c4d8803700362e5c47e8a21172e58cc3ba87db0e7e1cac3b690110c42049c5d2891d019206042c892c90b1a053c0a9848f097a18f40c386dd00d60d6c38f403f80725bf401b40399442298c31190f70dde421456280372bba028459b4037806e00245d4403795fa15e456189af0242099a019c6e70b4100660088019013e2a745a6862103ae1a0c91e40318b56009c12182d5036e437ca2640198022264c349801916a62a7416381270bc217c450040198d26464403285ef0d56200c3b792d115390046379801126020d54349879125ba15c42f286a72d3e507c9b6401186aa5b9a007c5e72e35001e3478ac7283a2e62000c0190066000436686cf0d861a2434586cb0cde001c036800f229e00e2007c001000e0064335866f2e11001e000866d000e006401884310cd61a2400886cb087217ec2f18f4f006e1b343679149091209fc243800f02ba0bdc11b4031803200cc00380010d9a1b3c36186890d161b2c0368031085e522401cd69f02bd00c600380110d1200c40038cd7003100de00c8007000200443448437085610d4a448031ad3e00c200cc68917f64db40008019199600cc36686cf0d861b2c0af401980ca00cc344803700322fec9b68c750822322a01bc00700ca00cc3448bfb2912201c63e8405191500ce3448033006e4db4647403797f600ce0038c910022316c0008033087219146444033800e32440088c5b0c86323a018cc9318ba1914645400780021b2c367800703c601140f381c50ea5001e01889df000e000400886cf0d121b2c6189493229209fa018c0010d9a1b3c345806d0d960044367803304fe001c3448548800f00c42b880070c5a4ecc344813e806300c434580010d9a1b3c2404033a2920002018c0010cd619bc01890cf007e00c4019868b006e00e40238c89183a3d345cc40478d1613dc60c8b98807300fc5f9868b1b0900de01b803913be2fb201fc68b026100e6000866b0cde451a01bc0010022316c6448c73086e1934647403180661a2c000866b0cde019429b8031006e31cc02390f90a3100de3458537191230742098066806300c400040338d9a1b0c2cd4007800e31a4344868b0b3900c607e80388033000434596e4800f001c36686c30b41001e000866d0cd61a240038439085e31ac05e8001000e10e46358019054607f426240078d1218043448aa8800b10440324001800a00040088689006216b401f8037000e2ef46238c392e0e1d2c86b870100660fec9b0860118b900ce008868b0eca01c4612802f006644240998be6800f1a2401b803f006216b4002800100221b3c365800703c64424123828b002a06e404b97070162310414296f50e9e435c3b4870105660de404d83fb26c2180464540b180225c1c36586cf03c60a2c0dc8015048e44242d686cd0d861a2c32680b101d20de40758071006604cc5f2893b01a61d1c2e38bee81d71c0438390d70ed65bd41598283186d03a605886890d96))))) (q (q (q (ReplayFast.packedGroup 6 0x187c0548565020a004c1288b41030a2d841308a6b04ae061c39d873f0fed098630f818516c209c496a42518c96004a082c88d015326ec090861f174202a42ae8197168244143b687750ede43bc39f8793286a57840a88b6123d247cc082825114d5065e98e884525a902a64dd801301522d0498e92d510fa09c45b040a9974229e44dd408796820b2496a80a91376192c090801305ba158422a87750e7e021c0c040a9a5aa4c745a082c9175a02bc0cb80251742167444f92c7272a004a040cacf0142020458393c5137502065158acf068224dc0508b0704c24e3c31480d7047e015c0e4958b0152242488980811baa0e1c788426194d6068c501425f959e3fa41bc80b102ae4b545358b0724c228aa0abcb6101622d845358acf01422d040ab8a2a83fb0b248498197824a00945d0416383463934567412b814e2d040958163159e016c31492d51315058e0538b4102560982053c0a702562eb449b827f02c62eb413f812b032e068c0e0c37d20c258143c84197975a09fc09586271596004c1be87930f221f4c80886e10dbe18b432f944f2d9614f20b1c2cf01ae4864051801302a226b40b190ac814f2eb458380a7168209fc37940a78d2e04ac5d68fe9159e029c2b994bd2c564d54aa2861f104a20b40eb82550f0629ac02d9136814f2b3c095837900265d142b184eb0ae215540a881c1014e01248788197034504ae1a783791a6e0d5458382cf2c86059c49b86a504be15b427181fd0256487212fc34f06f234dc1aa8b07059e590c0a88b2900262eb413f8ba10a2a4c741bc826b1a6d07065678151014e187c0898b410dd2046a0b1c7930f221f4c80889a882272d84024863b21e2095453540a7975a2d845678fe902a2029c009816b1ab22d02053c573297a204c32f951c80d7044c5b080af0c5609ac11f89ad00d60a9c0538ace8227044c362800102261b14abc801325aa2d840b1816702a23fa42b48a6b051a0ab41a787bd0fe60d54583833f0c1252ac5d085a10a2a12c48dc41ada5aa044c5b081ad160e070456741ad96c21b147f482cf2c860d3c146800114d5044eabc8013068a15a40c28b610226097c1a7835506720b3c58341138ad206145b08b912af2004c96a8fe902a2059c0b181ad1742137413d853f23c2111c0898a6b051a0ab41a783550db22c1ca8f833f08c608b480f411382ce08fc089920b0c3224242d1967084f71f4405f8ace835b24dc90f81ad023a2b3c2e9950529562c1a12fc569030a2d847f4828d14d614e41a288a1047e3dbc90c833b207a0b3c16b8df902861c4a05fc6871025021605f8b6080c7021403189bb263a2e8409185870b3a4f4c47d92e90d82004c2b8874128f24a4a031cba1263a018c5a089a1159d018e042858704f6018a04ad2b3168102160d18b9117424f4c535808513760254261408585064f4c0d1827f168229ac2b88587154e400c2238b91010a024412f811d25662b3a141cb910b0e16749e988b684ff161c2b891fd154d09ee2c3859d0ae62e849e9931d04f62e44313902484f712e40d08ace81af05ac2b1823f0faa329477a80d71745005e13c8017002509e65d088fb003e26ea139c533246909c61bc853902f601545a083430c5608fc018806b04d64034053c23f0c5624dc1bd94db0f26198434b944f0ede0b6c58380a71156075c167927510423f5a136ca2b1fd209b43c9909f06f214e40bd805504d62d02136c45d25aa1ef2135c34f06aa49d45834269824226ea132c63b25a901560098b6106a626ec0ad805517422b3c09385c484c318ec567425f8ac61edc0cf834b090d0126024960684bb0d0ca4f8df2814f22ac93a89ad014e3f8212cc62b0ace0412129ca1d0025093634395928497337429d8d5a83bb077421e8064846f18ac65f400d801a1ea203fd0ff220a075c03f41a18a52049484e400180020682088c001022108d60008a2684670004408423180022482117c00108e108960008f5e843f00044bd4213800243a2102c001248507fe00091c683fb00043d041fb800246620fac00122f507ce00085ca83db00048b041eb800234ea0f0c0012105074e00083108357000450341a78002084a0cec0012ca1064e0009722830b0004afe4183800217420bfc00105f1057e000947c82a70004b4c414f80021e3a0a5c001065d04560008114828f000415c41458002593209fc0012749046e00090268233000443241058002419a081c001217103f600081d281e7000493240f180020e9a075c00120b503a6000867e81cb263c4c0812512b9025e7688e910a763b2a031d1450025017609287e127ed00ee3228d4e800700ec032806300062ba454e801900ba2d742988025236a4e1202ec03b00062a74031806515d217bc7144003800600ec073400380761a9c0318065012e00640018add1fde0bec02a8b008007006434788c112f218a4353823f0006138c02a856b1ade2114273949b1602004c5c0805c812f0094031c03b00ca14dc0318a7b0076019429b8063153a019429b8e4a80c7522c57c8e4b16a500ee0328063012e00ec29b920710064cb406081b08077019429b803b00c6481c4018d650ede1a0c3de80010aca1b9c30f95fd288a22a48cf403b80ca025c01d8013287a034c23e8a6481a7259c903403b80c60194745943d240e202c3ed80d3125200ec58040d39d16) (ReplayFast.packedGroup 6 0x442c4009011011e59749d996bf0ae2004c22a855a814f168c6c1408f802217c4885880120221a3c01c800307e21a8404381050b461b7480c862d13b2082a043c053010e010401c80030b461a9c35084eb07e203ac074805d0f865b5c2f2862d2b96168c35084eb01d20fc4a2f8522810f014c020803900060d1c31485a30d4e004c0e4805d0d420fc497e96d70bca18b431a901927660d3c2b885732cba1b9c09e96290c3501762d19677041618dc0654053807234b400880530c5a17c41b840538d42168c01c80cb2cee000c1f885e280730174061805300720b3c02e82c504b6200c3c1876f100a168c03f82cd19f60b6c16e81d7023a010404f834b014e08b41948151109901fe34189830ddd019e54e88ed1519017601c80530b460234033807f00ba019203fc627015a021c5cd405d84b600e4167805d00a6019c12c808f00fe2d4a047cddf0a5606ba033c039059e014c02e8627058a096c401876f0d4e121c0f082cd0166023c16e8fad024e3fc202ec0530ace168c046803905a60b4433e886e80a700e416982d1059e096c400901110061f4c3b788050b461a0c029808d0c4e01740c582451dae115400986ef112a11cc05981b10ad60f34a12405d80a600e402e801b00ca0b4c167867d1bbe1a9c5b680b527ca019c25d9393002502d63538601028e15bc37486271bbe004465f8fc31af20bbc08c80b480bb377c8c88d85035d014e061862900720b4c16882cf0cfa096c401876f0d46168c0da818d025601040eb821f03ce014c0258b1502ae43fc596852700b9055e55d84730f6e004a095c039059e096c401818d0c521a9c34186e90f7a46dc1bb411381d227c490595ed0686482c11f815e820b168c04680cf01be08e493440398b46244c01c40d3a62a0b82061c6a702ba121a054d191000501fe7f78b2c80ab442c40187830ede56c403f94808053149c069401180aa27ac0148011013e075c34180c313b5015602a80a102090156347801100520414500801913d6377c9e791f728fe270a008c055020a0d1401480110026158c0b5950b27c202a41a78a010676066c8948040815300440098055240e2004808810527c24f1c1a78b2913d5004602a920710161f6c0148a0f002215cc8f240558a6a0042014c0a9240e2014b9880a9240e02a4406879b00aa28040829363057a00a44f540a9802214c429380a900c90156400901110da04140089363108a01547138012820b00444ed89f5020a285c293946b28164cb44a6811d022616949b14113820a1294008410593b627d4082811310061dbc7dd411391a60042082c9db13ea0b240088f2d129903ce2b880859dda004a008c0850022276c511894d01e6041405089f4820b096c401876f2c6644147898a1681e7004412d880d140203cc3b089f481e7280400886a7090e00a612d947f00510216008825b100a1a9c34189db010a280424380f3245a283a079c25b101a1e6c40187830ede01fc05789f5017f26b4a419274810b288c37380b1010a0572008c0bf0022288c4ed82590082075c34189eb0187283c1d79470817f004400189db13d605748c890b3142d00464f58011140102a68c88a16814f18a413b8d0904f902560798212810f131c2b38453090502161a4856f03d9020e2a9801281032c140b98b5e80d741944ab406387760192024d117033d005e031806b0ad201245b080171682055c5838359159e0d24945882527be018c024806b06ae2d82035cacf002e2d044dd8121220a421403586870ddd01ae03180a9159d018e00b8b41159e018c0358017018501ae567801716824c74726406393760484043401780c6005c4dd804916c2065c04a8ace80c701245b08013159e018c4dd806b175a23ec04a8ba1263a008400d8065160e05bc139406b959e018c4dd812100922d84054950501422c1a031cacf00922d8403180b102ae4c745839535058e2e84aa9921e80c72b3c0248b61175a01ac98e80a100c62c1c2b695572a0901ae5d68acf002601245b0802504f22e842ce8b910342049464a84610101015677b823f0c5218649318f6680932b3c1bc848700d601541348049047e26ec0428013154e1bcc4a58b0702a20f9a035c085002601544dd827104da2e4202ac04906f2029c0fc806b1cda06b2024cb41010a004c0248a13137501260248b4106f234dc095805480930de469b8b410d0e01242b48083168201241bc8d3704ca2d041bc8d3700ab02fc53540498d0e02140098379137601543b0815b14d61b0402482552799021e04392b2812b0484a8294bb160e52fc0c04085812a04141aa8b07069e005c4dd8acf010a2e840cb868d10b2054499a9492810b04141aa8b071fd20de400d808514d504167f4819720c102565a08acf002e09a409d40178ac6005c5b08fe9159e02540828b411a6e020a082c01716c255e405340bf859236a4515409589d62b3c00b809503462b2cb378b411a6e05440894095959e005c5b08563069604acabc8b410aa24b52041c2c920623a6405f86c121de1ddc1918f1f04920d2c5354017802e0d2437381d304be005e04180950162005c061cb41159e021c0fe4017815e02c45d691dd002d025696a8acf126e00945d0812501ae0252041c349175a158c49b806309ca020c5a0816b1592066497a80c281072eb403189370106058a054c9bb0242)) (q (ReplayFast.packedGroup 6 0x3266a58fb101523ed2049d4732112453a03cc1f7200901de14581c313f5018602580128037006c00140339d7a3ffc29d8ff8804b46d455b88151429006e064869d003600cc5b48061004a01da030c01b23621b1c076402580361a745b480330012138c2b580612b8e034c18980ed00f2203c36281530bfa4ad42e081f30b9a024c5c0802506de0aec80089e11f4e3d640628ab681a7006c37180ec819735ac29d8d7280671a74004801b00662da436391b108522a22064c00900360c4c49940c391b64e0c035817c8073045c95981ca803700e400180090036138c352812d0ad60aec7cd8ea11d863034a6291b48073006c90e80032362002401c80c3114e222c47493d710da22ec7a188d88187138c90e8003236200e40288129018604a402886a50036138c4f985d325d60ec41e181ab0d8a521a061c5d3292d00b6013802b0b5600b205ec2ad058500b601682431f6e186c2548b1a8113022491c40b59afa102c67240b3807a020a058c3fb07bd01962598064815b101403240a988060192053c40900c9028e206806481431054032409f88420192047c41900c901be0378064811b104c032408788360192040c4bb00c901fe1ff806480d7107c03240678a4a019202ec5f300c9015e29c858480ab14e485e40138aaa004a029c4550025012e0b580128093158c00940418aba004a01ec4eb002500e6028803c80670024940403189a20322014c5710065008698c8a98803304c498a8e08802f2b1c59c8ab71d3100462e690008007000c00b400f866650c2003c56703d9000e0078019000e00a40108007002217c4885880120222014001868300fe48b45c795a9169900861a5856f015e455c01080488053001c00885f12216200480888090df20064001800f016200a401c8055167e00c459c4039800e2b1c56680318c5e504cb5f80f28053003c00c80b1002217c40018007005200e402a803080732b1c5918acc80530064001800f164e015455940218c5216ac4ec823d03a2463a00cc00f00221a9c00c80210be2188c24380c30c4e02a40f082e880430064001800700224dcc53440198186189c001801904b6200c6ef800f0d4e1a0c24381e10f7a02cc99d907724a206c200cc6a7090e096c401876f1bbe000c007815d0c4e464497881e100ca14bc0c585310179000e001800f000e1a9c00c80210bf600a401c82bb226a40fc0f1800f068a004402081d5033a15bc8c88ff5071e0e2c69193fb199d00e6003800f003200a435385fb004200440f183191ed100a6b3b820f2e665b0a010c23f0c52003c0bd800700221a9cb4f85fb25e2035c88588090eb200849c780292606242402b402983ae08fc12382a7056a09bc114822b0a8e0e1c6ec8f8e80431a9c003969f221620342fd86290032003c1a2809900220c5404092f90c5e2ba47e396711525006600c86290c4e030a00cc007001e00641a285dd059e02843ea823f0192028c90c949f135a059c0144003801e0d1400380030142177401086290faa08fc06480a3293e44244d68029a51259c489891af0a96484c9a140218006006605080e6801f003c01c8007002200a4348804b004200645748b0500a617b48578803101a178456e876f0f363482029c007002226145824021807200a400180210096003c00386a72d3e099c385897915f218840df825915e1012e01c80290006008498a40298072003c12d801b10061dbc014809f03ae034a014c0390036377c00386a70bf64c5409880390d4e397c7248d8504b20c72007c007159a00a412d880d0f3620048088805007200443419357001e15c41a7927500ce48b45598259158e00ce2b98084805300a404f81d7007218a40038011159a29ec88480331eae0a9c54689ad047e51a402592d71f6d00a601c8007002200a45668a7b108a3d5c54640298072004c0018a7b2322006455d825900522b1a01cc007002200e451994fb159900e606180e7002217c488588030ede00e40ec8ff100a6000c51c919126ba3eb2029c01103b217c40508a41024242ba01cc0110be2001cad892a3007253ec51c80a1148100e658280a1167d00c659c8031167d00ce2f681f722362612018cb23164d001e0188007018500c601c8003000e1a9c01884c70ace00cc24340318062189c00386a10072000c1f8891f0c5a4644008805300ba149c793965d06e10176b048a5a80a700c431380070d4200e400183f1123e18b4903880120222c5c5b185712cba3bb4b5f80128063001c353848700ba014c018405d8b46023406780df048249a2029c0390006189c02983410b46113422a938d21be15842ad875f0d42052a018c0310072000c31380532322361401c800307820fc435085a3011a001c0089207100240442f8805d16022b1c4cc8a6480bb004c9f696bf069e18b49d48158806300e400191910c4e014c1a080070b46004435386830062082c03592fd2dae17943ad40538ace0612003c0531c1618b411f85a3241627c41a186290072000c350802107e2001c0898d150f8604442f282a706ee535a003c5a300a6482c1a1836d0072000c2298007015a09645c0850a800f014c11f836d0d4e001c0a380af26061ba41c58dd4800f014c42280130b4600e400180211c1618b41a1803100ba4bf42f293b30ae6001a029c6a70072000c02980a70c5a00442f8808704b2) (q (ReplayFast.packedGroup 6 0x254b3b81e10d8a1b24085824b04f902561338f0105de052404a844484cf0a54a8d820c80130024a8942658012257a012c009004909860048df284bb0024522416180120972001c161000505960b28002801f0024007425f8012271212dc009138d09661fe800284af00247524255801249c2129ce19000509460049054849f002457d424b80124552124c009226109164078002848300244f0423d80121cc211dc00914b108e61828002845700241a642298012455a113c0091621087e0049120843b0024696421b80122b7a10bc0092735084e00491b4841f002456c41fd801259c20fdd67d000507e6b29800283e70024aeb41e98012560a0f0c003001255ea0efc4cb0005074eade800283a31bec00141cda2be000a0e4c0092a51071ea00800283874aac00141c1a0a2000a0dfc6b9000506f635b800283771b8c00141b58d3e000a0d7c69d000506b634d80028357002450041a980122d4a0d1c009152906860048b4c832f00244a241918012264a0c6c00906dd062e0048b5c82ff002454f415b801227420a5c00916bd05262fb80028217002415d4107801227fa05dc6bd000502ae0048a46813f00244e040718012292202cc00321b2344469e82231aea17dc0c590d9253e09d48b28191026101466ba8d25043a34f201ace07006a027c02c814b0006002434f8069088a110c35c805107464af4398913105761b1c36480711736006c829810902160c3c0cd88212241016602c8ef0813f0164780809f02960bdc055409f80123c04189803500d2381c78082ef013e02ec8538183088502ee03480350889027e0bf90a70889025600492bd00a2429c04a4035800601647038f010bee00d40a58ee105ee02ac14a809f041902ae7d181491d0500d67038035042e006c0834035800617dc2f28059006a276c9cc87f3031a195201ac0091e0200d40dd80ab0e861d1486b870312c602ec8b440ab801206ec01a85e500b2077c12382bb18ad016602c815b01560b8c0a5415b8036381c083cb731d9903be3f280028157086c07780350156516202cc01b00b10356081810680e341d479181491cd50166703951b0006056c78081a10006381c02c83b702b60a9c78080710d6a17dc77081cd03f605640b3813116164d8c2a7407180b23b8415380711e521602038c00300121a6c7038f010626429c17785a301d1016603484450006056c0cb81a31c0e17dc7708f0101de016408095e5253e083410780d5019e038c14082f702b2059c09880711d1a3f447b18f911ffa06a40de824921e501c60a48e791cfe3a3c01a824f0c5e268403889f68347000c78081a1844e08847b28f390bee3d8c10782f7029239e20cbd51b1c0d056e5b98e0682a7000c35a86b7222e054c0e3815b145d06363178a288317002415791b4830b000cb338a2283030e8c00d83d482fb0024750416782ce2e640b7817582ea000a0b9c00906250486024812082df016c4d3416b80b6252208bc009022e27120b3c15902ce04c498a8e0682cf018450b800926ea2d4a030c00916a61e643ed904f0b1e00f4024857100c2004c0a8963f1659056655d81590a523c8a0b1c2cf2c860544958804a82bf14a455d415b83f640b40f141598012000c563815702be056c4ea808b02b224fcb3e82bb137a0ab47d1415b82be01bc55d808b1ae205640ad896a82bf000c0ba89db0006002409886e322be055c1579315159a38ec31796711cb90576b33800282b7000c2b486e3285505660bd8123026239620abc0091539052e00483131e0104f602d8964813300244d28098825b006c8bf40c5811603145cc412b970208ec548412997322b1c0b4808b258d036e26781cb1e45035e02e862101ad024e0378cc480b7002450b809315f2016c1a78d2f24ea2aec52d93150561016e004800327aa2aec5a982af213e1e443cc879b20221f6c9f8828d2b4a187c52d8b8300b62d545cc80db03821b8431e858e81b700a45c193d52b49024e0048b5306aa56bc84f87970df2036c0498b9881b700240018b5306aa427c3c987830f361b8c0948abb27aa26649b795a514b62cb40228b828127000c0048b5306aa036c5cf85a3055e1a742b98029007a2e0c0748657058a024c02e412984a6000a090c05b0409001e02d8006823349d44f7411780120d3c5a989ef24ea279a089d3c3000502a670081e901524e0a030c5710ae6012403040cb80aa13bc9f740b59976029c721409f8036546a046c08126b5021e037805d199100260048002806700cc05a808d013e021c0658ce2813f3f7429d8eb6811b027c046824a816b02d404f808d1ac102d66b980871fc900ce05a88dd014200ca05fc00300122d7405f8b3925660d4c5c6863b15cd02fe5ae8685017e2b9caa48a648223012cb2140bf859e2d7434280bf0d82213c3cd8b86817f2d745c680af006202fc0eb947a820b0494060896e81eb03d40828d53011e3f3a082c07f0152355a07acfcd1aa2028c7e440ed9b4a234449e409d800617dc58c4085800603b41578009010a291460d80f5013a4e1c521409d8ad6027207ac0030012254cb948b52813b464404e80f380de33e2076c085127a006c00180092e522712073c1311c1102160018c1b00120ab415586232a1e25149c392df25d23bcc4fc87c90ae202048c8952911d6021206bc0472795034e343808101e9) (ReplayFast.packedGroup 6 0x261228009004a10e478084370862003c0e186c90d8e044c00d806d22924fec01d8f991f623ed46eb8085048e39a201dcefb1bfa3bf46d184f701b100be0af8ac6804b003c01281791db1009600480a50226006c01293651446285c0548a28804b006c0898a23142e0bf44ed400b8f7a1fcc514862f02fa1942004c00f001600bc01c8009048a179400d93d503c640049b1817d2481002601c8f0103861b2436386c50226006c01a849f09ae03e40048a9903ce42a476c8179004900d601680c8805f003c0e186c52632002c002946f153100160f1801b0226070c36282450d8e05dc780804726324dec0e585fd0b5a018c4638155000a3d6a005d6270226006c007917f2002004c0e186c501423c0423f8a991db200bc7cc8f5d1bae096c0058029011900be00d81130189004e12284b1006a00bc0358015002636ec01d402f9f6a36ec53b400f801e044c051823b1e02070c04b803900360f3c5bc810b02864244388400f805e044c051823b1e02070c04b803900360f3c5bc917f02161b140d78161276a570c8488475001e020406189b2805f044c051823b1e02070c04b803900360edc0d7821f005e0c1c1628081025100be01c801b079e11748bf81af016a053c12083d5010201947d3802f1a8502d60e1801b1eda0434a7e40978492025a051c0a503fa02d4051862f1f8a0914089801b016e06a4294818a816f3b640fb8113035e4d4c1a78353016e2c049da8b38816f02dc9ab80bb8ae215cc2c4803d1e0210b40e340b7905a1e6c9ba40b58146006c9ea82a7048a17940898a23142e4cdc50780a980524d5c41587db2a9d028e052801b173e044c5d5807f8a523c0a03ac0ad00fe028c7808f9500ea34d2053cc4b248102960a481c08023070401c8015025a0042050c18f099e3c0204bc0fb20864c6412840958c32187436286730175023eaf4914d118d022694f966902020a8c0da81cf231e1b1405d4055835e41ac8228520805f00bc3824039807200140358d4480733ec40508d4a806b02b40538d4a806744cc780402d805a351c0478faa805b01fc0518d448057001403580ad1a8a45b46a340139e0201ac69a4009802600242fe40278d0a1a1c09e402582d6022c78140239e0202d40408168802b01ac0568d46802700240158035043100260098627004a004c369802b004600540048b8104860cda004c02b002a0f4c01281ad00261b1405d86d100120774267859b004e05cc33e82070a225b62013c02b002a0f4c004802501ea04fc10e4009801200940d680130d8a02ec04a85cd0cfa144cb6c8172804b06b400986c5017607a417a8015004e006c0998b0e8027004c01c802501f203fc1038054804b002400d8917007203e407f8013040e005401580231736009c6b481ad019a0c34b6c80e9037a14440198133007a52bc07a8025019602240ca80a9099e08ac2cd81ef27023fc4016819706a6250a012c02b0046005409581e30049022601c8023004e00546b481ad0056004c5cd80e9040e0c34b6c80330a2200f400d8133001206f448b80f901fe03340658195015208ac0f6822f03de4e047f8809680ab07cc0ea89ad03c500e60098015004e006c48b81dd02662c3c019c513027d005e5738016805b343457580a300fe342a012c5c903a9004e0138009019a050c00981730385004e0de8d2a8013008c01380151ad206b406880cd019e00ac0e081bf0d8a1b1c36481bb005a04fc08180e901fa03ac2ef85db170246540c0801b0012004c28d8b0f00ae21c408e80530336133c04481091f3600e2009c1bb019a3f6c7a080f901ee02940848719031d002600d81e9019a033c013801502e204d4587851700260984012810b0e32090400480ed016e0422016c1ad037e1b240e0802d006601542d385130cea06dc1c4405582e60702019c0cd07f100b60d68023004e00546b48033037e06ec364801b007a00b426780f902663f62016c0cd004e01540d681bf0d921b140118015005a029485b90a71fb100ce33e81bf0d921b1c0cc819b01f202940fa81dd0a1e2a94019803c801302040048ac7020e52444f4410d84b2019c1074095827e05ca031d601031e37747cf8f7700163d8201ac01b122d00c60188e072c5a04347038031261a00d40188e07012a018c00d962d021b059c086808b1fc5025600d930d2c5a07740dd8131284e15a4af1859680c7006cb1693bd03762dcc0d681bf261a07742e68063012a349468882151a7a042c098834b03a5043609881672c02022c9c5810b02fa3e8a084c18d02123f8c7e5820f00ce5972084c18d043a3f440478d54812b023c20e8f6280b301640d440639aba05b47bb405980c6068201ac06f018a35c2018c01b1c0e00c40ba81308063006c0188167006a01646b885291445016600d8e071e02093cb398109012a014636386c900d900c600d810d1c0e3c0401881312ce64524127834502124fec36380948063043402c8e07006a00c4692831f1e02014469e82151a22013c88b907122124aec0f18153254204dc0dc81c51aba05ec0c48d311b9632a2018c10d1c0e3c040858b7302e600c4098410d806a33dc02c8e071e0205cc40f81b52ce6042408681f3061d025607784312cad01667038059103e033c00d96732a36043c086820d03060424b6340599c0e00d400d805904ce05240d6829521b2)))) (q (q (ReplayFast.packedGroup 6 0x4f401692750049003e00d815d158e003c09e85290031003e030801b069600140ae8ac7023a00ec011800f2e421d440ac8049007a15c4041849d033d003e00d815d158e12c404080ef001e541c00f40238d2a00ec01180308077057403940238cb2057456385710ae60124059801b069600140ae8021158e047492d819f2292127401d81590c9a191c0114031800a057408e8ac70b1a1f743f390110f361b84316803102fe4ce492d80da80630e04af082af139e382c4ee402d8036005c4a8400580da00840028063005a49d41a7801f93b62b349a98156800b006c016806300da00140e88021158e0b3c00f804b13a9007e00d802d00c601b400281d1158e0d0c03980311576007c00c4031803600b4031806d000a0744563806b055e00841a180711566011c25c81310062095c6fd4047859e2acc48584b90fbe013c3e3834f10c20442002c01b035a01944ed806f00ba011c00280751caa4c346b1407580362ab2002c01b00ba01bc1a1862b1676021c002811b026101b601681af03f201b4039c01b005d01b601681af03f22b1c0358f2b00da01c600d8aba80db1a145468e9d0c9d01ae016815680cb006c0fc80c4809714a484d804b01cd018e016806182ae28cc31182ad0036055c9ea94c4805b0574016404b8096486202bc2cf02221f140b14051803606a4294909d0972068200fc01f015e0142016c01b005a06a402b8529025e030496487df104a50fc014822680af00b40c5405586860b3c0dd804d047e4864102910928a25af2021c01b142d00fe294803f213603042b8803d0e4e3ebc4aa402d803605740d78043173206fc364802100a600b40c280bf055e04c44d9929d1c1a20bc59c864704ae381a016c01b17321a1c3de85bf212600b43c98ca080a75284573884e8087006c021802100a601541c1837d26ea004408b40558f2a1e6439487db029a48d42c68139007a15c44aa405380360574294816f00a61e4c030876f24da0b840eb82291f59014e00d852900420e0c1be937504be0d3c08c401185fa03040084051809601240cd404f95ea1642019c62924ea47c41a1823f009a00cc08f8753161d0136314823f02c1011eb169627199100fe294803f0b19010e1718020800b0594002403b9dce001201cc2ef000900de1788004806b06f4002403385ea0012013c1a9004e5312016c1bb008500ae0a8937f0095009e88e81a8804b0394091835304c9008e81884b9034500860b98004803b06ec02d8027003a042ca628021000e33ea010c3830f261ce40c380910ede06ec9a880c105c2022c0eb92e52892260a00ec1311bf5005e0988247262a005c08582ad0042007402d402183c63fc470a401d8c465aacaa34017835604c498a8157048e076408581e302fa385200ac2351f35004e3638ab480231f7c1d48382801f45240288f40801308f412a400583861b1436480050012003cb3b801100ee092489c90c0802300140079677048a044c00d810b0022004c00b8067003a008400a80b904ba01d47cb40218b9a17f200ad319006a0054019401d9e9e2a2c256802c802f0014085800f2cee005c6e281e52ba9005e1228005001e59a47e2967703861b1400b862f2d9e01c200bc10b000a3e64122800f2cd23f1400986850c7e0abca3389be8027006c089810b0352004c1d68fa11f31004e00d81131732004408582450bca020431181c9014d00460e1800f000a06bc05281450d8a59dc12296690cf2185a007c00503861b140d78011001e029411286790405003e00785fd0489003e009800f000a070c36486c70d8a0914089801b0b92170c10380171e0205dc2678055006a4ad418082ff2c5a07ac0ff9555262a391a00bc10b14ee02b47dc86451f2d004e008800503861b243628245002e052400982171e9e008200bd2990131004e0e186c50d924afc0078009000a004c124801d0349004e00780350036070c362917f079e08c40898a991616341c23f8022802300140e186c90d8a0a5414d801300ee0042009c113001e0c5c00282a3052a033c0e186c70d8a09140bb904100e64524780803b14ed00460e1800504121b14101800f282219e40e186c9000a0a6c18b82ff05460a5410480e3019e08c4363801b035e078c00881dd01e2570c06a804d0172067c4a88dfc80230024089805709aa014c04a400f800a070c36486c5022609140d785cd13464a7c044800f0602145c17f8513034e3f0419b8233044a03a478080e3052a26d401c8077002e02ec782400f800a09144d18d2a8013001412280df001e002400985cd1346004411c40138012003c0d780c7274d002606680df000a0914089801b00120842007c0cd01be00141228113035e006c0a081150013082c0a485cd122e263403d8036800b002407080df000a029431c800f048a070c36286c7022605dc11e8a811e01001600480cd048a003c82081c30d8a1b1c0898177000a028498c937a801f002411e82450226003c0a4898d1e02004c01c400f804a003c76c40258012038406f86391e12044c00d862f144a01fc50c4011836634aa007c00901c2037c31c823d03861b2436386c5003640045a281e30c5e276414581e7047e013c0078deb03661c42007c23d01be2b8c10d814104710016004823d01c203340e186c5022626340478f01001e4c6403e8005229a2a62007c0110055) (ReplayFast.packedGroup 5 0x4aa451c4003805a00943178013005e0d3c1a9817d024a00142f2801300620764520805700a6000c30f824c80634fac170402f8c5e1a545fb86dd104a209c3b787e3024a0b7417086650446500a016c0250c5e004c0558213024a00142f28b5a805318bc00982c703ee41ec88680aa804b006c31780130352002c01282c706aa01e2012c01f004a17940774025803600a40d4862f00261a1c012802b269e28f2015c01f033900a600d897f035100960098029004a006c528402980363eb2012c01b035218bc34a940f14b62be404d8b2c8047006c5c1401f806a0012006c695001a1a1c16584e10cd1003641287eb0c5e1b6c2db85b90932017c0f8800d0161004e005801f0026003c56640138046080400d802500362aec002803500261684738804119f601d49534025958e02040ac4023802603ca00fc01b02ae17ac0128ac70b5a4f5400f8c1f25520d4c53d80231465009e2fe8004804b001400d93d50026055c2f28035003218bc9a780dd1466051c55940138036004c00293d514662aec045814925522b32009c0050036055c2f280351576004c045802f0292007c1a9802380aa2a32009ca7b00361a5c0ab835515760abc00f81cd00ce2b1c0098a8d2d5a536c116895a8027055c022897119f63c6a007c1490009002e4ed80078036001c007800b00464d8c0098a168047006c9b18a1705fa077c55b400b8036003c2828005004605244e180050bca002a011c043024a022c9b2812e80270494045812e801f006c00381d7004206ac50b804d024a04ec4fa40078036285c00386850042004c00789c30b7e26f400d8017051a00b41a282cf0179004e0ad809f024a188c427400f800a001c00789bd024a4d8c427400f80361a142f280170c460a34156934f0ade1ef436c82530fbe553c2df8ac6800f276c00380210086049401f8a22800f001401a80010036001401a8835109e001c9b2400580360014007812503521a1c08e801302de010c15794c50c42496c5c140138036001400781250d0e06c4013400f8042006c55d800f004a00b40ae8ac70a52001408e8013006e00e4011803102fe17ac317802b01ba00a40d1403180360274040805d02b208042eb4023801e00940168013007200dc0ae8ac70a521a140118005023a0d4c0188a8f04c60274316805d01b64d3c2eb856f046e28b2018c5eb0c5e00ac06e8029150900b6ace815a802700940ae8ac70a52008c0d7800f000a0474009803d01d2168c56685eb0c5e037401580292b3e068a015d2550b19004e0ae8ac7035e137494d8151002606fa012c15d158e14a4011800f069e0b3c01596428047006c007834f000a)) (q (ReplayFast.packedGroup 4 0x3400980030d0e001400385e5003e009c06b80d30046006400b401f801a15a400f86230052005a00fc0050ad2000c0098007055e17943438252803b007c0904015803e005200dc01b003900a600f8234804f006c5cc402580364f5200cc01f028d005e00d8a5a8023006c5cf400d8036002c0b780170025000e00d8001029606a40098125000a0524005808b00de000c00c8059079e4c346af4003803606a4000814b0292022c0058013024a000c9868e088007006c00f806f0352022c0098125012604c45b981470426344a000c01100060034009801f028e006c00f81a9024a000409080510315006600d8059079e394a006c01b002206a40098191001616b43438005004e179400c85290316077c0d0822711fa216465696ab102619940ed83b90019006600d80188023004c0058003035e00840148025003e006c34a862f002255cc59681931706007c0df85e50c420932008c125002214a405f40118c5e03043c98825251e0d3c1a9801124ea2ce2012c01b0052009498a813113664b2c0b7402980420094005800303f64d4c1a7835324ea261a012c01b00160abc0bd813100b6004c09385ad1bf607f43178e0e802f022c01240038036000c00b801b0006004c4ab817d021604c4417402580de0412001c013000e004c01486870006) (q (ReplayFast.packedGroup 3 0x3c000801100021a1400b800b000e004c001812500324ddc2b487bd001a005200cc0030026002c00c87930ede0b84110801b137100669ba800a802f000400880011756004c092803f0041001e0038009800a00240058003004a000400782af175600345c78621298900360ef800480130004002800f0a520042003c003000a001c6ab800b001e0abc69f810b001208f40fe8033043d001e0008005000e0d3c005800f055e0d5469f8b0524ea042a003c005001e00041a98b3e800b001c00281250025001e0058005001a004c0018687055e035c1588007003207ec00e8b8b00ce020484e400794aa00ac94e8a40800b) (ReplayFast.packedGroup 0 0x2800f000200240018013020a0042001c069000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32219 : (runProg 6 (evenMask 217) (s32219,get4 s32219 0) p32219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h50 h56 h63 h64 h76 h80 h84 h90 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32219 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R Z7849 u108 108),(R u1 Z6 1)⟩,⟨Z943,(R (R (R Z5121 u50 50) u84 84) u114 114),Z943,Z943⟩,⟨Z1821,Z6214,Z1821,Z1821⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z7074 u16 16) u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4215,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5327 u90 90),Z1129,Z1129⟩,⟨Z1966,Z6654,Z1966,Z1966⟩,⟨Z2965,Z7241,Z2965,Z2965⟩⟩,⟨⟨(R Z386 u80 80),Z4523,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1384,(R (R Z5488 u50 50) u114 114),Z1384,Z1384⟩,⟨Z2171,Z6793,Z2171,Z2171⟩,⟨Z3351,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4969,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5710,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u107 Z2438 107),Z6887,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3589,(R Z7628 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z5170 u84 84),Z982,Z982⟩,⟨Z1837,(R (R Z6342 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7091 u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z286,(R Z4282 u90 90),Z286,Z286⟩,⟨(R u71 Z1172 71),(R Z5350 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6722,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7302 u16 16) u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4644,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1461,Z5530,Z1461,Z1461⟩,⟨(R (R u107 Z2240 107) u108 108),Z6811,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3422,(R (R (R Z7475 u16 16) u80 80) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨(R u1 Z1672 1),(R (R Z5777 u50 50) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z6935 u16 16) u80 80),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3633,Z7717,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4074,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1064 117),(R (R Z5229 u50 50) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1868 u108 108),Z6430,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2884 56),(R Z7128 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4348 u50 50) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5390 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2057,Z6741,Z2057,Z2057⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4906 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1530 126),(R (R Z5575 u50 50) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6837,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,(R Z7502 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z828 1),(R Z5060 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1739,Z5998,Z1739,Z1739⟩,⟨Z2642,Z6969,Z2642,Z2642⟩,⟨Z3677,(R (R Z7763 u28 28) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4152 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z5286 u50 50) u114 114),Z1103,Z1103⟩,⟨Z1927,(R Z6533 u28 28),Z1927,Z1927⟩,⟨(R u57 Z2941 57),Z7182,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4431,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5429,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2093 57),Z6773,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7418 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,(R Z4940 u90 90),Z626,Z626⟩,⟨Z1581,(R (R Z5641 u50 50) u114 114),Z1581,Z1581⟩,⟨(R u126 Z2382 126),Z6860,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,Z7541,Z3524,Z3524⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5088 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1788,Z6102,Z1788,Z1788⟩,⟨Z2664,Z7016,Z2664,Z2664⟩,⟨Z3760,Z7806,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R Z5136 u84 84),Z961,Z961⟩,⟨Z1825,(R (R Z6294 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u117 Z2752 117),(R (R (R Z7078 u16 16) u80 80) u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4231 u50 50) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5332 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1976,(R Z6674 u108 108),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7274 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4532 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z5509,Z1390,Z1390⟩,⟨(R Z2186 u108 108),Z6797,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3359,(R (R (R Z7452 u16 16) u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z683,Z4977,Z683,Z683⟩,⟨Z1639,Z5730,Z1639,Z1639⟩,⟨Z2459,(R Z6913 u108 108),Z2459,Z2459⟩,⟨Z3595,Z7635,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5178 u50 50) u84 84) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1847,Z6370,Z1847,Z1847⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7098,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z290,(R Z4294 u90 90),Z290,Z290⟩,⟨Z1193,(R Z5356 u90 90),Z1193,Z1193⟩,⟨(R u71 Z2019 71),Z6726,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3092 u64 64),Z7326,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z473,Z4666,Z473,Z473⟩,⟨(R (R Z1472 u30 30) u61 61),Z5540,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2255 12),Z6816,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3434,(R (R (R Z7483 u16 16) u80 80) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R (R Z5826 u50 50) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6939 u16 16) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3644,(R Z7739 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4091,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5242,Z1077,Z1077⟩,⟨Z1893,Z6486,Z1893,Z1893⟩,⟨(R u56 Z2891 56),(R Z7135 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4375,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5398 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2069,Z6746,Z2069,Z2069⟩,⟨(R u126 Z3203 126),(R (R Z7403 u16 16) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4911 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u126 Z1542 126),Z5598,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2328,(R Z6843 u28 28),Z2328,Z2328⟩,⟨Z3495,(R Z7512 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5067 u50 50) u84 84) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1751,(R Z6014 u108 108),Z1751,Z1751⟩,⟨Z2646,(R Z6982 u28 28),Z2646,Z2646⟩,⟨Z3710,Z7769,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4166 u50 50) u84 84) u114 114),Z141,Z141⟩,⟨Z1108,(R (R Z5298 u50 50) u114 114),Z1108,Z1108⟩,⟨Z1940,(R (R Z6554 u28 28) u108 108),Z1940,Z1940⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7195 u16 16) u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4448 u50 50) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R (R Z5437 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z6780 u16 16) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7422 u16 16) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z632,(R Z4945 u90 90),Z632,Z632⟩,⟨Z1590,(R (R Z5657 u50 50) u114 114),Z1590,Z1590⟩,⟨(R u126 Z2390 126),Z6867,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,(R Z7578 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5095 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1792,(R Z6130 u28 28),Z1792,Z1792⟩,⟨(R u56 Z2672 56),Z7040,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3784,(R Z7812 u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R Z5146 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,(R (R (R Z6310 u16 16) u28 28) u80 80),Z1829,Z1829⟩,⟨(R u117 Z2761 117),Z7082,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z247,(R Z4255 u90 90),Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5338 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z6698 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R (R Z7293 u16 16) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4567 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,Z5514,Z1427,Z1427⟩,⟨(R u107 Z2228 107),Z6801,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3376,(R (R Z7459 u16 16) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z695,Z4984,Z695,Z695⟩,⟨(R Z1653 u80 80),(R (R Z5741 u50 50) u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6925,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3614,(R Z7678 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4058 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u53 53),(R Z5200 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1854,(R Z6386 u108 108),Z1854,Z1854⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7103 u108 108),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z294,Z4331,Z294,Z294⟩,⟨(R u56 Z1202 56),(R Z5363 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2030,(R (R Z6733 u16 16) u80 80),Z2030,Z2030⟩,⟨Z3102,(R Z7356 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4676 u50 50) u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1484,Z5549,Z1484,Z1484⟩,⟨Z2259,Z6824,Z2259,Z2259⟩,⟨Z3445,(R (R Z7488 u16 16) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),Z5034,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5954,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6946,Z2620,Z2620⟩,⟨Z3656,(R (R Z7744 u28 28) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4123 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1086,Z5258,Z1086,Z1086⟩,⟨Z1902,Z6502,Z1902,Z1902⟩,⟨(R (R u56 Z2900 56) u64 64),Z7147,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4392,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5410 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2078,Z6756,Z2078,Z2078⟩,⟨(R u126 Z3207 126),(R (R Z7408 u16 16) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,(R Z4921 u90 90),Z599,Z599⟩,⟨Z1554,Z5610,Z1554,Z1554⟩,⟨Z2339,Z6848,Z2339,Z2339⟩,⟨Z3503,Z7516,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5075 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z6050,Z1760,Z1760⟩,⟨Z2655,(R Z6993 u28 28),Z2655,Z2655⟩,⟨Z3733,(R Z7787 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z164,(R Z4182 u84 84),Z164,Z164⟩,⟨Z1119,(R Z5315 u90 90),Z1119,Z1119⟩,⟨Z1952,Z6610,Z1952,Z1952⟩,⟨(R u121 Z2953 121),(R (R Z7200 u16 16) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4475,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,(R (R Z5458 u50 50) u114 114),Z1370,Z1370⟩,⟨(R u121 Z2126 121),(R (R Z6785 u16 16) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R (R Z7439 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z646,Z4952,Z646,Z646⟩,⟨(R Z1602 u127 127),Z5670,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2401,(R Z6874 u108 108),Z2401,Z2401⟩,⟨Z3566,(R Z7588 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z921,(R Z5107 u84 84),Z921,Z921⟩,⟨(R u107 Z1799 107),Z6150,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2684 56),Z7062,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3826,Z7824,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,(R Z5152 u84 84),Z974,Z974⟩,⟨Z1833,(R (R Z6330 u16 16) u80 80),Z1833,Z1833⟩,⟨(R (R u117 Z2769 117) u125 125),Z7086,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z269,(R Z4271 u90 90),Z269,Z269⟩,⟨(R u71 Z1165 71),(R Z5344 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6717,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R (R Z7298 u16 16) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4623,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5521,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6807,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3384,(R (R Z7465 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4996 u50 50) u114 114),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1657 u80 80),(R (R Z5768 u50 50) u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6931,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3618,(R (R Z7693 u28 28) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4066,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R (R Z5216 u50 50) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1863,Z6406,Z1863,Z1863⟩,⟨(R (R Z2876 u120 120) u127 127),Z7120,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4343,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1229 u84 84),(R Z5375 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2044 56),Z6737,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3118 u108 108),Z7375,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z493,Z4702,Z493,Z493⟩,⟨(R Z1496 u125 125),(R (R Z5566 u50 50) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2295,Z6832,Z2295,Z2295⟩,⟨Z3452,Z7496,Z3452,Z3452⟩⟩,⟨⟨Z811,(R (R Z5042 u50 50) u114 114),Z811,Z811⟩,⟨Z1717,Z5978,Z1717,Z1717⟩,⟨Z2635,Z6957,Z2635,Z2635⟩,⟨Z3670,(R Z7753 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4138 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1095,Z5270,Z1095,Z1095⟩,⟨(R u117 Z1914 117),Z6514,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2933 57),(R Z7163 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4400 u50 50) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1282 u90 90),Z5421,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2082 u120 120),(R (R Z6764 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 Z3231 63),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z606,Z4935,Z606,Z606⟩,⟨(R u63 Z1566 63),(R (R Z5626 u50 50) u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2346 u125 125),Z6856,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,(R Z7522 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z875,(R (R Z5081 u84 84) u90 90),Z875,Z875⟩,⟨(R Z1764 u114 114),Z6082,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2660,(R Z6999 u28 28),Z2660,Z2660⟩,⟨Z3741,Z7800,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4199,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1125,(R Z5320 u90 90),Z1125,Z1125⟩,⟨Z1957,Z6634,Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7210,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4491 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1376,(R (R Z5467 u50 50) u114 114),Z1376,Z1376⟩,⟨(R Z2157 u46 46),(R (R (R Z6789 u16 16) u80 80) u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3335,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z651,(R (R Z4960 u50 50) u114 114),Z651,Z651⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨Z2429,(R Z6879 u108 108),Z2429,Z2429⟩,⟨Z3572,(R Z7608 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z938,(R Z5116 u84 84),Z938,Z938⟩,⟨Z1814,Z6166,Z1814,Z1814⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z7070 u16 16) u80 80),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3830,Z7835,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R Z7851 u108 108),(R u1 Z7 1)⟩,⟨Z954,(R Z5125 u84 84),Z954,Z954⟩,⟨Z1822,Z6226,Z1822,Z1822⟩,⟨(R u117 Z2746 117),(R (R Z7075 u16 16) u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4223,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5328 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1971,(R Z6658 u108 108),Z1971,Z1971⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7243,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4527,Z387,Z387⟩,⟨Z1387,Z5492,Z1387,Z1387⟩,⟨Z2180,Z6794,Z2180,Z2180⟩,⟨Z3352,(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4971,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5711 u50 50) u114 114),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z6889,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3591,(R Z7629 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R (R (R Z5172 u50 50) u84 84) u114 114),Z983,Z983⟩,⟨Z1838,Z6350,Z1838,Z1838⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7092,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z287,(R Z4283 u90 90),Z287,Z287⟩,⟨(R u71 Z1174 71),(R Z5352 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6723,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),(R (R (R Z7303 u16 16) u80 80) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4650 u50 50) u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5532,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3425,(R (R (R Z7479 u16 16) u80 80) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z5013,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R Z5817 u50 50) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3635,(R Z7723 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1067 117),Z5236,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1869 u108 108),Z6442,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2885 56),(R Z7130 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4362,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5391 u50 50) u90 90) u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2058,Z6743,Z2058,Z2058⟩,⟨(R u126 Z3200 126),(R (R Z7400 u16 16) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4907 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1535 126),Z5579,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6839 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3488,Z7503,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R Z5062 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,Z6002,Z1740,Z1740⟩,⟨Z2643,(R Z6972 u28 28),Z2643,Z2643⟩,⟨Z3691,(R (R Z7764 u28 28) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4159 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,Z5290,Z1104,Z1104⟩,⟨Z1928,(R Z6538 u28 28),Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R (R Z7188 u16 16) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4439,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,Z5431,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6774,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3302 126),(R (R (R Z7419 u16 16) u80 80) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z628,(R Z4941 u90 90),Z628,Z628⟩,⟨Z1582,Z5645,Z1582,Z1582⟩,⟨(R u126 Z2384 126),Z6861,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3528,(R Z7557 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5089 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1789 u43 43),Z6114,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2665,Z7024,Z2665,Z2665⟩,⟨Z3762,(R Z7808 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R Z5138 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1826,(R (R Z6298 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u117 Z2755 117),(R (R Z7079 u16 16) u80 80),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4232 u50 50) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5333 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z6682,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7275,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4536,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5510,Z1391,Z1391⟩,⟨Z2187,Z6798,Z2187,Z2187⟩,⟨Z3372,(R (R Z7456 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z684,Z4980,Z684,Z684⟩,⟨Z1641,(R (R Z5732 u50 50) u114 114),Z1641,Z1641⟩,⟨(R (R Z2475 u46 46) u64 64),Z6919,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3596,Z7638,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5181 u50 50) u84 84) u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1848,Z6374,Z1848,Z1848⟩,⟨(R u126 Z2818 126),Z7099,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z291,(R Z4306 u90 90),Z291,Z291⟩,⟨(R u56 Z1195 56),(R (R (R Z5357 u50 50) u90 90) u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2021 71),(R Z6727 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7338,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z484,Z4668,Z484,Z484⟩,⟨(R Z1473 u61 61),Z5544,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2256,Z6817,Z2256,Z2256⟩,⟨Z3437,(R (R (R Z7484 u16 16) u80 80) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z725 7),Z5019,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R (R Z5838 u50 50) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6940 u16 16) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3645,(R Z7741 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4099 u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5245,Z1079,Z1079⟩,⟨(R Z1894 u53 53),(R Z6493 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2894 56),(R Z7136 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4379,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),(R Z5401 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,Z6748,Z2071,Z2071⟩,⟨(R u126 Z3204 126),(R (R Z7405 u16 16) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4914 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 Z1546 126),Z5601,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2330,(R (R Z6844 u28 28) u108 108),Z2330,Z2330⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),(R Z5071 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,Z6022,Z1753,Z1753⟩,⟨Z2647,Z6983,Z2647,Z2647⟩,⟨Z3712,Z7771,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R (R Z4167 u50 50) u84 84) u114 114),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1109,(R (R Z5301 u50 50) u114 114),Z1109,Z1109⟩,⟨(R Z1945 u46 46),(R Z6562 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2949 121),(R (R Z7197 u16 16) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4452,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),Z5438,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6782 u16 16) u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3317,(R (R (R Z7424 u16 16) u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z635,(R (R (R Z4946 u50 50) u90 90) u114 114),Z635,Z635⟩,⟨Z1591,Z5661,Z1591,Z1591⟩,⟨(R u126 Z2391 126),Z6869,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,Z7581,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5096 u50 50) u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1793 107),Z6134,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2673 56),(R Z7049 u108 108),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3786,(R Z7813 u108 108),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5149 u84 84),Z969,Z969⟩,⟨Z1830,(R (R Z6322 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u117 Z2764 117),Z7083,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z263,(R Z4256 u90 90),Z263,Z263⟩,⟨(R u71 Z1158 71),(R Z5340 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6710,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R (R Z7294 u16 16) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4568 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5515 u50 50) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2230 107),(R Z6802 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3378,(R (R Z7461 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z696,(R (R Z4985 u50 50) u114 114),Z696,Z696⟩,⟨Z1654,Z5761,Z1654,Z1654⟩,⟨Z2482,Z6926,Z2482,Z2482⟩,⟨Z3615,(R Z7688 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4059 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1048 u53 53),(R (R (R Z5202 u50 50) u90 90) u114 114),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1856,Z6394,Z1856,Z1856⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7104,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z295,Z4332,Z295,Z295⟩,⟨Z1203,(R (R (R Z5367 u50 50) u90 90) u114 114),Z1203,Z1203⟩,⟨(R u56 Z2036 56),Z6734,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3104,(R Z7357 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4686 u50 50) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1487,Z5559,Z1487,Z1487⟩,⟨(R u12 Z2260 12),(R Z6825 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3446,Z7490,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5036 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6948,Z2623,Z2623⟩,⟨Z3661,(R Z7749 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4124 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5261,Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z6506,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7148 u108 108),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4396,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5418,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u120 120),Z6758,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3208 126),(R (R Z7409 u16 16) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z602,Z4924,Z602,Z602⟩,⟨(R u63 Z1557 63),(R (R Z5611 u50 50) u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2342 u125 125),Z6849,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3505,Z7517,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5076 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1761 u114 114),Z6058,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2656,(R Z6995 u28 28),Z2656,Z2656⟩,⟨Z3735,(R Z7792 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4184 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R Z5316 u90 90),Z1121,Z1121⟩,⟨Z1953,(R Z6614 u108 108),Z1953,Z1953⟩,⟨(R u121 Z2955 121),(R (R Z7201 u16 16) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4487,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5462,Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R (R Z6786 u16 16) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R (R (R Z7440 u16 16) u80 80) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z647,Z4953,Z647,Z647⟩,⟨(R Z1603 u127 127),(R (R Z5681 u50 50) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2404 63),Z6875,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3568,(R (R Z7593 u28 28) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z922,(R Z5108 u84 84),Z922,Z922⟩,⟨(R u107 Z1802 107),(R Z6154 u108 108),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u56 Z2685 56),(R Z7064 u108 108),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3827,Z7825,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z5155 u84 84),Z976,Z976⟩,⟨Z1834,(R (R (R Z6333 u16 16) u80 80) u108 108),Z1834,Z1834⟩,⟨(R (R u117 Z2770 117) u125 125),Z7087,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z270,(R Z4274 u90 90),Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z5345 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z6718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R (R Z7299 u16 16) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R (R Z4627 u50 50) u114 114),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),Z5522,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6808 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3385,(R (R Z7469 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z702 u80 80),Z5000,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1658 u80 80),Z5769,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z6932 u16 16) u80 80),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3619,(R Z7695 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4067,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5220,Z1054,Z1054⟩,⟨(R Z1865 u108 108),Z6418,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2879 56),Z7123,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4344,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5376 u50 50) u90 90) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2047 56),(R Z6738 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3119,Z7383,Z3119,Z3119⟩⟩,⟨⟨(R u12 Z499 12),Z4704,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1497 u125 125),Z5567,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2310,Z6833,Z2310,Z2310⟩,⟨Z3454,(R Z7497 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5045 u50 50) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z5982,Z1723,Z1723⟩,⟨Z2637,Z6960,Z2637,Z2637⟩,⟨Z3671,(R Z7754 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4139 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5271 u50 50) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1919,(R Z6518 u108 108),Z1919,Z1919⟩,⟨(R u57 Z2936 57),Z7165,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4404,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5424,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2083,Z6766,Z2083,Z2083⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7415 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z609,(R Z4937 u90 90),Z609,Z609⟩,⟨(R u63 Z1568 63),Z5630,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2347 u125 125),Z6857,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3519,(R Z7523 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z878,(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),Z878,Z878⟩,⟨Z1765,(R Z6086 u108 108),Z1765,Z1765⟩,⟨Z2661,Z7003,Z2661,Z2661⟩,⟨Z3756,Z7801,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4203,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1126,(R (R (R Z5321 u50 50) u90 90) u114 114),Z1126,Z1126⟩,⟨Z1961,(R Z6638 u108 108),Z1961,Z1961⟩,⟨(R u121 Z2962 121),(R Z7211 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4492 u50 50) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,Z5471,Z1378,Z1378⟩,⟨(R Z2159 u46 46),(R (R Z6790 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3337,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z652,Z4964,Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5693 u50 50) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z6880 u108 108),Z2431,Z2431⟩,⟨Z3574,(R Z7614 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z940,(R Z5117 u84 84),Z940,Z940⟩,⟨Z1818,(R (R Z6174 u16 16) u80 80),Z1818,Z1818⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z7071 u16 16) u80 80),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3831,(R Z7844 u108 108),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R (R (R Z5132 u50 50) u84 84) u114 114),Z956,Z956⟩,⟨Z1823,Z6245,Z1823,Z1823⟩,⟨(R u117 Z2749 117),(R (R Z7076 u16 16) u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4224,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5329 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1974,Z6666,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7244 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4530 u50 50) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R (R Z5494 u50 50) u114 114),Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z6795,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3353,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4972,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1633,Z5715,Z1633,Z1633⟩,⟨(R Z2451 u127 127),Z6890,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3593,(R Z7633 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R Z5173 u84 84),Z986,Z986⟩,⟨Z1839,Z6358,Z1839,Z1839⟩,⟨(R u62 Z2792 62),Z7093,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z288,(R (R (R Z4291 u50 50) u90 90) u114 114),Z288,Z288⟩,⟨(R u71 Z1175 71),(R Z5353 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6724,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7309,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4651 u50 50) u114 114),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5535,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2253,Z6813,Z2253,Z2253⟩,⟨Z3427,(R (R Z7481 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),Z5014,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R (R Z6937 u16 16) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R Z7728 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4082,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,Z5240,Z1070,Z1070⟩,⟨(R Z1870 u108 108),Z6446,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2888 56),(R (R Z7133 u28 28) u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z310 7),Z4371,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1235,(R Z5395 u90 90),Z1235,Z1235⟩,⟨Z2061,(R Z6744 u108 108),Z2061,Z2061⟩,⟨(R u126 Z3201 126),(R (R (R Z7401 u16 16) u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4908 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1536 126),Z5590,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2323,(R Z6840 u28 28),Z2323,Z2323⟩,⟨Z3489,Z7504,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R Z5063 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z6006,Z1743,Z1743⟩,⟨Z2644,Z6973,Z2644,Z2644⟩,⟨Z3707,(R (R Z7765 u28 28) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R Z5292 u50 50) u114 114),Z1105,Z1105⟩,⟨Z1931,(R Z6542 u28 28),Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R (R Z7189 u16 16) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4443,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z6777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),(R (R Z7420 u16 16) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z629,(R Z4942 u90 90),Z629,Z629⟩,⟨Z1584,Z5653,Z1584,Z1584⟩,⟨(R u126 Z2386 126),Z6864,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,Z7559,Z3531,Z3531⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5091 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1790 u43 43),Z6118,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2666,Z7026,Z2666,Z2666⟩,⟨Z3763,Z7809,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z5141 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1827,(R (R Z6305 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u117 Z2757 117),(R (R Z7080 u16 16) u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4236,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5334 u50 50) u90 90) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z6686,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z7283 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z4548,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,Z5511,Z1392,Z1392⟩,⟨(R Z2188 u108 108),Z6799,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3373,(R (R (R Z7457 u16 16) u80 80) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z685,Z4981,Z685,Z685⟩,⟨Z1643,Z5736,Z1643,Z1643⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6920,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3609,(R (R Z7648 u28 28) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5194 u90 90),Z1023,Z1023⟩,⟨Z1850,Z6378,Z1850,Z1850⟩,⟨Z2825,Z7100,Z2825,Z2825⟩⟩,⟨⟨Z292,Z4315,Z292,Z292⟩,⟨(R u56 Z1197 56),(R Z5358 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2022 71),Z6729,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7347,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4674 u50 50) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1479,(R (R Z5545 u50 50) u114 114),Z1479,Z1479⟩,⟨(R u12 Z2257 12),Z6820,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3439,(R (R (R Z7485 u16 16) u80 80) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z742 71),Z5029,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5841 u50 50) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R (R Z6941 u16 16) u80 80),Z2613,Z2613⟩,⟨Z3649,(R Z7742 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5248,Z1082,Z1082⟩,⟨Z1899,(R Z6494 u28 28),Z1899,Z1899⟩,⟨(R u56 Z2897 56),(R Z7141 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4383,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5403 u50 50) u90 90) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,(R (R Z6749 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u126 Z3205 126),(R (R Z7406 u16 16) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R Z4915 u50 50) u84 84) u114 114),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R Z1547 u90 90),(R (R Z5602 u50 50) u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2334,(R Z6846 u28 28),Z2334,Z2334⟩,⟨Z3500,Z7514,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5073 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z6026,Z1756,Z1756⟩,⟨Z2649,Z6987,Z2649,Z2649⟩,⟨Z3713,(R Z7772 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z4168 u50 50) u84 84) u114 114),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1112,(R Z5313 u90 90),Z1112,Z1112⟩,⟨(R Z1948 u46 46),Z6582,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2951 121),(R (R (R Z7198 u16 16) u80 80) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4464,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,Z5441,Z1368,Z1368⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3318,(R (R Z7426 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z641,(R Z4947 u90 90),Z641,Z641⟩,⟨Z1600,Z5665,Z1600,Z1600⟩,⟨(R u126 Z2393 126),(R Z6870 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3563,(R Z7584 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z917,(R Z5102 u84 84),Z917,Z917⟩,⟨Z1794,Z6138,Z1794,Z1794⟩,⟨Z2675,(R (R Z7053 u16 16) u80 80),Z2675,Z2675⟩,⟨Z3787,Z7815,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R Z5150 u84 84),Z971,Z971⟩,⟨Z1831,(R (R Z6325 u16 16) u80 80),Z1831,Z1831⟩,⟨(R (R u117 Z2766 117) u125 125),Z7084,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z267,(R Z4260 u90 90),Z267,Z267⟩,⟨(R u71 Z1161 71),(R Z5341 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6714,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7295 u16 16) u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5516,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2232 107),Z6804,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3380,(R (R Z7463 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z699 u80 80),Z4989,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5762 u50 50) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2488,Z6929,Z2488,Z2488⟩,⟨Z3616,(R Z7689 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4060 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u53 53),(R Z5206 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1857,Z6398,Z1857,Z1857⟩,⟨(R u117 Z2863 117),Z7107,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z296,Z4339,Z296,Z296⟩,⟨Z1210,(R Z5371 u90 90),Z1210,Z1210⟩,⟨Z2041,Z6735,Z2041,Z2041⟩,⟨Z3106,Z7365,Z3106,Z3106⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4687 u50 50) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1490,(R (R Z5560 u50 50) u114 114),Z1490,Z1490⟩,⟨(R u12 Z2261 12),(R Z6829 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3449,(R Z7491 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z749 71),Z5037,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R (R Z5970 u16 16) u80 80),Z1706,Z1706⟩,⟨Z2632,(R Z6949 u28 28),Z2632,Z2632⟩,⟨Z3663,(R (R Z7750 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4127 u84 84) u90 90),Z87,Z87⟩,⟨Z1089,(R (R Z5262 u50 50) u114 114),Z1089,Z1089⟩,⟨(R u117 Z1905 117),Z6510,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7150,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4398 u50 50) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),Z5419,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),Z6759,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3209 126),(R (R Z7410 u16 16) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z603,Z4927,Z603,Z603⟩,⟨(R u63 Z1560 63),Z5615,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2344 u125 125),Z6851,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3506,(R Z7518 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z859,(R (R Z5078 u84 84) u90 90),Z859,Z859⟩,⟨(R Z1762 u114 114),Z6074,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2658,(R Z6996 u28 28),Z2658,Z2658⟩,⟨Z3737,Z7798,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4191 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1123,(R Z5317 u90 90),Z1123,Z1123⟩,⟨Z1954,Z6622,Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z7204,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4489 u50 50) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,Z5465,Z1373,Z1373⟩,⟨Z2136,(R (R Z6787 u16 16) u80 80),Z2136,Z2136⟩,⟨Z3328,(R (R Z7442 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z649,Z4956,Z649,Z649⟩,⟨(R Z1604 u127 127),Z5685,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2415 63),Z6876,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3569,(R Z7595 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z924,(R (R (R Z5109 u50 50) u84 84) u114 114),Z924,Z924⟩,⟨(R u107 Z1805 107),Z6158,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2686,(R (R Z7068 u16 16) u80 80),Z2686,Z2686⟩,⟨Z3828,(R Z7827 u108 108),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,(R Z5165 u84 84),Z977,Z977⟩,⟨Z1835,(R (R (R Z6334 u16 16) u80 80) u108 108),Z1835,Z1835⟩,⟨(R (R u117 Z2771 117) u125 125),Z7088,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z284,(R Z4275 u90 90),Z284,Z284⟩,⟨(R u71 Z1169 71),(R (R (R Z5346 u50 50) u90 90) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6719,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7300 u16 16) u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z440,Z4641,Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5525,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6809,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3388,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z703,Z5002,Z703,Z703⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u80 80),(R (R Z6933 u16 16) u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3620,(R Z7696 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4068,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1056 117),Z5225,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1866 u108 108),Z6422,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2881 56),(R Z7124 u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4346 u50 50) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5377 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 Z2050 56),Z6739,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3120 u108 108),Z7390,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4904 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1498 u125 125),Z5570,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6834,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3455,Z7499,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5057 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,Z5986,Z1734,Z1734⟩,⟨Z2638,Z6965,Z2638,Z2638⟩,⟨Z3672,(R (R Z7759 u28 28) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4147 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1100 u30 30),Z5275,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1924,Z6526,Z1924,Z1924⟩,⟨(R u57 Z2937 57),Z7166,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4414,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5425 u50 50) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),Z6771,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7416 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,(R Z4938 u90 90),Z620,Z620⟩,⟨Z1574,(R (R Z5632 u50 50) u114 114),Z1574,Z1574⟩,⟨(R u126 Z2377 126),Z6858,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,(R (R Z7527 u28 28) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z885,(R (R Z5083 u84 84) u90 90),Z885,Z885⟩,⟨Z1771,Z6094,Z1771,Z1771⟩,⟨Z2662,Z7011,Z2662,Z2662⟩,⟨Z3758,Z7803,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4208,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1127,(R Z5322 u90 90),Z1127,Z1127⟩,⟨Z1962,Z6646,Z1962,Z1962⟩,⟨(R u121 Z2963 121),(R Z7223 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4508,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1379,(R (R Z5482 u50 50) u114 114),Z1379,Z1379⟩,⟨(R Z2161 u46 46),(R (R Z6791 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3339,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z657,Z4966,Z657,Z657⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5696 u50 50) u114 114),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z6881,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3575,(R Z7619 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z941,(R Z5119 u84 84),Z941,Z941⟩,⟨Z1819,Z6178,Z1819,Z1819⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z7072 u16 16) u28 28) u80 80),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3833,(R Z7845 u108 108),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R Z5133 u84 84),Z958,Z958⟩,⟨Z1824,Z6269,Z1824,Z1824⟩,⟨(R u117 Z2751 117),(R (R Z7077 u16 16) u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4227,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5330 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1975,Z6670,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7273,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4531 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z5497 u50 50) u114 114),Z1389,Z1389⟩,⟨(R Z2185 u108 108),(R Z6796 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3357,(R (R (R Z7451 u16 16) u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4973 u50 50) u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1637,(R (R Z5726 u50 50) u114 114),Z1637,Z1637⟩,⟨Z2454,Z6911,Z2454,Z2454⟩,⟨Z3594,Z7634,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z5176 u84 84),Z989,Z989⟩,⟨Z1845,(R Z6362 u28 28),Z1845,Z1845⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7096,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z289,(R (R (R Z4292 u50 50) u90 90) u114 114),Z289,Z289⟩,⟨Z1182,(R Z5355 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6725,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z7314,Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R Z4652 u50 50) u114 114),Z459,Z459⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5536 u50 50) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2254,(R Z6814 u108 108),Z2254,Z2254⟩,⟨Z3433,(R (R Z7482 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5015 u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R (R Z5823 u50 50) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R (R Z6938 u16 16) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R (R Z7737 u28 28) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4084,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5241 u50 50) u114 114),Z1076,Z1076⟩,⟨Z1871,Z6450,Z1871,Z1871⟩,⟨(R u56 Z2890 56),(R Z7134 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4372,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5397 u50 50) u90 90) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2067,Z6745,Z2067,Z2067⟩,⟨(R u126 Z3202 126),(R (R Z7402 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4910 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1541 126),(R (R Z5592 u50 50) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2325,(R Z6841 u28 28),Z2325,Z2325⟩,⟨Z3491,Z7507,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R Z5066 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,Z6010,Z1749,Z1749⟩,⟨Z2645,Z6976,Z2645,Z2645⟩,⟨Z3708,(R Z7768 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,Z5296,Z1107,Z1107⟩,⟨Z1937,(R Z6550 u28 28),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R (R (R Z7192 u16 16) u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R (R Z4447 u50 50) u114 114),Z334,Z334⟩,⟨(R Z1363 u28 28),Z5436,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),(R (R Z6779 u16 16) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),(R (R Z7421 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z631,(R Z4944 u90 90),Z631,Z631⟩,⟨Z1585,Z5656,Z1585,Z1585⟩,⟨(R u126 Z2388 126),(R Z6865 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3533,(R Z7563 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5092 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1791 u43 43),Z6126,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2671 56),(R (R Z7038 u16 16) u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3764,Z7810,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5142 u50 50) u84 84) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1828,(R (R Z6306 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u117 Z2758 117),(R (R Z7081 u16 16) u80 80),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5335 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R Z6694 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7286,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4558,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5513,Z1393,Z1393⟩,⟨(R u107 Z2226 107),Z6800,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3375,(R (R Z7458 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z687,Z4983,Z687,Z687⟩,⟨Z1650,(R (R Z5738 u50 50) u114 114),Z1650,Z1650⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6923,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3613,(R Z7650 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,(R Z4052 u84 84),Z35,Z35⟩,⟨Z1044,(R Z5198 u90 90),Z1044,Z1044⟩,⟨Z1851,Z6382,Z1851,Z1851⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7102,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z293,Z4316,Z293,Z293⟩,⟨(R u56 Z1200 56),(R Z5361 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2023 71),Z6732,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7348,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4675 u50 50) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1481,Z5546,Z1481,Z1481⟩,⟨(R u12 Z2258 12),Z6822,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3443,(R (R Z7486 u16 16) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5030 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R Z5855 u50 50) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R (R (R Z6942 u16 16) u80 80) u108 108),Z2619,Z2619⟩,⟨Z3651,(R Z7743 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4122 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,(R (R Z5252 u50 50) u114 114),Z1083,Z1083⟩,⟨(R u117 Z1900 117),Z6498,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7145,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4391,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5406 u50 50) u90 90) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u120 120),Z6751,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3206 126),(R (R (R Z7407 u16 16) u80 80) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z4919 u84 84),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1553,Z5606,Z1553,Z1553⟩,⟨Z2336,(R Z6847 u28 28),Z2336,Z2336⟩,⟨Z3501,Z7515,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5074 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1759 u114 114),Z6046,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2651,Z6990,Z2651,Z2651⟩,⟨Z3715,(R Z7778 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4172 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1114,(R Z5314 u90 90),Z1114,Z1114⟩,⟨Z1951,Z6602,Z1951,Z1951⟩,⟨(R u121 Z2952 121),(R (R Z7199 u16 16) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4471,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,(R (R Z5448 u50 50) u114 114),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6784 u16 16) u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3319,(R (R (R Z7434 u16 16) u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z644,(R Z4950 u90 90),Z644,Z644⟩,⟨(R Z1601 u127 127),(R (R Z5666 u50 50) u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2394 126),Z6872,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,Z7586,Z3564,Z3564⟩⟩,⟨⟨Z919,(R Z5105 u84 84),Z919,Z919⟩,⟨(R u107 Z1796 107),Z6142,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2683 56),Z7054,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3823,(R Z7823 u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,(R (R (R Z5151 u50 50) u84 84) u114 114),Z973,Z973⟩,⟨Z1832,(R (R Z6326 u16 16) u80 80),Z1832,Z1832⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7085 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z268,(R Z4263 u90 90),Z268,Z268⟩,⟨(R u71 Z1163 71),(R Z5342 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R (R Z6716 u16 16) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5519,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2233 107),Z6806,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3382,(R (R (R Z7464 u16 16) u80 80) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z700 u80 80),Z4992,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1656 u80 80),Z5766,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2501 u108 108),Z6930,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3617,(R Z7690 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4063,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,Z5214,Z1051,Z1051⟩,⟨Z1860,Z6402,Z1860,Z1860⟩,⟨(R u117 Z2864 117),(R Z7118 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z297,Z4340,Z297,Z297⟩,⟨Z1222,(R Z5374 u90 90),Z1222,Z1222⟩,⟨(R u56 Z2042 56),Z6736,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3115,Z7372,Z3115,Z3115⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4688 u50 50) u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1495 u125 125),Z5564,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u12 Z2262 12),Z6830,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3451,Z7494,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨Z2634,Z6950,Z2634,Z2634⟩,⟨Z3665,(R Z7752 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,(R Z4131 u84 84),Z88,Z88⟩,⟨Z1092,Z5269,Z1092,Z1092⟩,⟨(R u117 Z1911 117),Z6513,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7153,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4399 u50 50) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),Z5420,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),Z6761,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7412 u16 16) u80 80),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z605,(R (R Z4931 u50 50) u114 114),Z605,Z605⟩,⟨(R u63 Z1563 63),Z5625,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2345 u125 125),(R Z6852 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3510,Z7520,Z3510,Z3510⟩⟩,⟨⟨Z864,(R (R Z5080 u84 84) u90 90),Z864,Z864⟩,⟨(R Z1763 u114 114),Z6078,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2659,(R (R Z6997 u28 28) u108 108),Z2659,Z2659⟩,⟨Z3739,(R Z7799 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4195,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1124,(R Z5319 u90 90),Z1124,Z1124⟩,⟨Z1955,Z6626,Z1955,Z1955⟩,⟨(R u121 Z2957 121),(R Z7205 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4490 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z5466,Z1375,Z1375⟩,⟨Z2151,(R (R Z6788 u16 16) u80 80),Z2151,Z2151⟩,⟨Z3333,(R (R Z7443 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z650,Z4959,Z650,Z650⟩,⟨(R Z1605 u127 127),(R (R Z5687 u50 50) u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2428 107),Z6877,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3570,Z7607,Z3570,Z3570⟩⟩,⟨⟨Z926,(R Z5110 u84 84),Z926,Z926⟩,⟨(R u107 Z1808 107),Z6162,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2700,(R (R Z7069 u16 16) u80 80),Z2700,Z2700⟩,⟨Z3829,(R Z7828 u108 108),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R (R (R Z5166 u50 50) u84 84) u114 114),Z980,Z980⟩,⟨Z1836,(R (R Z6338 u16 16) u80 80),Z1836,Z1836⟩,⟨Z2772,Z7090,Z2772,Z2772⟩⟩,⟨⟨Z285,(R Z4276 u90 90),Z285,Z285⟩,⟨(R u71 Z1171 71),(R Z5347 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6720,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3048 121),(R (R Z7301 u16 16) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z446,Z4642,Z446,Z446⟩,⟨Z1447,(R (R Z5526 u50 50) u114 114),Z1447,Z1447⟩,⟨(R (R u107 Z2239 107) u108 108),Z6810,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3390,(R (R Z7474 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5006 u50 50) u114 114),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u1 Z1666 1),(R (R Z5774 u50 50) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6934 u16 16) u80 80),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3632,Z7707,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1058 117),Z5227,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1867,Z6426,Z1867,Z1867⟩,⟨(R u56 Z2882 56),Z7127,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4347 u50 50) u114 114),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1232 u120 120),(R Z5380 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2052,Z6740,Z2052,Z2052⟩,⟨(R Z3121 u108 108),Z7391,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4905 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1499 u125 125),(R (R Z5572 u50 50) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6835 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,Z7501,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R Z5058 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u50 50),(R Z5990 u28 28),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2640,(R Z6967 u108 108),Z2640,Z2640⟩,⟨Z3675,(R Z7761 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),Z5285,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1925,Z6530,Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z7168 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4427,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),Z5426,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2091 57),Z6772,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7417 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,(R Z4939 u90 90),Z621,Z621⟩,⟨Z1580,(R (R Z5638 u50 50) u114 114),Z1580,Z1580⟩,⟨(R u126 Z2380 126),(R Z6859 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,(R Z7529 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z5086 u84 84) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1787 u43 43),Z6098,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2663,(R Z7012 u108 108),Z2663,Z2663⟩,⟨Z3759,(R Z7804 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,Z4211,Z194,Z194⟩,⟨Z1128,(R Z5325 u90 90),Z1128,Z1128⟩,⟨Z1963,Z6650,Z1963,Z1963⟩,⟨(R (R u121 Z2964 121) u125 125),Z7233,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4515,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,Z5486,Z1381,Z1381⟩,⟨(R Z2162 u46 46),(R (R Z6792 u16 16) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3341,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4968,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5700,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R (R Z6886 u16 16) u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3579,(R Z7623 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z942,(R Z5120 u84 84),Z942,Z942⟩,⟨Z1820,Z6190,Z1820,Z1820⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z7073 u16 16) u80 80),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3854,Z7846,Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32219 ok32219)
