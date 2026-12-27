import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035953267681312868) (lf 57349) (lf 57349)) (node (lf 58827026571307) (lf 8486457142587358347328) (lf 58827026571307) (lf 58827026571307)) (node (lf 9003002017000365523092) (lf 16845832272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 855774093852000292) (lf 3244303) (lf 3244303))) (node (node (lf 106507) (lf 1117004865827602456) (lf 106507) (lf 106507)) (node (lf 12886417590) (lf 1035940071595622476) (lf 12886417590) (lf 12886417590)) (node (lf 14832804045) (lf 8191029983444245594120) (lf 14832804045) (lf 14832804045)) (node (lf 3178833) (lf 118754235842640) (lf 3178833) (lf 3178833))) (node (node (lf 30238650343447) (lf 9371864818334892130348) (lf 30238650343447) (lf 30238650343447)) (node (lf 125908377215173) (lf 137997836664840) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 74773770665992) (lf 57731273252903) (lf 57731273252903)) (lf 1138695)) (node (node (lf 12819095707) (lf 1035927976967716918) (lf 12819095707) (lf 12819095707)) (node (lf 59928820162635) (lf 138001058578458) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523800631) (lf 999880488116797460) (lf 8523800631) (lf 8523800631)) (lf 15435874315))) (node (node (node (lf 1204359) (lf 981879282806915096) (lf 1204359) (lf 1204359)) (node (lf 12684992683) (lf 9150503904843137646664) (lf 12684992683) (lf 12684992683)) (node (lf 53332287332425) (lf 138001863196740) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 91264834388006) (lf 3244315) (lf 3244315))) (node (node (lf 13758472325) (lf 1144037459110920216) (lf 13758472325) (lf 13758472325)) (node (lf 106115691372703) (lf 1026937270387376212) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587343) (lf 720650712538939400) (lf 17114587343) (lf 17114587343)) (lf 3277151)) (node (node (lf 48930482233365) (lf 9371972904725949218860) (lf 48930482233365) (lf 48930482233365)) (node (lf 12027736546106338197510) (lf 1130496974353940492) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13355992207901063921738) (lf 7453205258689818394636) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 125353386082328)) (node (node (lf 15100813457) (lf 13422641224) (lf 15100813457) (lf 15100813457)) (node (lf 5436465227) (lf 1130507970812559392) (lf 5436465227) (lf 5436465227)) (node (lf 206716307046488) (lf 101165136936982) (lf 206716307046488) (lf 206716307046488)) (lf 918844284206678088))) (node (node (node (lf 2483200005) (lf 13422362648) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 9150593976835685220424) (lf 1466419) (lf 1466419)) (node (lf 123709622493385) (lf 16845176912) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391789) (lf 909834889216999492) (lf 3391789) (lf 3391789))) (node (node (lf 2214731789) (lf 109962706092076) (lf 2214731789) (lf 2214731789)) (node (lf 106115691389089) (lf 1026943867457142880) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212065) (lf 747672311913824264) (lf 123710025212065) (lf 123710025212065)) (lf 3391851)) (node (node (lf 10403094669) (lf 7822284278442500816950) (lf 10403094669) (lf 10403094669)) (node (lf 48933166948361) (lf 1130493676355878932) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 7969669061156398088212) (lf 974899) (lf 974899)) (lf 12214951990)) (node (node (lf 8338730055520019054755) (lf 139652204838996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1728595) (lf 137999715794980) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 882790194058133530) (lf 2056381) (lf 2056381)) (lf 981896878281670732))) (node (node (node (lf 319495) (lf 1035933474257109016) (lf 319495) (lf 319495)) (node (lf 101717107957927) (lf 9150539935839179931724) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 7231790284410349322248) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440961) (lf 999906875724578884) (lf 3440961) (lf 3440961))) (node (node (lf 10134659219) (lf 7527172396562072010796) (lf 10134659219) (lf 10134659219)) (node (lf 1017928978064244931) (lf 1130484879457419272) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007331) (lf 882780298453483528) (lf 15504007331) (lf 15504007331)) (lf 3187075)) (node (node (lf 1302559) (lf 9150503894947532996662) (lf 1302559) (lf 1302559)) (node (lf 50032947060803) (lf 1130493676490096662) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 855785094202769428) (lf 2023603) (lf 2023603)) (lf 13422878792)) (node (node (lf 3691372583) (lf 136354877866086) (lf 3691372583) (lf 3691372583)) (node (lf 51133264076869) (lf 1130507971483648042) (lf 51133264076869) (lf 51133264076869)) (node (lf 3285391) (lf 999900283084193824) (lf 3285391) (lf 3285391)) (lf 1144030862041055243)))) (node (node (node (node (lf 155659) (lf 1144039658134208523) (lf 155659) (lf 155659)) (node (lf 10994736874783114616842) (lf 981890278997311552) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16577716441) (lf 138003608961118) (lf 16577716441) (lf 16577716441)) (node (lf 3195157) (lf 972867686445547556) (lf 3195157) (lf 3195157))) (node (node (lf 1155211) (lf 1035944469373550616) (lf 1155211) (lf 1155211)) (node (lf 136352328261814) (lf 8265123246295321624660) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 7231817306008113594376) (lf 69825498701915) (lf 69825498701915)) (lf 3277139)) (node (node (lf 10256632915856606773254) (lf 8486457131592242069548) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289221) (lf 1103500665089097736) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 7231790286609372577804) (lf 16577781927) (lf 16577781927)) (lf 196619)) (node (node (lf 14966841503) (lf 119859653066816) (lf 14966841503) (lf 14966841503)) (node (lf 59928820162629) (lf 1130514567479771162) (lf 59928820162629) (lf 59928820162629)) (node (lf 2040055) (lf 828750302432985110) (lf 2040055) (lf 2040055)) (lf 1138794))) (node (node (node (lf 1335435) (lf 12214255640) (lf 1335435) (lf 1335435)) (node (lf 11611185293) (lf 8412670170690432434248) (lf 11611185293) (lf 11611185293)) (node (lf 48933972287513) (lf 134703328591940) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211553) (lf 972868785957175334) (lf 3211553) (lf 3211553))) (node (node (lf 1187979) (lf 1144039658134208536) (lf 1187979) (lf 1187979)) (node (lf 105565935550622) (lf 9371981933915436531796) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690051161) (lf 828752500516749320) (lf 53332690051161) (lf 53332690051161)) (lf 3408225)) (node (node (lf 10330573015638421438472) (lf 1144008871808679980) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 57729259987013) (lf 1103489670241091596) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 882806691430170636) (lf 7315742797) (lf 7315742797)) (lf 139647037456408)) (node (node (lf 2617548835) (lf 119860458373196) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 137999447359520) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521802424) (lf 882787995705966614) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 981894678989979720))) (node (node (node (lf 10000343173) (lf 15033171992) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 9150611991234194735176) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454554312) (lf 5682227753418909384712) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375413) (lf 118759604551750) (lf 3375413) (lf 3375413))) (node (node (lf 5436088337) (lf 123156845821996) (lf 5436088337) (lf 5436088337)) (node (lf 12953526433) (lf 9371981940512506298464) (lf 12953526433) (lf 12953526433)) (node (lf 1013431976714764448) (lf 855785093397463048) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3285391)) (node (node (lf 12684894357) (lf 8486367065097252634678) (lf 12684894357) (lf 12684894357)) (node (lf 57729796874249) (lf 138001058529300) (lf 57729796874249) (lf 57729796874249)) (node (lf 811091) (lf 828750302298767380) (lf 811091) (lf 811091)) (lf 954863185621057590)) (node (node (lf 6778363941) (lf 14630600794) (lf 6778363941) (lf 6778363941)) (node (lf 1745107) (lf 134701181108260) (lf 1745107) (lf 1745107)) (node (lf 137455329837244) (lf 972862188887408666) (lf 137455329837244) (lf 137455329837244)) (lf 112159515033676))) (node (node (node (lf 1368199) (lf 981894675969933336) (lf 1368199) (lf 1368199)) (node (lf 101717107859607) (lf 8486484170782192386124) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 8191020976244990836744) (lf 6241869909) (lf 6241869909)) (node (lf 3195205) (lf 972885277557784644) (lf 3195205) (lf 3195205))) (node (node (lf 12013723795) (lf 8412616112101741101100) (lf 12013723795) (lf 12013723795)) (node (lf 55531042054213) (lf 1103469878763061256) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 8191237149027105013768) (lf 57731139018789) (lf 57731139018789)) (lf 3416479)) (node (node (lf 6375612447) (lf 8412670160794827784246) (lf 6375612447) (lf 6375612447)) (node (lf 99740291179273090748661770) (lf 1130507970141470742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 8191210134026410508308) (lf 1859795) (lf 1859795)) (lf 14228185172)) (node (node (lf 100066766635142) (lf 139654620758136) (lf 100066766635142) (lf 100066766635142)) (node (lf 12544200349672429731860) (lf 138000118448170) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3383707) (lf 87966299504672) (lf 3383707) (lf 3383707)) (lf 1026940571136852058)))) (node (node (node (node (lf 548899) (lf 139646433312779) (lf 548899) (lf 548899)) (node (lf 11476942986) (lf 9371972915721065496640) (lf 11476942986) (lf 11476942986)) (node (lf 16577716375) (lf 138001460543550) (lf 16577716375) (lf 16577716375)) (node (lf 3211543) (lf 882806693175001126) (lf 3211543) (lf 3211543))) (node (node (lf 1155085) (lf 1008926169741606936) (lf 1155085) (lf 1155085)) (node (lf 1548461) (lf 9150566961834990714964) (lf 1548461) (lf 1548461)) (node (lf 15101321423) (lf 8191047997842755108872) (lf 15101321423) (lf 15101321423)) (lf 3490133)) (node (node (lf 819742003734659206) (lf 8486484153190006341676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7822338331541218279556) (lf 137997836943368) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274597) (lf 7231799293808627335180) (lf 7047274597) (lf 7047274597)) (lf 109960491499544)) (node (node (lf 53328528744465) (lf 12885770304) (lf 53328528744465) (lf 53328528744465)) (node (lf 121509793849541) (lf 134700510019610) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114783927) (lf 6125057705276382412822) (lf 17114783927) (lf 17114783927)) (lf 17046757502))) (node (node (node (lf 1597603) (lf 981884780365135896) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 9371900862525073948744) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 138003608223814) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 909820590197129258) (lf 3227943) (lf 3227943))) (node (node (lf 1302667) (lf 1144050653250650136) (lf 1302667) (lf 1302667)) (node (lf 139650796011678) (lf 1008926170412744794) (lf 139650796011678) (lf 139650796011678)) (node (lf 53332689952801) (lf 7969732104954111623176) (lf 53332689952801) (lf 53332689952801)) (lf 3375461)) (node (node (lf 1270064574955216906) (lf 116560447045686) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 44535120453641) (lf 137998105182220) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 909804095912099852) (lf 7315497005) (lf 7315497005)) (lf 900814492534374444)) (node (node (lf 11476967587) (lf 13691076684) (lf 11476967587) (lf 11476967587)) (node (lf 1827023) (lf 1103473179177041956) (lf 1827023) (lf 1827023)) (node (lf 1007723) (lf 82470352060438) (lf 1007723) (lf 1007723)) (lf 1026930675263766600))) (node (node (node (lf 11074117765) (lf 16643981336) (lf 11074117765) (lf 11074117765)) (node (lf 169328146415636) (lf 9371981927318366765128) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 12348883024) (lf 3506485) (lf 3506485))) (node (node (lf 10805715081) (lf 136350985551916) (lf 10805715081) (lf 10805715081)) (node (lf 5033730115) (lf 9150621013826612281444) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 972878683709308936) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 12684796045) (lf 8486403093894271664182) (lf 12684796045) (lf 12684796045)) (node (lf 118760746287240) (lf 137998642053140) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023669) (lf 8191075026037589147668) (lf 2023669) (lf 2023669)) (lf 1026920779659116598)) (node (node (lf 125905692565637) (lf 126458870415456) (lf 125905692565637) (lf 125905692565637)) (node (lf 1794259) (lf 1130507971215212582) (lf 1794259) (lf 1794259)) (node (lf 14093884496544902398014) (lf 7969732118148251156512) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 981901276328181844))) (node (node (node (lf 4899151881) (lf 109958276907032) (lf 4899151881) (lf 4899151881)) (node (lf 105015642742935) (lf 8412724216084984234060) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820749) (lf 6124994647185017716744) (lf 6241820749) (lf 6241820749)) (node (lf 3227975) (lf 999906876395864132) (lf 3227975) (lf 3227975))) (node (node (lf 5704458261) (lf 9371846803936382615596) (lf 5704458261) (lf 5704458261)) (node (lf 117111478853827) (lf 1130494775062216712) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134568224772871192612) (lf 972852292208869384) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3539325)) (node (node (lf 4228112407) (lf 9371900852629469298742) (lf 4228112407) (lf 4228112407)) (node (lf 120410416439491) (lf 1130525562327777302) (lf 120410416439491) (lf 120410416439491)) (node (lf 2040053) (lf 81369229738004) (lf 2040053) (lf 2040053)) (lf 14630469643)) (node (node (lf 2617548809) (lf 8265042170506912530496) (lf 2617548809) (lf 2617548809)) (node (lf 117112149942421) (lf 134702926594110) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 828753601907441700) (lf 3260681) (lf 3260681)) (lf 1144034160575987723)))) (node (node (node (node (lf 1204357) (lf 11543085080) (lf 1204357) (lf 1204357)) (node (lf 1351139264859291684) (lf 8265060189303468556360) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 135254427451542) (lf 1130525565012131902) (lf 135254427451542) (lf 135254427451542)) (node (lf 3408153) (lf 972878685722574886) (lf 3408153) (lf 3408153))) (node (node (lf 9887797121270329483274) (lf 1026943867054456856) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 69823350956063) (lf 1008922871877861460) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070927) (lf 6272613635771236352008) (lf 14967070927) (lf 14967070927)) (lf 3440987)) (node (node (lf 18143619768329) (lf 1008900881645305900) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670172896167501956) (lf 1130491476795719692) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738633) (lf 6272586616372495335436) (lf 66527500738633) (lf 66527500738633)) (lf 119856096296984)) (node (node (lf 10625756950164884619280) (lf 119860189937736) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120960038027404) (lf 1130494776672829472) (lf 120960038027404) (lf 120960038027404)) (node (lf 2039929) (lf 8191102048734865047574) (lf 2039929) (lf 2039929)) (lf 1035933476472012864))) (node (node (node (lf 4630585349) (lf 100062672109592) (lf 4630585349) (lf 4630585349)) (node (lf 1581229) (lf 9150566955237920948296) (lf 1581229) (lf 1581229)) (node (lf 16711885013) (lf 1130525565817438282) (lf 16711885013) (lf 16711885013)) (node (lf 3522857) (lf 104465953325118) (lf 3522857) (lf 3522857))) (node (node (lf 1695903) (lf 8412535047308448284716) (lf 1695903) (lf 1695903)) (node (lf 21475368992) (lf 1026940568922259546) (lf 21475368992) (lf 21475368992)) (node (lf 53332287299617) (lf 747672309632122888) (lf 53332287299617) (lf 53332287299617)) (lf 3506533)) (node (node (lf 981871590588432522) (lf 126456051843126) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933703852101) (lf 1130485979774369812) (lf 48933703852101) (lf 48933703852101)) (node (lf 17047535822) (lf 6051207677487115059220) (lf 17047535822) (lf 17047535822)) (lf 1026915282100977708)) (node (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (node (lf 101553310987325458780586000) (lf 1103489671851704356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007725) (lf 7453250302382673575962) (lf 1007725) (lf 1007725)) (lf 1117002668079775816))) (node (node (node (lf 13221798021) (lf 954868679756480536) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578662) (lf 8265096220299510841420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 5903624711100845686792) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277119) (lf 104460584534078) (lf 3277119) (lf 3277119))) (node (node (lf 1543675923) (lf 7822284272944942678060) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 1144040757645885542) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 7453340364479616499720) (lf 15504023779) (lf 15504023779)) (lf 3449251)) (node (node (lf 990895282853200020) (lf 8265060179407863906358) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 118760746287240) (lf 1130488178931875862) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007219) (lf 738671709728833556) (lf 2007219) (lf 2007219)) (lf 1116992772475125814)) (node (node (lf 1026915284114751620) (lf 126459138850916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569875) (lf 1130525563401519142) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 747685504442744864) (lf 3195139) (lf 3195139)) (lf 1035944471588290644))) (node (node (node (lf 900799099506311300) (lf 981896874993221656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076626847213796245654) (lf 9371954907919625748556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810651) (lf 675614715594063880) (lf 1810651) (lf 1810651)) (node (lf 3195211) (lf 118754235842630) (lf 3195211) (lf 3195211))) (node (node (lf 14295408773) (lf 8412634126500250615852) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182403) (lf 1130507969201946632) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788370084) (lf 8191264170624869285896) (lf 134155788370084) (lf 134155788370084)) (lf 3441023)) (node (node (lf 10805829783) (lf 1008906379203444790) (lf 10805829783) (lf 10805829783)) (node (lf 981896882577490058) (lf 1130493676758532122) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523817079) (lf 909808493958610964) (lf 8523817079) (lf 8523817079)) (lf 15033524320)) (node (node (lf 162734700544036) (lf 918839884214009920) (lf 162734700544036) (lf 162734700544036)) (node (lf 121510330671253) (lf 16845832262) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 101166076264484) (lf 3244301) (lf 3244301)) (lf 1035951068658057312))))) (node (node (node (node (node (lf 155653) (lf 1117018060974129252) (lf 155653) (lf 155653)) (node (lf 58826892337187) (lf 954868681233039424) (lf 58826892337187) (lf 58826892337187)) (node (lf 9003002018649834291348) (lf 134704671424600) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260687) (lf 882795693897973796) (lf 3260687) (lf 3260687))) (node (node (lf 221195) (lf 981901273039798296) (lf 221195) (lf 221195)) (node (lf 136352328261814) (lf 9371981929517390020684) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810645) (lf 675614717875765256) (lf 1810645) (lf 1810645)) (node (lf 3211601) (lf 122052770775120) (lf 3211601) (lf 3211601))) (node (node (lf 84022336846697872777953286) (lf 8043735273822407524396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111478853765) (lf 1130514566271811592) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400238713586335782) (lf 8191327221019652587528) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 94567328481304)) (node (node (lf 14966579355) (lf 9371981917422762115126) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921869) (lf 1130507970409906202) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 7010456384819777716246) (lf 7986798647) (lf 7986798647)) (lf 15436177510))) (node (node (node (lf 1335431) (lf 1026915279751708696) (lf 1335431) (lf 1335431)) (node (lf 11611234445) (lf 9371864833728054919240) (lf 11611234445) (lf 11611234445)) (node (lf 66526963769429) (lf 134703328395332) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 972868784883286054) (lf 3277083) (lf 3277083))) (node (node (lf 13758734477) (lf 1035953265466703896) (lf 13758734477) (lf 13758734477)) (node (lf 140200686117047) (lf 9150611997831264501844) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587295) (lf 7969714090555602108424) (lf 17114587295) (lf 17114587295)) (lf 3318163)) (node (node (lf 48929945329673) (lf 1035922479409578028) (lf 48929945329673) (lf 48929945329673)) (node (lf 1646665) (lf 134702523580428) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 828753600296828940) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 126452897726488)) (node (node (lf 15101075617) (lf 136352864600136) (lf 15101075617) (lf 15101075617)) (node (lf 5436465223) (lf 1103489671583268896) (lf 5436465223) (lf 5436465223)) (node (lf 136905775325369) (lf 8191210135125922136086) (lf 136905775325369) (lf 136905775325369)) (lf 918844284475113544))) (node (node (node (lf 4630683653) (lf 13690830872) (lf 4630683653) (lf 4630683653)) (node (lf 450611) (lf 9371954905720602493000) (lf 450611) (lf 450611)) (node (lf 136904298930389) (lf 138003205652568) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440941) (lf 107764488208452) (lf 3440941) (lf 3440941))) (node (node (lf 5435957261) (lf 112161729380396) (lf 5435957261) (lf 5435957261)) (node (lf 12953575585) (lf 9150612004428334268512) (lf 12953575585) (lf 12953575585)) (node (lf 123710025179297) (lf 765686708141637640) (lf 123710025179297) (lf 123710025179297)) (lf 3441003)) (node (node (lf 14832328853) (lf 8043645207327418089526) (lf 14832328853) (lf 14832328853)) (node (lf 57729259970569) (lf 1130494775867523092) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007715) (lf 675621314945531924) (lf 1007715) (lf 1007715)) (lf 864791193073483830)) (node (node (lf 1351717) (lf 123159932829786) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 1103500666968145956) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 882790194729222170) (lf 2007261) (lf 2007261)) (lf 1008918476045942860))) (node (node (node (lf 581639) (lf 105560230330392) (lf 581639) (lf 581639)) (node (lf 101717107957911) (lf 9371900864724097204300) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 666607516339306504) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522881) (lf 107759119417412) (lf 3522881) (lf 3522881))) (node (node (lf 10403094675) (lf 7822320301741961707564) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 1103464381204840456) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 7453367386077380771848) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3219847)) (node (node (lf 2214846491) (lf 9371864823832450269238) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 1130496975025029142) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 909828289731313684) (lf 2056419) (lf 2056419)) (lf 13422911560)) (node (node (lf 6912663591) (lf 139653412798566) (lf 6912663591) (lf 6912663591)) (node (lf 51133264076821) (lf 1130511270018580522) (lf 51133264076821) (lf 51133264076821)) (node (lf 3350935) (lf 101165808025632) (lf 3350935) (lf 3350935)) (lf 1008926172358901850)))) (node (node (node (node (lf 548875) (lf 1117019160485757030) (lf 548875) (lf 548875)) (node (lf 10994736874783047434250) (lf 9150566950839874437184) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14967054487) (lf 16443179112) (lf 14967054487) (lf 14967054487)) (node (lf 3227925) (lf 999889284209819684) (lf 3227925) (lf 3227925))) (node (node (lf 1269899) (lf 116555346771992) (lf 1269899) (lf 1269899)) (node (lf 16644571321) (lf 8412697198885266473044) (lf 16644571321) (lf 16644571321)) (node (lf 12913153249393756454942) (lf 693629114103578632) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391829)) (node (node (lf 10671546515) (lf 954857686116761644) (lf 10671546515) (lf 10671546515)) (node (lf 125907840311429) (lf 1130522262853320712) (lf 125907840311429) (lf 125907840311429)) (node (lf 135255434215590) (lf 7453151215494289850380) (lf 135255434215590) (lf 135255434215590)) (lf 1138712)) (node (node (lf 8191210140627843104918) (lf 123158187999296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388872717) (lf 137999044706330) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130743) (lf 720658408449245206) (lf 16712130743) (lf 16712130743)) (lf 16644104312))) (node (node (node (lf 1597579) (lf 900819985864507416) (lf 1597579) (lf 1597579)) (node (lf 12684992653) (lf 8486457146985404858440) (lf 12684992653) (lf 12684992653)) (node (lf 66526426865689) (lf 138002265882694) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 999890383721447462) (lf 3244321) (lf 3244321))) (node (node (lf 1187975) (lf 1144040757645852696) (lf 1187975) (lf 1187975)) (node (lf 139650863194294) (lf 1144030862041235540) (lf 139650863194294) (lf 139650863194294)) (node (lf 53332690051153) (lf 7231862342004387381256) (lf 53332690051153) (lf 53332690051153)) (lf 3440993)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 137998105100300) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 909828289194442764) (lf 7315742765) (lf 7315742765)) (lf 11543085063)) (node (node (lf 2885984291) (lf 123158993305676) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 1130525562998865952) (lf 6375989319) (lf 6375989319)) (node (lf 136905573990584) (lf 972859988790263830) (lf 136905573990584) (lf 136905573990584)) (lf 981894679258415176))) (node (node (node (lf 11074084997) (lf 15301640216) (lf 11074084997) (lf 11074084997)) (node (lf 100067571941522) (lf 9371972920119112007752) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794139) (lf 7010393326728413020168) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 12348883014) (lf 3391797) (lf 3391797))) (node (node (lf 9731940489) (lf 125355869110316) (lf 9731940489) (lf 9731940489)) (node (lf 869299194305118368) (lf 1117015860944126048) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709958095008) (lf 882806691161735176) (lf 123709958095008) (lf 123709958095008)) (lf 3482023)) (node (node (lf 14832378005) (lf 7822320307239519846454) (lf 14832378005) (lf 14832378005)) (node (lf 57730333745161) (lf 1130507970007253012) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 7010483405318030360596) (lf 811059) (lf 811059)) (lf 981884783385329718)) (node (node (lf 827429) (lf 136354072559706) (lf 827429) (lf 827429)) (node (lf 14698586323) (lf 1130496976098770982) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 6125057710773940551712) (lf 2089087) (lf 2089087)) (lf 1117004866834595916))) (node (node (node (lf 1122313) (lf 1008916274136809496) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 981896876067078220) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869901) (lf 666607518621007880) (lf 6241869901) (lf 6241869901)) (node (lf 3342661) (lf 999906875724660804) (lf 3342661) (lf 3342661))) (node (node (lf 14161240211) (lf 8486403088396713525292) (lf 14161240211) (lf 14161240211)) (node (lf 55531042086981) (lf 1130491476527284232) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134568226422340206660) (lf 882780300735184904) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3441021)) (node (node (lf 2080595991) (lf 8486457137089800208438) (lf 2080595991) (lf 2080595991)) (node (lf 113813212455107) (lf 137998776188950) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 882786895523250196) (lf 1859763) (lf 1859763)) (lf 14227767307)) (node (node (lf 126455045701766) (lf 7527172407557188288576) (lf 126455045701766) (lf 126455045701766)) (node (lf 12544182333624451366932) (lf 1130525563669954602) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178761) (lf 972865486348402720) (lf 3178761) (lf 3178761)) (lf 119856096428122)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647305891946) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1144019866924957760) (lf 1417261) (lf 1417261)) (node (lf 135254830153938) (lf 1130514569895690302) (lf 135254830153938) (lf 135254830153938)) (node (lf 3227927) (lf 101166210400294) (lf 3227927) (lf 3227927))) (node (node (lf 9887652990688889487364) (lf 1026940568519524376) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564735) (lf 9371927890719907987540) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 693629116385280008) (lf 17114603743) (lf 17114603743)) (lf 3539285)) (node (node (lf 18143619768341) (lf 981879283881033772) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412634141899923931268) (lf 1130484879725854732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 7453160222693544607756) (lf 66527500755017) (lf 66527500755017)) (lf 112159246352408)) (node (node (lf 53330676293657) (lf 136352327729216) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713566560397) (lf 137999044902938) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023655) (lf 8191093041535610290198) (lf 2023655) (lf 2023655)) (lf 900825487650652224))) (node (node (node (lf 7158066364012550996100) (lf 1008906378532012056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243499) (lf 8265123239698251857992) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 16442523718) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 972870984980430890) (lf 3260711) (lf 3260711))) (node (node (lf 1695883) (lf 100067101294636) (lf 1695883) (lf 1695883)) (node (lf 1581121) (lf 9150593986731289870426) (lf 1581121) (lf 1581121)) (node (lf 53332555800657) (lf 8191093033839028895752) (lf 53332555800657) (lf 53332555800657)) (lf 3391845)) (node (node (lf 10404368998033136959498) (lf 119858981978166) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57730333745223) (lf 1103503963892465676) (lf 57730333745223) (lf 57730333745223)) (node (lf 2089191) (lf 8191264172823892541452) (lf 2089191) (lf 2089191)) (lf 900814492802809900)) (node (node (lf 12013838499) (lf 136353133035596) (lf 12013838499) (lf 12013838499)) (node (lf 53331750412361) (lf 134702523777060) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007707) (lf 972859989864153110) (lf 1007707) (lf 1007707)) (lf 1026930675532202056))) (node (node (node (lf 13221601413) (lf 17046683672) (lf 13221601413) (lf 13221601413)) (node (lf 20669825044) (lf 1144024264971468872) (lf 20669825044) (lf 20669825044)) (node (lf 104576584825608357357961290) (lf 630578719991365640) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522869) (lf 118759604682840) (lf 3522869) (lf 3522869))) (node (node (lf 1187977) (lf 139649520484396) (lf 1187977) (lf 1187977)) (node (lf 5570601027) (lf 9371981942711529554020) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 101164197412872) (lf 6913040483) (lf 6913040483)) (lf 3375481)) (node (node (lf 14832279693) (lf 900819988146356278) (lf 14832279693) (lf 14832279693)) (node (lf 13490487432) (lf 1130522263658627092) (lf 13490487432) (lf 13490487432)) (node (lf 2056437) (lf 720657311219318804) (lf 2056437) (lf 2056437)) (lf 1026920777309929483)) (node (node (lf 94569074278532) (lf 15033253984) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728707) (lf 137999849930790) (lf 1728707) (lf 1728707)) (node (lf 17114587327) (lf 8191093047033168429088) (lf 17114587327) (lf 17114587327)) (lf 1008922873824018516))) (node (node (node (lf 79791760533807327459983364) (lf 1117002666804314136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7010591510958326464662) (lf 8486511192379956658252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 6272568599774962565128) (lf 15101305051) (lf 15101305051)) (node (lf 3260743) (lf 118753162035270) (lf 3260743) (lf 3260743))) (node (node (lf 5704425477) (lf 7822338316140471222316) (lf 5704425477) (lf 5704425477)) (node (lf 125907571876035) (lf 1130496974085505032) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568226422339960868) (lf 999873890375745544) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3359103)) (node (node (lf 6375596055) (lf 8412697182392592056374) (lf 6375596055) (lf 6375596055)) (node (lf 8043708269824413548682) (lf 134700241584150) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 972858889278636052) (lf 2007269) (lf 2007269)) (lf 14630871130)) (node (node (lf 7046750245) (lf 8412616123096857378880) (lf 7046750245) (lf 7046750245)) (node (lf 121510599237829) (lf 138001461477438) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326217) (lf 747687703466000420) (lf 3326217) (lf 3326217)) (lf 1144034161448697946)))) (node (node (node (node (lf 1335429) (lf 864785690750451736) (lf 1335429) (lf 1335429)) (node (lf 11068532857727317475340) (lf 8412634141893413404744) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135254830153878) (lf 134702925938750) (lf 135254830153878) (lf 135254830153878)) (node (lf 3424537) (lf 999900283486847014) (lf 3424537) (lf 3424537))) (node (node (lf 9887797121270128132100) (lf 1035951066443415576) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 69823216672815) (lf 9150593983432754987092) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587355) (lf 828750301493461000) (lf 17114587355) (lf 17114587355)) (lf 3490139)) (node (node (lf 48930482233367) (lf 9371954890327439704108) (lf 48930482233367) (lf 48930482233367)) (node (lf 12027628456416746422278) (lf 1103472078054785036) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121032805) (lf 693631313126834188) (lf 8121032805) (lf 8121032805)) (lf 123154362794008)) (node (node (lf 12953329823) (lf 123158724870216) (lf 12953329823) (lf 12953329823)) (node (lf 990904631520952460) (lf 1130496975696117792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1693419988264484952) (lf 855785094336987158) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 105562445267008))) (node (node (node (lf 1409392645) (lf 1116992771199516696) (lf 1409392645) (lf 1409392645)) (node (lf 1417361) (lf 8412724213885960978504) (lf 1417361) (lf 1417361)) (node (lf 15101272265) (lf 138002266128458) (lf 15101272265) (lf 15101272265)) (node (lf 3195179) (lf 972881985465417790) (lf 3195179) (lf 3195179))) (node (node (lf 927828394321723526) (lf 819749697295401004) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12953575613) (lf 1117012562409242714) (lf 12953575613) (lf 12953575613)) (node (lf 12986944728738600517712) (lf 747672310303211528) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539301)) (node (node (lf 10805797013) (lf 12214681654) (lf 10805797013) (lf 10805797013)) (node (lf 57729796874309) (lf 1130488178797658132) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007735) (lf 6124994653782087483412) (lf 1007735) (lf 1007735)) (lf 94567328989228)) (node (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (node (lf 12396576851988690042896) (lf 134701180829732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 893021) (lf 972878684917268506) (lf 893021) (lf 893021)) (lf 1144024265575612488))) (node (node (node (lf 1105927) (lf 981890277923356696) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578646) (lf 8412670172889455689804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675210) (lf 6051198663690790535176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309887) (lf 972881980096708670) (lf 3309887) (lf 3309887))) (node (node (lf 1812111379) (lf 8043645201829859950636) (lf 1812111379) (lf 1812111379)) (node (lf 15235326147) (lf 1144050653250650218) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 855758701360300040) (lf 15369789635) (lf 15369789635)) (lf 3473785)) (node (node (lf 990895282853200012) (lf 8412634131997808754742) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1663051) (lf 1103469879702585366) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 828753600833699860) (lf 2056439) (lf 2056439)) (lf 1144014369970962486)) (node (node (lf 125355869642884) (lf 15301689444) (lf 125355869642884) (lf 125355869642884)) (node (lf 1744981) (lf 134701315325990) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 747685506053357600) (lf 3219847) (lf 3219847)) (lf 1117009264881107028))) (node (node (node (lf 900799099506311300) (lf 1008918473160097816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651826838) (lf 1026932872340865100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 7453160220494521352200) (lf 15101305045) (lf 15101305045)) (node (lf 3260747) (lf 122052770775110) (lf 3260747) (lf 3260747))) (node (node (lf 116558232961156) (lf 8486421102795223040044) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111747322053) (lf 1103489669972656136) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099004218327990436) (lf 909801898499457032) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506559)) (node (node (lf 12819112095) (lf 9150593966940080570422) (lf 12819112095) (lf 12819112095)) (node (lf 981897982089117834) (lf 1130494776270176282) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 7969903248337021779988) (lf 8121147495) (lf 8121147495)) (lf 15301640199)) (node (node (lf 1333122666856742920) (lf 9371864829330008408128) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 9003002018649834406084) (lf 134703731900490) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326221) (lf 972878685588357156) (lf 3326221) (lf 3326221)) (lf 1117015861950873696))))) (node (node (node (node (node (lf 548869) (lf 1117018061242564708) (lf 548869) (lf 548869)) (node (lf 10994466657705893576714) (lf 8412697187890150195264) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14967054547) (lf 138003206307928) (lf 14967054547) (lf 14967054547)) (node (lf 3326223) (lf 999889283538616356) (lf 3326223) (lf 3326223))) (node (node (lf 352267) (lf 1008922871206674456) (lf 352267) (lf 352267)) (node (lf 136352328261814) (lf 1117004865827848268) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810637) (lf 6272586614173472079880) (lf 1810637) (lf 1810637)) (lf 3244369)) (node (node (lf 10256524826167014998022) (lf 8265096202707324796972) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907571875973) (lf 134699301863432) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214755541699262988326) (lf 972852293282758664) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 100064618266648)) (node (node (lf 12819095703) (lf 109964048269376) (lf 12819095703) (lf 12819095703)) (node (lf 42336231399437) (lf 1130511268944838682) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114800375) (lf 8191048005539336503318) (lf 17114800375) (lf 17114800375)) (lf 1106026))) (node (node (node (lf 1597575) (lf 1035922479140667416) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 8043735289215570313288) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332377) (lf 1103500669115629636) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293467) (lf 91266445000742) (lf 3293467) (lf 3293467))) (node (node (lf 7527046280383705464964) (lf 125351439925272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 140200686117023) (lf 9371972926716181774420) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 8191075019440519381000) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342687)) (node (node (lf 48930482233353) (lf 9371981911925203976236) (lf 48930482233353) (lf 48930482233353)) (node (lf 44535120453701) (lf 138001058463756) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992207350703931434) (lf 7453250294686092181516) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 9060565016)) (node (node (lf 1008911880453079184) (lf 139651399532616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6376005711) (lf 137999447277600) (lf 6376005711) (lf 6376005711)) (node (lf 136905708437720) (lf 882787995034877974) (lf 136905708437720) (lf 136905708437720)) (lf 954873081225707592))) (node (node (node (lf 4630814725) (lf 14227767320) (lf 4630814725) (lf 4630814725)) (node (lf 417811) (lf 8486529204579442917448) (lf 417811) (lf 417811)) (node (lf 136903762026697) (lf 138003608305758) (lf 136903762026697) (lf 136903762026697)) (node (lf 3457325) (lf 107764488405060) (lf 3457325) (lf 3457325))) (node (node (lf 2214731785) (lf 116559775957036) (lf 2214731785) (lf 2214731785)) (node (lf 12953559225) (lf 9371972933313251541088) (lf 12953559225) (lf 12953559225)) (node (lf 123709890961569) (lf 8191120055436793167880) (lf 123709890961569) (lf 123709890961569)) (lf 3457387)) (node (node (lf 14832328845) (lf 8265006136212335362102) (lf 14832328845) (lf 14832328845)) (node (lf 57730333810761) (lf 1130496974890811412) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007699) (lf 828747003763834900) (lf 1007699) (lf 1007699)) (lf 900819990092513334)) (node (node (lf 6778298403) (lf 125358956118106) (lf 6778298403) (lf 6778298403)) (node (lf 5704933395) (lf 1103503965503078436) (lf 5704933395) (lf 5704933395)) (node (lf 2007229) (lf 882790196339834906) (lf 2007229) (lf 2007229)) (lf 1026932874287022156))) (node (node (node (lf 1122439) (lf 918844280247222296) (lf 1122439) (lf 1122439)) (node (lf 105015777091751) (lf 8265123241897275113548) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 666607517010395144) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 909834882237677636) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 8043681230626878980140) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 1130485978969063432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 882780299124572168) (lf 1876069) (lf 1876069)) (lf 3375485)) (node (node (lf 2214846487) (lf 8043735279319965663286) (lf 2214846487) (lf 2214846487)) (node (lf 58829979607107) (lf 134702523662358) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 972878684514615316) (lf 2056403) (lf 2056403)) (lf 13690830859)) (node (node (lf 88859811120685952352403462) (lf 16643981418) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 138000118366250) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 882793492593016864) (lf 3449251) (lf 3449251)) (lf 1008926169741606923)))) (node (node (node (node (lf 286739) (lf 1144040758250029158) (lf 286739) (lf 286739)) (node (lf 11544125578) (lf 8412724209487914467392) (lf 11544125578) (lf 11544125578)) (node (lf 16577667223) (lf 16845832296) (lf 16577667223) (lf 16577667223)) (node (lf 3277077) (lf 828755801064947750) (lf 3277077) (lf 3277077))) (node (node (lf 1400971) (lf 1117009263874179096) (lf 1400971) (lf 1400971)) (node (lf 12953559213) (lf 8486484175180238897236) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 7453178234893030866952) (lf 15101321435) (lf 15101321435)) (lf 3424597)) (node (node (lf 12282159251) (lf 8265123224305089069100) (lf 12282159251) (lf 12282159251)) (node (lf 125908377182341) (lf 1130525561388253192) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 666609716033650700) (lf 66527500755045) (lf 66527500755045)) (lf 105562176487448)) (node (node (lf 1318945) (lf 125357211287616) (lf 1318945) (lf 1318945)) (node (lf 100344827939109294114947140) (lf 1130522264061280282) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114783975) (lf 7969714098252183502870) (lf 17114783975) (lf 17114783975)) (lf 16643981323))) (node (node (node (lf 1335443) (lf 918834384642424856) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 954873079279550536) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769417) (lf 16442327110) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 972878685991010346) (lf 3277089) (lf 3277089))) (node (node (lf 1302673) (lf 136347495776280) (lf 1302673) (lf 1302673)) (node (lf 139650863194270) (lf 9372062998708729348180) (lf 139650863194270) (lf 139650863194270)) (node (lf 53332690051105) (lf 738665110377365512) (lf 53332690051105) (lf 53332690051105)) (lf 3490145)) (node (node (lf 1270031589404983306) (lf 109963377180726) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 48933703852103) (lf 1103492968776024076) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693645) (lf 101164465651724) (lf 7315693645) (lf 7315693645)) (lf 11543085067)) (node (node (lf 2886000675) (lf 125358016593996) (lf 2886000675) (lf 2886000675)) (node (lf 14966972619) (lf 134700912672800) (lf 14966972619) (lf 14966972619)) (node (lf 2056315) (lf 82470351978518) (lf 2056315) (lf 2056315)) (lf 1008916276754251848))) (node (node (node (lf 13221568645) (lf 15435874328) (lf 13221568645) (lf 13221568645)) (node (lf 20669939748) (lf 1035937872572366920) (lf 20669939748) (lf 20669939748)) (node (lf 52233044189259) (lf 7231754255613330292744) (lf 52233044189259) (lf 52233044189259)) (node (lf 3424565) (lf 111063023091786) (lf 3424565) (lf 3424565))) (node (node (lf 10805715085) (lf 126455380754476) (lf 10805715085) (lf 10805715085)) (node (lf 1597507) (lf 1144037459111002208) (lf 1597507) (lf 1597507)) (node (lf 123709958062240) (lf 101164197134344) (lf 123709958062240) (lf 123709958062240)) (lf 3359091)) (node (node (lf 12684894349) (lf 8265042165009354391606) (lf 12684894349) (lf 12684894349)) (node (lf 119310502109321) (lf 137998641971220) (lf 119310502109321) (lf 119310502109321)) (node (lf 679987) (lf 720657308937617428) (lf 679987) (lf 679987)) (lf 981884783653765174)) (node (node (lf 6778363941) (lf 139652607492186) (lf 6778363941) (lf 6778363941)) (node (lf 14295916739) (lf 134702523793446) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884832141406) (lf 828752502127362080) (lf 1720444884832141406) (lf 1720444884832141406)) (lf 1117004867103031372))) (node (node (node (lf 1677795333) (lf 1026930672914726936) (lf 1677795333) (lf 1677795333)) (node (lf 105015642841239) (lf 9150566957436944203852) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321749) (lf 5903633718300100444168) (lf 6510321749) (lf 6510321749)) (node (lf 3162439) (lf 107759119499332) (lf 3162439) (lf 3162439))) (node (node (lf 7748434236364146507923) (lf 900814490588217388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926090784102505085681668) (lf 1103472077786349576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134568226422340206628) (lf 909801896486158344) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3473789)) (node (node (lf 4228112411) (lf 954863183674900534) (lf 4228112411) (lf 4228112411)) (node (lf 120410416455883) (lf 1130514567211335702) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 7453367392674450538516) (lf 1728691) (lf 1728691)) (lf 14228217940)) (node (node (lf 1035927981061849222) (lf 7822320312737077985344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544200348022960848916) (lf 134701583761450) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3211529) (lf 87967910117408) (lf 3211529) (lf 3211529)) (lf 1117012563415990362)))) (node (node (node (node (lf 1106053) (lf 1144050653854679160) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 7822338331533634011208) (lf 24741897609229) (lf 24741897609229)) (node (lf 122060287918230) (lf 138001460625470) (lf 122060287918230) (lf 122060287918230)) (node (lf 3277079) (lf 909828290939273254) (lf 3277079) (lf 3277079))) (node (node (lf 9887797105876965343236) (lf 1035947767908483096) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 69823350956087) (lf 8412724220483030745172) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321375) (lf 6051252706886319079432) (lf 15101321375) (lf 15101321375)) (lf 3359067)) (node (node (lf 13745439023113) (lf 8412724198492798189612) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670170696942895236) (lf 1130488178260787212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032807) (lf 675616915288408076) (lf 8121032807) (lf 8121032807)) (lf 116557292929048)) (node (node (lf 53330676293649) (lf 112163608428616) (lf 53330676293649) (lf 53330676293649)) (node (lf 120960038027460) (lf 1103472079396962336) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577781943) (lf 738672809240461334) (lf 16577781943) (lf 16577781943)) (lf 954868683179196480))) (node (node (node (lf 872488965) (lf 1026920777309929496) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 8486484168583169130568) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 16845176902) (lf 15101272277) (lf 15101272277)) (node (lf 3408169) (lf 104465953243198) (lf 3408169) (lf 3408169))) (node (node (lf 1302663) (lf 7527091331768779194412) (lf 1302663) (lf 1302663)) (node (lf 21475369022) (lf 9371954915616207143002) (lf 21475369022) (lf 21475369022)) (node (lf 53332555800609) (lf 738665112659066888) (lf 53332555800609) (lf 53332555800609)) (lf 3424613)) (node (node (lf 14698143899) (lf 123157516910646) (lf 14698143899) (lf 14698143899)) (node (lf 48933166964745) (lf 1130525561656688652) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892559) (lf 972854492306014220) (lf 1892559) (lf 1892559)) (lf 918828891312324652)) (node (node (lf 15235063971) (lf 119860995244116) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395977) (lf 138001058660388) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089211) (lf 999881587628425238) (lf 2089211) (lf 2089211)) (lf 1035937874518523976))) (node (node (node (lf 11074183301) (lf 900825483422728216) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 9372062992111659581512) (lf 1499191) (lf 1499191)) (node (lf 104576584816600607743361050) (lf 630578721601978376) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3359031) (lf 122058139566174) (lf 3359031) (lf 3359031))) (node (node (lf 1319057) (lf 7379562415175108132908) (lf 1319057) (lf 1319057)) (node (lf 5033746499) (lf 1117018059967381604) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 7231979435594699227144) (lf 7181475939) (lf 7181475939)) (lf 3408249)) (node (node (lf 846764701211852940) (lf 9371846809433940754486) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 118760746287240) (lf 134700107366420) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007267) (lf 6125057704176870785044) (lf 2007267) (lf 2007267)) (lf 1035927978913873974)) (node (node (lf 125355869642914) (lf 136354475212896) (lf 125355869642914) (lf 125355869642914)) (node (lf 1728659) (lf 1130514568285077542) (lf 1728659) (lf 1728659)) (node (lf 1148555360443547838) (lf 738678306798600224) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 1026937272333533268))) (node (node (node (lf 110510650499205) (lf 1144024264971190296) (lf 110510650499205) (lf 110510650499205)) (node (lf 9076653869361651925158) (lf 1008918473831350348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 828744803935240200) (lf 14832853205) (lf 14832853205)) (node (lf 3342663) (lf 6979977286) (lf 3342663) (lf 3342663))) (node (node (lf 10182981044251920580612) (lf 8043699245025388494892) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 117111747289283) (lf 134702523547656) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 74773770584072) (lf 125909316706469) (lf 125909316706469)) (lf 3383707)) (node (node (lf 6375858207) (lf 8412724203990356328502) (lf 6375858207) (lf 6375858207)) (node (lf 927853687049044106) (lf 137998776467478) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 999880487445512212) (lf 2007253) (lf 2007253)) (lf 15033171975)) (node (node (lf 7046750217) (lf 8486403099391829803072) (lf 7046750217) (lf 7046750217)) (node (lf 121510599237781) (lf 134703329247300) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178765) (lf 8191102056431446442020) (lf 3178765) (lf 3178765)) (lf 1026943869403299936)))) (node (node (node (node (lf 1597573) (lf 900814488306286616) (lf 1597573) (lf 1597573)) (node (lf 1351139264859242508) (lf 8486421118188385828936) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 135254830104726) (lf 138001460822078) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162395) (lf 101166210678822) (lf 3162395) (lf 3162395))) (node (node (lf 13758505101) (lf 123152416636952) (lf 13758505101) (lf 13758505101)) (node (lf 11732417495893667069982) (lf 9371954912317672259668) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070879) (lf 7010483398720960593928) (lf 14967070879) (lf 14967070879)) (lf 3211615)) (node (node (lf 48929945346057) (lf 1026915280154820652) (lf 48929945346057) (lf 48929945346057)) (node (lf 98531217785703672605851654) (lf 1103473177566429196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258185) (lf 7453178237092054122508) (lf 7047258185) (lf 7047258185)) (lf 123151744958475)) (node (node (lf 15100813471) (lf 125357748158536) (lf 15100813471) (lf 15100813471)) (node (lf 120960037978252) (lf 134702523744288) (lf 120960037978252) (lf 120960037978252)) (node (lf 206716307161192) (lf 101165136658454) (lf 206716307161192) (lf 206716307161192)) (lf 1116998269764829248))) (node (node (node (lf 2483134469) (lf 1144014369366392856) (lf 2483134469) (lf 2483134469)) (node (lf 1581201) (lf 8486511190180933402696) (lf 1581201) (lf 1581201)) (node (lf 16711950553) (lf 138003608223824) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 104465953521726) (lf 3244331) (lf 3244331))) (node (node (lf 1187857) (lf 9150404810258172526636) (lf 1187857) (lf 1187857)) (node (lf 106115691421857) (lf 1144034160576118874) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600517664) (lf 7969741112153366380552) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457383)) (node (node (lf 10805797005) (lf 136351656640566) (lf 10805797005) (lf 10805797005)) (node (lf 44535120437257) (lf 1130491477332590612) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 828744804740546580) (lf 974947) (lf 974947)) (lf 1116987274916986924)) (node (node (lf 12013887651) (lf 14227947604) (lf 12013887651) (lf 12013887651)) (node (lf 12396644407632502292496) (lf 137999715713060) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 208915397443676) (lf 101165405372442) (lf 208915397443676) (lf 208915397443676)) (lf 1144024264971190283))) (node (node (node (lf 73735) (lf 1008911876090232856) (lf 73735) (lf 73735)) (node (lf 11437512780695877238806) (lf 8486457149184428113996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675162) (lf 6124985639985762959368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 107757508804676) (lf 3350935) (lf 3350935))) (node (node (lf 5570207763) (lf 8412580083304722071596) (lf 5570207763) (lf 5570207763)) (node (lf 14161633475) (lf 1130480481410842632) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 8191210127429340741640) (lf 15369789603) (lf 15369789603)) (lf 3506553)) (node (node (lf 990895282450497676) (lf 8486421108292781178934) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 50033081294923) (lf 1130491477466808342) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 7969741118750436147220) (lf 2023651) (lf 2023651)) (lf 12885426187)) (node (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 134702523826218) (lf 51132995625029) (lf 51132995625029)) (node (lf 3252619) (lf 101165807747104) (lf 3252619) (lf 3252619)) (lf 1117009265149542484))) (node (node (node (lf 109960827576454) (lf 1026932871938015256) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076653868811560468630) (lf 9150611993433217990732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 675614716265152520) (lf 15101305037) (lf 15101305037)) (node (lf 3457357) (lf 111057654382666) (lf 3457357) (lf 3457357))) (node (node (lf 1237015) (lf 918828889097732140) (lf 1237015) (lf 1237015)) (node (lf 125907840344261) (lf 1130511267736879112) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155788124324) (lf 972852292208951304) (lf 134155788124324) (lf 134155788124324)) (lf 3539327)) (node (node (lf 14966595743) (lf 1026920777712959542) (lf 14966595743) (lf 14966595743)) (node (lf 1679437) (lf 1130496975293464602) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 81370840432660) (lf 8121147447) (lf 8121147447)) (lf 15301640203)) (node (node (lf 162734700527624) (lf 8043735284817523802176) (lf 162734700527624) (lf 162734700527624)) (node (lf 9003002018649834406036) (lf 138002266783818) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162383) (lf 999900283352629284) (lf 3162383) (lf 3162383)) (lf 1117015860944044043))))) (node (node (node (node (node (lf 548871) (lf 1144039658738401380) (lf 548871) (lf 548871)) (node (lf 90068884478223274941366282) (lf 8486484164185122619456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564352151) (lf 134705074077790) (lf 14564352151) (lf 14564352151)) (node (lf 3178773) (lf 90166933454884) (lf 3178773) (lf 3178773))) (node (node (lf 614411) (lf 1026937269984591896) (lf 614411) (lf 614411)) (node (lf 16644513974) (lf 1144026463994724428) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 7010456377123196321800) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 10256632912558071889926) (lf 8412670155297269645356) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125908377247941) (lf 137997836746760) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 999873891047030792) (lf 15504007335) (lf 15504007335)) (lf 1105944)) (node (node (lf 14966579351) (lf 116561118134336) (lf 14966579351) (lf 14966579351)) (node (lf 51132727140421) (lf 137999044624410) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712130791) (lf 6125039690877872898070) (lf 16712130791) (lf 16712130791)) (lf 868363))) (node (node (node (lf 1204363) (lf 94565113888792) (lf 1204363) (lf 1204363)) (node (lf 12684992677) (lf 8265096218100487585864) (lf 12684992677) (lf 12684992677)) (node (lf 66526426865737) (lf 1130525565414785092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 91266445082662) (lf 3178785) (lf 3178785))) (node (node (lf 81605370723245044590002182) (lf 1117018059967332376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 140200551833759) (lf 1035944469642133588) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 720650714149552136) (lf 1843297) (lf 1843297)) (lf 3375457)) (node (node (lf 10330573015638421454868) (lf 1116987273641803820) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 48933166964805) (lf 1130507969470382092) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742821) (lf 855785093665898508) (lf 7315742821) (lf 7315742821)) (lf 136348502523928)) (node (node (lf 1335331) (lf 116561923440716) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 1130514567882424352) (lf 5302214727) (lf 5302214727)) (node (lf 136905708437688) (lf 7453367393773962166294) (lf 136905708437688) (lf 136905708437688)) (lf 981894675969933319))) (node (node (node (lf 9463472261) (lf 14630469656) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 1026930673317609544) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 5534653800828964536328) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522861) (lf 12348686406) (lf 3522861) (lf 3522861))) (node (node (lf 5435957257) (lf 119858310889516) (lf 5435957257) (lf 5435957257)) (node (lf 12953559201) (lf 1035951066711900256) (lf 12953559201) (lf 12953559201)) (node (lf 123709958095064) (lf 765686710423339016) (lf 123709958095064) (lf 123709958095064)) (lf 3506539)) (node (node (lf 10805747853) (lf 8412580088802280210486) (lf 10805747853) (lf 10805747853)) (node (lf 48933703852041) (lf 134702523645972) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007667) (lf 6125039689778361270292) (lf 1007667) (lf 1007667)) (lf 918834388602028086)) (node (node (lf 368677) (lf 126458467762266) (lf 368677) (lf 368677)) (node (lf 12470404363979179180050) (lf 1130525563267301412) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1810621) (lf 84669375315994) (lf 1810621) (lf 1810621)) (lf 1035940073541779532))) (node (node (node (lf 1237127) (lf 954873077803057176) (lf 1237127) (lf 1237127)) (node (lf 105015777091735) (lf 8412697194487219961932) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321755) (lf 7969660047360073564168) (lf 6510321755) (lf 6510321755)) (node (lf 3178821) (lf 909834883848290372) (lf 3178821) (lf 3178821))) (node (node (lf 10403111059) (lf 8265042159511796252716) (lf 10403111059) (lf 10403111059)) (node (lf 55530505183301) (lf 1130488177992351752) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162520133) (lf 7969876220142187741192) (lf 59930162520133) (lf 59930162520133)) (lf 3391869)) (node (node (lf 4228128799) (lf 8265096208204882935862) (lf 4228128799) (lf 4228128799)) (node (lf 99739700883462732043010058) (lf 138001058545686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 101165002719252) (lf 2056371) (lf 2056371)) (lf 13691347020)) (node (node (lf 127005875298467) (lf 17046683754) (lf 127005875298467) (lf 127005875298467)) (node (lf 12544200349672429731908) (lf 1130514568553513002) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3514795) (lf 882793493264105504) (lf 3514795) (lf 3514795)) (lf 1008926172627337306)))) (node (node (node (node (lf 548883) (lf 136348770959466) (lf 548883) (lf 548883)) (node (lf 94569476931722) (lf 1026926275271098432) (lf 94569476931722) (lf 94569476931722)) (node (lf 14967005335) (lf 1130511271360757822) (lf 14967005335) (lf 14967005335)) (node (lf 3162391) (lf 855785095410728998) (lf 3162391) (lf 3162391))) (node (node (lf 1663115) (lf 1144030862041055256) (lf 1663115) (lf 1663115)) (node (lf 1581245) (lf 981901274113589332) (lf 1581245) (lf 1581245)) (node (lf 140202833862875) (lf 693629114774667272) (lf 140202833862875) (lf 140202833862875)) (lf 3473749)) (node (node (lf 12282224791) (lf 8412697176895033917484) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172896167502018) (lf 134699302060040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 5682272791614206427148) (lf 57731273498697) (lf 57731273498697)) (lf 109960223064088)) (node (node (lf 35736342700049) (lf 126456722931776) (lf 35736342700049) (lf 35736342700049)) (node (lf 100344827939109294114897932) (lf 1130525562596212762) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2089207) (lf 720658410730946582) (lf 2089207) (lf 2089207)) (lf 16644137080))) (node (node (node (lf 1597587) (lf 954863182198259736) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 9150539933640156676168) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287234073) (lf 16844980294) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211559) (lf 101166479114282) (lf 3211559) (lf 3211559))) (node (node (lf 1695889) (lf 139646433312792) (lf 1695889) (lf 1695889)) (node (lf 1144019871287656606) (lf 8412724223781565628506) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332690018385) (lf 738665111048454152) (lf 53332690018385) (lf 53332690018385)) (lf 3514795)) (node (node (lf 10404368998033136959498) (lf 112162400469046) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57729796874311) (lf 134699570298892) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 101164465848332) (lf 7315693613) (lf 7315693613)) (lf 11543863340)) (node (node (lf 11208532131) (lf 126457528238156) (lf 11208532131) (lf 11208532131)) (node (lf 1695947) (lf 137999447556128) (lf 1695947) (lf 1695947)) (node (lf 1040507) (lf 909809593470238742) (lf 1040507) (lf 1040507)) (lf 1008916277022687304))) (node (node (node (lf 10000375941) (lf 868376) (lf 10000375941) (lf 10000375941)) (node (lf 20669939732) (lf 9150620998433449492552) (lf 20669939732) (lf 20669939732)) (node (lf 51133398278219) (lf 630578719320277000) (lf 51133398278219) (lf 51133398278219)) (node (lf 3473717) (lf 111063023288394) (lf 3473717) (lf 3473717))) (node (node (lf 1187981) (lf 11543593004) (lf 1187981) (lf 1187981)) (node (lf 4765294659) (lf 9372063005305799114848) (lf 4765294659) (lf 4765294659)) (node (lf 123709823844512) (lf 101164197216264) (lf 123709823844512) (lf 123709823844512)) (lf 3391859)) (node (node (lf 14832377997) (lf 8412616117599299239990) (lf 14832377997) (lf 14832377997)) (node (lf 14497161412) (lf 1130514567077117972) (lf 14497161412) (lf 14497161412)) (node (lf 13651140118577370775602) (lf 7969714097152671875092) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1008906381149601846)) (node (node (lf 125905692565667) (lf 125359358771296) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916691) (lf 138001058676774) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884832141374) (lf 738678305187987488) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 981901276059746388))) (node (node (node (lf 1677860873) (lf 1035937872303685656) (lf 1677860873) (lf 1677860873)) (node (lf 100617327796375) (lf 9371927886321861476428) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 6051207670890045292552) (lf 6510321741) (lf 6510321741)) (node (lf 3211591) (lf 972885278631592004) (lf 3211591) (lf 3211591))) (node (node (lf 1220629) (lf 9150485875051465343020) (lf 1220629) (lf 1220629)) (node (lf 112713432342723) (lf 1130493675550572552) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134550210374361710628) (lf 74772159971336) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3506557)) (node (node (lf 6375596059) (lf 9150539923744552026166) (lf 6375596059) (lf 6375596059)) (node (lf 120410282221763) (lf 137998776270870) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 882786896194338836) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14630838362)) (node (node (lf 126456052375686) (lf 8043681241621995257920) (lf 126456052375686) (lf 126456052375686)) (node (lf 12544200349672429617172) (lf 138000118644778) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3227913) (lf 87967910199328) (lf 3227913) (lf 3227913)) (lf 1117012563684425818)))) (node (node (node (node (lf 1138821) (lf 819749693805658136) (lf 1138821) (lf 1138821)) (node (lf 1351104630041640972) (lf 8043699260418551283784) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1108007568621060246) (lf 1130522266477199422) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3326231) (lf 101166210482214) (lf 3326231) (lf 3326231))) (node (node (lf 81000834017446539126980612) (lf 119853881704472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823350956079) (lf 8486511196778003169364) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862815) (lf 6125039683181291503624) (lf 140202833862815) (lf 140202833862815)) (lf 3391835)) (node (node (lf 48929945346069) (lf 8486511174787770613804) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670172895966150788) (lf 1103469879031496716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274569) (lf 5903651734897633214476) (lf 7047274569) (lf 7047274569)) (lf 119855827861528)) (node (node (lf 10625612834976808763408) (lf 116561655005256) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 112713499443340) (lf 1130493677161185312) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023607) (lf 828753600967917590) (lf 2023607) (lf 2023607)) (lf 1026926277217255488))) (node (node (node (lf 1409359877) (lf 1035927976698888216) (lf 1409359877) (lf 1409359877)) (node (lf 12953428113) (lf 981894677043822664) (lf 12953428113) (lf 12953428113)) (node (lf 14564368585) (lf 138002265931850) (lf 14564368585) (lf 14564368585)) (node (lf 3457321) (lf 909831590682116158) (lf 3457321) (lf 3457321))) (node (node (lf 1695879) (lf 7822239236948668891180) (lf 1695879) (lf 1695879)) (node (lf 175926223028256) (lf 8486529214475047567450) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332555735073) (lf 828753600028393480) (lf 53332555735073) (lf 53332555735073)) (lf 3457381)) (node (node (lf 14698111123) (lf 125356540198966) (lf 14698111123) (lf 14698111123)) (node (lf 57729259986953) (lf 134699570495500) (lf 57729259986953) (lf 57729259986953)) (node (lf 2089167) (lf 5903633724897170210836) (lf 2089167) (lf 2089167)) (lf 954857688062918700)) (node (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (node (lf 53331750363153) (lf 1103486373316771876) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056411) (lf 828753601236353050) (lf 2056411) (lf 2056411)) (lf 1117002667811340360))) (node (node (node (lf 13221666949) (lf 918839882200645656) (lf 13221666949) (lf 13221666949)) (node (lf 34638307581975) (lf 8043735291414593568844) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 5534689829625983565832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424567) (lf 882809985267433534) (lf 3424567) (lf 3424567))) (node (node (lf 1204243) (lf 7527136367765052981292) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 1144039658134257764) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 855758700689211400) (lf 7181492323) (lf 7181492323)) (lf 3424633)) (node (node (lf 990879889287708812) (lf 7822338321638029361206) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14497161352) (lf 137998642249748) (lf 14497161352) (lf 14497161352)) (node (lf 2007251) (lf 7969732111551181389844) (lf 2007251) (lf 2007251)) (lf 1116992772206690358)) (node (node (lf 125355399856260) (lf 139653010145376) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698569923) (lf 137999850012710) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075)) (lf 1026937272601968724))) (node (node (node (lf 79174032212100) (lf 954875276826345496) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925142) (lf 9150593979034708475980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 7010438362724686807048) (lf 14832853197) (lf 14832853197)) (node (lf 3162443) (lf 999917870841004102) (lf 3162443) (lf 3162443))) (node (node (lf 14295408787) (lf 8265060173910305767468) (lf 14295408787) (lf 14295408787)) (node (lf 125907840311491) (lf 138001058430984) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370116) (lf 909801896888844296) (lf 134155788370116) (lf 134155788370116)) (lf 3408255)) (node (node (lf 10805829787) (lf 8486511180285328752694) (lf 10805829787) (lf 10805829787)) (node (lf 981897982156300426) (lf 1130491477735243802) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023543) (lf 81370840350740) (lf 2023543) (lf 2023543)) (lf 15033491552)) (node (node (lf 7046733833) (lf 8412634137495366893632) (lf 7046733833) (lf 7046733833)) (node (lf 119311307415701) (lf 16443179078) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 855785095276511268) (lf 3195149) (lf 3195149)) (lf 1026943869671735392)))) (node (node (node (node (lf 1138823) (lf 954857684640038936) (lf 1138823) (lf 1138823)) (node (lf 11611234469) (lf 918844282260521032) (lf 11611234469) (lf 11611234469)) (node (lf 1777753) (lf 134703328313412) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 882796791127900198) (lf 3195163) (lf 3195163))) (node (node (lf 11610988677) (lf 1117015860944044056) (lf 11610988677) (lf 11610988677)) (node (lf 11732696719070564040734) (lf 8486529211176512684116) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699612319) (lf 720650711867850760) (lf 140202699612319) (lf 140202699612319)) (lf 3244383)) (node (node (lf 18143619751945) (lf 9150611975841031946284) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736546106405347334) (lf 1130494775330652172) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032777) (lf 693631313797922828) (lf 8121032777) (lf 8121032777)) (lf 123154631229464)) (node (node (lf 12953329809) (lf 126457259802696) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 138001058627616) (lf 1695823) (lf 1695823)) (node (lf 206716307161176) (lf 972878684648833046) (lf 206716307161176) (lf 206716307161176)) (lf 1144019867529101376))) (node (node (node (lf 4630618117) (lf 12885426200) (lf 4630618117) (lf 4630618117)) (node (lf 12886311056) (lf 1008916274808094792) (lf 12886311056) (lf 12886311056)) (node (lf 16711885001) (lf 16442523728) (lf 16711885001) (lf 16711885001)) (node (lf 3326251) (lf 107764488126532) (lf 3326251) (lf 3326251))) (node (node (lf 1140957193) (lf 105564659515436) (lf 1140957193) (lf 1140957193)) (node (lf 12953575609) (lf 8486529217773582450784) (lf 12953575609) (lf 12953575609)) (node (lf 12986944727638820388896) (lf 8191102041038283653128) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359083)) (node (node (lf 14832378011) (lf 7379562420672666271798) (lf 14832378011) (lf 14832378011)) (node (lf 57730333745221) (lf 1103472078591655956) (lf 57730333745221) (lf 57730333745221)) (node (lf 974931) (lf 675621312663830548) (lf 974931) (lf 974931)) (lf 12214919222)) (node (node (lf 15235113123) (lf 136353669906516) (lf 15235113123) (lf 15235113123)) (node (lf 12396644407632502259728) (lf 1130514568150859812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056413) (lf 8191210137324945391642) (lf 2056413) (lf 2056413)) (lf 954875280517398604))) (node (node (node (lf 188423) (lf 1026926274868150296) (lf 188423) (lf 188423)) (node (lf 105015777091763) (lf 954875278302806092) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029609626) (lf 828743704423596040) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408193) (lf 972885277557702724) (lf 3408193) (lf 3408193))) (node (node (lf 1812127763) (lf 864785693569187884) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 855758702970912776) (lf 15504007363) (lf 15504007363)) (lf 3539321)) (node (node (lf 990895282853150860) (lf 918834386655871030) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 58829174317131) (lf 1103472078725873686) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023635) (lf 8191102047635353419796) (lf 2023635) (lf 2023635)) (lf 12886040640)) (node (node (lf 3691307043) (lf 139653278580836) (lf 3691307043) (lf 3691307043)) (node (lf 46734814781461) (lf 138001058709546) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 972878685319921696) (lf 3260675) (lf 3260675)) (lf 1144030862645379156))) (node (node (node (lf 1138699) (lf 1035940071326973976) (lf 1138699) (lf 1138699)) (node (lf 136902151184567) (lf 9371972922318135263308) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843421) (lf 7969669054559328321544) (lf 1843421) (lf 1843421)) (node (lf 3490125) (lf 972888577166475338) (lf 3490125) (lf 3490125))) (node (node (lf 30238247673875) (lf 9150503889449974857772) (lf 30238247673875) (lf 30238247673875)) (node (lf 112713432342661) (lf 134699301781512) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 999873890375827464) (lf 1892455) (lf 1892455)) (lf 9059893259)) (node (node (lf 10671579287) (lf 9371972910223507357750) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 134702523695130) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 972858890352525332) (lf 8523800679) (lf 8523800679)) (lf 15301959780)) (node (node (lf 1400875) (lf 8412670166292385923136) (lf 1400875) (lf 1400875)) (node (lf 9002984002601856041108) (lf 16443179088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211535) (lf 101166076461092) (lf 3211535) (lf 3211535)) (lf 1144037459715145824))))))
set_option maxRecDepth 524288 in
private def p29431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16962d28f119e221e141348b808b4b1694427806d00de3e647558b3b16b204645bb80d5047e084c7d181a5094e130c0a38b8b171e2c541d283bf0102024c7d3c6871f4b19742fd4fa38ab615947d0c17d08393e66038884e96f32de47c7c0cf045208fa2d2c5530ab616941458b809e4f1b5c3304eab97023c9c7558ae69e4f1e14427811516b209a4788cb7b03ea2e4a757c115109d3aae07780650b8216fc0ae8f671ef53a960db8210971b16745a9c5bd0daa1ba437346378d9618da5a4c04702bd2cf605680b51eb11e162db8eaf13921e1459e8b4916b22e34070811102f2061c5c7848916a6274a5c6cb3d16922d647d08f8f132216fc2a985651d4a2e3c75589d308160ff45c689bd084a213a755c5c10b7e068c0ac4ea58b6e27247578fa11f1e2644243848913a6068c5a9c5bf09952d260ed8b3d0b6e272475785bf1692038c09d8f1b03062dc424484cb13a52d2659e85bf0aa615945a483fd08720a1c7cc4b49937a076c59e8b3901e2213a5a1c3c3085611a47884b3d9276213c7d082570f0a3e3c4c88293167a2e0414382c916ee046c08c8b8d15ce10fc069807c967b213c07e87850b6e272475785c10aca2cf40718f1b027602b40c182cb1d4a0a1c21f843d134201f44e9807109122c3259ecf27109e1e145a18b49050e3e8c59e811b023207a45a98ae1003610fc7554fa38f0a1e242db8177027200b40f44f27909e1e142e085bf0aa61594077811501e226f41fe8401087210dc14382cb15ee03547934fa19f423e6c5c18bf301fa3e8c5a5884f0502044c1648ba09f4716dc4e48eaf0aca038c78d81831832122475289d3087a0a1a7d0c5b505563e847c585c10b7e2e0416081589f433e045c08f9f8b6a0afc1554f9d8af2167234bc6e90d2d3b7e25e8edf0b3d1b5e36c86d69f372e0c0ed8b689f332d9c7cbc1db17011a2e374868a9f2b034c7ac4f9386f6304a7c7cf8f1d5d3e4615f8b809f1f0a5449d4f8d811608327c5c18105613e262868e9483b705fc0ed4f87806a00dc593814116952c4e08c8115167a04f458946f38dea1bcc7844ea39d462b9a7c2c3b109493e0e2da818504ce0ac27c0c0e31e7d3dfe0d781d29efb019c0c2826702213dc67b88b5902c62d727bdc0cb00ed3de636886308bdf1b442f74f7780be04122eec05f0bb93dd605c82b09ee73c1c2ce4f7182ca05ac5bb4f6f80923b42325c64b049917de37185f69edb1b8c31d4f6b8bfa1b842fa4f6980a6029203cc06700f23d9e2e085bf008e01240ae45e38cea029c2f186049ecb18040534f63814e0c743008f618da219c27afc06100c62f4a7aec2d506413d6e016821083b7022c0ed4f59809201da7abc6d10c25177605386010bba184c0844f55810602145be460f8dc2183a311c6c90c453d4e2da82bf04ca0aaa2ebc5d70c1e04127a8c18102b53d3e371861e9e9b11440974f4b8dc219b233dc0a70c021774338831a8bc3187c2edc6e30bfd001e097861f0c46176c2f085ff0cf6029c00383669e9305ec2da82c305593cce2da82ad01760acc1cf8197014e3ccc3134f318ace156c033806904f23cc27a3c0ad047d3d162da817b05820ab27a1c0a70c023d062ee861302093cfe0c08f1a9e7b038408846098c521b8c3044f3b811a0832760c08f1d813ce602380769e6b1bdc360c6e90d81076e2db8f3483ab075400d81da9e6f022c79ac0e702713cce37085fc9e6316d405a82b09e5f02b41584f2d80d23cae0d781e89e530fdc07d4f27809a01ea792ce8d0b353c8e00e8f218062074a2f4c5cf0de617a4372c6e50b793c762df85650aa63c7278fc0d100ed3c7618083fa9e3716dc78cc08b02713a3e2bc8e8e9e2f15942ad84189e2b16d429c80b905593c4e2ba82fb09020fea2d4c575087216a20dcc1b9037615ba772c28f090a3b92788c3e90bcf1a442cf85e70db93c3e2ba85c89e1b02741ce4f0b85c60e72784c5791df13c1e36a8f058dd2192a2f2c6d70bca198415a4f038b2e3bba780c1b5006517462c085d09dff064c15b46558dea195277ec4bb1df71a2c37486a89df316bc2e8464d8c9a0adc2f286609def120c2e44ef5849e3b162de8ec50c993bce23b85c88d1b1b643464ef181aa08fa777c5710b493bb60d184ce9dd7179432b825a9dd31b643264ee7847a02ea772c19f013a056a74dc5630aaa3a6a771c28f0b913b8625d8edf8dae1b6435544f78ae613da76ec581052a096276dc019005e0c4276cc0651daf034c03b4333866633f41978cf086670d14680833319dd3b562da8ed3851a17221a2c345065a33d2768c06501a201e2000c005000600041d1832d06363b3e0828ecd8ce63b2e36486149d9302cc05b80329d8f16f435a8ec58db21baa0dac1b3036a15ba761c08f161a3b061d6837a9d7f16242d24ebd876202ea75dc47d07313ae60688eb780ca01da75ac0d100ca3ace1a680789d6311f41ce45ab8ae216aa757c5b513cd3ab60328eab81a601ea754c66d1d4f1b843404ea58ab6105a20dc41b0abe1052751cb0308a22c32750c4851d3f0a442e44e9d8aca155c74dc28f1d3312142e44e9788d616cc1b185290d2b114c2de86950dea1b9274ac59d09da3a4e36a86b38dd21aca748c47d0b913a3e2ce85cf1d1b1b4c745c6f50de53a262b4855f03d2142a743c57d0b3d0f3e1e683cf00653a162cf85410499) (ReplayFast.packedGroup 6 0xe0c1048c27166a084c7b44ea59d4a3e82788c6e10d020eea5dfc5d70b7e16dc7a08f11011e2efa788c5b51e823c4422885d70b7e304c61b82ad1e923e0c2658ba709621de27c1cee7057e3cc27a0cf1108a2156c2b283af1f061072788c5d70b7e16dc788808f075e2efe1bb837b004a2efa788cf4104663c44228816f010601747c98c3701be031c1d285e09e8311442db81b11e82023c1d7802506f53c4603385d70b7e16dc7a082331e223f1a7e5c3a500ba0cc418f4fc78106114461b80c702de01741d280a70c021b4433885ff0dc6187c6158331025a003c18d4fbb804a02ea7d0c2111f962f627c1cc131f062ff27a6c08d042200c42db83af06f53d0622885d70b7e16dc0d88f11811e0ebc1bb837b177f0b5c1ce80cf017506c65f3808d1d4a08445ea81b103e22efa2ebcfa11f763c442eb8b870bae3c447e88fad1eaa058402e8f4d1e8205ec0be8fc11f7e3ef605385ff0dc6187c0984f9396e211445b64f4d9e223f447d68f550172175c7a0817b1f82058402e817d1f7e029c2fe86e10d0202c42db8c35186230bc1a4845107763d346154f419f26061c2eb8f111fa23eb47aa816100ba2e945b58fbd01be04647a04fc19f8208cc6084fc19f5a2f927decfbd16d53e4e7c98fd11e22062c7a985d717f13e4e7e885d71f7e3eb45f28f111eaa058402e8185182208cc05385fd0dc21a047c94fbf98620e946174f938bae30c45d28c351faa30ba7a6c37d06ed041608a81049e57017408c81049d9f07bc11f825505660a72753c5c10b7e056a302c25503d1175e788816100ba175c1d583a3187a2e2c0be818717523efc5b745d7817216d429c84ff1fa23c447d68f5502c202c402e85b70bae18145f78c4104660cc40538b750c020eec368837d0ce20ddc18e82d5187518162eb80b90b6a14e427f8f111fa23eb47aa81610162017419b8b751d4e181418f8f5502c202e405885b70b6a19c433986d10d92180430a80a704662e6c5be8be902f20eec5b1837d01be0ddc0848be7053611444e6460580ba02e40b08fd11f5a3c447aa85b50a7213fc2eb83371d9e05f43028bea9d9f3a9c02e80b902c23f447d68f111eaa16d429c84ff0bae0cdc5cd86058466029c30286a31d9d3a9e02e80b902c23f447d68f111eaa16d429c84ff0bae0cdc7538ecf0ce219cc36886c90c021854053823316fa2fac0c38b6302323f02767c05d063d3a9e0c6805d016202e40b08fd11f5a3c447aa85b50a7213fc2eb833716ea0a4c05a848703163ee40fb8bc1180209a47954b758b6e1a1434386d10cba19c4302831d014e0b3416a823306f62f9a5b4cf5516fa2e2c1198b6789623a9a2ebcfd11e22175c5c18f531701175e05c85b50a7213fc0b085d7183a31040bd818506622ebc7ef8b748baf02e42da853909fe3c447e88fad1eaa0584058805d0b6e0cdc2eb8b671d9e2e8460a817916d2037c18f866d0cde1b8437186810c3e0eec1be83771e993b3e7e88f5302f62e7a5b3cfc7183205ec5d545d7866e02e42da853909fe058402e8b67090e06247ec811901be175c767831c8baf00142eb4b679fa22d9c60c8f5318112d9e19b80b90b6a14e427f816100ba3e4c0c28b671fbf037c7ef4f93817202c42db8c1509620efc34286d10ce20c7416682d51f252d9e0c68fd11e22062c7a98b669fbf017408c81051d9a0c7a105c233001e0044099836504153efe08c8fbe9f43156c2b281791f413f762f1831e9fb700340964f9582323e527eccc19030e2da27ebc5fd014d3f562588349077d3f4e19883be9fa302e47e7c5b51f9b14e42b1855b0a153f2e0d881f1178d3f26007812e9f8f05f40c48ba09e9b3d3460946cf8dd21b3c2a74fc5835a084c1024eab890e3aaa7dac5b70b6a3ed414a89cc9f8716dc4c44eab81fa3aaa7e0c0df0209175e7888b8301be0464062816100ba01cc2eb85ea9f7f020c06f812d1e833d043104fbd81be04b27ddc0c5018e2ea27dcc4b1077d3ede051822e9f6b16dc4994f8b8b6a3e2a7d9c0df02d6021412b812d1f2a3ec67ab86208bb7004c05385db0bb13ea60d88fa88cb705b4041865a8d47197433a42238112088c106465b853a04b4312c65b0d4618927b5cf6b014d089602882250362074a2f0c0a70bc204b27d7c2c905153a9e05383bf1d4e17f27d6c08d1d493eae067823e9f53023410f820e832f04640cb409380ba02fc04980731f4717bc2fc4f9581be040a59dc0d516753abe2da8b4183020ab259dc1771e36008401681db0116159c2ad8f491d5e09f23c2c7850b4a2d047d58b3b03b6022c2b3855b02ee3c6c0108f4904fa0354757c0bb0a6a07aa5a0cb410b4a022c59d81771e3604f40168f948c971ba43254b618b8216fc11f80ad019e3c6c071815e968316940ed8fa31f522d8459d813b1d5e2d027d4c5a50f0a3ea40e98fab83b6159c2ad802d035e3cfc13e4fa9811617042df85b700320154028813902ee057a7d1c1c30b4a022c59d81771e3604f401681c7119e3e562e08211045d3e462b1855309f12cee2d28b3b1e23076c0c18eab8ab6159420e4b3b8b4a2c4c427419780ba03140b2819702062ce67ab862a962717042df8f1b01c6057c04881db16262ce408f8b5c8b4b3aac59d85a516b301947ca45a595ce16947c885a50f0a159c2ad8f1116b209dc1648b770232213a7ccc23903a5)) (q (ReplayFast.packedGroup 6 0x3f4c61540118022175c0d882ef02da3ffc7b842ef836200447ea82ee86f70ec461e42ef836200447d68b3500ba020c60a8b9917d106c600880690106175c59281b102da3dc47a480d5017602240478c11164e3f9460941b183620a4c7c981b100222c941778f5316ea3022177c1b10022175c2da82b104e2156c2b28487083906c65928011010601740d88fc1014e17f4370868105de3fbc61842ef8106017400881b11f82029c2fe86e10d022c940088069166a175c2db8c3509620dec5d241b1964a06c419880111f5a2dd41778c1896eb0cc42eb805d0b6e16d425284a71ff10bbe59a806b0b6e2fac7e382ef187106c6592801100d22cd42eb85bf0b6e06c45ba8ba101aa02ec044808f164e0e646098be387061f025bac4870b5906c60088b250b6a14e427f8fad00d22cd42eb85b703620dee06a8773017506c62438331166a020c02e806b0b7e16dc2658b750cf2029c0d882ef8ee626641bb837b05de0d4a5bac5b709623ee43f38b74964b159459280110bae16d415882710ab62f7e1d8841c964b00447d68b35010601741d88b2b164a30445f28b9984663ef2595c16d02de3062592c08300ba2cac0538b25173208cc5f94b9980223eb45928bde8b5b16fc0c684b1099616b2595cb2506623eec5f94b2587620044034855b0aca14d40f787f384d2107233ccba104662e6a2d6c5b7138506c630086d10ce217fc371861f1f2a3e845f18c1280232cac0d88679002206c42eb85b5055a3d2459a85bf0b6e3f6426585ad17322f6425887e71f0516b62eb85b5055a0afc1498b350aa616dc2ad85ad1f06169c3f987ef03ea3a3a33cc5d70b6a3fda008c5d70b6a06c415682bf180206c47a483b10cf2175c2da82ad057e00445fc467982de058c5d540118362175c2da82ad057e2f3c1d881b10bae16d415682bf181206c41d780b30bae16d415682bf010600441188b2517fa0b5433c8f94964b140411c820d17dd19e62eb85b5055a0afc59a80830cde1b8c33c836707062f7c1118b2480230cc42eb85b50562095402e80a70bfa180437086d10d0219c43188fa51f4200440f24fa59e9214047dc8bae836306c47f18bd6988314046204c218dc619e2595c39f1f9d06c60d88fce963f023c1bb41b1876206c233ac3a5186106c67e781b1182206c402e8b3502da0e7c0598083075e30ac5e98235014e17f42ff86e10dc617d430f863b0cf219d41b3800504162f94111820d1656084c04b4675846a02bc059808306fa0dfc1c18c211656088c0298be51f8a02920d8cfcf036230645e8816f07462cd4041805d075e304c16a86751f2a140460e46758cde19c437186d10cf218041b380a7070608c4593822317c106c61d7816d01660cc41d1808300ba3eec0538233046a06c45e582d50446083418d8b1f042619d41c18fa5184d3eee02e85ff0c021b8c368861f0ce22f8c18d412f82da020c06b812e97c705b459a80831f912cd65f18fbb17c62cd47c9c5d70b6a30447c982ac9fb316dc2da84a50b7e159c2ad8f49055a0ac426782bf081609e259acbe31fda2cd47ec4f71825616d40b18f71174209c41584b358bae16dc59a85b51fe21294253805d06623fe61d185b50a7213fc7fc4fff9e9230527fec5b71ff7023c1bd4ff9863e19b43708681077d3fde15682bf18013f9601a82d5070602542fc86d10ce23f925f1cbe3017e031c5988089017a175c7f88fcf1feb01a405d4ff39662088c5f44ff187622cd25f1c5b7166a16d42eb8be3075a3f9e2528fd3811e16dc1bd82d7004a0ddc05d80cf1d612f8e5f18fe718562f8c7f38fe897c73f4c5f18233010605b402e80a70bfa1b843408b3507623fbe2db85b50bae12942538c35985e0efc1a48c349fc305b40418fe09fc707d46204fd397c608cc041816d00ba029c2fe86e10d022cd42eb85b70b6a3f8c1d884a5186e129c7e94fed9f9a2cd27f1cbe30466020c0b6805d014e180436886710bfe1b8c31d861f166a082c02e85b507623f8a7f2c05d1fd92f8e59a8fe517c63d345f283a317d12f8e7a685b70b6a175c1d684a5094e023c1bd82d7059a0ddc1be8be517c63fbc195866d0dc21a041dc8be89fdf01745f48fed86620c6a7f2cb350bae16dc2da83b1094a129c7e68fad17ca3fac7f28bef0cda0cdc3708681077e2fa27f5cfe718563fa61d08c2e9fcf0e9c1d18c369fcb16d41d8805d03620b547f1c32109fe14e27e6c5b507623f327f0c0df1fbf095c2ee4fd9982a3f567a98c009f7703140638c151e922ea27c9c2bf17f13aa67dd837a9d4b0df41dd4c27806a025a5dfc2c917f92cd62db8bbf166a023c1d7837706f630c41be82cd05ae309c1958c3d0746031c2da853909fe0eec7548fa0966b2efc61e8b351f262fac752816d02c630647a48baa9d4b16d429c84ff177e30e42eb8fc718320ac47528c311f2b0e8402e82d51f293f1e2da853909fe0e84063808300ba08cc05385ff0c021b8c368861f0c7619c41058c311f4301747cac33106393e4e2eb8f69811a083410880231e8308ec05d4b35977e30e461e8b351832175c2da82ad177e0afc6044ea584aa30e41d080c70106017433886730da21b243008615014e08c45ec8f4904e22eac7ca8f92966b2efc6188331015e02cc1d080c7010601740b68ea517d608cc05385fd0bfe1b8437186810c760eec1be836306fe) (ReplayFast.packedGroup 6 0x1e2097cf5f073e0414033812f1eaa04c437185ff0cde1a74053837703210dee00c8f1e832311447af839f00222c1c58082d50bae122a082c12f03222e2c5bb80c9020a3f3a0c8cfcf025e3d541cf83b1020a18140c88bab01920dea302cc3701922e9a0c8cf5f0b7e132c2db84510262270c371866f108e06445d28ba905aa175e1db831a8b4b30540648ba08263187c2288130877b004457580c9160d0dde7b38f1e85df3ce45904201808e3dea097c12f046608c45e8412f97962f82082cf5f07620e7c7aa80a70bfa17fc30086030dc21b8c36886c90d02187c3188659020a04bc1778255040216945c18b8917162ddc5c7867509620d8c1de4365865e3ee2177c39f1ebe029c30086d10c6208045bd8b87035a0d940f24201873e3d7c05385ff0dc618ec30f83b1015e08fc1098205001a06b40998bd508a22f62097c3b1015e019c008820104aa04bc1778ae6825f02bc0338011025e2be4177c07700320442097c0af00ce00440888019025e01dc751420185660a747af83b1073e02bc0338bd1182a30646088011035a07942808baf1f722c44191807c820b180c36486a1073e2f9c5be8be917d62e6c22884b10915004630a81050bae16d41588255055a0acc7a482ef076200420d8c6c90c1900462db808b0bae04e406b81db002206c40cb8173175506c65ae816916e100465a781050c0a175c2da82b104e23eb41bb85b70cf6022c2eb813901ae04142da82b104aa0ab415980110f0a3d2458981b1040208e440c467b820a175c2da82ad00221e145be82010cf63e0c11c872e8cf7156c2b28bde86ef181430a85b70116175c09c80d7005a04142da82b104e2095415682b31f5a01a402e8f4905de2c4c0d880af073e021479980a706ee2d7230ac1050c0a175c2da82b104ca00445c046139d5e3e2c15f82788c0b041400885d70ace156c2da82ad05620afc7cb82788bc70e9c608437780ba180436886130c090bbe2e085bf0b6e2d420d8cb63032e2e6a082c0110bae17042df85b7169e04145c18c15011604e401080e306ee00447cd8b830b6e022c2eb813901c62d2c08a8f8700ba0e7c1d78c1318220b5417741058022175c2e085bf0b6e04145b781050362004430a85e30cf600442eb80691fea3b9c5c380d504762d8233dc1051f9d178e5a783a306623f3c5ba85e28c2b16fc2db808b0112023c58a839917c62e222f1c01117323eb40348b4f0bae01747fa8ee701aa08ec5b08b8f16d22dda082c0110ab615941d88615020a178c5c5461580220ec45cc839f016e02cc5a785d700ba16dc5fe8b87010a08cc0ed8139014e2dac06b80e30c022d3436881150c26040c5b6825717a5041600883b1075e156c2b281051712178e0ed841c820b19ec7d6801107622e641cf80b701662d3c2eb805d0b6e2cd40ed8139005a035c07181eb09fe3e542f1867304661b245b18b450c2a041259ac67b1f5a00441d88b99073e02bc0598b4f16fa08cc59a837d06fe0e0c5c28b1500a6029411c8b9303ee2de233dc01107622e641d7839f01662d3c2eb85b70cf62f5461a8b89046a0214788467b80220ec45cc839f0166175c2db8bd7027200b4108867b04662f2e11a8bca8cf70b540438331169e017433d4bd780220ec45cc839f169e2dec11a85e306cb14045c941b1969e00442eb85c10b7e16dc0d88b83182a022c09c802101c60ddc0088f9b170616dc04585d70272038c5a581151f0e1e1402e839f075e304c7b88c1083632d3c00885d70b8216fc2db836503622dbe5c58b51811604e401080e306ef3e8405d41b1969e0d9400885d70b8216fc2db81b106ee2e1c04581391fea038c7d04377969e0d947e741b18b6a2d3c1b2853909fe06c41198085002201742db83a306622dd45cc80a717f217f430086e10da21a043388fcb07762e3c61c837d01160dda5a7c011018a02fc0638ba9166204f45c5436580220ec45cc83af073e02dc05981b1046602142eb805d0b6e029c30086d10c260d945b68b4f1716076c09c8b6f01ae038c0828b5096db00442eb805d0b6e2e1c0ed813916d600b406b80e3169a0454302c60502052d3e00885d700ba16dc5fc8b8903b604e45b680d701c604145a7436583620214119801107622e641cf805d014e17fc37185d9075e02cc1b28f5317ae310461b4365810a00443c285d700ba16dc5c38bd3185604e40d6836501ae038c009803716993d4e00883b117320ebc1cf80b30bae16dc5fc8b8917aa3c460ed813916da035c7ef41b18022175c2e085bf0b6e3d4c7888fad17d22df40d8808b0272038c7c98ff51f43033c06a815e9f2700445be81db16c616dc04585d70272038c5a28115006e1e1402e83af186a2ff47b8c36505df0cc417780729eb73d2c2f54f119f9e3d4c00880b3075e0ec47888bfd186a2e6411a8c409ea702fc0638ff29883021c1cf805d014e1804368867117f231047ae4bfd8022175c2db8b8717fa2f92788c0110bae16dc5bd8bfd179530d600885d70b6e2e245f38bfd9eb604e25fcc0110f0a0d8c59a4b9982e205d45b881db171d2cd6043833100ba2c9e0538f110bf9178e02e80870bc63e52592cf4f0cdd00460088b350b6e01bc42346759f6a3f0a177c5eb0dc219b418d40118bae00440d88c2f03620e7c1d383ab0b6e16d461e8fe7186d06c61cf85b70b6a0e8c1d08675094a))) (q (q (ReplayFast.packedGroup 6 0x44586461380222c2a306c011160d18160088b028c070044580460180222bf22ffc01115e517f60088af08bc7004457745d780222baa2d6c01115c916960088ae08aa7004456e437b80222b9a1b2c01115f10bbe0088b108413019c0238f1e840b05e4100c0671e79055e365864482ab055c2e38154827310fc75f4131808e032c75b4105894a0f442304077801a159c2ad807703b6184a03bc13100ee034c0068f31020904c60538077801a16d415f82ad015a02d403b8f39001a3d247534077801a0afc7a4801115e23a9c0088f8f15de07cc588403d8dc21872006c03d00d2003404585b700ee05dc09c802d167607a203bc03d00ee004457c8131040101de03b8131007a08060348ed680f300bc18b4077807a00340088b0300222bac0b380871f5a01a404585b70b6a082427f853903d602e40168138807b16dc006808b007a05dc09c8019004203540ed85670ab609f4008807900ee2be203cc5b7011605dc09c8019004204f40ed8078814f004457b407981aa01dc00885bf15e22c0c5728257073201e201ec03d0022029c57c4131809217042df8b48807b0034053803c825f072c74a40a781a601942e085bf00ee3ce4024815e807b076c045801115e22c0c5758ae5046a059c12b808700c2004458383bd0742029c30086d10c6200f40f281a7035a0844579403d80222c442808b00801b00345c4803d1f5a2e1c16a83a717062df4119801115ce3d5403480d317162e4c197812f02622dda097c0630b6a059c06480a70bfa180437086d10d0219c418e84ff0a720ec47dc8b8e801b080401e800d00222be4068812e8403003406a803d00d2004410081311605080601e800d01aa01a4100820502633ce406a8fad0b8204c41648377045e08fa098c0d500d2159c2ad81310036005c0f481eb04ee14d4105c179017508161b280111602082c16a801116022c1c588832f00c608cc06a8fad1eaa154c2db85630b6a0a7411f8f8f04262bbc27c81ab040a18f43688671063a13fc29c83b11d4614444e2429d80220b2457b420b80222c1c06a85bf0b6e2b741cc83830ece26a4751817d07623fd2100c03d001a3eb40088af31ece00447d68af3026303540348076801b003401e8069002216d41d8853909fe04c457c8c131742178c60a85a518223074069806305aa0cbc18e866d0dc21a041df83bb09720dfc60b8201181d04c601e85b5001a0ec429c84ff1f5a3d540b6813117ce30dc3028c2b187608cc03183a3065e3f72098c16d007a16d400683b10a7213fc7d68f550412034c1b28131047e084c105823305de0a741bd8ba9174a2ebc06182d5065e2c6418e8f8f0cde2e5c37181ab0c7608121bdc23304260d9406985b50a7213fc03480c901820dec61785ad008e0b540d5807b040a0c8c31f86a306390a76109829c8b5b2f041148b3085df0ec402f80630e022dac0c38ff4853b08cc1b2816d014e17fc371861f0c763f6c102420b86ca3eb40348b9b04162fa2100c04d1d6504c601e83651f5a3d542da800d076214e427f816d041201a42a98563056608e411184f905de0a74098820106f62ea40618b1886f703240608b3086cb0e9c7f4429d80c61dec39581c9177904c611980d302da01a405386030d92196414e8255026207a2177c0d31f5a01a45cd8be91fd6082e5f78be501920cbc03182d5063a19b4370868107760e0c177420980222bcc1de8b0716022c4411983a100c60b540c8c32f1ec500360068c131832114460c8ba10b5a3052006c03d001a004458180d3025f01a4082400d965600f47d68f550322034c10585d70c1a04bc11f82130412300400680c9173d003605385ff0dc618ec30f85fd0dc21a046048451001a2e6c5f2836517dd0826069823f04263eb4306820b16560dec05385fd0bfe1b8437186810c3e18ec1048c3d17d21144006c205001a04ca104cb2b1f5a18545f58c45186208141978209001a0eec1b181328c2b156c2b284510fe619d2097cfad0c1a175c105837b025d1836119867917d62fa422885ac8baf0e9c7df437b81a601a41bd8ba901823ce4598437b81a601a406480c31e722c62105c5bf0996018c6188c2f174a12c43ba412f8446034c5958fad1eaa154c2db8563014e17fc371863b047213e40978c3d17d22f0422885d6825f158c2a984f9014e180c36486590c021b4433885ff0dc618ec30f85fd0dc21a042df84cb1f5a04bc1bd8fad00d22fac622820b1d9e13fc618832f06390dee2db845106f6175e0d58205039227121bdc5b717362fbc2588fb90a3a2aba097c5b7178e2e5c228812e86ef012c75c422380963b62106c0611f6506462df84cb002216dc7518b0d160e2bac097c4b1138501e62db893b12660d8c497403d9fa201e4046821100223da4057803d03222b9a01ec0791ed202bc0468211002200f40c88af8807b020c0978079011a0834109821104463ea47af8fcf1fd602bc0c88011007a2c0a0c8c0230263006c03b403d80222bc45838aef15ba08d401e838301863dac04b407980f204be0978b831f9a2e62097cfcd165501e603c855b0aca3f3420e41059ece01da03ccfcf020a035403380110ace156c2b283b1025e2b9c2098079059209d41bd8110825f0ec408280d50022156c2b28131025e2c34209807905923022098c0d50022156c2b28b0308262efc03cc1a50876) (ReplayFast.packedGroup 6 0x2241cc4f83811e022c247845e9ef710d42674f7188fe068c0ad47c98a561f227b5c28f05922c427b4c3630a413d9e2128f6387860fa27acc08f011611d47ac4d4b9a8e34dc12b82bf1a953d7e1f48f5d849e3d6e329869296230224013801701162c440aa4f59879611827aac089011a08ba7a9c0170052074a7a1c28d0112005c04680291daa3cf65a6822e9e7318ec33684ea9e6713642b74f31802e00a40eb4463811e022c1e8849b08c53bae77586f89e57124c2644f27811e022c1e884609e3f00d40398fa30d413c46077824e9e17009c05881109daf2f841f34ecf836e07aa0dfc053014906f60de81bf0add3b0e0d781ea9d7f0354164823e9d6b11dc5c24eb38afe173a757c0d51d4f05ec05d4ea381aa05f405d4e939a5e00ec6b346f38de61b4a747ce930b3936fe033841a9b4713542784d0987060dfc6844d8596a63a1a5a2cb450635360e01a8c4587060252620c45106cd30f602a80fa987705ac06f812c987317dc04a46eb8d0e18fa021c0430dd530de30580f4986b017c7a14c3180b200ca617c181055130ae7748660984f1214051815e983b3a2c2e64c1989a613b260bc6870df5305623d85c8982711ec1fd4c118b16169a5cfc46901e22e7a607c3cb1e2530261e583fa980315c42e44bfd8d121b0a5fcc2510633152c278430f861e007418c4bef80a60e4c5f4c2d706212f96777855d09f12f8e121865304992f8633e863e97bf06342644bd98912119c25e4bd788ea0f2c1fe4b6d8a4e2db25eac3c9086a0ff25e9c3cb08012f462cb841c9797165c13b4bc786022f061e483fe84b7090c14a825a977f18ec33c852285b315a427c84f700b20b641884bbd87920ff25d7c30709f52eae0d182ca97530c0427b4ba789ba00ca5d2c3c91743120c1fd4b9f8106021c22a83c317371a6434683e8973315e42cf4b9785fa0e725c9c6d50b3d1aae35486ab0d161b5c1f4853f0b3d2e3e07c84009717137426d8032970f108c78583e6970b0f4422e445588d211525c1c537033a132a5c0cf27056d06760d0819d01752dee2c785d496f30a4c15b4b778b7a14ec2cf4b7596a6166a222c4451ddd2db6043808516d92dc65a9859e96df1a6436b859e96db13542914455878611525b5c089019a02ea5b4c01903a5001e0b180df08a2001a5b0cb1f1ff60b5c7584b5d80aa075a5a8cb5d02d62d425aecb5d1b0605cc6df4b5d82e205b40ba8d8496a305bc0b68da2969f17dc3374b4d8ae6075a5a5c47f02bd2d167ad8072967712641e8845a820705c412b810296730f44239848d08b5025e061803f0716025a59ac14b15e52cc6271856e9657053c0a685c8963304c40aa4b158926131a2f0c08504661782589c47d07290b1e16385c8962303ec241815a961b0f241fd4b0b9d8a0942583c067030a02ea581c2c50b912c062c784930ba92bf601a833d071601cc57ccfa301292bde1a380730be619a41df4af382921722578c18702212bbe0c282bf04ce0aa2575c4670bbd082e033820a95cf12042e44ae582da04b2570c1891d792b7621b83c91e252abe25c83b892670b3c18d492f852208ba3f9c199012a17dc31447858c1617e23bdc38b01291dd61a68eac8e57183c36c47018972066237ac22d0b911bc601883128ddf001418d46ed96723dda375c3e501e91ba67bb8fb1026506c60d880128dcf00b40e946e38ba60ab2370c18504011b660b580df1eed1b4617e84f68d9b3b1c27846cb85fa3a6c27b46c98b7a198c15b46c585b60b642b746bf81a218ce0248eb6821318cc765810884f7165c13a427384e6158413d46bd81be0422003c087000d1ade1d28fb88d6b08d47f046af87523d72049c08101251ab62d78e8e8d4b059479546a18102309a34ec05503a517462d785d0868b0d1c1a2469b8b6e3b0a039c05d00e514962d885248a4716c429145218b621482229c5b308a504b6041812c812f020404b409b8102026a103c085040d04ce0418132863b018c18e4369810e0da218dc06306350c860318320863f018c18f41e580c20792084c05f0211041e02f81068207017c0814367810e0d9a04ac0810129026604080988b9b16bc2e644558b6611522e7c5af0b9d04e62b881388d23019c7ac46578db2195a30dc6d90c351a2636c86b48c7b1ba431e46418dd21902305c6d10c1519de3708fd68ccb1b8433b46638cca198a329c6650ca5191e33286468c73199431c46878d5e1ab233fc6af0d3519f635786908cf71abc33f46798d961b1233ac6cb0d7919c6365867c8cdb1b2c35b454f8dea153a335c6f50d7d197632e86a48cd3197434346598cba19aa1e3c6c9078d18b6364862c8bb31b8c2ec46458dc619a22dec6f10b7918fe37785bc8c7b1b9c2de463b8dda16f22efc6eb0b79153e366854e878f1a241e340138bbe004a2ecc5d9002516a62c485a886e7023c1b940a58112029227cc57309f107a603481e886eb023c1ba4379811e0de20f6c06903d907ae03481ea83df01a40f74211811a0842107c08d041d17562da85d487fb15d41fe445d8b6e117222fc5b708bd11862db846088b716dc22d411180ce044203ec06500f913f62b984fc89f715cc27d44038aea100a1ffc57507fd0fee2ba83fa880315d4200407b80ca01ea2d3c5710b4d118e2db846280ef0d6c03b46318b0e3bba30fc04b1d5918760268eb48c2b)) (q (ReplayFast.packedGroup 6 0x8400a80fb1a8e3f3474c9033022640d6635832f18c5351e010801501f602d405581a50f5a1e940788d46a067019c0328c83065e31e27e6c06706920cc46d681191bd93a660328ca7065e327a69dcd87021234ec16280b501561c6c0d283b50e2610e4055823f0042005407d8c269a773a646c342c59b0e34ec1628e99887e1c3a162cfcb1a761c6c084857100d235641da8713058a3f3474c479580ce01943ca4df386620cf471f4b4f969e025269dcd871bba10fc69d4ddd8b1609fc2d34d3b9b0e042469d8fcb00ce37cc1988065065e320c1928ceb0b46009400a8ddd20460c541fb8c6b02260b246534ddd80ca37cc19780690662330401080152066078c21c80fb1bba1d22819c06700ca320c0348cc10eaa095c15f8cde9be701a40328071197233d40f98df3195935660328d4b1cf60d246794d4b86620cbc6834d3b9b0e1d146a5806900ce008400a858908721e9407d80f11ab234ea6a5c06900ce019401080150b1210e42d387a501f603c46ac8c5d02320b246a54d5980ca005401181e30f6a408c3d881d70396316c0fa8d589bd7019c1988dab023237aa816c6310f6937660348065065a0d1c65c4db580ce10626cccf950499318605b80b500ce318425241098212361e2c48eee9b0316246af4d7580d2019c0328d7518e2048c69d4d7580d2019408e811718b9357e03383c90831352608c8c98993b1d3c0f187f8993337643824c6187a2106260eccd1023631d23cac1e50f2a317c03380650f2f044c63a479580ce07940328c9a83cb079408c811f1a7907966a481151b1104263838797087e30746af8c690872102403480670212079408f81151b1e07d46c341e58f2e1c1c21f8c1d081210e46af8c691ad204241478d4700ce40b43d641099ad231a40348065004a00540848c5918d631746318501051e1eb41948c61062a408c3cc81930ff104261478c69016a01a4033806500461e5464b8ca7193e31b428080d90522083c1568c99193a08c40d6817104ae04240f2479581e21e526b4c021002a03ea6afc0b7016a12946a8c5b7194b15c46f74c1d88723072634c0b501560a3c0d24c1d8b12169c383858900ce10742b480690a16357c60e8021002a03ec6348d99022a04646a84c6980ce01946408c691949357e60e80b5015601940108015034a0b0413f80fb1ad233cc6838d5f1b6935a66cc81151ad236046ba82571b6b14043aa4d9980ce07d46da4c69822631a26afc06700ca320412b8cdc983b01a403380650042005465f8d99022a03ec6af46a7983a1a9a817c2950ba20ad437ec6630df9309e1488c268f5b1eb438781930f2540b608c811f1a860cdc69f4db1866e36c26bec3371af937760788c6a8f2f04e43cb801500463e646ee4dd983c61c8a3cbc5850b6a15c46ec8797205a1c3c0558025002a377481790311cea0cac736823f044e17242418485062140c6034833703ea3882817c06900ca33bc6808cbb0a02147439190230e4140b6034806503261eb40388cef1a0240b465d47978f261c34038806900ca33bc68087971975376605a80ab034a37623cbc5010a3a1e648118796a05b140428e87f920461fd2815c1c703961ce26f7c4790b91351e03480651aa6351c0fa8c588f2b1c543e981930f2937660348065194237640fa8dee9be700540118f990501377603480651bba40ac657cdf303ea32ba815c06900ca07cc0fb8cba9bbb01a40328d011c4e07c47034d9d80ce01946ce8ccd02323772814c5850b4d409e3a281e30f6940960f88d00a04701a43b6502180d2019c15182729e7b171479e40058be219cc198831b000a01ca80fc47902bd407616783270635406e5d080faa017011c8054775809a1dd280cc2d706e5405e06d8132a02b06e40f4501388a204ca35ec16b0d7940461e982df0add403e11881e4a01b11dc1b68b3a8dd305ac06f81130dd1402e065807aa01310ec263500781c63c62802c3af05be0dd2801c493086a131a800c19d1fd53ffe31d86790a413fe636a86b309d53fde2bd859a9feb0f247f9c5970add3f962968fe49fe301247564bf985d22fe41f585490a9a13c47ca824e97f31a3c349866d0ca62fe27f7c4d509d53fb629f85411ebd3fae23f84ca9fd3164415185d49fcf0f4420e4fe585ce14642754fe38a920f7c2784fe189b213da33dc50f09a614b4275838d0cf61ae25f4c4f909ee01645f4438f8c7619c41c74fdf8b2e104a7eec4670912114a7edc2f3060a00ca03cc01900f13f6614a82b69faf32dc7eace110656384a7c5c1e31c391db626c850a8e8308e42ed472f8b0e169a2edcfd10f1e1d0439785db1e163dc43bc8f8b0eda1b5431e8fd38b621e223b6c46d08ce1db47ac87729fa33dac7e5c5890b4d36a621f85aa9a2b11e422f4d119b5234541bf8d109b530e0c1c28da89f9308c433b4fc7805207a27e2c4791e4d3f0e37584bc9f8310f42d54fbf88fa3e1a7dec67d07cd3eee0448027002e022c07d815c9f7312141cc47c98a621f227c1c4731f053ed61c5837f1a553ece1498b009f63093c32986df0b3d3e96294873a9f47022400b808d00523e860eb822e9f3711041fd4f9789da3e56336864e9f27090c1274f71851e02240458f709f1715f4743859d083e108c28a876d0f060f245eac5930831176e295878886c311ec5ea435d86ba0d842ed4f87811e) (ReplayFast.packedGroup 6 0x19463183b7101533f60338c258ad2157420e4b098ca6094a374c065161230943748cce984b2c2419890349613391c0328d3e95e715b42b0841c90170c9c2438dbe8feb167430acf07049d0fe605b80251ffa0cfe7a2800c866701941fc8333067e0cb468043418682397c1a58e6286830d04710433586560cdc19a8e6e87f30cd430a433f80ca0ccc68243278646202c19f87f5064e0044584833106560cd46128af307f239a265ec52f039a094c629cf9509e530963ff8c2496131fd46b883278fea0cfc405832300ca314c1938cf119de0ce4670806507f22bfc579432780ca314c1918327161233f41928ce707f22bca193c06518a60c8c196832719ca0fe40328b0515e72bcc26743f9804a00541fc847d062132761e48c1298c316147774c5380ce3c5a3ffc025002a15d42b983148c0b02dc0348065004a3ff403bc0770c091fee67b838518a51fe62348f628feb202c19f84351ad11f4e6f283311bcd0ede1fb8d68867f0edc81e833e8e9f1534127433f876e0cfc3e987f902121fec289874f1016019463087e28fa71d3c19f83b710161f4c08487fb00ca31846d587e399d60c9468047d3866239823a7c7d3076e04243fd8e7b0ff2144c3a747d3867e0edc08487fb00ca1f4c21387f50fc6339c1948d048fc701a41db81090ff61f4c21380650fea32f40338c7f1a060b8c19985a10daa1b4c3458e8b07de0fac23483c10a7e1f8c24d84190ffe165c8118ef88feb0edc08487fb0fa6109c19f861586620cdc740433f876e04243fd80650fea0cfc3e984270c2a388c678461582120c8c224433f867e0edc81e433f90160cfc1fa8575021218540328f0f19990cfe3fa8065193a33c4670833f0e9d32763fa8c9d1c47397c710c33d1ce532761a5874e98c30c8c81d47f5876e04243fd880b06461fd43e98427207604243fd8e7918c2144c3fc47f5876e202c08487fb193a0fdc18387f50a321d3a6ecc541049d1d3e1db81090ff640dc6af87ff0b2e3e743a78d778daa3c147c94c9d8646009400a831107ee35dc6af85970b2632726bbc0691c4637647104d719ae20d1c1a48e789ae339cc1a58e749017202c0328c6398c635c41a48d769b57144c6d5480b90160cc46be503d80e21c6a811c2570e9d3f362c4843d1ddd36ae28c87f919be1fd2405c0651f9a31921dbc065094e0ecc6d583b718c900263398f611d963d940048f76876f202c2538615021236ac1918065076e2bfc6668cf108920fd4787cee30515202e25381091b5602dc05a806900ce019420f842d08423c3c3ed880b083640dc6af84a50b2e2f5c3ab83b703c632e27fbc32919c939de26a852709d90ede6d583b69caf136427c4dc18ad2157420c43b7876604240328dc1076e33f26e0c06507660c8c084903b19ca0ca46804dab9b820ecc0848e571b56398473b8c611e1f10b421087db1cf7164c6af4e77866a3a02730cdab0646042481d8e75065639b26d5c3230212019c1a58343066e3fdc630903b1cc236942048119204636aa630ce770a66164c6304e579b820ecc1918e571cf60d2c1a18f0f1fef39cc30a81092076307c6f2844907ea31a2787c343064604240338ff72076369408c8f0e9fef0d2c7394f0f8e4e144c3914e7b864604241db8c3300ce36b473d8615021239e422483f518d237b408c87230e4e3fdc2bd86d30dba3a2c34384bb08ce1c5c24d85cd0e51395e1d9832b066e395c7364c6998d2172272bc335066e37041d98323021240ec7404dc1876635f46e04deb9e0a094a6e0c3b31ae136ae39385190e41362e2408bbc9ae702d405581a49ab30cac72146e9866e39421d9c0650dd20ecc69fcccd0692392a282c457072605521d9c3b3067a0d1c37483230212019c2828d3f1ab237ac81d8da5023237926acc615021231a40a58d4d1e1e356235ace570d6a37026a6c5730b9134fe28283b3068e1ba4191810900ce34fc6a68d73022a362c6d54d738dd20ecc2828067068e34fc6a68323021235cc6c5d03d089134fe08f81191a7d35360338d8b022a353281ec5750c2a31a477b4d59804a005422483151cbd14161d9833d06920d1c37483b50646042439387130b421b5436d86d30d6619d474585050e4239e473183070891337e2c990228a0b141439185330e52335e2bc85cc8a0b15ec269850503e213ba1d9c10907660ede216842f0e4d0ece374806500d232e40338c7907660edc05a80ab19be327c0d282c119ae05c412b82350d6a322c09e813b189e318c04080d90bb9337e19181090dd20194678844900ce31e41da8cf50676338481d8c6302261c9c3898519060e1c8237fc0a307391ba6198832f065a0ecc1da83b7064604240328d05089204246ac8065065e0cb41988d05064a33ac1f98323206640ec63580d900d233045878615016e02d42e48c691d32059408986ff0dd208d425285d319bd1ba6197833100ca0424191832d1a0a0c94675903b18d640cc5878d590c2a1ba474c8c691dee112281dc3f708911ba60b2844b01b21ba47bb8c930c22115c610836719f540e67a7813286cf0b541b350378b1e357a30ac0b7016a01942da85b7094a18526a3c64b0da934ee05a80ab034a1e523c2c0950f0a03d237fc6ff18690b166f98ccc82130b146c381091a7610fc21c8d46a06b0194666832f19a53f3603290349a8f02d405581a500ca)))) (q (q (q (ReplayFast.packedGroup 6 0xa542e750578afa167282ac2df1ff52e1e24286d50d162e1a829c593082541462c48412a09f19f435c504b875e412a826cffb05be0b5c27b504b842200c47fd4b6f8af2108c5b78fdca0930bf47f04f178b3e1b54782868b1e2d411e2a683e89f1716bc7c550458daa16726ecc63d0bbe1b547748dd90b39410e1d790111ff541065f083eca07f3ba4129503d8222107281dcdeb0da93f761e18fdca06b0f542b7503387aa04345e840ed821a0f54076503180b2075a097c51b025d408e00e81d6a02715442e4500f88460fba379c6f30b3d149626b85249ff301641ce42ff85fe0e727fbc653049d35de6bb8e869feb2e047434fc99dd2093a7d2c17701753e6e185839c9f1718f436a8f9c998f14046634f678842108c5244f6387de3d167ad82529e53040c3d24f258b0a17525dfc5b10a4e2efa78bc74f07d12efe26a8bbe9e1f16bc2bc8b7096a72d4c2d045e182da1782374c50d0dd10ece06083b2800b031c0024de98a2a3e2a33dc2e70cf50a7e119829e8cbb149c6f44341866e197219ac33506813be62348f669d3f05bc8094e998aea3fd23bdc0c30ef52bf60618afc8d6f032435b46af80c61aba049c035012539e623d8f9a9ae70d846b946ff890a1bfa6d1c5271b452e2614a85d08d4302fc350469b80221a6a5bec083010e2e240428f4d16f9360621c8d809ce714c47d24b0d886e2c32737c5af0c7539a622084c69cc3068c7f54e5f891a402272cc511039214bc60c4e3f805a00640eb4e258ad6142a711c56d04f138861d881890ba6129270fc1ad201d38062c783d10936104a6f6c49b170937a61758da29bcf03542664c1f8662307a6f2c3cb08b936c62b786c51a9713840194cc78af23c942e64cc189220672075c0eb08b23c62650c0e71ef931a606a81a5047e1ffe23f8e9e8fc7007416b901a8fb303841318110812f0b3c1d180970bf23d8418d471b8a5a13aa374c57b09a63fe42ce45d78a5a3a521fcc71b00ce108c393841b090e04220b9c48502bd040e0b9810300ce01948198c7c8207040c0b98067066236c20b9c10307f20cac198833702e639b21fcc10302e601943f1433389061002193c46907860f9a0b9c17306460ccc3748103064e03bc0328cc10e0e04541fc85d719420fcc19187ff06c231a22ebc025002a0c5466f87d887f301941fc85d68fb301a40328cc70fb2140465d47d981e21f62663c0651a01330619381130e0d315623483c31af91bb62e68e8d0b3d0ece01d87f282e70c9c0b98113076603240b286ec82e705cc081832f06620c8c3ff86e900ca33041fc8b2b18a905ce0818333064e1ba4077817306c20fcc19187ff19820fe46344cc186623a621c8c0ef06c105ce01d83230ffe0cc401280b7012237947fe801506220e446f3837d0186020419783a300d2019402d80231d3233042618e911a9605cc1488095041e17d47e48cc69bcf31a474c4de58646009400a8311090a009400a839906211bae37584be9b5b155c2a8841c84bf097c2b74dab83a613ea6d2c48507351bb60cc816501b21bb26bec68b07cd0cce19981029ae7019c20d80b7016a2f5c81b84a49ae315b413e4d6b8c56066264fc165101703647bb460b82d206621a2c1731eed040e1a281031c960d247234103868a182c08143b789060eda305c60b1015307e60f833d068639d260fce5d0692398a405cd71059235cc26280650c0617241488ebe8c170c8c3ff880a8207040c1a28de9069237b2081cc9f00ca180c0818bf7183e181e23f85c8820735ac1d9834506920cf4193811f018a00dc07783230156009400a8da501b2059408182bf033218ac11f860b184e03d41ed83111cc50ece25383b28207327c1a28d6b069236ac1938da501b2047c01b80ef1afa0acc6d683db090603d40af86071f1e183c08181f11c0136b61918327068a35ac19e83491b56369406c8d7d056603bc0558025002a398c1888c27047d36ae0348e249b4b019c6d64d7d832e095c72c4d6b868a40c473a4d6989060c42661c4770731327e147829118f302ac11f4c1f868a0c9c08f8e4707661c6a405cc1f068630ca1a2c065064e33341a28c9f101633bc253806500ce31e40b280d902263ddc7ab862b01920662405c06500ce31e41938ccd068a327c0b280d902263ddc7ab862b19de03240cc83b389620eca1a2c345059235ca1a2c065068a33c40338c79098633cc0b9880b03460a2a1a2c065068a33ba627c4831779202e0328cef098633cc1d284c500d232e457f86030646016c01280150046110c40583110b920df40a68291189e083c040803b018602546618fc90be91e1601d80c10f0934fe2b484009a071124632c481076f0f242004327876e0c9c405c0650fc63384677833b19e91f8e32e87e28fa701a435ac5930a1519761978ff687d712142004327864e0d0c19e83eb1ce90f162c9841c864f0fac00883b710160c9c71f8d6b183e39741a4865d078a2cd46f243c59cba0e940338da502320f1232ece5d074a031c0338da50cba1f4c25881190e3519760348e1f00ce369405a80ab034a0b0409d86b48c2f1b6c2d043eb876e0cac19883371cd90f160b9841f094e10f421a87270e2a168436a868b07d60f141e18f770916197430b43b79016008400a8f29076d318e34583ea876f318c1db8d7d00ca3192631c3b700ca0cc41978c6a876f) (ReplayFast.packedGroup 6 0x11fc5c1517589060ff28b7c24322de3612784c4891e1145ce17a82e0a2e3036c32d5069a27241a28b7c41f07fa03bc77a4d999b3213b28b6c5930ade352e26f8d4aa2d70bec1ca51678a5e459a784c6d30dba3a2c3438f09097a0a4c0c690e28de715e437951698c2e13b28b3c1cd0bbe454e3448ee904a60934077854b22a61002850c43717792476850891ca2cb190432f49278a5e149c49346659f4e0ee22fac6650be9185e3368616972715f45c951638a5e149c485516185d60ba450c515fa09e368a55acab51539457605081729d53023c754505f8486417a549c46d08ce2a4a8adc439177945662c484391ddd455e212915581e2411e2ef8ef50d1a411a584c46d01e22c228a9c2e309e11a9e35384bca2a311b4482514f88ce18f2321c1cd0c86086a861c5b12185453623684671449452e068815e8a07078c28151498a1e30621c6c36307193b1e068807c91fb425447e465d8b623b1c32e514782b2056c8a2c04f01f5450e1218ef8a15b03c4856514189ee01640e9513f8b3e3a342e7513d885e28ba410c193104144ee0c990a70b7944e61d68b1ea26f0f4c2b7513586b60b8c1ca513383263f0a898c2e5076a108477ecefd064d44be34c868d064d44b62a690f6a2570a4c79240cd819a3d76029815c9df303c47ae8ef8a2530b9476b51279fb613da892c0591e433c841885123890a3002890c63d0dee173256dc5af0b622b6a88fc3d10add44761d68374a23703c477c511988563c5a87cc4870ba929960c982b894b3299452c43e787860d8c21082e5076a0f9c1c686710d1d179e2be85e7064d3b86770859e98ab315429885291215315652f852b11e503360ac815d019a0292544c01b00620c4252cca5908de119c52b4a5994b211ac54448f598aa23d2799c5731e65285650a846f144d2af61b18b6e94eb16c455e46098c12194c12685470a822dc247ad0f90a5214ac47a48f794ea14a429588f694eb29d42988918a22b145488a4a419482223288bc423084e10ac4354e8587ce1a4c33e86530dba3a1288ac51f1455444e26e81d29f3712140508f9a948310942148a40a2232a742168a30a21f2a74218888ea21b090c2be8258a21733f427c510988d214ac85c488d913e21cc210888ca20f14ac5b8510582061c3a807c46d201d260e2bc857d0af6260a881c17b02b1440605480b1034a2c4287fc08b01120572834cb1f20d210725bbc46f08ce21e255dc5b30b622aea304c6df16ed03d607a8609033143f616b8374950f2a1c294852b12012a1e4948531150d43ee87d85290a5623fa87dc9270a622a1287cc9130a6229aa788c3c10a9a3c4287bc1c7049943d622690ba9e233c44200503f836a074a321d03f0c852af62d785b3157943ce0e39098a17316cc85c50f189b213ea6d8c6e9124516362c68db0a1df0b5c1bc5051879241427e4cfc90a76151c7d850ed9f3a43ae74a86d50a96192a6ccc5411b3118fe296863ea07740ec2d050e99f2a3062873c46f08ce299a872c4390c61414621c905094db29b4235846714ed29b6559846f14d9438e14382caa1c3073448e50df8b2a13842b750dd89020284184839ca1b70ed425d50d985c63a3a86bc2d721ab015c18950d381de3e4a7e4cb710bbe15047e44a838af215ec54150a9a152368a858c5931b611bf629390b0896b3e5c12944a9852a434c25a84a9056e1bf42e850d3852a3a1c7fa86d3095a3a2c2e850d1958a11bc53f50cf80b2015420050cd951a11ac52e50cb952611ac53150c98a52149c52d50c7875e2c7a482c90308ce241285fc527217d43162f2859c9d1f149c7478fee9e6b29ec79a90ba9f7b14bc31e46b99f7a1ae2786c4851e19430e7638fee87d303c41f44a6f88d211c453750c18d12198285fc4d5039613b285ec47f098d42ee2bf85cca1730f0c76b4b9384861b3c5c94a6588d211c42368a64956b11a42368ab49e2f03c478b50b7884625d285ac1cd20fd42ce20f8356a16314ac46e50af88fa131a856cf5d07dd3e26269857b1f1142ae12185830a9d2e9e27e84f906162e9a854cf9504a5429e33182b8a14b070c27c50a387a23f7a799c5971e65428626a85b10486160484c864f0c9219b42a783dd1b4541ee83d8e86a13f063415c450d8b0614345c6509d888e3bba845c57b2115426e0e6909984860932584cb090b79425e0e68252a12b149c84a4dab806200746d54be3815e08fa53dc4d70a4124765f185bc91fb2474297852d11f9247648e853114f54256295852911f136ae16f82d71b55424e35c86bb0ca619f484982509fdb108c78bcfed1e2d424e2a683ec94e314a42938a70a12314a42938a7ca11f0b7c2714f079e0e166a846c1cb1831422e286859ca1131944329867d0b7a15141f650878a5a1ba23a7c74f07d92f865f083eea10b0d3c0268356a1070ebc29c508192ca0a54549507f8b621354293907d9d8e13b283dc2431a8d3ffe2d884d50a4e3ffa83cc4d920ef164c2b7506d8b6a41b283ad03b0b3d41ce07b8032a0e341bc51d8433113141be216843110d941b62c7856e971f12041848b8e899304ec264506b82061eea3dbc1030f6d1e4e08187929feb0a547fa506981720442833c02d04214196017801d01f52e1e2118b870b41418e1218250a0c30bf437f505f81e2093a5a1c0f1168541761458bb2a0b7153412650598b02)) (q (ReplayFast.packedGroup 6 0xbdc5378ffaa25f052c1458553052208942b99137225e074475680a70b9147860bb8f18a3bf057c0ad80e3187944de0a5828b0aa6089423f8449226e07447568ec3156a386466881f51ca547660458154a3af05ec0aa5137852244be8da8fdca16308bc27d84dd042141ae2cb91369c13382468281f11c513f76108822e8f2f44bc7ee4553a0d63f842a98e5700b2052c2b9888d03a606cc01180290f2e42c289ec4cf1982131a5efc48717be0ada5c2c48d17091e5e6c6913c83cb079464d879718bd42c61e490b093cf16c44f351d5a376270c23589aaa38f14c429589b0a377119c23789a8a35f0c1c1ce5171890e1bb28a0c5310a5627e281ac59320692a760bd91c7034929e68d78a9d08e229e252ac08f14a938b62db8e2ca24b0a544594f99815208fa754c37509b62fa22a9c14b17c6154c11285731d5241ac7f08e5705ee0c2c44681b303a6008c0148f99073141ae0a5820c9fe70a2c13a4f999ff63ff41e890b09f0303540d24ea9829636ec1064e2da36e37ea537c13714dd37ee1e88ff288bf041422f4dab9b560dd26ddcfe1224a395a6c6c04d1d5935a628a8a3c8ef741ac3c987b702061ab414a87448aa7052c24284830aa608348928fe08aa7052c72b820da37608fa0a5c225029611fc0d182390419052e112814b047215cc14784830b9208340cf819b0aa518966d58ffa8aa716dc7a4918d00190f1601f877a841b15cc14785c90ac6353c10684fa82970a3c11285730aa6052c2e48239041a066c22485b70ab6159411e8f49001a3aa41d68412841b0a3c0ad815f1e7e1a720a5c239078a154c1bb813f0296066c16482c3156a0acc4468fa90892083412a8624836715ac0d991408c4b36ec7168d650c4a38ea106cf2d022233446dd8e191c5a359471d8d9f022a08321e2c23907892da60bf80e702210f162a9888d187a11e42428553044a05544468f19017205fc0c182d9078a14e2446c02d16d1207e02c84f68aa70a3c1128573047222342e4856309f6353c0cf844900fa184c2a985e3103e085479d85fe9a9f18140ad815f01163cfc0718f8100ae003452ac2d7006522366a7819f08ca08e472b8d6914aa223440f91910a5646947c54d69859201f42248e531bf607dc6684d4f844a395c242847909f213f426d8edb062214e405c8057233135062d28d4f18ce04646a04ca3909231fe21188448b4b169463f811f1b1916960898115194508967cc82251ad215cc14784830b92158c27d8053175e08e48eb42259ad215cc1478f990906172480580a7057e15cc14784830b9208942ff80850b6e0d940068233218e180c306837d01460c1c03183a31b561694300869b028e0c940ba83bd164d3e666b48f9922e2121427e8053236145c6147900b0ae617242b180a709f62fbc8b84f999ad20a3c80585731f3211fc30391d517de0a3c2b985c9014e45c615f800c9f3335a414785731f32054c2e485650ab6112461e80e108313e666b4900b0b4a121411c91d88b4b0894028828f0ae6172405385ff1f32169414782b3035e17f41188f3f02b20dec160828706ca09548b84f3f806200b42db8f191e7e02e48eecffd0019476e16e8372a3b301448ebc0cf014935a66b484fd045201448eb464d8c9a0932312c23322e10a7e06d8ae50c4a0a7a8ebcd6903a6137427b425b8b02096a8eac56309ed33c61948cf09d9311e41ec81371d9244742304ec988f2465c22e8375026e3b228e9c4db09ed474609a845ca39f11247ef51cd8b2642c420c850b04de092a8e5c595236e15ba8cfd19f1325472601b8072956b2ad444651178796465a0fcc1c703f12ad688b89b7085a265a549ca931569471e05682ac9f57040c3b04d699ad23eaa8e2c32f069233328e1c597206947064c18b70a36f091c8db50cb80d2432a8dfc2630add46f620684070add065e06c8196a37702bc29c51b987a2465a40fc81f111946de12480329ad308a46b44f159e2a0032888d11110ce10c4513513f8af244fa376c5790dd946d626e84f8a27b0a2c0534d6980a6028c6b44a9b9c3a334c0f88dfe9483121c8cb488d9482223489e8a9aa36714543da51b18622136c27c438f876a0e3a8d7c46d08de298a1f3c52907cd35a6148857309f2158c26d8d690b9146b62cb83d5049215ba8d5c483079e00cc07b83fca34b445c88a51118846266a52aca55234a44428d4c0a31f71469e2cb856d04e9295652a8aad08422b3a8d2c4270846290a8d1c24b0d89468602b80faa33f0a5449e46f9821e2f4232bc6570df1467605780b903492e5e2428b96a33705ec15651999e3205528cbc47908b50b861e982e0a32b14543cc519380ce38f470e8da104ae1cfa865c067016a0ab41394a6f87b21172471ca6f21950f862bc8e8f07c23e2a25ac1cd09690dae75d8b6106d63b0240fc81f084e10ac40e481f91c610cc40f5191a322109c2158870a32328b4219888a9e270ba48614c0f981e3c4a578c41915e2104a876c357210a3ada7f2c4d51fc93c4e23f82fb1e26100c1e6839d072a051c76084cc8a47073487641ff83fe0d6c291518f851609e2290c4d50a4146361d78ea8a31710ec1a751898b5e16c45555187852a0ad28c2c2e30dd117962f28e86a3070a042d351818876133a8afd15f064d45fe23f8c00a2fb111c267517b8b1642728bcc5f7013145de2c3909c9707) (ReplayFast.packedGroup 6 0x46ba906c1cb1195482e8ee82d70019179e21185e6a41338d42808e0e88071204201520788863bba902c1cb038e22e2901c04b207d468e40281cd0e793f1e7e380ba983b307409281191b3d09ae0f781eb04d606e2895c28f02b543e61d68457203133ce679845119d943ae22590e1875a406218ec2d5074e0c72853c03500e542461ad845aa05f00648174e6980b200cc17c8e689a3302140418d18a05f00bc1894fc3806200bc8d146598cb217ea7bfc04b09ee075a7a6c29122fd1c060648700836f06dc0f44f09809203ea54fcabf153e108c5684aaf865a2aba779c2d72239097602f806104b93bae23a8dec9b333bac29e8d989dd743ac2ce4ed387420eea734c05903b136ee6dd88ff0a2a146c28f88fb11f223846f2c59309b23f846f28e569b77456409c8dba9bcb0c147bf850a9b77238428b851d11f636ec47c4de188f639a226fc4df0a1536762bd85cc9ae715a422e846105be4472663c3ad06e52a161e783fa902b3b04209480d80b22952403c49b2371200e630841f0c7a3f0c32f848722560ada400c5811dd617423f1d09115aa14b454242219e9a412c11085570b861172110c3af2096084479d803104423bcc1ba47c7837207b23e2c3a705aa0c6a15ec2bd0b911ede23a8de48f5b386412b8e3a8eab0a4c87c47218d0e121c25e470d89f61c82374c46d1fd910262c4877708121e2c21886e90e1a163c3bb84090f1610c420f85971b7e121c394902f0e09102620485890f1515de2c4879c88131ba401080150b32102424385770e1a1e4c2cb8dbf086e0a1407d8d3a8aef1ddc2bb81930e0d15de2bb859f214e1b7a3a8c46f0c7910262cb87770ea21ba43aa8103015602d40d2859900d2008400a82851b3a1e5407d85930812064c3d68799086e1e866638e18881337842048dde8eab1d44374870d0de60a542cb87048ea3163c3c84739a10e1c82398c4831dc51ba678486e90b12165c3ab82430eee163c40a85af016e02d43db843715ba36fc6b987cb094a03bc23787e30602200c2968ef48dd33c242c785930b2e157c3bb80b7016a040c374880d0eaa1ed42d7843715ba36fc3e384a508de1f8c23a8301100214b48b746e98abe165c78481030aee1ce43a282430dd21cc4632848101de0fec20f8fb08e633c242cb858f0dd2040c39c87450f761ddc3d0846f0ea208e439847518b5e040c2ae853121c213dc3d846e98b1e1ce42c485510dd2009400a874782960c4a374c2e30206181418384810f621ba42978ed30e611ce63bb858f0b2e02dc05a843715ba36fc6b984a501de1f8c17183010e8e090c39c87c50c2a422a39cc4750aa2157c302846f210e201c2d7916f0a623b4c39c47478e8e421c3a84edf88da108c76f4f09816e163c05a8f091b7e480c2524f098b121e2c2bb841f0eee167c2c4858f0b2e0a3c901876f0daa1a2c78487df22361ca2784c4671e11480e14785510c0a37ba900c58f00ce47f61e891fca3ff10dc6af51fd8936107276ed0590cae3b728fdc1150226329a8fcc43f1b7d315e03380651a8607d462b51f78b2a08942b5827ca3eb34fc27d51f386023f828b5c1bd042100161d18004993f044c64f4da581463692290c5270a413fbe240916a998316d46a64c098a4e3fba5c2c473170929be23c8a6e93cf16bc4f347e388ea302216ec2dd0fc50d76043835c968b019c66040078752001a004c05f00111a9619e803900e5000e08c800506623b2c352800f00062d128f8c04b1e0147be11b80baa3db124c26551eb88d6177a801c47b200535962398d64a3d33b6c8d051e7809201ea188c0570621479624b84ca97032e042ce51e38a6e02ea8e9c2a50175359624784ca99a3359466881151b3d33c6029805702a9339e044808f07350cd619a8ce719e234128e6c10d0831470e0868278a36746dc8e151b18ada2f2a8d7c0cb0149465e26d82f909ed464e23484710f811dee23c877aa25f46c427e50b988d242e238fc71f085a10c4388471f8e3e10cc3d750b19e920032284c5090add2d2e14781a3169523d636a88f518a928560c482ac8ef7465c2308b3b030602ea2a9ca1508da11c450c42258b2a142a0a5c225225e120c8d7912f0ef63f8417c84830aa60a4411285732366154c3bd8e57039e44bc7f0830d05f2136424182910296089488090b107ee1f4c8d550b1852205740af8177047606923bdc5530522052c1128573232642c40e8828b0ef6181c75680a68ef708940a58553052244bc8c9828b2162073c0e8848322021dec86591cc9ea30ab40bd8f508ef7052c3bd8553044a0a448c990b1039e052c897910103a2120c8e6c3cf080203dc8e98032a32744bc2418553052208942b982f9232646ce30385b71a9e3d241bc800ca327052c8c991b30516432a8d9c14b0aa60a448979101044a120c17c9137061a00cc07b815d01ce0a2c5a081eb04e5464e0a58553052244bc880913705060aac0f691cd0f6e040c8d99192a39b363405384830ae6154c14882f9061a089489b803301ee05740af8177029631a289bc4dd039e13e23bdc7b7020646cc3bd512fa25e47342428e570aa60a440a582250ae6187c14591df014e44dc05c8c68a39b154c8978e57039e074426c8fe1029615cc16c82911d5a0a2c053860708923b6c18880250056473289bc1cf03a212142b98c69016a05f48d486ff14aa))) (q (q (ReplayFast.packedGroup 6 0x7c2cc802b004e005c28c880501f6203c3f487b3079210d4801874718251fa67df8c4b0fee119c3f447338e16007c63982b70e66120c20f8431099e1de23bfc0890116120c8954733856e0224045815518e61ccc62582b7003e03bc3e68c3a8e6731cc15b801f0112022c0aa87cd01de1ccc3bf4c778882133a399c5190e6614bc7e44733803e023c3998fef187730ec7e44c73856e02240138017011603ec0aa4c4b89020c1c6734c4788fe44423e1c5b30ee51ece3d987c308ce1f023d9c46b08de1f9a15bc0b101520adc0d282390052005c0e9801f0f66146c3bf47b39cae007c28a87828ebf0224046892e856f0adc00f875f0a3e007c28d87b28ebf0adc00b80a91d6e322a15bc0b3002e00a415b82390bb61d7c0e98e570a711d7e2b985b51fd2130416342b7988e0634625865f0ebe3ecc15b4c4b9f7e11fc2b98c4722220a4461d81491fa63f1431e83610f7d311e2b980b1016600ac15691dd18d130ee3e48e731b751efe8c987d108d61efa5a8c08901162c960aa880f9eb2009c00b80fa900b02248ec47dd86022c323dcc08f01120bf41cb445f8b6e02cc058808f0116117a3b1c47f1b690c8608a8d60803f007c00880b10f1e15c47e887631fa20a447cc410585023f2a00fc7b9003e04142b980b10152023c01481eb0f1e3774190823f00ee31a43e6c29116211ee608280170052395c0e98105003e1e3c72b82270472136411285950ae602cc058802b0b4e09948ee876398d22c4200fc1050ec602cc058801f01523f1c3b685870f1d1d8e3a080b30f1e460c2c285388d5f02c42ed82a8868315847124105820a0c8605480171d6d041608287830a221dfa18fc0b30a710416299810501620ac41568ddd0f1d06461e48435083105c62228316820b14cc27f87b9011e022403f808d01161e3c3ee8f0b101e04145a88171188e31cc6408c7b04660eac16a8c7d00c6030c0c84105863e3d64059802b23ba02c4047801701160d04082847702720c5c19043419eb200ac00b9177062a0c861a08762863f02cc0588fcd094905c63ee8f0b101e13fc045817119221abc0478cf905aa0e9c190417189fe023c0158017075605c43e68321063e0b3c1918ce320a20c523e6c08b011e3234357c66f1e9e30ea0b8c4ff0112022c357866f1e9e1f340b88c4901be3a7a3e6c08d0116321406f87cc82e313fc3578f61075605c4031807f011608cc4028f650186323a407c4ff011e022c66c8c87101e31dc4028cdc901f023c66c80891896161c0158017101e45dc9038315068233541cb83850f45203e0478cd90112312c059802b23ba02c400b808b020a129423b8f5902720c5c66d834107061e8a402c16b01be114435790390cdd1f766ee80b10152005c01481d70efe1c2c3af851d03961d8c8bb8779034a064c64a47cd811a022c6428cc50d5e2c9474f47b9a45632b4299880f011e33b440287dd1f7e322c3e68cf30f720b9c6704cad8112005c0468029195a37740eb892f1f3132b601481e91972005c6564cf38056005c3e6831706c63d643f74c8b8056005c7df8357242a0d4a3eec8050c0602cc058808f0056005c0458c8b020a129423b8f590f9a0c5c3ee82eb19c1322e0458c8b011e33cc68a87eea457005c01481eb197232b60f981d7195948a6018802f0495489e241828f198134fe24083071a7e2eba7fbcc091d1e1aec2a08ff6a44316ec90cc51b244144462da85c8a18716dc4e44a2f8ae628ba619cb0f186630fa6dac43b162930ce1988c328c97192c2a584ee9b3314b46cc410781b2041a5a5c57d1ee6426254ac1cb038e2452517c22903a921c627787d78a9609323eac7d50fae04845d687d70faa2d2c2158431024604840778db5145e21c42b9857503962a526dac5710fae048c7d78af4969703c42ba8571137d28be1bb8bc890e315c491481a3169604c457447d78fae15c442847d78faa489c438841f1b6a15d42e190c305c628bc433842d0fae4862861c41f0aea28bc433842d110a430c44785791d1e222a438c42707ca489c3ea922b222215e47478870a457107c51752298516302a913c5731095444620f85752222430c43a521d8a5e4872861c5c31629199e7a58666969f030c3e28383169d3d9e0b8880a8d4b031c3524b818a4e430a514c57d1701229e51d8f6714511f5e45387d6a27b02e475e4889952e10c444450ff884610ac44d4db581de170c2e290fe914f15442ab8db48faf170c89e47d5883e1f543eb851b0a3a229c517c5510aae104c1d88419030e489451748a78ae203c443947d7883e1f542b985710fae10a421388a68faf107c3ea85730ae21f5c07888a68faf107c3ea8423085615cc436841f0fad28be03380ef0b86171487f80ba8faf170c2b98357210a3ae426788988fab15cc2a885710aea155c51787d715461f5428f9227145128be2a885710aea155c28d851d0fb61f7451792278832104c0c383b10176489606983568b07165413e45038b06140a911ce1d1b42095c71e4ef78aea0a4477b521d839a366290cd219084e4872378c01b0de148860e58d98a43f120418383faa43b0fec44251b3a36600ca90dc3b11d45486621383c91109485e2c784a30ba9485618b84410625484e0d78b5c8a4715e42978522a42315d42db84750b91483e2448cd681eb03640b280f4950b120c54251af808e) (ReplayFast.packedGroup 6 0x14bc321507388da44c21fcc41f07f137ee2db8dfaa0bb129c8a843e788d20f9a828c24721bd3c0602a8f00a07303040cc50258452326a0ecc055006630f40ec82f91509388e02982d707260c4a15dc2bb0b9137b62af8e22858b0b14723439581f203dc6a542fd85fa0e52229c453162f0d6c58b47d988721f642d44ca18b12126c6f68f2519423f9a80ec307232e13dc2b484dd06662e3c8394fef83d63b0c8da4fd189062c32796c5870eda3cb472b4fc7851e48427e2c29118013ece72c90c1057107060f381c09ddb11fc7764fa788e244a27cac5931ecb0f242094c158aea305279ec47d09953c7e1838fe09e2709ec0884f0b8a4e14bc46f4ed389c20842762c48107f53a7e20c80e115e137be2db8dee9d2b05441ce4e2b986a09e2713cdd71b2e046465b471b89a61c6a3ecc3c9177a0fec02b8313005e0b6c16b84130832061c7be81110fb2003474c4e258afa2e320fdc63503f5381e0e584ec8cb300fc1768659012913b631d85bd0cda194c2764df58a5e07343598f0509db1f5c2764ddf827221026e5c46d22ad369e23790da9b130ec429c40038746000a6bcc165033135be2b58249048e449a6b0c5271e2534de8e9921723c5345617e84fc9a1b0eb46154d0b99ca0e0c6714d099a22369a67cc39d08ee3fec1cb4caf85521752620c3a9188131d60ad804f02b113ae2ef854309d5292e28d8a4a8d4f12243534b75839631d41294b2588462dd2535c52d0a4e29aa409ccf910262c9465d84b1195d32ee6fa81f51965204e40981f703e632fc2588cba99f333e46ea8e0b0962381a67cccf91a1207c46ed84b11c55342665384b11a0d33e68128e268e370bac38d4cf386120faa668c5431d2931d67ca84ee98570b5c7fd4889a1fe2222091ccd1185634f40918c749857047408b8c5e90f721dc43d842311012eae1478baa983b01a46154b37983a2cda676c3c9243d339e17d840299bb15745d44cdb9d8a43ca66cc2e30dfd335628d8ac4998b0bd41994cb98ad6157413a4cad9dc608fa64dc0cf00a202942428ee31f1d325e1c990ee992b20a44298295107d32460c091d6991b014c52a4c8b818a000a615c1af1855321e21f828a836f06dc796822e986b06e40f5411b809a3ada005c1eb00363b62004c3a302ca046c1968009001630d2004c11b065a05940044c858222101c20691be88bb3fec1ba847708b914262838508990305a45b346b79ec21a1435b448b8896122a63ec0c5024a01ca004c009063531ee192893298e703541054c3b87461a147b0901c96cf0e945b34c3180ca034c05d4c2d810a08cc7b24c2b8d8a30c2614c17b18d1308e15a8c2b21ed2c6e2d88b1a97eb14bc29689009747263414a89369693263c14a8938968f22fc89288d2966f377c64d811d1b112cce8cf89e8965f3a1c4bf4b29823a048c0928d369647127458ec47923a12c6e2d989c8962f12141ca4afb9a1235ba3eac7d51af20e1468647d587160dfc68543bf806206ec27c8316812708e40498c330ae208e41458afb077e170c2b9857504722e745a3822317661f54601861d02622c8c58e8c0b17fe0e74274838b14b603c443e47d58faa2bee61d85751e110efe0498239186630ec2ba8f090472063404985c30b8a08ec5a48c2c843f0e8c25c832d077d024e049857104720a2c63d409395f62c5c11c8b2316362c5c599821f185215cc7988093187608ec11c8213165e2ca41c58b1d8ae22c72594c0c70ae215d478f86a10bf60a2c61e8b28965f031c2b985710aea016418b837d1e3e1a842fd828b23422ca66398669022a0eec5b2839f04152c8e2b8828b16452c6e11c8b1a963b0a2c5fa4b1b8ae20a2c5ff4b17845208e46118bc8812708e404980c5017e2e547c78b1681272bec58d8c3b0472084c5978b2d01262e8c6438b28812715c411c8c7d0ae601640eb81af187608e4642821301262c740fa8b36966708e45964b1b96362cbe11c8229165b15c482e4b1b8472320401c82e31876170c2e2839d19162cbc58d833d043e321461480730be619a435b8b3307623234596837308ae056a646c37f1da5322e61d823904262bec2b8905d190f024c642c575023e30f46394c818ae231f61458b9c987730ec11c8571051615cc71f8bb318f707dc6054c738ae20a2c5a34af7818e2bda3eac7d5168d30ee11c823b003230b2305c62d0c1530b675b8c32984715c40fb905c960b3e9c1dd4aff874608cc5934afb84760c8c57d8aff187e308c61683370f5e2c1257fcafb15fe0d0c61f4aff95f62bfc5824c338ae20a2c57a4c298062007479e4aff86461eaa57dc32315f60cec19e87ab161d2bee1918afb201630cc197834915fd2bee19185c30ae617142ba8afb061e30ec1cc822f05ae0c5400d821095f70c8c61483490f562bea61dc5c30ae615d4187805907320b5c18a4c35986a0024609c00f06352a6e54d8b9b973607d40f98ca8973737c40fb8cb696a3204c592cdcb03ea3252409c1f703e6325a407c3c31736114a402c4a508be02ea3fbc1eb04f91fa6198832519d51ebe026807a8f57034c03e47a3879241da3a3c5270a5e1cea399c0170052075c3af42b78b5e16c4409401f856e023c0448027002e022c3998465003e2d440aa80fb1fde31dc3d9401f8e660adc044808b003e1d1c59287aa8e8f11ac23387a31f7e1eba00fc733056e)) (q (ReplayFast.packedGroup 6 0x12f212bc11d0812065c2e184650b8e1ddc05580b7004a47fc38a87270846121423c871306e61c5c2d983c304ae0b2c14980b50e0a3a1c5c986d309a2195488687d3193102d605580b7016a4084252879e84af1c5c3bb80ab0c0a02dc05a818d1656095c38287392042129212bc4231d0e1b5436e868b0d0e0c9c7da84be832f065c08e8256857b37346fe84b11bf10a360fa80691aa6315c2858d48832f1c1c3b4811d0eee1e2c1468197031a019c390875b0af23b7c24384890e860af43a54739815601a403387388eb71ddc2368431031a1d6c3a184bd01e21aaa3a1c0ab00d2019c24387398f3e165c5e882c11ae11c8608e87770f160a340cb818d0afa3b7c3c8811d0eee121c03384890ede0af61e8840908390a360cb811d0eee0a343ed80ab0e4e11b4212818d0b1e48043f682c30baa121c25e86a90d16446a146c0ab032e047416480ab031a1ddc302806720420a3438a874908623a1c36e86870b1e48043e78467097a121c20e85d50aae0af2146c777084611b4055818d00d20194204828d17360b0c2d085d50e421b720cbc021002a065c07d82870f2a1c1a146c01500460a340e94197802a008407d825501560a3c159860500ce019400a80231a9a075c39c902b0b922cfc5ca8aed032e2d7a39cc2390155047621d811c8de704640898ade851b02ac1468605002a008c5a685c88d2f01a46ba8d5c8bcf02ac13f810300ce1ddc0848409090e47e420e8f290e8a44141e891430f5115de151827c88eb11d45e940ab98f21ce430280b5012631a42bb87430f261bcc084848701563bdc61380670bce019434b8d41002a008c14081d7087e0b645e847938156008461e8d8105151d0e03480650e7f2d446ea8ca703e2376a39cc2910e7115de14885770bce064c3bb87398126181430345e78e7202ac88285e705151ce67e686f28e470e8c18d470d88960dca379c28b01551a5e0338065165231b408b8c588bcf321c08445d38a522e32273c5b323d5114e1219156823b01941ab40ab9f561e4c055811d0e4e1c54229847b08822b7464e8e7b0fba1c4c17187390e45114e055811d0e2a3eac12bc4371abd04760558fab0f2615dc08e84090eee01a4033872707f2139c24382570af215f439487050ba609ca12bc46d1dc2167c36a86d30d161a5c74582570e52480438b85b307860c9c5b882e30712114c38944e788da019c3cf841d19fa1c141e083d10afa090c83d8e870e2e070c36a85b30bce18f436782e309ce1c3208ec43b0239095e03480670de62e241498256823b019c3938dbf1b82124c24387290fa61c8c3a1811c84af09cc382411d80d21e8472440ab9f56019c0328021002a02ac1ed811c81573eac033806500420054055811d81f6048c21d8d3a815702ac7d58437206d02ae3c9878b1f5615dc03380650f6a02ac21b8b3681573eac05a80ab00d2019c0d284410e7e0954157811d0f5a367a08ec0b50e7e095415780650aee01a43ce811d1992095c65b473fa1961cfa3dac06900ce0194010801501f61f7c09181e50af2107c0c6859f1fea1b7c3a4866316f209ca3cfc06900ce37b45e8479d80ce366c14a87908f330fdc8d04793982236a405a9029055e15dc814806902061d143dd82950f3a169c2c392090f6915de2bb87990f2600540118cdf03ad1e4e3c9806900ca2a6a3a1c065216515de033879300d21e7c14982730e8637a42bb479f8f2601a40338c770e8609cc6f68f5d0f3e174c5e8479f8aee1ab43cf4f5d89fe46542bb4c778aee1e4c0348de88f3b01a403392228aef1e743c985770b4d1e4e3c98c76990f121c8fc4793990e1e4a63bc065224d307e23d8c7695a3015c7ae4a4f983e2b4428e8a4e983f145c2888a488fd3307c3f48cf4a083422412785470a9a41028d9c5bb1ec545e626e81af09f13e9615392169917395472583ab19153dfe6048daf97fa1482645ce4b1bc639446d08c8b19a534760458fa49a2702040438d1c9a23165c20c8dc10aca15b41ec43cf879e10021ecd06b23650f5e2db856f07b20f5c019404b8096075c26c8f7e9a1334446848d13071636ba622d1790d05081e01d8c44835b06b4118820686430c8466451d1811a3af2573c57515cd3a367438e8d20b12b3e0268316955b2ab42128acea37f06140bc82cb1e8d44a690d85d4a03f055480f8f369e3744a489b8fda95ab060c1d68f1b005e3ff2493c927123e14ac56a50e98a2243a28cfc2271cad41ce2449072a32710e467651578afa1fd25c0c519170145462bd85150b391d56354865f03263bfc3aa84bc98570ebc6154f2b8b1e124c2ea8f2b226305ec657512989ee2e2c0e884fc9eaf3d5c315512786ae1e4a892d1db08313d5e7ab86d8899310d426483609d673a2c7594d8f9aa647ec6c750ff8ad638aa86fceb706a935ce2e38d7309f53bae24d8eeb0b1e17540c08caea1b708d41198e0ca1830a2c7154d5f8812357a5d1cba313bd13265c2848d099140e60b1903880130324004421f8192087a407c469101d1fa619787e88f4715d43d14ec9805a3b22607c441181d0d9e1d3836698f70e8c63d50a7817e429a26fc59309bd2f1e21b8bc69a33020468c4f3782fe3cda1f0c52707c124762d7891c8b1b16d42c6507780ca47c204bc325012d1dee1e8877a8cbb14b432e4ec980323b2214fc16d053d353e2e08d4e8c87) (ReplayFast.packedGroup 6 0x14cc525841f17a6007c29a91911852121c24a8cd701761bdc39084cf0476119484a863c989b16541a08274985314d400f8de70176043c20d4a4b8a3e292a5e9c01f16f342bc39088ee96df2de45b74bd1937214644cb4bc1908214644254b7996f2238c88c4ba78a6a007c3bd4b8b8ad208925c1c79d0801067623f819d099d2de6518851915492dbe454851910e92dae178803296a303c42cf90751f621b54274854d18c52d361d88fe8966f04343cf4b29891a428a58ec63d0dee335a58ac1e70449163600f857509060f2421b8b0d21422f54829830305e203dc1ca810f0e0e16343898f8495c311b478b401581ee005256fc46d22312a162d785b115ad29562d889da94930f4c3b74a45813e0c4a07ac11301e928ee40e89a2899311ec264494f85c6252e21a8c9c91df11f4267481d903a26744d084d50a4e15e409748e9839641ea473c41f1dd9219623f81a31ef5207605b89a4901b0a44051848502b520164cd846f132904064a5842b105502de0809159016d1fee297913a8e6315d43984101820202dc176c5750b6a1cc2080c10105da21ca3d6c5b51ded040617680b70b6a21b4080881d243214b4432829115cd0406436852f02023e24299886e86db145452242ed85da02dc4ce89a30b6a3bdc46085bb039a3e241b642ed8f5a02dc2da8ef7059e20142da80b71dee120c47387fb0792203421882ec91cf16d405b8ef70156239c2de863d0ca61b54743909b11dd239e0558d85149120162da80b71dee2014167c1e1059e23a2402c5b5016e3bdc24188050ff60f24406843113352036055916711dd201605b88050b6a3bdc24180ab0b1e0f2447391671019239e055916711a9203605587cf11cd201605589f3129e28ec2c887ce8ff729248378a3a8fdb0b0c3ca47df8fbe1fb41c1837f1a511fb6720838b1a55008601087fb06fe0e2c62847df9a5a39341c28e428d5f0a8c357872680d301a40ae47db85c62f023e5cf9301de1f2a3e9c2e31e222e4a3e7c63d0ea91f2e84f8c268f770a447db47b5830a10723d8c1b520611eb680180b68f5306048814769892e1da23d2d2211c0d1da611e8724879f14dc3b44015802a0f3a3d0c01523a11e7e00a8d1087af00541eb43d9802a0f623cec0151e011e5600a91288f27005478d4395802a0e523c8c0152039076600a81d88f1700546b7477b802a40023bbc0151a951dbe00a916c8ed3005469b4761802a32323adc01510191d5e00a8ea68e9700548e54749802a2e2a3a2c01510091d0e00a913c8e7300547344737802a2a12394c01523dd1c9e00a91d28e4b00548f14721802a486a38bc0150ef51c5600a8a548e270054716470f802a46aa383c015236d163600a858c8e0b00545d346dd802a3f6a355c0151d451a5e00a8eae8d2b00547a04605802a2daa0cec0150339179e00a8ae08b4b0054773450d802a3af205dc015017500ce00a8032897b005474442ed8156143417643f9887a2c5209fc2eb10c902de25e813f07f212f409f858507a2126c79280b71fce099c81444bd897a04fc29fc3d10b1e126c7f48a6f163a04447f344bf8a5a149c50f44bd827e12f41e8858f09362c748e78cae897b102409f448f802a2e0a204c0151f06123c5c143f9851e16d465243819dae14fc5b8436d8a66267a1aec5b503bf0a3c891413f932e077c2b8813f0b6a3a84055899d1332230429984690a5e267c2ef86891cb10bb62998a3c83bf077c4cb42cf8a56291a146c5b504af024c75041e18a5e149c47641df934626642349119108104fe09f8994832f0d8c7bf413f933a26644cb847113420d8c7ff412386c60bac630841f064e1a3c33c8520821315ec5c641039ce2399c2288dc48203073443640ff96d23f9a05bc585163a32ba055c5b1134101a68f0815e80cf16cc34a406585ea3b12012c2c31851008e00a80a304761214613815d1a3a46a41b68fdd005a4782010cd0b189900560118025087a040c00a902d0272009200ac015004a008c7e084ff027201a200ac0b7002a02ac01280211b0203ec011843d00ce019434b8d750346169205bc02502724412034c1030156009413f902680470094084848723f200940848487004602ac03480650042005420480b71bba169c08191051b0233f43d887a501f6072c07882c918b60a346aa40b7804a0424243910b0047009405b80231b02179a05bc10101fe02dc0e1802500ce3f046c085890eee0424243841d07820f44081870f0f4a1d148a680f107d204767ad90628203304401240ff9b52009205bc025016b107c6c34023804a181400a80231e9a074a037c2cf05d901b629684e6804b040c012876080b714a47b4402580da009408e8409032e11943bb82870e4e47fc02d87150e2e0fe4242871300de1ca4244857916de3c3c1c08ee080df0f0c0558fe9090e3a5c392406d823a10248ff819708ca1ddc3b480f11fda1e2a02dc479032d009608e8409032e11943bb80b700d2019c032805b004a008400a825723fe03ec3ca813f090a11e41b980b502461d5c3ed87cb0fda03c462f8d5b1a7a358c037806d03c2077c07f810106b9048e05b802506e6019c0328015004247fc07d8123083e1e540c680ab097e3a1c36a86dd1e0a1a2c34390f3097a121c20e83c107d208e439b44bf80ce0194091841f0f2a06343a4874b01e21aac6b18d4508a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c2c185388827126428a841289331264238851514e52a5e28a8ac8952715e483a47a382b2012c26387a3152e14e22c1c01f0f16165c2c1828b0aa604343c98be28b0702bc8768597047222347918ec304460ebc2c18077080e2a4a54bc0b9015e007c2869032952715cc00f81b520ee1b741a947a3803e13f48da86dc8b07007c3c587a3057e154a24cc515152d0a8628a8aa882b3012c2638fe11cae088c00f878b0b3212647f082f3060a14d472b91f3003e1e2c2b9828f02b20a840cd91dd0472326c0e9888d187a45e480f858289330a2c053849894eb23dc2118c5494bb2e6478786d51afa3152525c5972399286e3838e98942b02e429c47a3803e1e8c27b80590e0e3fbc13e47a38ad61e8a382c56b0e09229e00f84fd09f20c343a441b38ad606ca437c61f1b1a13f23fbc5150a3e21ba3d1c4dd0fed1c162ae85528b9f0bdc27b458d803e13f417b8704836706cc27c45539fde09e2283c5990295131e2cc814b0095126626c85950ae6007c79991ad183a2e2a114c5bf1ffa0ab41cc82291e8d125639084c686ab088c1aa441388da11bc52e43ff8a5a149c54043f185e21c3a1dec52d0ea10db623985c886cb007c34a404b80960d0628d851513b10c2600c80a484ef10ec5e94275a36230d209ac19b051e11e409a8c75014a44aa0b0c3d11645033628a888880f3146c28f836c8097012c03c8e61092a0ffa03cc079009614cc06680ef04723cec29a8159167a058474e810f09320c245ea8487083e1bb403a8a931fda33520b0c53502b20a840b0837d003e120413a839d0282051c39883650c1a180430185ff16fa0ef419d806315fd09d624085750b2a015c1f882f524161c1c581850904e901e6025853313ce08e447e8079149615e413b88a70b3e1b5c28f834084ef012c11c83ff015a03341e4828f0906066c07c80a502b6060c37c4079819a0ffc59e858d06a601e413b43ff80960dd600f85350b490d062a985de84ef4684784835282b3007c2d240cd809608f400f853501760a842ca810f23ee03340be82c90a0e09da066c04b019a08f400f85350176043c2ca828f1d3a12140ac818308390c261e8849d0df1033602580cd003e39840bac491092a1692066c309009608e447e80cd0a660d0452c8375019a012c29983410472107c0ba851b13bd05d652c817486eb0d3c52588a71e1d0d06025801f07fe428c025801f07fe166406683d10b2a112420e830906a604c4025828f2372407c75c801d06e90c26066830f14360d04184804b047214cc20984a5015a05f40c181bf02a9104e1a0801f015e1d0a1a0c0cd061e16541a0835708260f4c5674341819a012c184853509320f0411c841f0a6629d452c82e311fa0d042bc8ed700e90d0653a83408933007c37c85a48613012c00f830907ff126424e85a4861346e416b8374819b0edc2ba804b003e08e418485cf1a1a0334240823d0bce1e8a066c5cf06120ffc025823911fa121c2998a4b0b5e03345de8465163903361f980cc8b9f173c2ca8f648b9f0c24025823907fe14cc52585790aea107c1f98b990da63a2c06682f5047a14d42e78ffb05261e8e0068cac819b40bc0258239051e01a406681bf015a3c62184c3ff0a66292c5eb841f22e2445c16b87a3222e0b5c2db85750796414400f8309206600ca3d1d11706eb14d41ba43ff8f460f241ff47a38aca012c21b8bd70f4638841618c1e8f470bec5eb90e1003e0bc41818707001a1e8c5a08dc08acb10dc7ca43ff886e0ffa1fec5750ade16fc1fe41918aea16dc1e5856e8097012c0c885990ac90d66181835900920ffa2b2c01f079210dc5ea9053021e14d405d835701a214cc60f8c28868329642b240758a362a92025c5350682079c03a84870322007c50a856d049209bc1308bd5042214cc20f86ed0e422e6c05681831e8e0a440258eb716a1012e04f8cf1045e012c1a94b9b803e30c45a8cb5110a528560c88075142a007c087840b244a02ea50ac5950b320a2c13b853314290d0603a8595032216641128341231e2d0600f810d081642143bb4b07803201e486f456591fa2dc20bac8fd1e1d01d629a859500ea141c0ba45578a362482283c56d04de10720bac07503ce064410885070b320a2c2998323003e2c1c0ba85570aca101c1ec8bcb23360ab45a08cf106a6012c7a38b67826224ba0bac1e7042214cc2ca801f0df2107415680bb017a31cc61880a70a122fc46038bf717fe2f745ce817500c602141198b66960f007c82985570aca42141ec4075832240cc1a085990516165400f822504ea09e43bb8b0700ea0d4c02c8b9a96a30d4c8d081e4948f146c5084a1b88760d5c8428ed8897f286c25f8a46968b120c2b4839507f92b8629689ce83232b841e48575032216542cc85330a6a292c376913f090e0a4c1458b45083a09bc28491dd014e00747564b45832214cc5258599051644fc1498c4c95c32d140c88533149615e45e88bc115c22d444e74ba788d211b44e14b6f81263d1a5a2c5350a66064400f8ba7090e125424686ed01762dbc1b5c0cf06d5286e25f85291435064620f85990322229c5a28533185315d41e48c51051630a2628c50717aa043c1378dfb1f0930a650a8c4c968b064445383c9083e165420948a78b32147c28d88a68323107c2ca801f18a211ec6148191168a133a628c51f0156) (ReplayFast.packedGroup 6 0x2f42259c0750e2608ec5c180750a6608e450e913f120a17945234413830a1752150c52d14bd074e28a8b4913c501d60e980750e2608ac1a041d383a61c4c15088010f46074c38980750096297405680cf172e104c066858f195e126c58d804b0a2a12cc6c2863d12ee25243aa883694bb1e8c11f4a1fa42e1c924d7c9b908e226b24b3c1d5153524060b0849b195d1e8e0e9801f0eaf08f41e742a1803e124c29b843b1602379c3ab84cc83a701d44b38713100208ac0e98901150e29e44f3807500960a848e0422b803e120c5d48301045615a43d1874883a701d40e989678a720ec4730820c92bb14ac54041d380ea03340e94499906610ac4b341d390021c4c0e9823d1202012c03a859908260a1c0f78499038613f41828eb71535074e48080750826074a480c8010e2622e668a8f9b22261b42400c07506811dee554842b11551bb62d8918908462b322f4caa908462b2225ec977084625aa259c7f7135d074e03a804b1e1e074c74685150fee2572150ca9708460a8203ac04b0e2601d41c0c48304ed0dd6480846f123509de2c9843707923a7c85040758a660e04389804b003e01d482485351cae070c1ba819d083e09dc83d84bc86eb01d43898fe105e641241c0801f14b23b2445c86dc834315cc7714075870211943898075083e0dd426781a117050dd603a85930bd2107c1c0804b096629641ba88bb07a228748298419090e03f412188008967075420f804b0b321bb414182ab143a38e46fb84b315291bb62c9801f1d3a1bf48298419030e143225ec96308e225c213bc5350dda121c3bd40758e2601d41c084650096075413b91810876068425e48bb917625642388966917711bc23689568aaf05841e88a6f207901d61c080750aae287489f407599aa11b403a45578aae0dd600f86fd0702296409a83748aaf007c74e85350b4a066c147804b0b32164c14391bf0596062420e43818a66155c389804b003e22ec82485351fc2395c17181c3033a279c20f83809177155c23f88bb083e133c0d0841f21da1c4a482c04b171522ee2ab8a1f117609dc389438194ba0e0454448bb91fa2f022abc7130a6637942ab48b9a2f22f4237ec0ad015e16922abc55711fa279c389804b1782107c1a78357159e00c40f484de8bd32e6c66a44bd8b262c1c5788569097a142c00d83bf21bd155e02585330aae1c4c82489050bd2291c45d8cd48bd3012c29985570e2641244f385e90dfa2f4c45c8423183a14ac2978ac0917701d421188ba8aaf007c38985350b4a066c11e853320920a3c4f3804b0b322ffc2be828717060b2c2cf82930daa44fc4ef8fbd0aad22e674688b91e1d22ee74386df0cc61b544f39187056a277c7de8b4691732fdc45c852711752fde295852f12f91bf678586fd141d2f2e2958ad68bd315e42f48a1d8096146c5d14905809624145e58a1d0a56146c5fb4c1d8a3624525ffc04b0a3624da5fbc97f12ea108c7874bd3a2c6241c2958aa097a3164c3b64bcb8096146c45c4bc196e215f402592050c112e6e21180749717146c4bf4b83883e43b250fc51b15092876025851b12d12416025851b12f90dae778823f1e7a35941b547f78a6214a449147138fee24142cc8483143e1fdc2cc801f0e261e440a58b832006147c4828a1d08de35a25c1c51f00961fdc3898483003e1e4447080ab125a177c8b78ee90ad2429484c4a1f852201e4476ccc102951fde482911511da10ac3fb48ed920a147c47691151aee03c43fb48ed809614544a848e1943e238429488ec943f14ac2988a1e96a30f248a94b41872235da591c46f1b092c768e28ccf066e391a581c9cf08de26b2544d07b12e12976544854d14b90e0654383809513351c5cc476f87a21dba482c7130b322186299814a903b10cc21388868e27147c40e458d8b62233a2bbd05d120a11a4486455380a201540af43c18a2a21820e9d1411b7614a446f415989061f72025cb0303a605642c8804b0b32007c7d285370f1602ec11e80d306a60c141e0828b0aa50f062b9801f021a1d24836840706ad0cd636e8fe083a72c0c0ac85b5009615cc2cc801f03a60f248cb8335061a1c1c74c84dd0e9207ac08683c0866b012c58181d3079205642c885b50ae6166427e84f7036a15ac0f583c1021a0cd21e0c5910b6a15dc860433582b216d4025857303a60f242c884fd232e007c3ce833283a7056400f848f16060cd488a804b0b3246941e08a8903a644bc02b804d08921fdc0788c6703ee355a0e9c1590a6e3e9402c836503a50f0658191a502b20cd417191150a6e3e9400f80bb009616442da85730b320c2c17b8707019e16340e184f50e2615bc82183c107321194742458d89f216342b4844914950cd60ac801f066a123e249848e866b012c58181590a6e15cc2da8fa509fa13dc26d8b1d1d5215a488a85910b32007c8d291cf093621bc22487f714960cd4078879d143a1ba46bd8a3306c628fa58ec365193633e2581c53302b12bfe53d848721212a4e078842b20e929ce21d8356914f0b1c265422b80320c3411588a6943b145450e422ba32e15cc00f84f70ad2158c2ae8b82845315cc114908304723aec78a822b1d2108a611c85731fc2395c29a919f05ee3a4411491dc8f4703dc199458383121292263c74909ed12665498f0f18aa03c48e3881882b3166402584c702b2)) (q (ReplayFast.packedGroup 6 0x10e00980150866120c02187dd1259010e009841f090601d400a84330862010c5de80ef12960b8c7fb893681bb03bc1718ff6808725d44a6852704ee2c348c28976808324fc4a089450ec60e047e8898305c60c047478946802b0054142857d002601d4020859d0dbe198c6518845084e210423f83bb192a0ad2020c83f002b0a1400a8013085610c403a89b708fe15f42ce86d30caa1b547828116802b004c2158285002a15f403a88d90b3a1b5478290f2802b01d4009801504b604bc1ee857d0b3a1b7c33186d30caa1b547828291048642647c987cb04ba01040218573188e2114421885307c614a47c540438b62221c43e83e30a523892020c0410b3a1b5436085b109aa2db474781c50d9e037416981b100850f762be859d0dbe198c36a8f050b6216647c987cb10f614a471283e308de2212097c075090604ba12dc57d00ea00542ce86d30caa1b547828013050a096c23f811684b710c421589b6822f10ac20f8f93022e096c79589c0850b120c0098075025f15f42ce86d51e0a107c8698bbc802b1664142801300ea005409788590e26108c42e8763055632545f88bf30ffd04be2cc82850afa04bc2ba87ad0ffe0aac64a8bf2825f120c42e842d10aa1f747e890d910bd0056009842b130e004c21884330b32120c097801509060a441ee88ec825f004c2198599147604bc1eecc0f0aea1eb43ff8de1055616dc89c800c825f004c218898a802b1f744f84013802624ec009884f002a01d42be859b0daa3c1400990f3119d005603a857d0b361b5478285992132070c00a8289025d005603a857d0b361b54782801520be004c1ee80f515410f7603a857d0b361b5478287ad07ba03d414a8ad6802b01d42be859b0daa3c14009801521e6237a00ac0130f3601d42be859b0daa3c142cc88e9141e005482f8a0288773c1407ac1cb2131004e009882901ea004c49580750b421b7c33186db0c6e22cc15c81c703fa047c81d40f5889e01d414880130b320a2407a9101002a1dbc21d8529095244644ab44a985221214254443b8b32004c2278075051203d41489101002a10ec3b7c29108ca22ec254d06111d9113e03a8013126e135429381cb22d10f762be90c4831f01f48058ff1229503d62b98c0d0ffd004e03a818f002616641448e570ae601d427c8c0d0ad2157407a43c781f203dc3a440f58f8e03d21b5cd3f175e03e407b8c4b0e91063e0e18b4a825f395c07a913703d90056148848311da02643c98301226e074400a40f59ca613f43ba8a9a802703d4009812f00ea15f42cd86df0cc61b4c74586d51e0a42640c783c707ba41641b5844f15490f762be85b1212a26bc5b843c7952a212c56f89b8831f16c43e589af1b0a14a4864905f10f903d61ed8013025e01d42be859b0dbe198c36986550daa3c142d890991f2603bc0208361078e1eb43e580f51b0a14a4538887d14fe0a5477f40f5a1a2096c2548ff501ea063c44c401380ea15f42cd86d50d6639dc60486c10a4e1b4c32a8f050b622dc41ee8012887716c45a9412f80ea1664144812f087627fc4f689f70a521dba4f6c3c910be2b745c789f31d5a01c4669476f8b320a24097857d0b361b543598f0513da0a443b78a0d0b622c8a097c57d09aa149c09749eda17e43cc46e441582c2123410084148edf305421a8c04889f417c45443dd8a4e3a1c36985b10afa090c1ee8b70887701d42be859b0daa3c1482f885e878f01d42be859b0dbe198c36a8f05078e16c42be8f9301de0d84425843b220e232a21dc9cf08763bfc7758ba2878f120c03a876e802701145b684d50b6215f41218f93038a2e4c12e82d301ba004c1e3844f0a41278e05b8a3083ff070c17181fe9293135c8554939a38e233a011c291004501e603c8a4e840f030c10345b98a7616e21dfc1af077d1f4e06487d2800703140014743815e1d0a48ec02f1d9124162df8d4e8b9f136c2e7488f8106344a2e0c3cd198901262e08fdc808f00642e085bf0b6e011c024806890ef11b45c348378a4e247216ec02f05b91f662c487d88d4f119c353480188da2c922dcc5b919a10efe00d83be8fa70e8c557465d88e219723c8cc4b0f211d0e059874283ff1eec0ff8da48edf168436a8f050d6616c426a87d318111c4e389842b084e2152389c859086627b22fdc075163629645a9459f80ae0c5a2abc2e905ce21da2a7c7b316a512ce03a8b8c8933109c219888e87bb135474783dd0a9d11062db8f270edd10ee4e7846713890f065d389b508ce26da1ddc43b1e550e7e89885d486cb10ec776434188823272115c47b04ed04d6056813483a712342ab40cd8932108c218882e80eb1c4c03a822b1001026618084fc80eb033403a871320c20d04066871300ea4184051837d009608e429982ab143a084c1918599050638e469380c3013217ec33483bb074638d2066c07504261c4c191804b0b32007c11c8283096620042b98793226e00bc0f68ec906f20d9405c839f0a6e0abc00687ff019a3e3c0e98e391c6e349c1c180c3188a0eea066c04b01720abc27e80cd0096074c71d8e0f1bee0d340f88cc886cb1c4c03a801f10021e4c0178ec90ae612cc0258239106e16d43ff8365019a485c1498515078215f449c43c18b3e1b7c33182b50782281c5a18a00906f12cc29c4801868212ce025807509661e8e89b85e583d2) (ReplayFast.packedGroup 6 0x3e2a2fdd0f312b5153e08088fc8a0f03d44a344fba4524042239c28f1bdd0f8e2398e5e87bb0a4422641019cae005e08080170ebe1e4c27c87050c0e15cc2cc855d1315005e080815909fa181c00b81010e0a166427c83051f3216442b9898b0e91005e00b8101060a0b8c03a84f9236a15ac2ae83e314b20f742fd43e38ae6247423c845f07ad040628381010b6a3bdc04fd1b505223f7404f912e8203181c2838591002e01d42cc88f512d20f8c58d854f09f604041e380ef01ba1f246ec454f8c0e141c47a80170b6a153c20f871f1301153e2cc870505160c3417c8507002e181c03a854f0e0e16442da85730792254c44ec10d1c55153e3e4854e87c724747ac83e30e9222740c882f90e0d23d600b807511ea13f42cc8ab505c617ea47ac599002e112470085068bf7168447a85fa802f005c23f8db513d9005e4f6900313da123c00b912e93db11fc2cc814b0a720ec4804498b821a0a2c4f649798b6226f2376c9bd0a52269a1eec3dd14ea1bb45c647059cae1c120f3c1e704f91c164bc81590e090f1e2b483c706651c1611c828f12f2181c4c582bf05862c44147823d09fa46d438281bf0dba038480f498b8c0e165c14784f9047a13f48da898b03d615ac0df82c904fa407c08691a093db15a42b190fe931713e48da81eb197126061e48a4b12fb0c3417c841492f3166414789690472181c283859105460a3c72b91b5047a07ac4bc84fd09f20b240df91e90ad6407c13e4979854607ac65c84f88a9f3d647e9854e8383091c0e047058e0a13e24bbc287014d181e00982390026181c147859912d1181e72b89770c0e296458d8075022e12f24bbc479002625c62db81a092db26d407888468c0f181c147801292d7120c27d83c723e925a6241809911d9181e2b98f910c0d257e2be8f0721e521d671a8e390662332238bc1c716951266211871688571264518842b10e9254e18682f91f3210524a3c52d0a5e22d249cc9ad0a62232a08bc939238e045a4a2ccbb03ee07cc65f49198a6e1a52084c10916a5222648c8527122906ee0dd81ea87af1d241eb410982122222442c591234e221413e49418d7e0d5a49fc0290056138a49dc2a7017524ae03a85a09203164413e840b0ba9085e8b2821691d306d459848df886231fa25ecb53097a2e3246cc42b109122ee0e4907c916f45e40f648b196b23822457cdd51b2a046465a48a38d7e133a450c3d120d922766b984fb01161d2244cc5b113c9222e37886c509c5221e0bd85d4910b0f542078f7d0ba921ee648921690db046469c48678af6228a3d9cbf50f65218e866846908e229a225ec57b0afa12f242fc96908e2256a42ec46d139d21664c5846d130d215623889b6907f14b42de47b394fe14c4490476f8ede008408a8d088d9f1ecc3678c6a827f219c09f886c907b2da420587b6850b3894142463b8c762f8476b866d1fc520e600e8031011e0f5c58f48338b5e4482417c8330a5a14bc479482d905a20bc5514833920e14c452d47c98f9239cc39a482f85ca0ba453e482d85ce0ba4530436d8b6e0db2376c5af0dd91c5e21588a08b071b847ba858308390dc655688b082c305841b887169057260c2ce48178912285a190c3211b35203e8b08a268a9316fc2db800d241615223eec489101d1f56834802f06f11f2e2288cfa8f67363c08f81191a851e6e81a8a4900651dbe3ea8afb1ad91c4e2418485061d1b3e8fd8c828d5b137427d437186e202ea31ac635196d1206240839a8cab3944722838b1a5d18d670983311c2d17a602b8314842b37c469182151c1915261ce8b1e8a0736bc73b44eb8c1a18041928602899b2c7427542c5858a13346ac8cce89d7334c72883311c9513366f98325199512360f58278889f18d40fe444d8b6e11e46a644158e92286a1f1c30d01f211d21f0c6b30d82302489a852087bb15ec2bc85e8877716ec53d90bb06b629021c0c5910ba90b4e24683d120a50a1685b896884ef167436a86d70d6613aa12ec54907d907fe26a8e8f03fe39da12dc58f120108ae26b850283a7078c55b41c588de2e320d8c79311d904be29489ac822f14a446141018b8e47d206ecf590f65010e0638072808311bc4d34015814621da009c013002a010441c8433085610c44a9896d12f22b7423d894b0456257c3ee82e31302421c4be4041802a004c20f80750afa0104431859d0da61b7c7458663050a222c211889d008622bc7ec8b89031a121c266404380ea124c5808293145206342664041802610c42158433002a107c03a8285140628b454c876308fe2aac14a8a29031a133a00ac01300ea0054020804301ba20d441784271056033420f8763107a04047c585990a5614a440b84a9105904062348471106220b45c2848d172e04f426640dd808200540098043105e109c41580cd00ea1d8c1f0883c8087005402085b10026107c03a804319da20b4294841f19da20b41e48483177a1f74077882b1bb210b42358833082a20c2021c0150082004c20f8075106a0f242418bbd01ba0fea020c013086210ac219801500ea16640208043019a040408b812f0a5614a445b84a912ad04be03a876312e23e7436b8f8b025e25ac2c9904903a6255c2738964825f3e743698e8b0daa1b0453d90bb0d5a0d6c2268b392101045e03a8015002603343b1897112d2149c7c5922112d1))) (q (q (ReplayFast.packedGroup 6 0x154c22b830b03ad148607891b317f1115e37a81d4870b115c66342d185a20e1462085f5012903fe07f8eb48a1311dc65045058396071c48f41dd97962482017c01d006213cc0ee81e900ee007401780310e2a13aa0eec01d09e600c40f485fd0a0a077426f4505925a078c4cf44f38b6a402c03d80af1e5e15220c0c28f0ae60602268c4830fb109662c082590cae1742266c46d01e210943aa824f9e0a1a2c12743f988fe0fe222cc5270e09093e127854d07d11046025852287d701d45a541e78ada157c0f343998b3a3e742bd8a5086e307440e7803285f70a042c5828a819b1044066896f084a25ea158c23706e109d680283af21fa13da137cb7b093644e212fc1cb038e2372050c01d090a02841cc8be31ffa0ac486e839d05f63fec02684e50bd20d6c00d8ef122ba33c428284591fd60fac2e2804d09ca00742f482e3003609bc29983810b2202dc271825f099909be29c85950a42072c13a850904c209bc2d38c8b03ca01d445642758c2e134413a854b049a193c336851d09e5185e272852f1026222213ac9e70d9a09d44e945218a421b0c34481cb1b450fae7a38be303d20aa41f58f250a7218562c3918289a3204c51f43eb85062a6a1cac07506eb0bfc13bc59500c9070602c80531fb904de13b837516a501962cc8065051e0a2c272829103aa04da032c59909ca01943b4828b0aea120c60685c8826f072c6ff40ed84720752032c57500ca16dc1e58fc71eb22e3c00980ed0e960dbc8b940ed80ca3d647e3801307962e3c3bb8395026e03b2032c0650ad2134474d81c1168a0e541f582e3083e185c0e584ee83833efc88082910e8e4862032c3c9171e219c2418f8707922e3c27282ff0382019420f85750ade1d2c12085c101de18542d048679db20bba0e0c031038214d47fd41c1a3523cec0ea81c090bf0f2476282e319da2b0c6c580ef039642a4565483b8b263a7a419c0750b391046066883a881f103c20881b48f4b02b415443ab8c1e3d2c1d58c13068905ee0bd817d1e4905760af87a502b90dce80883728fe701740318ccc8c5f02fc61c862e802f0dac00b47a99ee6094a2e3ce130756386a1e3c7a90db90e6e18083c709ed08b62e3822d07351fb62b985690ac6136c2cb8707113a00ca3d4c1eb0d5d1dfe3bf8bd88f4b05dc7c0477f9df61fe2357c5970d5d1cde2b885b51d4103b612480ec8e4f0c0473c41d98ae602641e48bc7086e3c7444681b503b11c3e295883280cf0f0c85c806705c62c5a1ecc4f709f201641ec430b9e7e451a17bc2f706161c1a37ec07b15351ae637f91a905c60d6c3cb44b7839a2c22256c2911aa112ae0e5907e84eb09d425684ab1b9d09d66e984b71c0909ce2c5857104ea09ca357c2492385199e80883788c7710dc18183f08a87120c07c8ad106650c0e07c8303066512862d8884e893318ec2a185450d7213c222ec66700dd08967698fad04490fc61f8873685ff001c00942fb890a02847fc42cb81460a442428c270d5e056a158c48501420bfa14ec0c10fe508de24c910e800f01d4003406580ca1c3a003c0070f4a0a3c11b819f15ce3a745c782b105f601ec14e42b1890a0fac0a3839c846f001c3d2859915ba0a3c11b877f0dfa2b9c03d8976846f03e48ae4181890a4442003c7a5000e0b2c147848503023d0c76a80a3046e1fb4613912b01c6117439382b08597001c3d28485051e0b2c7dd81810fd91176250900d1e6e36b2165c007059608f422e46af81c6468222ec5370d5d0b2e147859921c50ac60c085d503063c6422b839883371fd43ce40078472001c42f87db0336176c2d285350f4a0ac424289830b360f8436a42b1a43a233a003c7a5090a16641be8e9d000d06062ad9012800f0a3c14382cb1e763dd415887a9031206040c29065167a11748a380a7005a17240f48b9d17ba301c5bf8b6515ea2fec5e68231018a001a42fc1a30f4a23bc20f82390b421b543598df5039639dc46747f58062408a3edc8df11b226da3d9c6f1205e1d8237ac6f523bd1e96272876984721d7e0ea81348e3f14bc45d470598323acc358455786b614821f6c2eb07d909de13b853d0a763ce209fc557027d181e6ec853b0a8e1fd22fdc4e50e3d05860158160879b3efc5bc40259e9200920e0c4e1038101961e680648b733374222454f81923202283c58f23f907165179024826b08e408081c500ea153c5a685330a0e04d42dc88fd243116e658d810111fa273c8738b53171a10c44334135851e04d423c85a51eb23eea2a7c239038a176c3ab4285850a2d4a283c1c51ee21da4730439183962d2a1bac41f0fb50aee23882ba838b08e40e242bb8a5a18f20e2c1c50a9e48620e2c10113be071402581010b5e15e446588fd171a2c0c08082bb00963e7436a8f0506e90aee02582ba86eb071c1c88252857724e44d78f8a838b01d408082bb038a141c3d981cb243a16e41ba84ec8a0f040415d81c51f3a1b5478285070b5e1e920e2c7051f3a1b5478281c50bf623e20e2cf9d0daa3c142bc85af0c0e14c40e28a95213225d2303c91508de181a382c97f0e2e248215dc47f02021c142cc875f03960a1c5d58bb3176a0aea3afc97f1242239c4af471f85d60b9c4f1470590ca040438285231f3a1b5478285fb0a623e2c879885e8e0b3e7436a8f050e0a141c90c4705920e23e4238860791fa) (ReplayFast.packedGroup 6 0x386400485ab156900fe09d85eb0e5636da01cc7011c2d002670980c50072386470b83db009a2f341968009029a12e46eb8f6f028e081465b8d230e2200fc01a8e1103360692004c3c90072386470b832d018a365c20d8419090e165c2c78179196e3dbc6eb84b90012290c4a6829b048609620bcc04d000a000c7658dd70db2053e09d8db6829b00e470c8e17065a0314026886a807f31ec01f838b08b9031601c8357018a3f4201cc437007101be3198cb68073385c01c8439029900e670b83f71c22053c1ed804d017a479c65b80390d4a17b4322806f1c25053e1928e12829b0fdc708841f01de01341c3838b0712348c8058cb7067a3f24439404d809a385a035c6bf1bad0136026806b1bae05340a78bcd179e172203ece130f8a325c70a404d80d6375c03e804d1b2e32dc08a8d5b179a2f3c59a407d80fa3844062c0bd02350136691806b1bae05e402682011ab600ec0888027018a006406180bd1c26018c0e88e15169e0c8c03d863483a301ac6eb817916d236dc08880d7005a074470785e10bd107460bc8111004e0ebc34b404d80d6375c5e680251a4601f470881d11ab600ec357806b1bae05e478982471c3a384c1978b4f1c2a1c543ad804d153507e665b803505ae38547098635169d074603e8e1100ae1abc691806b1bae2f3470e801f0096069401882d71c2a384c0b091a107060cbc2d583f105ea28820d2c057004a09ea0cdc2dd1c2a2d3c70941859e62066a0b0c0e10f3104ae0618b05012901f605e812b06460cf403e8cb68257348c1c582e3025601ac6eb80c50716030c58283c48257023c1cb87668253186409440c5874a1c8470d406b817a01ac65b80c51b2e044c3198d5a82430e2c32c40c59c3a01ac65b8121018a385a090c06b196e02f470c81210d22356a062c7750816384c7088e1b06521adc63d40978262348a035c06b031a049470c81d11c4e058404b81851c3605a4062806b1c1e36dc2e3805d179a2f3c203840d22d617d204bc06b031a049470c81d1012e047c6ad8e2701c202f45e68bcf034a165c20391bd0256348c044804f0e92451421b819b0df904ae2e3812a82c301ac0c681251c3207442e3811f1ab6389c0a08d230257384c070879905a2384449985d10cdd025e035818d024a38640e8811f1ab6389c07080bd179a2f3c2b685610c2e348c0fc826d048e1e6470882d11c26171c0958db701163cdc0b082110f3a385c10a80968257386c0b480c502560882168c0e10f323f520fcc6171a4601ac0c681251c32074470d8169023e356c71380e1018a1b845b48e130b8e07e4110c3151b6e383c01a8e1b00ba0b444998e151ec230b41108e0c8c2f047c6ad8bcd179e054c0a885c88beb384c70685e1185a003c7b08635063517a61088e0c8aef0e2c33283c48abf0d347f845239e9631ec70943c18746384a1b7c7751c310d2e1b78e12817b02f40678d22817b02a4057834b0abe15dc65b80350a4638641a582191c2e12e463e81250bda17c42fb862d207236dc2f48e11017a0df41c183c08bd315dc65b85231c3200d410c8c7d0bda17462fb83c51c2d15de70980cb1a46148c70c834b1c2e15dc70885d106fa0e0c7798e148ba3385c1d180d11bae148c70c82190fa61a143418f610bee1bbc0658d23017b02f404a457781a2375c0658d231c2e0e2c61d87d28a47034c709834b015e02a4291855f8d56375a291ccb706de385a245cdb7078343e470a436f8816000c6cb434b9c2e386c1a584b106dd0d2e70d8e13019e348c1a5836f81aa375a1a5c34b01a632da1a5c1691c2e0e9410c80bd015e0d2c342869f07720df41c1838b1c2a38442459018869700d4035818d0432385c7b085ef214e31f4713811f1c32356c0708c7b062b1e6470842199c2e384c1978e1c841b0d2c70e41f98f323f5a0e8c40b1c4d06966eb8cb71c4e047c1008d5a834345e40f440a196ae2d542e44041808209540d083c104b601040d081d10486216405081a5184501062bb81f900820f02050c9d708da2702020c46508be086402081d10426068405082f70419028629181a1043207441098041047e02740508f0d19860dbc09c831484330864025855e843301040e88213043222e40a542198a46157c90e81d083f307e41e0804b0432157a0fcc1f90abe0f0410ccc1108ca32820fcc04106fa06840e88859038e16ec122859d22a2150487b864f0c6e055c0fc81fd0432087470f80350c5d09160e385bb0daa1b7c3208f05048a08722c0c553000d06860d085810b76486429141a1878216dc23281a08b03119414783c10b6e30042af4577926211b449a455380964872291c85d13710fae08081c307d5074602085530abe148c9108229139e11b40e8455f937e11b44ea43d7a092052a0e8c2291371073e0e781d107ad01060208855135501062368040834b0a5442c417b82f606922a9c57108ca154c2af8fc50b6e0f022afcdef0aed154e1488523918a11b446443b388ca16ec57f8d9c85ef162c2b885b71fc2136417b911e848b43dc12982450cc618e415a82b903fa047c0b3878508da0eca152c2a5242d09ee383827a845315cc05182291d42158c48284f6895312141488c01095108a611c8485052215cc2548c01222235447a485cf001a3fec114919c84a30944849865109e2097633e825c88af08e479d430b9c7e)) (q (ReplayFast.packedGroup 6 0x7ac54d803d1f4a1e3c01fc5a5051500f60028e5709f213740f58a9b050200ee11e8741079d00e624990bc800b088c27e84f9060a0d346e08eb9000a1d2407080e7163100161118027000900de141800f93c22ccc0074035804e00b459b400fa41238f2002c4fd09f20c1408d80a90e91000610c80351bae00146918e17006e000406380388003003c70a8e130f8a1a8c2f980351bae001469180370002356c02691c90073082465b4037806e00046ad8d9701b2003c70a8e1305aa0e9c03180351bae021c01c8611184217dc1b38369007a386c2288db7027a348c01d809b0bb2084c0d38203041e383201ece13001e38546cb803700721844610836708963d3c01a8dd70002356c06c803f1b6e2b9401e8e0f0346388201fc0351bae022c390403d806a375c0be80011ab6036457286e31c1d00e66cb80011ab600d46eb804d020e1b647b382551b6e383c1618c2e806f365c70b800f1c2a00d46eb83831a4604f46db816b0002356c06c80351bae003c70a80370c223d3c09984511c3605f41d88604806f05ac0008d5b009a202a01ac04d006a05a470b80c9096206643158037000a348c7098039201618d201cc00f1c2a0b547b087231c2d00de7098323006a385c0b4800f1c2a013416a80391c2200dc70c87230ce618b43804039801e385416a80351c2e12c406483a906fe0ee43428f610e4500de19180351c2e12c40648169009a0d340378d6a806b003c70a80350742385a01ac0351c3200e41068cb7000a00dc69140399c3602f401e8e0f007e013c01c90db0f42061c6cb80351c32013470b84b90086384a027c0631c2500e601e8e0f006a38640b3800f1c2a021c33b8627009a00e201fc0c91c2d00f605e8e1b000a348c04485e6806f0c8c80540359c3600dc01a80050c6a402c69140359c36384c0078e15000200d46ad40379c26003c70a80011ab60c8c01ac40b0f8a365c7668c9e801f385c0078e11009a00dc2f586a5006a32da01bc00f0a46384201ac005012d003e00280351a45001670b80c30002356c01d804d000a386401b8e1106720f941e281210bf2003c61b4037800a386470b80011ab600ec709832d074604ac1be83831c2a0b5c88e8e171c260e8c70c804d017a386c2578af7023632da002ce170002356c01d80051c2600dc3ba8e10806f0e8c1c583250255001670b80011ab600ec0268cb715fa384431a80090706001470a4035806a000462780bd00a60e4c16b8317011e06fc01b8c9714de0dc43a484f8806f0e4c7794035817a0e4c0df8291006a2fbc3d9843907e623b201ace1300a60e4c05e81bf05ae00046ad804d06460d3421b8cb71c2e0c5c01b80c7226e01cc03787610bd61a1406b8f4b007e01f46cb840b14dd001616b808f009a02f40028323069a384c65b8e17018e429c1d1806f0bd61a147a5831b001e00fc1d78d970816386c035820b1bad001670b8005007a32da002c0c3006a384c1d180011ab600ec16b804d000a01cc31185eb0bda17cc7a585f70cd20c6c007803f1b2e102c70d804f1b6e05bc80b809508960df4877406b89620302027c2d71c2600d4061804d0002356c01d80730be619a41d185eb1e960c6c007803f1b2e05fc04780bd075e02ea01fc04d000a3b2c1d186d9068a36dc70d8ea5070900f605e87ae806b384c196836f0c6900065e78bcd000200d469180bd009e00f401a8d23000205445e68bcf1d2100f63ff80a4806b0004253803d1c2200fc65b80351bae01ac6db80e31c2e03041a387991c31030605f804d214e058c2f8860b1c3501ae01a8dd7007e32dc00084a7009a40e431585ef0c6a429a01ac03f196e00d401e8e110002013409d8b851c2e07e431a800906fa0e0c1bc8e14807f01ac70b8001007a384401f80bd0abe3864253804d1c260cb41d180430d22365a021c1651af20534313403f8186385a01ec03d017e03040358cb6807b000425380bd007a479c70b8e1306460e8c2bb403d809a32dc57e8e168013429c05f8af8800300f470c80c51c2e000425c89411bad000601f8e111c2e00240218d9707820002021c05701c203ea000c1471c2600040b5814e800300f470c8e17018a0c8c0268001029a17ac0bc8043196d05e635f8147807a386470b80c50646013405e8dd7028e1a447098d97074605940a68681043d05367a5860f0636003c7bb4147996e385c6eb81471c3600fc70880c50646058c0a68d2282c703240268035214e17b42f885f70c5a02546c1903906fa122a0a6ccb7007a386470b804d028236dc0b187010c5a001470941478012051c6cb80e1007e46847084147807a03f4243841a807f051c6eb86bf017a031401e82e3028e375c0a68d971c2e013465b803f0d49051e171803d018a02f40a38d97029b1a441a8414782ca385c01e8e19009a1c0431485f7078a348c0a08f571b6d01be65b804d179e17bc8538d23038a2a6a01ece17017a00f4037804d028e384435285f10c5a375c0648afd1a4605046db8163033212c41a58e1a828f375c0a381611b2d051e0628e13069a000c65b403d9c2e0314191814d1c220d3470b8cb7018e384c02681470276348c6db8035214e17ac2f6803d0bee02546c1837d1c2a1e640b080d71b2e05ac1d5813321d6386a0a6c14d0d7e32da0a6c04d028e0532062cfcb0189053657e8d22818b03140048448818b) (ReplayFast.packedGroup 6 0x404293884e82034864428407390a201cc42581cb020102ee29b8fa50175040603a921d1b322064146884280e7214403981690202070c36b8ee902560934414854102df012c2ce41698dae04ac414804b0b3a16842bd841f109a33b48248845084e2102095c57d02d101ce428807302560604009412b80e620a41f5885080e721440258073108e102400b812b1086040423781c307ba206429886070c1203bc20f8bd70fb504ae095816f103104ae0398847109e128424d8eb508ee102429585df00820c1c0958141073901ce2d98025002e119c039816f1032177c295884e82df16d42544073804a005c2338fa50a6e16cc421807310321c2c34a41698dae20ca0b2c4d301ea072c2888f9682c7058c0b2884682c7026c428852909120d8c79a884d0c623f8420f82e30f2e058a0b2c3dd103211bc29485af0bbe3ba404d88511b0e377c8ac841f108a44b47d34163a2b2211204dc09b0a4e05940b1816f02d220620b7c5291085026e0b286c102de1acc2bc807502f207fc04d417982ca058c40c416f82ca058c2cc84a70b9616c40b7870310460304020863c82df05a40b781650b620f745bb863c82df05a40b285b10ea221f20b4c229109505962bc80752089058e360852b0af201d42cc85cb0b62059406186d31d161c2c0b188010c7a21141e583bb0182213413b884a82cb20a42958075094e16c471280410aea004c23981638a5612848a78846829f072c1298b7504ba19420a6c28f1801051e296846f1c0d04de2178429136d04ce09c84d082570c1c20184371a0500d600c8034824311c41f640e788d6039a08dc4e11629037606e8040820f15b444240e78a520e32071c35521e10326012899c818b149c0ff40c380963e7202dc4d700b503061cd814a816b1424814409f879218ea00bc017016a03044ea80c3139e027c8f989b6813f02d406089d50186273c7f084d9002e412404f83db0bca0efc35a40c3813e24d428d8390818304e400b40b5813e005c4e881390189027e00b809f0272275204fc04b016a03044e7921d020e232436a85330d663c144eb85790192070c126854b013d030605a804b0186010400b90490a6626ac4eb80e31f1502d602580c3008227442bd80c1119202d45c685b113a5030602589d10af6167436a86b3018626dc00b811b01ce070c0608d150396273a060c9ab02020302073c04b0b3a1b5478280c3008209342a38b8d051a039a08dc04b13a215ec2ce86d51e0a1acc061804113ae3e2c06481c3049a152c04f89cf0452039e4d580e38a52274a064c0c30082012c7c589b701921a2c78280230dfe03bc171874e819326ac0808ae08187005c06189d50192039c4e780e3020f012c8458f9d13a214cc4eb40e7802e030c4ea804b23e602644e881c30af61ea2064c0170ef203241cd89ce8193005c06189d52442005c06189d5009603bc21b801719ce2f5c4d589c30a5a16cc09b40c38b16111205ac52b13a5027e27785d705c61bfc4d54017816a275400b80c313a215ec04f89b715262122061c0e7016b005c06c80b513a2030c72b40b59336145c04f884901b2005c4cd807110de030c65a409f838602d406c80170452027a05ac1c71191005e06c915913aa041c05a81c3002d02d68ac89d5133602d408389d10a3e15ec2cd86db0c6e0322083d15901cf218406c40b581ce02d44ea40e7933610cc42440e38daa03860e58dea81b3273c4cd88490a3a072c038844f139e266c28e81cb0d6639dc4e940d7839637d422740c9909201c40fe40c785ce14b428e81cb18a603d2062c0c513aa145449a81e309fe0a0c5a58001039622dc4e740c593aa145449a82390e2e2322061c041136e070c09c8d871336107c424861f01e23d8c17182e51fc226ac424807113a2145c42489b701e231ac02a8c3d04521b9a060c71b139d02f6145848c813712841de8842812f21344a4882880fb0f2c16c4025804a01f47f54095903e13e203ecfcd0926052c0028a72804b00942b9807d098a025404d8ef1044e1724888919b012d026e04a807d098a130c2b982c3114e025e13a800c812b08a40d18ef080fb00942b990bd09821c8404790b1058e17241138f98804b00945f280d5098615cc27c8563098a229c7e2823e804b3ebc2b9802509f2068c72b855d0ac615cc7f78c69197205f41cf8a1480e714c42ef406f8b2e3fca035c57320f1018e0e581c7124101862828bb28087072c02140538a0a37fa027c195057101360f180008087071c41140098012010c000813917a2012c4f08501000a07d46664009807a3ea4027810f0086001466980a717a200f4026800100c21abc2cb8573064638bc04282310f161e4c78981d9004a30f40e28de31ace39446978e93023e153c0048e550caa103c1e3404f808601342cb878b04f10136047801f1c9e022469787b91ca20e0c3b34043807a001419181af008613fc2f282550fe60134045808d0112023c00f8d2f19a638bc7278e4b1b7a02fc18e83a70ce63d8476586bd1b4209c471e816d185901362b9804309b200f40d785e5000a029c8d6833480873b0c01ec00509f2395c01e81bb153500f601e8e57063e13e427e83050e9204e472b84f90ad2158c2b9826b0ad6010c2ae810d04fa0afc145404389f2137472b8005027207b41438a9a807b13e426e8e571a2a040400281390a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4202bc045079215d4828809f034e1cca022c04507920ccc2418291034e15d402b900b1c461724053807704ca003202bc057044a24ba02fca450665015e02281a702f6165c1e4857500be170402b8e99035e138a02bc045034e068c02b405f808a0f241998045034e068c0bd805f00af01e402b405f8b2e15d44458e9880af0f242df82ef1b1a1002022c0f900ae165c0228291079215d420c83f50b91011602b82911d5a02d44a582550bc618042d6804500be06ec01882cd1fba05045be837b0d7a037c30885d9035206ac2fe8fad0bfd06ee1e48597083a16dc7608e21001902d62cb83c907ee106202bc2911eaa069c0bd8597079215d408680b507ee015c75681910d8a0c4c01981af837a1eea0c8c5b7035a0b5c40a40b5821a0f245d080f908163ab40c880b51dee06b60538f7d001902d6756894b034e05ec2cb8575035a028c33384eb0bc6180405a82ee835b120c087859705220f242ba892f1e6e45ac0ad80a705923e020c8c0f9090604340d3817b0b2e0f242ba85b70322110422d87b7211e05040de892e834f0564241829111da068e21c8f0282f7159c77b41098326193205eca23102e286205ac4e9133900fe0868249005a165c05e403d816a14dc01f90fd100e022c05d80cf0a6e16440998fa50b4a00f405a803f021214cc27c84dd05b605ec8ac830d034505ee76d8311233104267d285370b6a15cc02c84f5235a1a544be8f20807f164401f91fd0a6e02d404584fd163e06b405d8fa5007a16d42b98919111a06bc09980cf23320b643ce403f8a6605ec01f8c111b0e099c1318900807f022c27e810d0a6e02d40d3803d0c3e3e9401f8108834f16442b9826f1b562c7c13681ce8213022c01e82c5016a14cc2da8807034e2c6c02581ad06e223840d78041021106be1e4833301f210520d6c4db05c1069e16289a282f707ac76186ac816b022c05d8537007a173c0678cf9060e02d47fd8fb8816b0f4424d80b5239d022e2da817b09523e6411c85331bba0a8c0bd8c4b003e00a401e81eb1ea613e42b58901156a022a0bdc533034e02a46ee817b0f9a3e6201ec03d0a661ee401e8139034f118c3e180dd003e1e0c3c787890ece15ec2e941a58b7a194c12981c711a100f609c803d05460a2c004403d807a15ac26e84d90272164450f81eb047a3fca0d1c28b0fd900f601e84f6820f012c2d0403d807a04e408384f8807b13d401e4107860a0bcc38385b50b2e15cc27a83d90ade06bc004828b0546041a071c57301c62f4426c80350236002436e826104d202c46fd841b0a663e120cdcc5d03e6316a0ccc46d1ac1065621485208303072c0e388f882f311c40e5852d05d609420b6c137147a1094515416b96d20804088830902a9011e2fe804709e505a623283fb0081058e0788f4481a33dbc0688cf300f504ce34b8794825b2ccc43a4123805e4772080c497110e479206dc2e90a4102fe2de86cd011f194c3eb408d81e24102045ce5304aa022c0468dc91c66023c6d9826904ce38a472d816d017e35fc06d812d053e18842e58f79063e13fc70f40bf9ca6023c6d9826304d2009c0148c43116230f424183c91d320fec27a8b5c811f022c6e48e5304aa1af406f86111e9e04046bf808f04ca2b9472d408f8116372435e86110bee3db40b580df011e39fc0448d35011a38cc054807f005238a411888b10d3a18cc1098d05035a02fc350835f0bb9040612a808b1b921af430885f7011e39fc0448d35040e3a0204bc84f024604cc4258097002e040404d84ab08ce12b44234123903204cc425852f0246025c03388530b5e040404d81691c0d04ce0998843012e005c0338162826704cc26c8123083e025c03388530b5e3c7c27b88450082395c17181c304522064427852b0b7a3b5c329905a82672134099884300ce214c2bf8097002e04042428181108e12242e686f702f2212c1f0884e82f3025c00b806710a606044238489109a04cc42181790246107c2bf85cd0df61a1c25d86f70d16026c08081392326210442287ab064e0b8c3f441818266210c242884d02f2019c429857f013616dc7e2881907a2213c295870f1cde121c33c845b06b629ea0bfc4d30e3d05e60918097013605a621c80408267025c00b809b02660ed46ef4133812e005c0338853109a15fc091841f013610fc4208133090e173460b8da68267048c04d8097002e10fc420846f06fa2134099835b0cf609d442541338246026c21c8845012e005c0338853087e210483991b9108d048e6c3809a812f3f3404d406780ce005c04b90031089025e03380170136161484e8841004a212c2048847020211a46b0884e80cf213c299884d02f2211c23384ff0b62026c3858123027221046c39159083e21141e183e710861cdc7cd88190a561b9485c8067012e0b8c2439033098d048e04d884b02d2210c0918133108905e604d8479194240a20b4c09b0e6e206485a8101813605a4080884b0b7221040bc8517109905e6080884b02d2026c2c38f1f240e210c00b853302c7214c0b1884e82d305a4414809b1f9a005c080884b109e21143858d871bbe107c28b884d0a663f8442982e302c6210c11482f7103244244234169813604044258ddf04aa145c796884c8203026c28e8dde81370404425807310a62144427809b004a005a095c74f01de008c0e188708203) (ReplayFast.packedGroup 6 0x30c0838065085505e63598e771341048617581cb0a5a05e42a5854d09e2413c090406b87a201aa0afc8db10422432033c15f131216148ac8fcd00cd057e1ae815f0b9605f20afcfcd0b9613941488fa30f5a14dc0c880ad1f4a0f3c0af419189ca3e8c34a417d827a45640be82e9039613940ea8323061e061628e8e0282fb361c4e6813d0b6a220c038817d04fe3fa41518533081609ca0bec9cd027a259404385331519057e4e685851b0e010420f815f136e220c4b289fd08761d520afc13d02be361c20f80da82bf27342c2889102be273409e81990a1e14cc44a417b885242b206dc1cb01b5055621480da8293073424c413d939a04f40a480b70272272a0a4c5b5004a05240aa80ab147227bc5198537146e41340bd8869032605f4401846f0f22285a0bec5290a56285c4728ae706d60c1c116417b9466161451284cd108105562c781550272282c04b8025156613341cd8a9082bf2ac45048a8f099a225a0aac0250f721fbc3f587e70f82161422285b10a521c646e587d0829308e4045c0250eae022c2ed41418bb60f3a09ec13d028227144d480250a6647544e3857b00ea2c6c2e989c8828329ac90c413d827a01d44e2921d051a231a09ec48513321b4417e853720a9019e00b8067099a26d2043c1e30a2e10ec0e581fa810b03c4127408380ea141203fc6ff185646a201cc5112119000e3c3813d000601d45b686c30dae1a242d08c09083e0b8c01c8ba5010900e60018075027a2db4361868918120b8c03f82b300261b5c2d0841f01861b1c33f8083010e00e44a58b2902bd0216043808500822efa09ec787027a000c03f82b3002601d40a086c30dae030c0b785a1101215ec3c08155083e000c8248ced0f7a109c3f0414182821e040a4877d02ab395c0018075010e02147d482751c61052609e81410f021df4001859907ad050604380850a4904f63be800300fe0acc0098081804a00f201cc00300ea168420f803880ff000c040807f00ea04f40a090570ea504f6001807502aa02043ae8007027a030c0a4881082ab01fc001875d02aa001c3a9857d010220ca0aac1cb0281052629981488283000c04080c3009601fc404853302a901fe0bd80250102000c2cc807f22a21e048f98141056224aa03fc75d047a01fc1e7417b8102000c2cc915110c21e020afc7f108aa1f820aac59d0af61e020a4d08b0f010506001808100ea3e72040c75d0daa08e43208081010a1cb40e3821b0a561e1a09ece7717fa2db2001c0030f1903ae48e81b08007050409e875d0006005c3968081010a025c0c981c7042e0ae2001c4ad029203ac4478f370006021c0408d330b1210741ea91e11a4234c4258801681d705540408149010a000c68c8b21095a0a4489180ea82ab12b48254003895a052404180810b12057c05680b9030605f40c3888f101a055468b8d0f1a36449421f91e71892000c68f415f895a05240bd9139010e02040428d2502be223a0bdc737094a0eb47dc415d852208bc61e815c829305245be817b08f23f120bdc14916fa028c0bd8ef700821dac3b88083010e16cc22a867f0c7e1d920bdc77d0292028c89b8083010e021486382111b7103ae79b85710b122bcc20e8373017203aa0a4c145029104f623f813d029305247e2415fa0ce3c620a4cb7d1e7e08445be81db010e02145b18be71d562b545f5413d810e0204042814916fa3e345908be7027a2b547f54149887a45fc38481490e5a00940af41498ed611fc8ad8149099d057e040808501e2190c3be414182823f343c641418282057c3c6877102f6361c21c876a82f7021c04184550d321a3488d870882bf05043fe87e51b0e107c21c89b7173e1c720a0c78d051e3542096c28f0899032e0c98bd8816b0304020407b872a245a03cc5810aa6004a02fd15900520a1c24180790792011402f829122ea150c199807b014e3bda03ccef70f5a00a41e48079086a0fdc2db855b0b06003437f87d480f3156c74f405f80be050407b84830f5a01140148291079215d411c823b036e479c14085a911da004c14080a7153606142c9807905562ccc71e407b8c3a01ec065815e80ef006c0e0405f847200a43d68045052201dc2418361052202d402f80a302b902d6241915b008a0a44476405f89060f241b080450522017c0ae40778906456c0098adb05120d841e4833305c62da400e85c105f21f8c03b815f02ee3b44157812d147501de048813d201607944208881113e11bc1c74059907a141a022c0451ded015e026875880930a0c4f087df009a2582022c437005216d456e85b70b7e2c34877800d1eea156c1e485670ac60ff441d853880530f240148045086e3f440248597083201642cb810d1db20642024c0290aea069c0228fd10b2e0f243d840458aea0f242cb817b034e00a402281a3009201e430f82ee80931fd44744045890601142ba859700520f240da81a7219e075a022c53500520f242df81a70c3e029c7e7921304ca482c2004029834e05ec2cb83c90aea015c01487ad008900a60148089127e01242b7404580ae01147e882f107920c0c03b80f70472068c2cb8575006602d476781b905162d9c05340b58472068c0bd8597231e08e40d1817b021e027e2cb82ad1fe501de21b8c4e80af011421b8add02f6165c1e48bd50aca043402b85630b6e0ff489c81ad01a6)) (q (ReplayFast.packedGroup 6 0x268c4ce80b380a6052a058c9a301560bfc01586d70166033c2ef81e10a4e28fc17f802b0daa1a2c78286b300ea028c05c8a2d0dd202c443b40cf93460bfc27281790082268c05cc02905fd02ce4d182ff00561b5427280ab097e201431e40b187be04aa032c065133902b68018056815302040a5409f85fe0104142405780ae014a00ac04b0029027652a863c812b163403c8a5480af00ac36a8057012a02043458041013e1f6c04e409f808218f45e99119013e01e42938826813f208c29588a4813b15144bc83e90941025602b80270522440411d80ba80af014c01586d500ae01f62da806b81261ffa02bc409091e3efc3df87c30f9218f202ac47d081247b43028b611d75014e0138012806707540294027847201441528033004e1d7a01ec4fb06f1009e29f8033007a009c0a0403d851e067c772809d200e05ca019c0330e5202bc3924037926e27144dc884b0afa2d0a019c28f1f45009e11c82ed1fd20a8c5a6804b04aa0a3c2da82b30ebe12147dd84570b4a17240c3818317da306c5b98b910466037c32d401d903a0d84838400f803a003c01b8ddd004e02c4056803c804f015400e80371bba003c0d98051004a15cc019847708be0bdc6fd84dd004d015601b8ddd0272003c0d980511e8e00cc5f185b700fa3ccc29c403d9e8e143201bc5892306003c0288f2d025a2854019c01d004a3e1200ec1390066007415f8fca803b3f2c0198ddd1b0e08f42d1803701fe007405c918d001a077a00ec033006e003c00e91dd03bd00de0198ddd001e3afc6c385a3047a0144796843905b2107450a816a8067003c0288be31f3204142c58c111dde06cc21f801d00661db429c40338ae609a48bc8265184a47741ec401d803a3c8c8cb85cf225d003e019855d000a08e42d3828105220094880800e8067456411484f909ee088c11c8573027216246c382d917d23b6c7e58281000a107437c81ad1909003e81984db226e0dc401981c109f9002611c8013000a44dc14187a313c207b402b800905561e942c7872500aa15a41ea83d306e213e2004c28303da004c5bd800e800b44dc2b98005001200dc05880b903121274826800d142a136404a879a806f00240028025006e14d425285b700d500de0048005226e08e40138009226e08e401e8013055607ac01b403da26e0024002823903d6027a013c5891b0e169c0f5840b05020ab413e4009a26e08e4012803d0946004c14081e9205214cc4f080571231001600280090a6e128c34a4009800a44dc0128027007a092a002c025000a02a405880b3094a11e43a240058472033c145814b0f26002400280e501d2004c1558b330642026a067c56b012a158411c85a705021c1c13084df1b110336015882a8187127c1c0408b8b6e11e4254829101d501ee3d6804880b316cc575405589461ed490b405180aa020404580130b1e0a042d380590a66278402b80010a6e009402882e3018606cc02480410ae62a6c0f18f470266070c44684f512de1c947b188a1019e03bc8cc40558102022c009858f0502169c02c853313c20094000804903c60332028c4fd1ea613dc446874900a215cc2b4855d00aa14dc02c8533010221ec392810b0502096c2d386251f3601ea085c473033e4662061c58f000a36342da857309fa13dc2b4920280b345e429981ea8093016429b8dab100e489c012803d002601648ac90fb14da2aec024875919b61cf2024c58f0792009401e811b22b2012474f83f712d501261e49175004a00f49138283002601642c785b5079215cc29987c7021e14dc6d580490186102c08885d502160aa2061cef1018501268d78d8d0091044620584130221046e1e4858f0b6a15cc0da888d00aa1ce4199410f8792163c2b98bc700aa026203dc013009101662da8ae7060e009401e853718ca33b402c862502a2120202ac0550b6a40fa039c02b0daa012c31e8f8b0b66273201acadd0ebd00ae01a804b0b42107c1e6802b021e01cc0258f9d00f600d42d0841f05a6046c47189a5084e298c55585fb1701046e0258374821f01cc01a8025009616847ce899d086622a2015c0350096168420f810f217a12448c58a73079a0094567802b0339043e539847b11460d8203dc073006a00940b7857b0a7614f402585a11f3a2b4c56c852700f60c8c1f1813d0ef6252c60782e3150611ac79c407b82de15ec02585a11f3a2944213921d155200a44924073806a009402585a1083e05bc2bd853b0a7a102429987630926400c05b90af103a10cc431813f07fe3ce201ac07302de15ec02585a11f3a00d45648431115500d602585a1083e01cc01a859901c6052a01ac07b0052012c2d0841f02de15ec7ce810f085a046c01a892500f22b4a08dc99d00f223c2087cac500f2246a01ac3c90aea15945ea811b006a043c0c880b31eb212920c8c3c906b22dac1a7407b809616847ce823680e7012c0b7857b007a01cc020807b0a662afc2558ac680f7010401e804b0b4205bc2bd8599084614cc54f84ab154d01ce02585a10b3201ec218807280f700a401e816f0af601ec2998abe80f701e403d417d91820ba4272920d032a025a0bcc8c1134602dc4ce84111349059e2dd82b9056a08740b3829c8007000c2a7410780062c9a061c1e5013501960e584e5016e012c0bc80650daa0e62032c59509ca02dc02581790daa) (ReplayFast.packedGroup 6 0x2a32034c6bb0ca625b412940678006110c6c340438086426a00fc0970006018400f805f0016019c4db8139005e04dc06d406780d2007c02f8003052201742d78097027200bc28e87ab085e051c30980db00cd01a6001843f005e107c04b8061003e017c020829100ba16bc28e84ab01b6051c8618067a246295a032c42f005d007e00f890f012e000c032841f087e10e401780db1205019603082b302be243400f80970006243c09c802f0396075421780711ba23b1c65840619f9a000a02ec003139a019c005401f801e000a00cc1390005002e00580039396000c4e6805700f6271400c8003027a272c28989cd00ae1eb490e88c68033000c4e689cb00ae1eb409e80190a320e5490e89108033000c4e689cb00ae01ec4e240038032272c00989cb000610444e480030a56272c2e58073003e1dcc05a89c4800727244e588c700ba007c4e28017045246ec001405d9392272c01586d50d66012c60482e30a4e15e436088c7018a172c2d7805d13523f9401780730682475202ec9a9057626d200cc9cb00ba08e40038027139a00ac36a86b3009613940e58e77003101764e58027139a01d44e282390af216bc01287731392005c46380c10a5620044da404f8a5a16bc366808f107d010e14a86491e0a3a2c32f8bdf171100f6174802e805b003c4b9401f804a271200cc91308222ae2005c00f1389000e03a8f8b0a5226a2000c003000215542a8850a8007002c001857100320b24134801f175a2dcc04d85c30b8a04640898b0f16b2028200fc00b003209a400182c90ae615c4025809b012607542828b9516be04640898aed16b22cfa00cc00b1816012c04985730ae20754030400b8ae6024c0ea85710016302c0418bb2801715c4143400396de024c5f18ef11f3230c42b981d50b8615c41458c33165a2e7412f8003008500062ba8001003e015c18f40018002002c00c8c310e8636b200cc00101a61a4400585c30b8a3b64098801918620ebc59d80688017000406980931e8e0f3c50a4001800215c404985c30ae607545968c330516010c12f823f01aa2e74001c119024a064c5b28c03152a102c26540018ae215cc04981d50016170c2a885590aea000401689e1013614145768bb11766017475f82bf172a09f45db811f024a043411a8b3f178605848a2840b17720e745e28bbb105a000c2808c3e805b024c00580010ae607540258bc90126002c000804b161e012c00581f117b500062b8857303aa0a1c57a8bb303e2000200fc0930ae615c400f8f3123462f22005c09300163b0c2b9857503de07ac00d802d01f600f45768af5008609a475f8ae30de62ba201ec093009e012c01e404f812615cc2b8850501362cb45d98b3f023e0454164826916b500f62b98c0b179209a475f86cf008500e62db807e805f01947e68039133e00bc8728064805f00bc4db8065015202e44ce8041015618c4420841f01e228fc2939046805f02e44ce80b7015600bc5188a531082149c6e5402f815202e401e8041005e01940278a25091203244ce898700ca02ac3188a2d1082107c2939132809f02a405c899d007a01040178065015602c43d380cf13de18c451b8841083e072c293804e819f032403240b1816202a405c899d005e0194397863104fe210420f80f10fba1dfc090835b032646a44f540b1817200f4058802e819309fc39740b1932e2674055884101e2109405e88e50efe064c05840bd8a5e12da058c0651bba2352054c841017202dc01c8a51007a28d4515802f147a01940b680f10efe064c6ee89f4807b02c40548065005e00f413f884100820194055863101ca107c00b913b015645544c340b1895a0192054c039133d00f60178c1100c900be03280c900ca03a46c38439008202a40e584e51082107c2c380cf0ae211cc14787ab005e121c07f8105180203ac389848501da3dac01e82c90a6a169405e8107080e02c480a873f1026047c4078f63136d041e0c58143028a1dba082c0a90a6a048a07fc0e9057e03b2017c06501d2361c21c8571051e02a427281cb005e300424280ed0e2621042c380eb059203fc0828107080a405439f80b1023207d46c840b1816232aa083ccb31ba604646c941058816101c80a894481ff382c20588ae81db019439780a881d703a427280ec805f0a3c2df802f031e029c34d85e3001a0b0418540e980ca1854054404f832618f436486eb2266197432f8299052e0e94027810681cb019400782ce8153033c01c8a5112a228f405c899d015227d4072805f052a00e44758243039a042442040e58072254405c899d019e29445158039039620dc52640a98072254405480391456090c0328a3d0ae211cc51a8ef9108100e6032800f133a144401c84ab1341037e14787310906063c2f140b9801e019201cc0390172033c06f813d08d2017c51840df88ca01942db8fc4819f019400780b68173033c05b80810171033e05c803911e2095406740b9807202e44aa8051016d00e606f85bb00ca003c4ce88c100721ac4745866b00ca11942dd8fc50b6e26844cc90f514f5037e05c80cf80ca003c4ce8e590d76194c0e4821308ca094c0ea892d019e261413f8bb50299033e28880d71f66047c42040b980ca02e4064c00f133902e62dd816481632654175899681534564032c9a301520324272806505fd02a6058899d0152))) (q (q (ReplayFast.packedGroup 6 0x1be0038ada80db001c87d4069800e264a033c00711fd014e0038a768097001c4f44049800e26ca01ac00711a100ae003893c804f001c4df4023800e1e3a00ec0071179006600389e4802b0a3c24280668027001c0408926801729bc001400780260064241800712e200740038019002a005c1ed80130016166400184670472052c0248022803b001c00c8159003900660038027003206845e84027804e006400980070d960072013c00b0032005402080130472009c01580350082279c03a91c7097900d603a88cf019a1b6c33a822b116500ae0158909124623ec4928abd010d00ae4f3804100ea12f43fb895c804f279c4c188f709650066009800700561b5c00a800b0b32009c0a580190d96005c00191c700b1009e0038013002a002c11c8599029600643658003002e233c46288d3157a230a009c00b000e16640a58027002a004c0248291045200d4376404991721f240368c548027002c00385990296009c00a80490026045c03d8d148027002c0038015004e01242cc814b002600ac36a868b01161e4c001801708460c9c1718fe1007d01262cc814b0f721f241489100804f004c2cc800b002a001c0a58027004500d6880806c804700ac36a8f0500ea1664039863d1f160adc0458022804f01040368add01b9008e2a385b121ee24a200ac025000f012c003802b0dae00540018023012a139c4d64023802a001c001802300fe00ac36b804b00ae139c01a40238096005400180070472232c02b81d50ebe029c0e389b915ba037a00ac007005600542db806b00460a3c013837d006b1b5403a804b00ae012404e4027809600542db806b000e00ac36a88fd013a13244d7402380d20052003c015000e0d940094015802e008c003802b0daa009c01a81c300a6012c003802b0daa3c14126854d002a0222029c04b00a500d6011800700561b5402580530046001c01382910016166405187bb090a08e47ee8fad1ea2091c0374023804e012c01a8017013e2b740518023090a08e41ce80ef00260b8c01586d50d16403c4dc409f806a012c09a801300561b54029c05313b626b4294809c80a7012c5814035802e002c0138035047200ac36a804b00a6000c23c8e3f008a010404e809f01463ea40ae409f8096025609789da80a700ac3698e8b00a5022602f89b880a7483c02589de806b08e400940278096009c0208035002600ac36a8057013900d601380410096002c00c803500ae01ca01ac04b00162a1403a8057013d009e0138007006a004a013c04b00561b5c00b80271f8e000c02b8058804f00ac36a804b0016009c1be805300af276c29588ca80a71b54025800b150a01d431e804980960254465402780962a1447e8b030c79002e00580ad002d002e02b87ad00960124013800b0a56276a005c04900ae012c005402780ae02241be805300561b54025809d0016014c015802700ea0256025824513190226253805300561b5402588fd16060272024c04900ad01ee368888d1f361d22036c07b0181012e90c85270a5a26c417f802b0daa1acc025806d0112008c0e186ff05c6192a044c2ff00561b5407780e0810f006400140798f6e000a036c079011201b403c808713ce0bfc02580a90d821acc31e8041119e231460482bb05c6230c2ab8b12810f01e41ca82ff009602a435980870112253c04a408780da0e5417f802b0da63a2c36b80a90112021c0018059002d022629388ce810f0f2c4f386c10c7a234c46783b3119901b617f802b0dae012c05486b300ae120c0438f59000602240368df50e690226044839d00f20b8c604873a810f0bfc02b802b0dae012c05486b309ca021c56e848f00f2036446785271812016417180030906019c74a8474812b30246d8408785fe00ac36b804b015202ac27288fd012a139c04340ab9bea230a04ac4e500f2025400b83bd118502a636a802b05fd029e1ed8057089611a403940a185ca00ba049c5bf1fba3cfc0ad408f9912114467140878812000a000c00109f5020e000830a80d300041b6406780024442030c00110710176000879e808f00047e1404380022caa01bc00120d500b60009050803f00042e4401d800e1664059400b8f5a232a003c01300160064003803680330004239400b800e00bc0058433003a20d4077807508a5002e0058b410031002e00382391f8e000c838802700161b4c74586d7002e016490781dc8033001c49b400b97322cba001c003001e00b40058a05001600b442d8019005e01c400f894300060a04043872f140d00b60218019005e01840018d8708720104023801f001e0174545802d05ca090c0bd405d8032000c6c3843900860df4007830f005e0b9c11c81d503960612023c047003e20c2023c003001e010c00c802f018e224a021c04300ba0064001828f003e12140ef818f014e0bbc02385351f3e048a023c003001e007c00c802f03de147402381d312e5017652b8003001e299c00c8d87083e00bc06d887880874564001401f800637744c4800b8016025c0218193003e017429780670906073429782b916a21982033c4a70b5e010489d40438016005c033801f039a025c001804322ee00bc0aa89b48087019c001801f039a14bc04b80690086111c017815522922a32021c09700ba007c0e6847f0006019c034804301060554017917b22fa1d3424a40839cb2) (ReplayFast.packedGroup 6 0xbc1648097006a00fc0104001800a361c01b802504fe168c000403f800a00dc007823903aa0a3c6c3802504fe168c001801d008e167c0f4901f00990086002803f004100d604b8239010e001401a800f0302361c20f85b3008a03c408e87f8808b00140078003008220bc66d88f2806b00140078009006e09fc01a8962807f04e4038403b801e001201cc03d029d00de7e58004806b16bc001895912b622d405e8956805f001409c87aa805704e40024025800a04e43d58024805302c40598cee8033006406080b50192338200cc01919d600bc67a40279cea031c6804025819e0bba011c023004a009c01580b10052323a015ce6508a2370a013c0c1016a023a012c025018202d4674402599fe02c4735402381a2040c06180368033030c0628e62801703c40428128800f01c40fe40058006009c0158009000a08e40378007008200ec04f400781aa00160038041000a00ec013808d0135001e0138025000e0014004803b0016193c336804b004600d40e68da3003100ae078809a801701a40128007000a002401d804b004600d40e6800b049a1aec18c4023804a16bc003806b003201f426a846903961b32005c6470cc600942d78007094e073484b80bf01e203cc2388166800b009c004806f0076002c01580410dca19ac66c804905c60bac0038fe1012a0064011805b000900ae012800705d600e4024400b8076002c015800705d6005c04d80f1003200d403a80488057009404e400b801201bc6e5809a800b00140058793005500ee01d80d9009100ee01d80070a4e006201dc229007600d2019c003008100c61478081003d005605080ab064d000e8ac80150062000c05b80068007017c01881d522b2000c143803f0062456411c8032807f000c8ac82890062002403982ab019a37da01bcdc71d06114473e4031802a45640154015a2b2000c1e48add008a10dc00480310e4e0c045e3809902d203bc0e1806d00de0052018d159008a022c8ac8007086e0f247e8917505c603bc8548018805333dc2288cfe8007000c007800300520c0401540298052000c2418fd1051e0152014c02901f200a4001830d076d00a6001802b0792000c393843701c62f1c180803f2035000e24181a301b600a407780031fa20b8c00c8007011642a2001c00301b600a4145809b011607547f880d28007000c7e880db051e00a47f8808b03aa178c00f400381b62194014807b000e0f24171809102760164030803705e2447400c807f00061354018403780c2036c014807b01ee2194048813b00460fdc07c80ef0792435437890d71ede0b6c02e8003035a00dc2d9805304823bd2030c0db051e219404883f701360f2456e808900c20194309801e80b304ec0c6802907ee026c00380ef0b2e0f2420b8fe900f203f4037801909aa029c56e808900ca016430d8126814f0b8c003803180a600c2048c0db07ee0f247ef828f01b60fdc053809100fa007a053c5970792061c20c409181b603dc4328091225602bc17680a6815f00a405781bf15ba037206dc361002e456c00380db0a5e0f24850809b005203740e691530cc2299403440dd8116075406f40dba2b600a401a40d98a520062000c3af0001005600a8b0a815b11c405680a107dd004e269801302fd03567308f7102e9034e0388ca881a3341c3e58c92819f180c064860c819b017c045405388ce11ac029400180021c32017c325005d0326197802e818f0cac01740c5866200ba061c33d005d03061a4802e81770cdc017407180e200ba05cc517005d02de28e802e816b0cec01740b3865200ba058c343005d02b6214802e8157108401740a788961292049c44b163d02462258f1880071184001408188f2000a03ec5b700050076007801c80cf0a440494039807201aa030cadd01a1015600788ec80a30b7c030403b8a560062015c0090295004e2dd84b480130024040802b000600242c88055007601440098ddd1dde107c03389b9012e005c266898c80cf019c02085b3002e233c4c887fb109d019e02081cb002e149c04b85b30f9e261c0b1911a8027014402a803b008200ac00185b3001214cc04a80070026022c0534051801208ec1488fa30175013639f86cf009a047c0898c6f03e631c2026c19b03ee21b201dc7ad0012456400980070a66025401580030b660154045809d08ce029a018c08b0d9900ae24d80090b2214dc23181330056020402a838100760994018403b83aa169c04e808b057900c600485910a6e118c1c082a7186200ac040896715de47f2015c00908c608ec29b893b01861a5200ec031003605c437840098012161401d9182802b090c01540098a6607bc00a828d0011005600c80090a660254028801d009a005414140518a5600ac299809502ca014400340098092019c004805080cf001c0e580070a5a14cc04a90e9000e03d4015405580aa019a03ac1cd0a4e42a484b82e30c9e3ac40ab80910439019e1fc804907f21024001801906c60fe400c8025000e1d8c299802f00ce0254287850280cf006401784e5081214cc8018003012a143c03e805500ea065c0e6806680ab163c29b847d02020152054c3b5005d029e28884ec800f001c4ee4033800e00ca04fc0070349027600389d4812b001c4f0408b800e1412044c00710bd01fe003889880f7001c4934075800e20b2039c0071665)) (q (ReplayFast.packedGroup 5 0x11a006c00300b201240e5915e8017005c001803500b200f400580030082016402a8527011a0132005c0350012002c0018059007a012400180590156010400a868f0ce2039c025803e8017000c01a852d00b2010401e800913ce000c02c808d0085001e00680510006001c006801f001200ec04b80250082003c4dc8ac503261094009800a801f000c109857f008a26dc0c980310d4e003a022c0310006010404286a9002e032c0244025804a001c035806f01721eac1774013805601c2003c003001a004c012805f001200ec45489b9008a018c07882530c9e3c1431b865f14ca2b1403480b9000d004e01d805d001a24dc009809701e20194006801300be15fc039865f0dee1734243806d04a6194433e82b914ca063400b8f3d00d202b44d640739e0a094c036c1c72419019601d800d00690176006824303c63b74028c03b0069004e0068003007626e2006c05100ba16bc009800300a20034032852705410196001805100ba144400685af1c0e269c2358048801b000c028805d0a22072c0328257137a1164281829306b60032032c05100ba16bc009c0030a2201644628013012d0176028800300122702028c07f00561444269803d16e9012e2448efc809301f40394043809200e60e680be803b000c02c87ab05de33ac12b801c806f02dc01c402da08e15142a38f5e8027035c7d9811f0025009e001890a8047000c00d8040803f01ec01b4005806e001475f401986a60062002c02100da002403c80050dfe482c12b4005806e0084004807900da017400280430ace009c19f4005806e017401d802100da012c0048079000a0a440328c730a92007c04080231fba079c0164023804201b4049807502ee1c841bb802b004500161488005241601dc10880431f41009e02891dc8043008403040198032009a043ccbd00ff03c404b4073810201ca029c52f029100a6001830e804f014c014802680a7339473680bb1cb9007601e80a100a5001600e8004800300044c7407b80020bea03cc001153901d60008f8080e73f14002406fa2f60012036c001233901a684e800480cb000488040618c62001202fc58b000901762c3800480b700044fd40598002261a02ac00113f1014e00089f6809b000442b404b80020a02024c0011035011e00088d6808b0004508403f8002284a01ac001131900be00088be801f001403e800f005e241a018c41f1dde0012017c0811f8900960008281006d008621e800480373f340024001800a3f34002802503be005c002802f051e361c01b8025003e08f4164800f012e08e40ea827f0002054c052801b03d201342058812800300dc01280310002) (q (ReplayFast.packedGroup 3 0x340008007000a025c05b807101ae002401387ab05de329c03581930005002605b80d70396001c00284ab08ca003c14887ab002232d2003c009000e002a004c009000e004c01e80151156072c05b808700362094019889b0092013c05586b910fd0056009803d01e200540248007119a02dc65e401581e2004c23480368027001c4ec4003800626da008c0030105003e00188c4801b000c4dc400b800626ea000c02b000600d402c803d016e0004043802e8003000c01a80b70002002c00282570596004400e4001800e0002005c02b0036000c01a8059007a0024020800b002e02ac054805b0b5e0154293800d0072) (ReplayFast.packedGroup 2 0x15803b000e0004030841f000600140048033012e03c402b802c801300840034005800e00140048291090a095c051801100cd00263d580290031000e000803d000e018420f800300920c9c347866d0d26194c05b81cb10e1000e000803d000e018420f80030046014a001c17d0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29431 : (runProg 6 (evenMask 217) (s29431,get4 s29431 0) p29431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h64 h76 h78 h84 h90 h93 h99 h104 h107 h116 h117 h118 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u55 := (R u119 Z2825 119)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s29431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1027,Z5612,Z1027,Z1027⟩,⟨Z2187,(R (R Z6552 u28 28) u104 104),Z2187,Z2187⟩,⟨Z3385,(R Z7532 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4857 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5743 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2391 126),Z6761,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3689,(R (R Z7844 u104 104) u116 116),Z3689,Z3689⟩⟩,⟨⟨Z499,Z5267,Z499,Z499⟩,⟨Z1752,(R Z6004 u99 99),Z1752,Z1752⟩,⟨Z2623,(R (R Z6876 u104 104) u116 116),Z2623,Z2623⟩,(R (R Z3918 u29 29) u93 93)⟩,⟨⟨(R u71 Z745 71),(R Z5499 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1927,(R Z6256 u28 28),Z1927,Z1927⟩,⟨(R u57 Z3031 57),(R Z7170 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4403 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4776 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1104 88),Z5661,(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2253,(R Z6604 u99 99),Z2253,Z2253⟩,⟨Z3445,(R (R Z7613 u99 99) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z291 78),(R Z4888 u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1585,(R Z5775 u117 117),Z1585,Z1585⟩,⟨(R u107 Z2444 107),(R Z6788 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3754⟩,⟨⟨Z559,Z5302,Z559,Z559⟩,⟨(R Z1791 u43 43),Z6056,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2740 u55 55),Z6940,(R Z2740 u55 55),(R Z2740 u55 55)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u7 Z1981 7),Z6316,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7255 u28 28) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4814 u29 29) u76 76) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,Z5691,Z1235,Z1235⟩,⟨Z2279,(R (R Z6684 u104 104) u116 116),Z2279,Z2279⟩,⟨Z3528,(R Z7742 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5223 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1638,(R Z5839 u117 117),Z1638,Z1638⟩,⟨Z2484,(R Z6816 u116 116),Z2484,Z2484⟩,Z3803⟩,⟨⟨(R u78 Z683 78),Z5433,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1833,Z6116,Z1833,Z1833⟩,⟨(R u57 Z2941 57),Z7049,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨Z859,(R (R Z5550 u29 29) u93 93),Z859,Z859⟩,⟨Z2083,(R Z6384 u104 104),Z2083,Z2083⟩,⟨(R u126 Z3199 126),(R Z7370 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4833 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1369,Z5715,Z1369,Z1369⟩,⟨Z2346,Z6740,Z2346,Z2346⟩,⟨Z3616,(R Z7800 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z415 65),Z5247,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1706 u99 99),Z5960,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2548 121),(R Z6856 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3866⟩,⟨⟨Z705,Z5462,Z705,Z705⟩,⟨Z1876,Z6180,Z1876,Z1876⟩,⟨(R u121 Z2957 121),(R Z7128 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4374 u29 29) u93 93)⟩,⟨⟨(R u20 Z922 20),(R (R Z5579 u29 29) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2147,Z6460,Z2147,Z2147⟩,⟨Z3324,(R Z7450 u28 28),Z3324,Z3324⟩,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1047 u29 29),(R Z5628 u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u107 Z2221 107),(R Z6560 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3413,(R Z7562 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5761,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2404,Z6771,Z2404,Z2404⟩,Z3703⟩,⟨⟨(R Z519 u43 43),Z5272,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1756,Z6014,Z1756,Z1756⟩,⟨(R u119 Z2657 119),Z6893,(R u119 Z2657 119),(R u119 Z2657 119)⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z751 71),(R (R Z5513 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1936,Z6272,Z1936,Z1936⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7192 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4799 u29 29) u76 76) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1114 88),Z5666,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2257,(R Z6622 u116 116),Z2257,Z2257⟩,⟨Z3470,(R Z7628 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z318 71),(R Z4893 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5782,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2455,(R Z6796 u28 28),Z2455,Z2455⟩,Z3759⟩,⟨⟨(R Z572 u28 28),(R Z5309 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1821,Z6070,Z1821,Z1821⟩,⟨(R u62 Z2780 62),(R Z6993 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5534 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R Z6332 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u128 128),(R Z7267 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4482⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),Z5696,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2294 u76 76),Z6715,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3563,(R (R Z7750 u28 28) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5228 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u88 Z1649 88),Z5846,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2503 u128 128),(R Z6839 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3823⟩,⟨⟨(R u78 Z690 78),Z5438,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1837,(R Z6132 u28 28),Z1837,Z1837⟩,⟨(R u57 Z2945 57),(R Z7072 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4330⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6394 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7393 u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4841 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1375,Z5727,Z1375,Z1375⟩,⟨(R u62 Z2354 62),Z6745,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3633,(R Z7808 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z427 65),Z5252,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1726,Z5970,Z1726,Z1726⟩,⟨Z2576,Z6860,Z2576,Z2576⟩,Z3875⟩,⟨⟨(R u7 Z714 7),Z5467,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1894,Z6200,Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z7142,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4382 u29 29) u93 93)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5586 u29 29) u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2159 u58 58),(R Z6476 u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3341,(R (R Z7469 u99 99) u104 104),Z3341,Z3341⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4719 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5642,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u107 Z2234 107),(R Z6576 u99 99),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3424,(R Z7589 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z247,(R Z4876 u76 76),Z247,Z247⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5766,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2432 107),Z6776,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3713⟩,⟨⟨(R Z540 u76 76),Z5287,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1760,(R Z6024 u116 116),Z1760,Z1760⟩,⟨(R u20 Z2670 20),Z6909,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4004 u76 76)⟩,⟨⟨Z776,(R (R (R Z5517 u29 29) u93 93) u117 117),Z776,Z776⟩,⟨Z1955,(R Z6286 u116 116),Z1955,Z1955⟩,⟨(R u121 Z3057 121),Z7202,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4418 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4805 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),Z5671,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,(R Z6644 u99 99),Z2261,Z2261⟩,⟨Z3501,(R Z7676 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z324 71),(R Z4903 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5819 u117 117),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2463,Z6802,Z2463,Z2463⟩,Z3775⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z5421 u29 29) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1825,(R Z6084 u104 104),Z1825,Z1825⟩,⟨(R u62 Z2792 62),(R Z7022 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4206⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6350,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7285 u104 104) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5701,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,⟨Z3569,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5233 u29 29) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u1 Z1666 1),Z5855,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z6844 u28 28),Z2507,Z2507⟩,Z3854⟩,⟨⟨(R u78 Z695 78),Z5449,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6152 u104 104),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2949 121),Z7079,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4346⟩,⟨⟨Z909,(R (R Z5567 u29 29) u93 93),Z909,Z909⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6416,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3234 u64 64),Z7407,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4560⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4845 u76 76) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1384,Z5732,Z1384,Z1384⟩,⟨(R u62 Z2365 62),Z6751,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3645,(R Z7815 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u26 Z456 26),Z5257,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1740,Z5980,Z1740,Z1740⟩,⟨(R Z2585 u58 58),(R Z6865 u99 99),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3879⟩,⟨⟨(R u7 Z722 7),Z5472,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1908,Z6224,Z1908,Z1908⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7153 u99 99) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4391 u29 29) u93 93)⟩,⟨⟨(R u20 Z973 20),Z5591,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2171,(R Z6534 u28 28),Z2171,Z2171⟩,⟨Z3355,(R Z7491 u28 28),Z3355,Z3355⟩,Z4647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4770 u29 29) u76 76) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5656,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6592,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3433,(R Z7593 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z271 u14 14),(R Z4883 u76 76),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1563,(R Z5770 u117 117),Z1563,Z1563⟩,⟨(R u107 Z2438 107),Z6781,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3737⟩,⟨⟨Z551,(R Z5294 u117 117),Z551,Z551⟩,⟨Z1764,Z6044,Z1764,Z1764⟩,⟨Z2680,Z6920,Z2680,Z2680⟩,(R Z4020 u76 76)⟩,⟨⟨(R Z780 u14 14),(R (R Z5524 u29 29) u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6300,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3071,Z7224,Z3071,Z3071⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4809 u76 76) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 (R u88 Z1223 88) 120),Z5685,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u107 Z2271 107),Z6664,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3515,(R (R Z7736 u28 28) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z331 71),Z5216,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5824 u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2472,(R Z6811 u99 99),Z2472,Z2472⟩,Z3782⟩,⟨⟨(R Z651 u93 93),(R (R Z5426 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1829,Z6104,Z1829,Z1829⟩,⟨(R u119 (R (R Z2877 u87 87) u117 117) 119),Z7039,(R u119 (R (R Z2877 u87 87) u117 117) 119),(R u119 (R (R Z2877 u87 87) u117 117) 119)⟩,Z4230⟩,⟨⟨(R u65 Z851 65),(R (R Z5545 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2052,Z6370,Z2052,Z2052⟩,⟨(R u62 Z3181 62),Z7337,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4828 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1363 u28 28),Z5710,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,Z6733,Z2339,Z2339⟩,⟨Z3610,(R (R Z7780 u99 99) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z389 1),Z5237,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),(R Z5865 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6850,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3861⟩,⟨⟨(R u78 Z701 78),Z5457,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6172,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2953 121),(R Z7093 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4364⟩,⟨⟨(R Z915 u90 90),(R (R Z5572 u29 29) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2128 121),Z6440,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R Z7418 u104 104),Z3319,Z3319⟩,Z4570⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4851 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1391,Z5737,Z1391,Z1391⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6757 u99 99),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3663,(R (R Z7828 u99 99) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u78 Z484 78),Z5262,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1746,Z5996,Z1746,Z1746⟩,⟨(R (R Z2608 u116 116) u118 118),Z6871,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3883⟩,⟨⟨(R u71 Z736 71),(R Z5490 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1922 u117 117),Z6240,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3019 57),(R Z7158 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z5604 u117 117),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z2180,(R (R Z6544 u28 28) u99 99),Z2180,Z2180⟩,⟨Z3375,(R (R Z7526 u28 28) u104 104),Z3375,Z3375⟩,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1030,(R Z5613 u117 117),Z1030,Z1030⟩,⟨Z2188,(R Z6554 u28 28),Z2188,Z2188⟩,⟨Z3386,(R Z7544 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4860 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5746,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6762 u116 116),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3690,(R (R Z7846 u104 104) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z514,Z5269,Z514,Z514⟩,⟨Z1753,Z6008,Z1753,Z1753⟩,⟨(R Z2635 u55 55),Z6878,(R Z2635 u55 55),(R Z2635 u55 55)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u71 Z746 71),Z5502,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1928,Z6260,Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z7179,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4404 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4778 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1105 88),Z5662,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2254,(R Z6610 u104 104),Z2254,Z2254⟩,⟨Z3446,(R Z7614 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z293 78),(R Z4889 u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1586,Z5777,Z1586,Z1586⟩,⟨(R u107 Z2446 107),Z6789,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3756⟩,⟨⟨Z561,(R Z5303 u117 117),Z561,Z561⟩,⟨Z1818,(R Z6062 u28 28),Z1818,Z1818⟩,⟨Z2744,(R Z6961 u28 28),Z2744,Z2744⟩,(R Z4030 u76 76)⟩,⟨⟨(R u78 Z800 78),(R (R Z5530 u29 29) u93 93),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u7 Z1984 7),Z6318,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3107,Z7262,Z3107,Z3107⟩,Z4472⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5692,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2280,(R Z6696 u116 116),Z2280,Z2280⟩,⟨Z3530,(R (R Z7743 u28 28) u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5224 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u88 Z1640 88),Z5841,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2487,(R Z6822 u99 99),Z2487,Z2487⟩,Z3805⟩,⟨⟨(R u78 Z685 78),Z5435,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1834,Z6120,Z1834,Z1834⟩,⟨(R u57 Z2942 57),(R Z7051 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4318⟩,⟨⟨Z864,(R (R Z5559 u29 29) u93 93),Z864,Z864⟩,⟨(R u57 Z2089 57),Z6386,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R Z7372 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4834 u76 76) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1370,Z5716,Z1370,Z1370⟩,⟨Z2347,(R Z6741 u99 99),Z2347,Z2347⟩,⟨Z3619,(R (R Z7801 u99 99) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z418 65),Z5248,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨(R Z2556 u117 117),Z6857,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3868⟩,⟨⟨(R u7 Z707 7),Z5463,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,Z6188,Z1879,Z1879⟩,⟨(R u121 Z2958 121),(R Z7131 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4376 u29 29) u93 93)⟩,⟨⟨(R u20 Z926 20),(R (R Z5580 u29 29) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2149,Z6464,Z2149,Z2149⟩,⟨Z3328,(R (R Z7451 u28 28) u116 116),Z3328,Z3328⟩,Z4622⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4702,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1049 u29 29),Z5630,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u107 Z2222 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3415,(R Z7564 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4864 u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5762,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2423 u43 43),(R Z6772 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3708⟩,⟨⟨(R u107 Z532 107),(R Z5273 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1757,Z6016,Z1757,Z1757⟩,⟨(R (R Z2663 u99 99) u116 116),Z6895,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R (R Z3996 u29 29) u76 76) u93 93)⟩,⟨⟨Z754,(R (R Z5514 u29 29) u93 93),Z754,Z754⟩,⟨Z1937,(R Z6276 u104 104),Z1937,Z1937⟩,⟨(R u121 Z3048 121),(R Z7195 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4414 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4801 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1116 88),Z5667,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2258,(R Z6632 u99 99),Z2258,Z2258⟩,⟨Z3471,(R Z7630 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z319 71),(R Z4897 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5785 u117 117),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2456,Z6798,Z2456,Z2456⟩,Z3760⟩,⟨⟨Z599,(R (R Z5418 u29 29) u93 93),Z599,Z599⟩,⟨Z1822,(R Z6076 u99 99),Z1822,Z1822⟩,⟨(R u62 Z2781 62),(R Z6995 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4197 u29 29) u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5535 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z6340,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7274 u99 99),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5697,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2295,Z6722,Z2295,Z2295⟩,⟨Z3564,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5229 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1655 u128 128),(R Z5848 u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6840 u28 28),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3830⟩,⟨⟨(R u78 Z691 78),Z5444,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1838,Z6136,Z1838,Z1838⟩,⟨(R u57 Z2946 57),Z7073,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4338⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z5564 u29 29) u93 93),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u121 Z2115 121),Z6404,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,Z7398,Z3211,Z3211⟩,Z4546⟩⟩,⟨⟨⟨Z141,(R Z4842 u76 76),Z141,Z141⟩,⟨Z1376,(R Z5728 u117 117),Z1376,Z1376⟩,⟨(R u62 Z2356 62),(R Z6746 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3641,(R Z7809 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z431 65),Z5253,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1729,Z5972,Z1729,Z1729⟩,⟨(R Z2581 u58 58),(R Z6861 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3876⟩,⟨⟨(R u7 Z716 7),Z5468,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1898,(R Z6208 u99 99),Z1898,Z1898⟩,⟨(R u121 Z2962 121),(R Z7145 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4383 u29 29) u93 93)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5587,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2160 u58 58),Z6484,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3351,(R Z7470 u99 99),Z3351,Z3351⟩,(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4720 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z5649 u117 117),Z1076,Z1076⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6580,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3425,(R (R Z7590 u28 28) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z268 u14 14),(R Z4877 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1553,Z5767,Z1553,Z1553⟩,⟨(R u107 Z2433 107),(R Z6777 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3715⟩,⟨⟨Z547,(R Z5288 u117 117),Z547,Z547⟩,⟨Z1761,Z6032,Z1761,Z1761⟩,⟨Z2674,Z6911,Z2674,Z2674⟩,(R Z4006 u76 76)⟩,⟨⟨Z777,(R (R Z5519 u29 29) u93 93),Z777,Z777⟩,⟨Z1957,(R Z6288 u116 116),Z1957,Z1957⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7212,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4806 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1143 7),Z5680,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,(R (R Z6646 u99 99) u116 116),Z2262,Z2262⟩,⟨Z3503,(R Z7683 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5208 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1606,Z5821,Z1606,Z1606⟩,⟨Z2465,Z6803,Z2465,Z2465⟩,Z3776⟩,⟨⟨(R Z625 u29 29),(R (R Z5423 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1826,Z6090,Z1826,Z1826⟩,⟨(R u120 (R u119 Z2856 119) 120),Z7024,(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,Z4208⟩,⟨⟨(R u65 Z845 65),(R (R Z5540 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2035,(R Z6362 u28 28),Z2035,Z2035⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7288 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4825 u29 29) u76 76) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5704 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2316,(R Z6726 u104 104),Z2316,Z2316⟩,⟨Z3570,(R (R Z7764 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z5234 u29 29) u93 93),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u1 Z1668 1),Z5856,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3858⟩,⟨⟨(R u78 Z696 78),(R Z5450 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6156,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2950 121),(R Z7080 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4347⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5568 u29 29) u93 93) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6424 u99 99),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u119 Z3257 119),Z7408,(R u119 Z3257 119),(R u119 Z3257 119)⟩,Z4562⟩⟩,⟨⟨⟨Z163,(R Z4847 u76 76),Z163,Z163⟩,⟨Z1388,Z5733,Z1388,Z1388⟩,⟨(R u126 Z2377 126),Z6752,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3647,(R (R Z7823 u99 99) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u26 Z460 26),Z5258,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1741,Z5984,Z1741,Z1741⟩,⟨(R Z2586 u58 58),(R Z6866 u99 99),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3880⟩,⟨⟨(R u7 Z723 7),Z5482,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1919,(R Z6226 u116 116),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7154 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R u20 Z974 20),Z5592,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2173,(R Z6536 u28 28),Z2173,Z2173⟩,⟨Z3359,(R Z7496 u104 104),Z3359,Z3359⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4771 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),Z5657,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6594 u116 116),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3434,(R Z7594 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z272 u14 14),(R Z4884 u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1571,Z5772,Z1571,Z1571⟩,⟨(R u107 Z2439 107),(R Z6783 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3739⟩,⟨⟨Z553,Z5297,Z553,Z553⟩,⟨(R Z1787 u43 43),Z6046,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u20 Z2681 20),(R Z6925 u99 99),(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z4022 u76 76)⟩,⟨⟨(R u78 Z787 78),(R (R Z5525 u29 29) u93 93),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1975 u118 118),Z6304,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7248 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4811 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z5687,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u107 Z2273 107),(R Z6668 u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3519,(R Z7737 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5218 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u88 Z1634 88),(R Z5833 u117 117),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R Z2475 u64 64),(R Z6813 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3783⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1830,Z6108,Z1830,Z1830⟩,⟨(R u57 Z2938 57),Z7040,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z5546 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2053 u56 56),(R Z6374 u99 99),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3191 62),(R Z7358 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4510⟩⟩,⟨⟨⟨Z88,(R Z4830 u76 76),Z88,Z88⟩,⟨(R Z1364 u28 28),Z5711,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2342,Z6734,Z2342,Z2342⟩,⟨Z3611,(R Z7792 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z392 1),Z5239,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1695 65),(R Z5871 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z6851 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3862⟩,⟨⟨(R u78 Z702 78),Z5458,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z7097 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4366⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5573 u29 29) u93 93) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2136,(R Z6442 u116 116),Z2136,Z2136⟩,⟨Z3320,(R Z7421 u116 116),Z3320,Z3320⟩,Z4582⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4852 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1392,(R Z5739 u117 117),Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z6758,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3666,(R (R Z7830 u99 99) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5263,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1749,Z5998,Z1749,Z1749⟩,⟨(R Z2611 u118 118),(R Z6872 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3885⟩,⟨⟨(R u71 Z739 71),Z5492,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1923 u117 117),Z6244,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),Z7159,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4397 u29 29) u93 93)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z5607,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2183,(R Z6546 u28 28),Z2183,Z2183⟩,⟨Z3380,(R Z7527 u28 28),Z3380,Z3380⟩,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4688,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1044 u29 29),Z5626,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u107 Z2216 107),(R Z6556 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3390,(R Z7558 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4861 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5748 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6767,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3691⟩,⟨⟨(R Z515 u43 43),Z5270,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1754,(R Z6010 u104 104),Z1754,Z1754⟩,⟨Z2637,(R Z6879 u116 116),Z2637,Z2637⟩,(R Z3990 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5509 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1931,Z6264,Z1931,Z1931⟩,⟨(R u121 Z3045 121),Z7185,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4406 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4779 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z5664,Z1108,Z1108⟩,⟨Z2255,Z6614,Z2255,Z2255⟩,⟨Z3447,(R (R Z7616 u99 99) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z296,(R (R Z4890 u76 76) u117 117),Z296,Z296⟩,⟨Z1589,Z5778,Z1589,Z1589⟩,⟨Z2451,Z6790,Z2451,Z2451⟩,Z3757⟩,⟨⟨Z564,Z5306,Z564,Z564⟩,⟨Z1819,(R Z6064 u28 28),Z1819,Z1819⟩,⟨(R Z2745 u55 55),Z6976,(R Z2745 u55 55),(R Z2745 u55 55)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R Z809 u76 76),(R (R Z5531 u29 29) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1986 7),(R Z6324 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7265 u99 99),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4474⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5693,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2282,(R Z6704 u116 116),Z2282,Z2282⟩,⟨Z3531,(R (R Z7746 u28 28) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5225 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u88 Z1643 88),Z5842,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2493,Z6826,Z2493,Z2493⟩,Z3806⟩,⟨⟨(R u78 Z687 78),Z5436,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1835,Z6124,Z1835,Z1835⟩,⟨(R u57 Z2943 57),(R Z7058 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4322⟩,⟨⟨(R u26 Z873 26),(R (R Z5560 u29 29) u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u57 Z2093 57),Z6390,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3206 126),(R Z7375 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4530⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4838 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1372,Z5725,Z1372,Z1372⟩,⟨Z2348,(R Z6743 u104 104),Z2348,Z2348⟩,⟨Z3620,(R Z7803 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z421 65),Z5250,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1723,Z5964,Z1723,Z1723⟩,⟨Z2560,(R Z6858 u104 104),Z2560,Z2560⟩,Z3873⟩,⟨⟨(R u7 Z710 7),Z5465,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1888,(R Z6194 u28 28),Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R Z7133 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4379 u29 29) u93 93)⟩,⟨⟨Z943,(R (R (R Z5582 u29 29) u93 93) u117 117),Z943,Z943⟩,⟨Z2151,(R Z6468 u99 99),Z2151,Z2151⟩,⟨Z3333,(R Z7461 u99 99),Z3333,Z3333⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4706,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5632,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u107 Z2225 107),(R (R Z6564 u28 28) u116 116),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3417,(R Z7568 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 Z1541 126),Z5763,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2428 107),Z6773,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3710⟩,⟨⟨(R u107 Z535 107),Z5285,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1758,Z6020,Z1758,Z1758⟩,⟨Z2668,(R Z6896 u104 104),Z2668,Z2668⟩,(R Z3998 u76 76)⟩,⟨⟨Z758,(R (R Z5515 u29 29) u93 93),Z758,Z758⟩,⟨Z1945,Z6280,Z1945,Z1945⟩,⟨(R u121 Z3055 121),Z7198,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4802 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R Z5668 u117 117),Z1119,Z1119⟩,⟨Z2259,(R (R Z6634 u99 99) u104 104),Z2259,Z2259⟩,⟨Z3472,(R Z7648 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4899 u76 76) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1603 u87 87) u93 93),Z5788,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2458,(R Z6799 u99 99),Z2458,Z2458⟩,Z3762⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5419 u29 29) u93 93),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1823,Z6078,Z1823,Z1823⟩,⟨(R u62 Z2789 62),(R (R Z6996 u28 28) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R u1 Z823 1),(R (R Z5536 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2018 71),(R Z6342 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3124,(R (R Z7276 u99 99) u116 116),Z3124,Z3124⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5698 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2297,Z6723,Z2297,Z2297⟩,⟨Z3566,(R (R Z7754 u28 28) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5230 u29 29) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1659,(R Z5849 u117 117),Z1659,Z1659⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z6841 u28 28) u99 99),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3833⟩,⟨⟨(R u78 Z692 78),Z5447,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1859,(R Z6144 u99 99),Z1859,Z1859⟩,⟨(R u57 Z2947 57),(R Z7075 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4340⟩,⟨⟨(R u26 Z882 26),(R (R Z5565 u29 29) u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u121 Z2117 121),(R Z6410 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7401 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩,Z4548⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4843 u76 76),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1379,Z5730,Z1379,Z1379⟩,⟨(R u62 Z2360 62),Z6749,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3642,(R (R Z7810 u104 104) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z436,(R Z5254 u117 117),Z436,Z436⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨(R Z2582 u58 58),(R Z6863 u99 99),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3877⟩,⟨⟨(R u7 Z719 7),(R Z5469 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1899,Z6212,Z1899,Z1899⟩,⟨(R u121 Z2963 121),Z7146,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4384 u29 29) u93 93)⟩,⟨⟨(R Z967 u84 84),Z5588,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2161 u58 58),(R Z6486 u116 116),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3352,(R (R Z7472 u99 99) u116 116),Z3352,Z3352⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4730,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,Z5653,Z1082,Z1082⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6584 u104 104),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3427,(R Z7591 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z269 u14 14),(R Z4878 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1560,Z5768,Z1560,Z1560⟩,⟨(R u107 Z2434 107),Z6779,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3733⟩,⟨⟨Z548,Z5292,Z548,Z548⟩,⟨Z1762,Z6040,Z1762,Z1762⟩,⟨(R u20 Z2675 20),(R Z6912 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R Z4010 u76 76)⟩,⟨⟨Z778,(R (R Z5521 u29 29) u93 93),Z778,Z778⟩,⟨(R (R Z1971 u104 104) u118 118),Z6294,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3059 121),(R Z7213 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4430⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4807 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),Z5682,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2269 107),(R (R Z6648 u99 99) u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3509,(R (R Z7734 u28 28) u99 99),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z327 71),Z5211,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5822,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2467,(R Z6804 u116 116),Z2467,Z2467⟩,Z3778⟩,⟨⟨(R u78 Z629 78),(R (R Z5424 u29 29) u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1827,Z6092,Z1827,Z1827⟩,⟨(R u120 (R u119 Z2857 119) 120),(R Z7032 u116 116),(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,Z4212⟩,⟨⟨(R u65 Z847 65),(R (R Z5543 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2041,(R Z6364 u28 28),Z2041,Z2041⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7290 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4826 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,Z5707,Z1341,Z1341⟩,⟨Z2320,(R Z6729 u116 116),Z2320,Z2320⟩,⟨Z3572,(R (R Z7766 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z5235,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u1 Z1672 1),(R Z5858 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6848,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3859⟩,⟨⟨(R u78 Z699 78),Z5453,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6162 u116 116),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u121 Z2951 121),Z7082,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4350⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5570 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6428,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3260 u128 128),(R Z7409 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4566⟩⟩,⟨⟨⟨Z180,(R Z4848 u76 76),Z180,Z180⟩,⟨Z1389,(R Z5734 u117 117),Z1389,Z1389⟩,⟨(R u126 Z2380 126),(R Z6754 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3651,(R (R (R Z7825 u99 99) u104 104) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z462 u14 14),Z5260,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1743,(R Z5990 u28 28),Z1743,Z1743⟩,⟨Z2596,(R (R Z6867 u99 99) u116 116),Z2596,Z2596⟩,Z3881⟩,⟨⟨(R u7 Z725 7),Z5488,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1920 u117 117),(R Z6228 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7155 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4393 u29 29) u93 93)⟩,⟨⟨(R u20 Z980 20),Z5593,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2175,(R Z6538 u28 28),Z2175,Z2175⟩,⟨Z3372,Z7498,Z3372,Z3372⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4772 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5658,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6596 u116 116),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3441,(R (R Z7595 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4885 u76 76) u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1574 u29 29),Z5773,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2440 107),Z6784,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3752⟩,⟨⟨Z555,(R Z5299 u117 117),Z555,Z555⟩,⟨Z1788,Z6050,Z1788,Z1788⟩,⟨(R u20 Z2682 20),Z6926,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4023 u76 76)⟩,⟨⟨(R u78 Z788 78),(R (R Z5526 u29 29) u93 93),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6310 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7250 u28 28) u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4812 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z5688,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u107 Z2274 107),(R Z6680 u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3521,(R (R Z7739 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z334,Z5220,Z334,Z334⟩,⟨Z1635,(R Z5834 u117 117),Z1635,Z1635⟩,⟨(R Z2477 u64 64),Z6814,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3789⟩,⟨⟨(R u78 Z680 78),(R (R Z5429 u29 29) u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1831,Z6112,Z1831,Z1831⟩,⟨(R u57 Z2939 57),(R Z7043 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4248⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2054 u56 56),(R Z6376 u99 99),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z7360 u28 28) u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,Z4511⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4831 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1365 u28 28),Z5712,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2344,Z6735,Z2344,Z2344⟩,⟨Z3613,(R (R Z7798 u99 99) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z396 1),Z5241,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1703 65),Z5956,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6853,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3863⟩,⟨⟨(R u78 Z703 78),Z5459,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1873,Z6176,Z1873,Z1873⟩,⟨(R u121 Z2955 121),Z7103,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4371 u29 29) u93 93)⟩,⟨⟨Z917,(R (R Z5575 u29 29) u93 93),Z917,Z917⟩,⟨Z2141,(R Z6454 u28 28),Z2141,Z2141⟩,⟨Z3322,(R (R Z7446 u28 28) u99 99),Z3322,Z3322⟩,Z4584⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4853 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1393,Z5741,Z1393,Z1393⟩,⟨(R u126 Z2388 126),(R Z6759 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3675,(R (R Z7835 u104 104) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z493,(R Z5264 u117 117),Z493,Z493⟩,⟨Z1750,Z6000,Z1750,Z1750⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6874 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3886⟩,⟨⟨(R u71 Z740 71),(R Z5495 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1924,Z6248,Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R (R Z7165 u104 104) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z5609,(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z2185,(R Z6548 u28 28),Z2185,Z2185⟩,⟨Z3382,(R Z7528 u28 28),Z3382,Z3382⟩,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4690,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1046,Z5627,Z1046,Z1046⟩,⟨(R u107 Z2219 107),(R Z6558 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3412,(R (R Z7559 u104 104) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5749 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z6770,Z2401,Z2401⟩,Z3696⟩,⟨⟨(R Z517 u43 43),Z5271,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1755,(R Z6012 u104 104),Z1755,Z1755⟩,⟨(R u119 Z2652 119),(R Z6881 u116 116),(R u119 Z2652 119),(R u119 Z2652 119)⟩,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z749 71),(R (R Z5511 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1935,(R Z6268 u99 99),Z1935,Z1935⟩,⟨(R u121 Z3046 121),Z7189,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4780 u76 76) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1113 88),Z5665,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2256,Z6620,Z2256,Z2256⟩,⟨Z3469,(R (R Z7625 u104 104) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z317 7),(R Z4892 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1598,(R Z5779 u117 117),Z1598,Z1598⟩,⟨Z2454,(R Z6791 u116 116),Z2454,Z2454⟩,Z3758⟩,⟨⟨(R Z569 u28 28),(R Z5308 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1820,Z6068,Z1820,Z1820⟩,⟨(R u62 Z2777 62),(R Z6992 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4042 u76 76)⟩,⟨⟨Z811,(R (R Z5532 u29 29) u93 93),Z811,Z811⟩,⟨(R u7 Z1990 7),Z6328,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7266,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4481⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4818 u29 29) u76 76) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),(R Z5694 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,Z6714,Z2285,Z2285⟩,⟨Z3534,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5227 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u88 Z1646 88),(R Z5843 u117 117),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6827 u116 116),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3808⟩,⟨⟨(R u78 Z689 78),Z5437,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1836,(R Z6130 u28 28),Z1836,Z1836⟩,⟨(R u57 Z2944 57),Z7069,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4326⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5561 u29 29) u93 93),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z2105 u43 43),Z6392,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3209 126),(R (R Z7390 u104 104) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4534⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4839 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1373,Z5726,Z1373,Z1373⟩,⟨(R u62 Z2351 62),Z6744,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3632,(R Z7806 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z424 65),Z5251,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1724,Z5968,Z1724,Z1724⟩,⟨Z2566,Z6859,Z2566,Z2566⟩,Z3874⟩,⟨⟨(R u7 Z713 7),Z5466,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1893,(R Z6196 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4380 u29 29) u93 93)⟩,⟨⟨Z958,(R (R (R Z5583 u29 29) u93 93) u117 117),Z958,Z958⟩,⟨(R Z2157 u58 58),Z6472,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3337,(R Z7463 u104 104),Z3337,Z3337⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4716 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5639 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 Z2228 107),Z6572,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3422,(R Z7588 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4867 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5764 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2430,(R Z6774 u104 104),Z2430,Z2430⟩,Z3712⟩,⟨⟨(R u107 Z538 107),Z5286,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1759,(R Z6022 u116 116),Z1759,Z1759⟩,⟨Z2669,Z6901,Z2669,Z2669⟩,(R Z4002 u76 76)⟩,⟨⟨Z775,(R (R Z5516 u29 29) u93 93),Z775,Z775⟩,⟨Z1950,Z6284,Z1950,Z1950⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7200 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4416 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4803 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u118 118),Z5670,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2260,(R (R Z6636 u99 99) u104 104),Z2260,Z2260⟩,⟨Z3500,(R (R Z7650 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4900 u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1604 u87 87),Z5817,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2459,(R Z6801 u104 104),Z2459,Z2459⟩,Z3763⟩,⟨⟨(R Z621 u14 14),(R (R Z5420 u29 29) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1824,(R Z6082 u104 104),Z1824,Z1824⟩,⟨(R u62 Z2790 62),(R (R Z6999 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z5537 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z6344 u116 116),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7278 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5700,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2300,(R Z6724 u99 99),Z2300,Z2300⟩,⟨Z3568,(R (R Z7757 u28 28) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u1 Z1663 1),Z5852,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z6843 u28 28) u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3835⟩,⟨⟨(R u78 Z693 78),Z5448,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6148,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7078,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4342⟩,⟨⟨Z897,(R (R Z5566 u29 29) u93 93),Z897,Z897⟩,⟨(R u121 Z2119 121),(R Z6412 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7406 u104 104),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩,Z4558⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4844 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1381,Z5731,Z1381,Z1381⟩,⟨(R u62 Z2362 62),Z6750,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3644,(R Z7813 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z440,Z5256,Z440,Z440⟩,⟨Z1739,Z5976,Z1739,Z1739⟩,⟨(R Z2584 u58 58),(R (R Z6864 u99 99) u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3878⟩,⟨⟨(R u7 Z720 7),Z5471,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1902,(R Z6216 u104 104),Z1902,Z1902⟩,⟨(R u121 Z2964 121),(R Z7147 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4390 u29 29) u93 93)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5590,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2162 u58 58),(R Z6488 u116 116),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3353,(R (R Z7481 u104 104) u116 116),Z3353,Z3353⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4769 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5655,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u107 Z2238 107),Z6588,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3430,(R (R Z7592 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z270,(R (R Z4879 u76 76) u117 117),Z270,Z270⟩,⟨Z1562,Z5769,Z1562,Z1562⟩,⟨Z2437,Z6780,Z2437,Z2437⟩,Z3735⟩,⟨⟨Z550,Z5293,Z550,Z550⟩,⟨Z1763,Z6042,Z1763,Z1763⟩,⟨(R u20 Z2676 20),Z6917,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4018 u76 76)⟩,⟨⟨(R Z779 u14 14),(R (R Z5522 u29 29) u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6296,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7217 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4446⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4808 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1222 88),(R Z5683 u117 117),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u107 Z2270 107),(R Z6656 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3512,(R Z7735 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z329 71),Z5212,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5823,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2469,(R Z6808 u28 28),Z2469,Z2469⟩,Z3780⟩,⟨⟨(R u78 Z632 78),(R (R Z5425 u29 29) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1828,(R Z6094 u116 116),Z1828,Z1828⟩,⟨(R u120 (R u119 Z2859 119) 120),Z7038,(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,Z4214⟩,⟨⟨(R u65 Z849 65),(R (R Z5544 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2048,Z6366,Z2048,Z2048⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4827 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,Z5709,Z1358,Z1358⟩,⟨Z2336,Z6731,Z2336,Z2336⟩,⟨Z3575,(R Z7769 u99 99),Z3575,Z3575⟩⟩,⟨⟨Z387,Z5236,Z387,Z387⟩,⟨(R u65 Z1692 65),(R Z5859 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z6849 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩,⟨⟨(R u78 Z700 78),Z5454,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z6164 u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2952 121),Z7091,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4362⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5571 u29 29) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R Z6432 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,(R Z7413 u28 28),Z3318,Z3318⟩,Z4568⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4849 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1390,Z5736,Z1390,Z1390⟩,⟨(R u126 Z2382 126),Z6755,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3661,(R Z7827 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u78 Z473 78),Z5261,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1744,(R Z5992 u28 28),Z1744,Z1744⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6869 u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3882⟩,⟨⟨(R u71 Z733 71),Z5489,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1921 u117 117),Z6236,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3018,(R (R Z7156 u99 99) u116 116),Z3018,Z3018⟩,(R (R Z4394 u29 29) u93 93)⟩,⟨⟨(R u20 Z986 20),Z5602,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2177,(R (R Z6542 u28 28) u99 99),Z2177,Z2177⟩,⟨Z3373,(R Z7522 u28 28),Z3373,Z3373⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4774 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1103 88),(R Z5659 u117 117),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2242,(R Z6602 u99 99),Z2242,Z2242⟩,⟨Z3443,(R Z7605 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z290 78),(R Z4887 u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1579 u29 29),Z5774,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2443,(R Z6786 u99 99),Z2443,Z2443⟩,Z3753⟩,⟨⟨Z557,Z5301,Z557,Z557⟩,⟨(R Z1790 u43 43),Z6052,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u20 Z2686 20),(R Z6927 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4024 u76 76)⟩,⟨⟨(R u78 Z798 78),(R (R Z5527 u29 29) u93 93),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1977,(R Z6312 u28 28),Z1977,Z1977⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7253 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4466⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4813 u29 29) u76 76) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R Z5689 u117 117),(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨(R u107 Z2276 107),(R (R Z6682 u104 104) u116 116),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3525,(R (R Z7741 u28 28) u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5222 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u88 Z1637 88),Z5838,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2480 u64 64),Z6815,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3801⟩,⟨⟨(R u78 Z682 78),Z5431,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1832,Z6114,Z1832,Z1832⟩,⟨(R u57 Z2940 57),(R Z7046 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4314 u29 29) u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R Z5549 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2055 u56 56),Z6380,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3198 126),Z7367,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4516⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1368,(R Z5713 u117 117),Z1368,Z1368⟩,⟨Z2345,(R Z6738 u28 28),Z2345,Z2345⟩,⟨Z3615,(R Z7799 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z398 1),(R Z5243 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6854 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3864⟩,⟨⟨(R u78 Z704 78),(R Z5460 u117 117),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1874,Z6178,Z1874,Z1874⟩,⟨(R u121 Z2956 121),Z7104,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4372 u29 29) u93 93)⟩,⟨⟨(R u20 Z919 20),(R (R Z5576 u29 29) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2145,(R Z6456 u28 28),Z2145,Z2145⟩,⟨Z3323,(R Z7449 u28 28),Z3323,Z3323⟩,Z4586⟩⟩,⟨⟨⟨Z194,(R Z4854 u76 76),Z194,Z194⟩,⟨Z1427,Z5742,Z1427,Z1427⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6760,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3677,(R Z7838 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z496,Z5266,Z496,Z496⟩,⟨Z1751,(R Z6002 u99 99),Z1751,Z1751⟩,⟨Z2613,(R Z6875 u104 104),Z2613,Z2613⟩,(R Z3895 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5498,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,(R Z6254 u28 28),Z1925,Z1925⟩,⟨(R u57 Z3029 57),(R Z7168 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4400 u29 29) u93 93)⟩,⟨⟨Z1023,Z5611,Z1023,Z1023⟩,⟨Z2186,(R (R Z6550 u28 28) u104 104),Z2186,Z2186⟩,⟨Z3384,(R (R Z7529 u28 28) u116 116),Z3384,Z3384⟩,Z4670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29431 ok29431)
