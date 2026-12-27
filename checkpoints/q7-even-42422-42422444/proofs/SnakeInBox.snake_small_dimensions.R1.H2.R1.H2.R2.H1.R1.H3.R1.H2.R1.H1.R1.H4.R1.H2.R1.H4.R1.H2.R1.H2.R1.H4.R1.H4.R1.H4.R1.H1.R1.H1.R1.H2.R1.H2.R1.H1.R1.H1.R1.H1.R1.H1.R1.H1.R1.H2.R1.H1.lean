import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28573 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543830572) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 8633995055385167888428) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1044931879700398088) (lf 1663051) (lf 1663051)) (lf 132507192058063)) (node (node (lf 614411) (lf 837753097467265048) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 8855446063959214129210) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388905489) (lf 747682203089190932) (lf 44535388905489) (lf 44535388905489)) (lf 3195139)) (node (node (lf 10403111059) (lf 1116978477548240924) (lf 10403111059) (lf 10403111059)) (node (lf 1507492) (lf 131954818023496) (lf 1507492) (lf 1507492)) (node (lf 1794139) (lf 7453205266386399789082) (lf 1794139) (lf 1794139)) (lf 3473723)) (node (node (lf 18143888236565) (lf 1080963973643681832) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 127554489851942) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 108863060230186) (lf 1859683) (lf 1859683)) (lf 3359091))) (node (node (node (lf 1335435) (lf 12886007872) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 131952938975276) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 130851011411976) (lf 1679437) (lf 1679437)) (lf 132507192074449)) (node (node (lf 112711552835717) (lf 8855211858086892765208) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450159) (lf 112163071557696) (lf 1450159) (lf 1450159)) (node (lf 132506252353741) (lf 127554489204756) (lf 132506252353741) (lf 132506252353741)) (lf 3162383)) (node (node (lf 47832447000599) (lf 8855256896282189807644) (lf 47832447000599) (lf 47832447000599)) (node (lf 136901614297241) (lf 119860995244116) (lf 136901614297241) (lf 136901614297241)) (node (lf 990912328639266970) (lf 91270202834976) (lf 990912328639266970) (lf 990912328639266970)) (lf 3342663)) (node (node (lf 2214846487) (lf 963882476215304232) (lf 2214846487) (lf 2214846487)) (node (lf 954875284611965122) (lf 1044912088490803208) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407277777063) (lf 127556637884486) (lf 131407277777063) (lf 131407277777063)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 1035945571099918422) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732508196) (lf 8265042165009354391606) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724033677) (lf 7305604284502109274124) (lf 114912724033677) (lf 114912724033677)) (lf 974899)) (node (node (lf 1302663) (lf 7527172385566955733016) (lf 1302663) (lf 1302663)) (node (lf 62125695639569) (lf 123158187999296) (lf 62125695639569) (lf 62125695639569)) (node (lf 6107619411) (lf 1044919786011836438) (lf 6107619411) (lf 6107619411)) (lf 3375389)) (node (node (lf 18143619768341) (lf 8855337961075482624028) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581243) (lf 131955757547606) (lf 1581243) (lf 1581243)) (node (lf 53332690001999) (lf 111061412429856) (lf 53332690001999) (lf 53332690001999)) (lf 3359067)) (node (node (lf 35736342732825) (lf 1080983764853276712) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007083520195) (lf 828744803935240200) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093896) (lf 1044949476047454278) (lf 136355080093896) (lf 136355080093896)) (lf 900803497418096664))) (node (node (node (lf 40134926082057) (lf 6715317487938654404632) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 136351656640566) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 1044928581433901068) (lf 6375989319) (lf 6375989319)) (lf 7986667575)) (node (node (lf 5436219409) (lf 8486511163792654336024) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564880016) (lf 112163608428616) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14765695186) (lf 12349259798) (lf 14765695186) (lf 14765695186)) (lf 3195179)) (node (node (lf 50031738740763) (lf 9150666010240467468316) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926222913568) (lf 136354475212896) (lf 175926222913568) (lf 175926222913568)) (node (lf 8265145767599913156766) (lf 96768163708966) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3539303)) (node (node (lf 106113677893777) (lf 9150404810258172526636) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120437257) (lf 8781370829800298774536) (lf 44535120437257) (lf 44535120437257)) (lf 16175177963) (lf 94567328481320)))) (node (node (node (node (lf 548875) (lf 963870384875814966) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 7674728314962298044424) (lf 120410416455883) (lf 120410416455883)) (lf 16040943823)) (node (node (lf 1663115) (lf 954846689523728408) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 136351925076026) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192721) (lf 10334978068) (lf 62128917192721) (lf 62128917192721)) (lf 3482023)) (node (node (lf 14161240211) (lf 7527046286976412385308) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 117661435084876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224209946) (lf 91269800181786) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375425)) (node (node (lf 1279039888305635348) (lf 1116994970222805032) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 42336097181763) (lf 13556949066) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772475619) (lf 127555698294832) (lf 15772475619) (lf 15772475619)) (lf 3539315))) (node (node (node (lf 1597603) (lf 954873081494143048) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 9150666019036560490540) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388872717) (lf 909804095509004300) (lf 44535388872717) (lf 44535388872717)) (lf 132507057856689)) (node (node (lf 7527046280383705464964) (lf 9150404799263056248856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 9150503900445091135552) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 127555160375316) (lf 123709085524113) (lf 123709085524113)) (lf 3293455)) (node (node (lf 84023517438318590189256710) (lf 8855274910680699322396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1116998273120780440) (lf 126458065109076) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14832853197) (lf 7305703374689027883040) (lf 14832853197) (lf 14832853197)) (lf 3178833)) (node (node (lf 10805829787) (lf 1080976068271767592) (lf 10805829787) (lf 10805829787)) (node (lf 954875284410613892) (lf 792708304429285384) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071984270166999238) (lf 127557308973136) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539325))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 9150539923744552026166) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 6125039685380314759180) (lf 130305886822541) (lf 130305886822541)) (lf 13651122103079349665842)) (node (node (lf 1695903) (lf 9150485864056349065240) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 126456722931776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 1044923084546768918) (lf 14295916691) (lf 14295916691)) (lf 3244321)) (node (node (lf 1261025489527685140) (lf 9150548916650155622428) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1532087) (lf 9150666042126304673878) (lf 1532087) (lf 1532087)) (node (lf 123710025195679) (lf 130852622024736) (lf 123710025195679) (lf 123710025195679)) (lf 3490139)) (node (node (lf 53330676293657) (lf 1117015860944044072) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007486173379) (lf 1044917586049024008) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545429098570) (lf 15570911306) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1008889888475185176))) (node (node (node (lf 84122371432581) (lf 7526974227183351070744) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 9150449853951027707962) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 909828289194442764) (lf 14966989007) (lf 14966989007)) (lf 25233924212)) (node (node (lf 14026940557) (lf 131951596797976) (lf 14026940557) (lf 14026940557)) (node (lf 1499315) (lf 8043735289215570313288) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 108861718052886) (lf 1761367) (lf 1761367)) (lf 3457325)) (node (node (lf 120407194837147) (lf 918828887084204072) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288670369) (lf 131956831289446) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556818464) (lf 127555698212902) (lf 193520556818464) (lf 193520556818464)) (lf 3457387)) (node (node (lf 123705863905425) (lf 7527136367765052981292) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455614601) (lf 1044925282630533128) (lf 114912455614601) (lf 114912455614601)) (lf 16175177901) (lf 109960223064104)))) (node (node (node (node (lf 1138821) (lf 12214951990) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 119858310889516) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 1044943974328483848) (lf 129207314784459) (lf 129207314784459)) (lf 8855513644349823500462)) (node (node (lf 81000833945388945089052676) (lf 10200875032) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 9150666026733141884986) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573325) (lf 891800691847462932) (lf 123709085573325) (lf 123709085573325)) (lf 3178761)) (node (node (lf 46731190542357) (lf 94568469331996) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639127) (lf 9150593979034708475980) (lf 12416639127) (lf 12416639127)) (node (lf 122610379350171) (lf 127555698114586) (lf 122610379350171) (lf 122610379350171)) (lf 3506497)) (node (node (lf 121506572230797) (lf 12885426216) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953832472922519257092) (lf 6051162634893771505672) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15772442787) (lf 114361021104176) (lf 15772442787) (lf 15772442787)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 13422362635) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 7379562420672666271798) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301387) (lf 6272568601973985820684) (lf 121510062301387) (lf 121510062301387)) (lf 1085498367919587504)) (node (node (lf 1187979) (lf 9150422813661565763608) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8855392024062220468288) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 13153894420) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162391)) (node (node (lf 118208171532435) (lf 105563585773596) (lf 118208171532435) (lf 118208171532435)) (node (lf 172627285393434) (lf 9150621005030519259220) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101304989) (lf 12349341728) (lf 15101304989) (lf 15101304989)) (lf 3391829)) (node (node (lf 10671579287) (lf 1053958868151468072) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 9126969352) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 111063828348996) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 117656804573195))) (node (node (node (lf 188423) (lf 16643981319) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 9150548930943806783542) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 87970325725196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15168323762)) (node (node (lf 1140957193) (lf 8855355973274968883224) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 9150620994035402981440) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 6272640665065582018582) (lf 14698569923) (lf 14698569923)) (lf 3211559)) (node (node (lf 101715631349897) (lf 8855446047466539712540) (lf 101715631349897) (lf 101715631349897)) (node (lf 1499295) (lf 126458467762266) (lf 1499295) (lf 1499295)) (node (lf 15101321375) (lf 1044928583044513828) (lf 15101321375) (lf 15101321375)) (lf 3375457)) (node (node (lf 106113677910173) (lf 16643981352) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486430125394151096454) (lf 84671522357256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962059) (lf 15973810286) (lf 131407411962059) (lf 131407411962059)) (lf 1080947482513244184))) (node (node (node (lf 684626317392527492) (lf 8264843990133075312664) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 8265042167208377647162) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1044942875085275148) (lf 16040714443) (lf 16040714443)) (lf 16712007864)) (node (node (lf 11879587985) (lf 8855491081263790243864) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 117661166649416) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 122055857782806) (lf 122609976631495) (lf 122609976631495)) (lf 3309873)) (node (node (lf 102815008776339) (lf 11543085096) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033746499) (lf 9150639029324633423974) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212065) (lf 111061815083046) (lf 123710025212065) (lf 123710025212065)) (lf 3342703)) (node (node (lf 8264866511433774596240) (lf 105564659515436) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 128106595131529) (lf 7453232278088559411208) (lf 128106595131529) (lf 128106595131529)) (lf 62129856929895) (lf 123154362794024)))) (node (node (node (node (lf 1204359) (lf 981886982677020730) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 8855446056262632734764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 8191291192222633558024) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 202317723713584)) (node (node (lf 112710479126669) (lf 1116976278524985368) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 8043681241621995257920) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 765702099425329172) (lf 132506252353743) (lf 132506252353743)) (lf 3178765)) (node (node (lf 10182981044251920580612) (lf 7084369465202851627036) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 9150621000632472748108) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 15570518042) (lf 120410684874907) (lf 120410684874907)) (lf 3162439)) (node (node (lf 120956816408716) (lf 981894675969933352) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747322053) (lf 7231754255613330292744) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 936856486981271620) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 1117004867103031372) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 9150449851752004452406) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 7674521151578461880332) (lf 130305886871749) (lf 130305886871749)) (lf 974965)) (node (node (lf 1695889) (lf 8486367048604578218008) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 8265123235300205346880) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609772716176) (lf 13556596756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3326231)) (node (node (lf 7896026202252887867526) (lf 7527172387765978988572) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550758555) (lf 9150566962934502342742) (lf 12550758555) (lf 12550758555)) (node (lf 8265136760400524181660) (lf 7674737335355692335136) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3539285)) (node (node (lf 14966579351) (lf 1053959967663112232) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 5903633718300100444168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 122058944790596) (lf 136905372803273) (lf 136905372803273)) (lf 83572212170776))) (node (node (node (lf 1237127) (lf 1080990363466727526) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 9150593966940080570422) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 6494001588452941152268) (lf 5436465223) (lf 5436465223)) (lf 8121147479)) (node (node (lf 2214731785) (lf 119856968712216) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 7822338331533634011208) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531287650685304900) (lf 6494019608349008805910) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3408169)) (node (node (lf 101165338640520) (lf 136349911810076) (lf 101165338640520) (lf 101165338640520)) (node (lf 21475369008) (lf 9150666044325327929434) (lf 21475369008) (lf 21475369008)) (node (lf 14967070927) (lf 107763145932836) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 123708011454623) (lf 1117024657037197352) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 7305631303900850290696) (lf 1646665) (lf 1646665)) (lf 1071986469458690218) (lf 837755301926486044))) (node (node (node (lf 900803498022609030) (lf 8855139800492854706200) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292645) (lf 9150503897146556252218) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 747680004065902612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1958111)) (node (node (lf 1204243) (lf 864776894657396764) (lf 1204243) (lf 1204243)) (node (lf 12416606373) (lf 123158724870216) (lf 12416606373) (lf 12416606373)) (node (lf 122060220809366) (lf 6125039693076896153626) (lf 122060220809366) (lf 122060220809366)) (lf 3522871)) (node (node (lf 8043618172539944263818) (lf 963870381587218472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235326147) (lf 747685506925772832) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095008) (lf 828759099868315690) (lf 123709958095008) (lf 123709958095008)) (lf 3457393)) (node (node (lf 8265006124671490523280) (lf 8043681230626878980140) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8560226109437932765320) (lf 6494019600652427411464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175194347) (lf 136348502523944))))) (node (node (node (node (node (lf 286725) (lf 1080958477629521964) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 116559775957036) (lf 3422871587) (lf 3422871587)) (node (lf 58829979623499) (lf 12349145096) (lf 58829979623499) (lf 58829979623499)) (lf 16175194319)) (node (node (lf 1155211) (lf 864774695634141208) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 9150593969139103825978) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 882790193923571732) (lf 62128917192781) (lf 62128917192781)) (lf 3227907)) (node (node (lf 12013723795) (lf 6715389547731715719196) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 7674566195271317061658) (lf 52232909840411) (lf 52232909840411)) (lf 3506491)) (node (node (lf 18143888236557) (lf 1116992771199516712) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 936845487368699952) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 111062083518506) (lf 7181492323) (lf 7181492323)) (lf 3391859))) (node (node (node (lf 1597579) (lf 1035933476472012864) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 136350985551916) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 747674506507747340) (lf 44535388921925) (lf 44535388921925)) (lf 132507192074417)) (node (node (lf 112711552966797) (lf 9150359763266782461976) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 8486421113790339317824) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 792726996127137812) (lf 123709085556881) (lf 123709085556881)) (lf 3211535)) (node (node (lf 47832446984211) (lf 9150404801462079504412) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526425) (lf 9150566961834990714964) (lf 12953526425) (lf 12953526425)) (node (lf 999919527894007962) (lf 1044926383752790048) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195211)) (node (node (lf 2080595991) (lf 1008918473160097832) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 693629111150739464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608413863) (lf 936859785516154954) (lf 128108608413863) (lf 128108608413863)) (lf 3441021))) (node (node (node (lf 13221568645) (lf 1080981567373705302) (lf 13221568645) (lf 13221568645)) (node (lf 1333091880732491784) (lf 109963377180726) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510062301325) (lf 7453178237092054122508) (lf 121510062301325) (lf 121510062301325)) (lf 811091)) (node (node (lf 1433735) (lf 8265042148516679974936) (lf 1433735) (lf 1433735)) (node (lf 62126769446929) (lf 8486511185782886891584) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 828750302432985110) (lf 14430150867) (lf 14430150867)) (lf 3391773)) (node (node (lf 13745439023113) (lf 112160655638556) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581239) (lf 136353804124246) (lf 1581239) (lf 1581239)) (node (lf 105784551419033653416149022) (lf 114359947362336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391835)) (node (node (lf 53328528777241) (lf 1117012562409111592) (lf 53328528777241) (lf 53328528777241)) (node (lf 118211393167559) (lf 7305586267904576503816) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465800) (lf 122059079008326) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 918817895927611416))) (node (node (node (lf 79790579942186610048679940) (lf 6862891440528599253016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913991695816810634) (lf 9150620988537844842550) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 96766418878476) (lf 7449731143) (lf 7449731143)) (lf 206716307161204)) (node (node (lf 9731940489) (lf 8855446045267516456984) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564863632) (lf 8486421118188385828936) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14295908548) (lf 7453367393773962166294) (lf 14295908548) (lf 14295908548)) (lf 3244331)) (node (node (lf 50031738707987) (lf 819749693805658152) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526449) (lf 8855473106447699329120) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 1044931881713664038) (lf 1843297) (lf 1843297)) (lf 3359083)) (node (node (lf 123705863938193) (lf 7084387488397454164012) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912455614661) (lf 6272631650169745866760) (lf 114912455614661) (lf 114912455614661)) (lf 15906726093) (lf 100064618266664)))) (node (node (node (node (lf 548899) (lf 981884783385329718) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 117659287601196) (lf 12013838499) (lf 12013838499)) (node (lf 129206509478091) (lf 107761266884616) (lf 129206509478091) (lf 129206509478091)) (lf 16040943791)) (node (node (lf 1155085) (lf 963853888912687128) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 8855473085556978401338) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553310987325458780586000) (lf 747685501624123412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3514795)) (node (node (lf 945853788618670227) (lf 7822194192156302082076) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107957927) (lf 9150548943038434689100) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 1044926383350136858) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408193)) (node (node (lf 1279039888305635340) (lf 918839882200645672) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 46734412128323) (lf 630578715964833800) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007363) (lf 107763951239216) (lf 15504007363) (lf 15504007363)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 1008916276754251848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 102266795671606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104516) (lf 936825693675880460) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507057660081)) (node (node (lf 7527046286980976582794) (lf 7379535382582227583000) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433767) (lf 7896161332227578953792) (lf 1433767) (lf 1433767)) (node (lf 132505178546321) (lf 1507348) (lf 132505178546321) (lf 132505178546321)) (lf 3326223)) (node (node (lf 84023517546408279781031942) (lf 9150422815860589019164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 128657088397396) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 96767761055776) (lf 14832853149) (lf 14832853149)) (lf 3244369)) (node (node (lf 10805829783) (lf 1117004865827602472) (lf 10805829783) (lf 10805829783)) (node (lf 954875284611965060) (lf 101164196724744) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1071984270166999206) (lf 1900728) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3383707))) (node (node (node (lf 882795696314450053) (lf 1035951068658057312) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 58827831861283) (lf 8043744286519220420662) (lf 58827831861283) (lf 58827831861283)) (node (lf 8117504253868195217548) (lf 7231844329804901122060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859795)) (node (node (lf 1695919) (lf 8265060162915189489688) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 128655746220096) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698602707) (lf 6272631657866327261206) (lf 14698602707) (lf 14698602707)) (lf 3277089)) (node (node (lf 1261025489527685128) (lf 9150566931048665137180) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1532079) (lf 123159932829786) (lf 1532079) (lf 1532079)) (node (lf 123710025162959) (lf 91270471270436) (lf 123710025162959) (lf 123710025162959)) (lf 3539291)) (node (node (lf 87045020344130017658339344) (lf 15435874344) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127008023044291) (lf 8781325793804024987656) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 122059750096976) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 10201653272))) (node (node (node (lf 110510650499205) (lf 7822122132363240767512) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131685) (lf 7527172404258653405242) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 936849886958714892) (lf 16040730831) (lf 16040730831)) (lf 2040040)) (node (node (lf 10805715081) (lf 136349643374616) (lf 10805715081) (lf 10805715081)) (node (lf 1532083) (lf 116561655005256) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 7674755344256643710998) (lf 52232641372183) (lf 52232641372183)) (lf 3178801)) (node (node (lf 102814874558611) (lf 954857684640038952) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115221553312) (lf 136354877866086) (lf 106115221553312) (lf 106115221553312)) (node (lf 1585320401457250336) (lf 107763280150566) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162479)) (node (node (lf 123708011454617) (lf 7822284272944942678060) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595147913) (lf 6272640657369000624136) (lf 128106595147913) (lf 128106595147913)) (lf 15906480301) (lf 112159246352424)))) (node (node (node (node (lf 1204357) (lf 1116992772206690358) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 8855419034664868462636) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 7674755336560062316552) (lf 120410416439491) (lf 120410416439491)) (lf 1974385)) (node (node (lf 81000834017446539126980612) (lf 1035911484024356888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7527172407557188288576) (lf 1433647) (lf 1433647)) (node (lf 132505178595533) (lf 936836688792256532) (lf 132505178595533) (lf 132505178595533)) (lf 3211529)) (node (node (lf 46730922074117) (lf 8486276978811053899804) (lf 46730922074117) (lf 46730922074117)) (node (lf 12282388647) (lf 126457528238156) (lf 12282388647) (lf 12282388647)) (node (lf 122610245066955) (lf 107762474844186) (lf 122610245066955) (lf 122610245066955)) (lf 3522881)) (node (node (lf 87971467575436) (lf 1116998268757737512) (lf 87971467575436) (lf 87971467575436)) (node (lf 112713432342723) (lf 6124949611188743929864) (lf 112713432342723) (lf 112713432342723)) (node (lf 1053968771877191842) (lf 122057602613296) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 13422911560) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 7527136373262611120182) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 6493929530858903093260) (lf 130306155323595) (lf 130306155323595)) (lf 1085498367919390896)) (node (node (lf 1187975) (lf 7379562404179991855128) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 8043744292016778559552) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855378520966094717072) (lf 127556502716436) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3211543)) (node (node (lf 118209782145171) (lf 8486367050803601473564) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 8855491114249139077204) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 7305793446681575456800) (lf 14832804045) (lf 14832804045)) (lf 3424597)) (node (node (lf 1302683) (lf 1117009263874179112) (lf 1302683) (lf 1302683)) (node (lf 56630687883331) (lf 127552475791368) (lf 56630687883331) (lf 56630687883331)) (node (lf 136905372803303) (lf 1044946177378304068) (lf 136905372803303) (lf 136905372803303)) (lf 702645113813434392))) (node (node (node (lf 319495) (lf 16644104312) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 119858981978166) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898083468) (lf 90169349013516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 991349)) (node (node (lf 2214731789) (lf 116558433779736) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 8855491103254022799424) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 6494001593950499291158) (lf 14698569875) (lf 14698569875)) (lf 3227943)) (node (node (lf 828750302635278472) (lf 9150593952646429409308) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864793395251757214) (lf 131956025983066) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 122610245099727) (lf 96768029491236) (lf 122610245099727) (lf 122610245099727)) (lf 3408225)) (node (node (lf 123705863954589) (lf 1117019159478976552) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466154191170060422) (lf 6272613635771236352008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131407411962027) (lf 1116976279532273688))) (node (node (node (lf 7379382255801213173892) (lf 85772107743256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351106279510458404) (lf 109963645616186) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 108861046964236) (lf 14966972615) (lf 14966972615)) (lf 3113076)) (node (node (lf 14027071633) (lf 9150638986443679940632) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 8265123239698251857992) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 15570485270) (lf 118211661586583) (lf 118211661586583)) (lf 3359031)) (node (node (lf 120409073868947) (lf 1116987273641295912) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 9150666050922397696102) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 114360350015526) (lf 123710025113761) (lf 123710025113761)) (lf 3375473)) (node (node (lf 8265006124671624773784) (lf 9150449846254446313516) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 128107132035209) (lf 91268592222216) (lf 128107132035209) (lf 128107132035209)) (lf 110620845065368920025317422) (lf 1105960)))) (node (node (node (node (lf 1335431) (lf 1053944576715079738) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 9150593961442522431532) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 1044949471886704648) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 202317723467824)) (node (node (lf 112711552868493) (lf 7084324427007554584600) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 8265042170506912530496) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 792723697592205332) (lf 123709085556937) (lf 123709085556937)) (lf 3195149)) (node (node (lf 1237015) (lf 7379517370382741323804) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 9150666036628746534988) (lf 12416639129) (lf 12416639129)) (node (lf 999920078253867210) (lf 7305649331493499338784) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211591)) (node (node (lf 120957017759884) (lf 13422362664) (lf 120957017759884) (lf 120957017759884)) (node (lf 112713432342661) (lf 7453115184498247565320) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777123) (lf 13154844740) (lf 131407277777123) (lf 131407277777123)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 1117009265149542484) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 7527172402059630149686) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 82472767504396) (lf 112713566560397) (lf 112713566560397)) (lf 958563)) (node (node (lf 1302667) (lf 8633941001194523066392) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 119859653066816) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 13959299092) (lf 1728595) (lf 1728595)) (lf 3490073)) (node (node (lf 7896026205551489900678) (lf 7822320292945868685340) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 102816283967642) (lf 123159664394326) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 108862389141536) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 1826975) (lf 1080981565829988392) (lf 1826975) (lf 1826975)) (node (lf 98531217821735768159698950) (lf 6124994647185017716744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465800) (lf 15570862148) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 774702707851493400))) (node (node (node (lf 1368199) (lf 1117024658312331376) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 126456051843126) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 1044926382410612748) (lf 5302214727) (lf 5302214727)) (lf 8121147447)) (node (node (lf 3288473609) (lf 8855419023669752184856) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 7896125307828606435400) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531287650685304852) (lf 93468555034646) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3424553)) (node (node (lf 101165808427144) (lf 8855473069064303984668) (lf 101165808427144) (lf 101165808427144)) (node (lf 21475368992) (lf 126458870415456) (lf 21475368992) (lf 21475368992)) (node (lf 14967070879) (lf 114360215797796) (lf 14967070879) (lf 14967070879)) (lf 3359079)) (node (node (lf 88521223381137) (lf 7379517379178834346028) (lf 88521223381137) (lf 88521223381137)) (node (lf 44535120453701) (lf 7453205256490795139080) (lf 44535120453701) (lf 44535120453701)) (lf 1071986469458493610) (lf 900805696441352220))) (node (node (node (lf 106507) (lf 9150287705672744402968) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 9150539925943575281722) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 101165136265236) (lf 1712209) (lf 1712209)) (lf 1949918)) (node (node (lf 1543675923) (lf 900805692213231644) (lf 1543675923) (lf 1543675923)) (node (lf 12349489316) (lf 8855446071655795523656) (lf 12349489316) (lf 12349489316)) (node (lf 118211594469526) (lf 828750302701420570) (lf 118211594469526) (lf 118211594469526)) (lf 3359035)) (node (node (lf 8043618171440365453450) (lf 1008906378532012072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 792721503199559712) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 96768432144426) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3482023)) (node (node (lf 1335331) (lf 109962706092076) (lf 1335331) (lf 1335331)) (node (lf 1044945627757707400) (lf 93467615510536) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507192090831) (lf 900814492534374444))))) (node (node (node (node (node (lf 548869) (lf 864791193073483830) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 8486457131592242069548) (lf 6644097059) (lf 6644097059)) (node (lf 58829979607107) (lf 127555697967112) (lf 58829979607107) (lf 58829979607107)) (lf 16175194287)) (node (node (lf 1269899) (lf 900803493189976088) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 126456320278586) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 891797393312530452) (lf 62128917192777) (lf 62128917192777)) (lf 3318163)) (node (node (lf 14161207443) (lf 6862963500321660567580) (lf 14161207443) (lf 14161207443)) (node (lf 1396180759362289702) (lf 116561923440716) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1558297154224275530) (lf 87971265249306) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522875)) (node (node (lf 15944730714125) (lf 900822184887795752) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 11812118576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024035) (lf 15570649130) (lf 6913024035) (lf 6913024035)) (lf 3424627))) (node (node (node (lf 1335443) (lf 1116998270033264704) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 9150620983040286703660) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 882782497342128140) (lf 44535388921869) (lf 44535388921869)) (lf 132507191877809)) (node (node (lf 6346382602072256233604) (lf 100065759117336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 8633995066380284166208) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 11408850964) (lf 132505178579089) (lf 132505178579089)) (lf 3244303)) (node (node (lf 47832447049751) (lf 7379535384781250838556) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711688377) (lf 123159530176596) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 7305676353091263610912) (lf 15101305051) (lf 15101305051)) (lf 3457357)) (node (node (lf 6375596059) (lf 13690830888) (lf 6375596059) (lf 6375596059)) (node (lf 918844288368394372) (lf 720650709317615624) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143526599) (lf 13557497930) (lf 131407143526599) (lf 131407143526599)) (lf 3473789))) (node (node (node (lf 11074117765) (lf 1117010364392734806) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 7674539165976971395084) (lf 130306155323533) (lf 130306155323533)) (lf 811059)) (node (node (lf 1695879) (lf 109961363914776) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 8855446067257749012544) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 7305631311597431685142) (lf 14698586323) (lf 14698586323)) (lf 3440925)) (node (node (lf 18143619768329) (lf 8633995046589074866204) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581231) (lf 9150621006130030886998) (lf 1581231) (lf 1581231)) (node (lf 123710025195735) (lf 122056528871456) (lf 123710025195735) (lf 123710025195735)) (lf 3440987)) (node (node (lf 53328528777233) (lf 15033172008) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007486189767) (lf 7453160220494521352200) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355549880520) (lf 15570878534) (lf 136355549880520) (lf 136355549880520)) (lf 954846692946640920))) (node (node (node (lf 79791760533807327459983364) (lf 7084252369413516525592) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913990596238000266) (lf 9150666024534118629430) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 1044931879968833548) (lf 14027448523) (lf 14027448523)) (lf 206716307161204)) (node (node (lf 10805715085) (lf 126454038577176) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 8633995070778330677320) (lf 1466419) (lf 1466419)) (node (lf 120960574963908) (lf 7674728322658879438870) (lf 120960574963908) (lf 120960574963908)) (lf 3309867)) (node (node (lf 85231410240267290920763402) (lf 837764092583575592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526433) (lf 9150621011627589025888) (lf 12953526433) (lf 12953526433)) (node (lf 53332689952801) (lf 909828290939273254) (lf 53332689952801) (lf 53332689952801)) (lf 3391851)) (node (node (lf 123708011454621) (lf 7379535393577343860780) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595147973) (lf 6493992579054663139336) (lf 128106595147973) (lf 128106595147973)) (lf 15906726061) (lf 100064886702120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884783653765174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 8855401020266358947884) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 1044942874816839688) (lf 120410282221763) (lf 120410282221763)) (lf 16040911055)) (node (node (lf 42334217805837) (lf 981868287690604568) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 9150620990736868098106) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298454544) (lf 101165807435796) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3547567)) (node (node (lf 46730922074131) (lf 7895981168451274506268) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957911) (lf 119860458373196) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350227) (lf 6494019610548032061466) (lf 122610379350227) (lf 122610379350227)) (lf 3440961)) (node (node (lf 88521223397517) (lf 954868679756480552) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 5682227753418909384712) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 108863462883376) (lf 15504007331) (lf 15504007331)) (lf 3408249))) (node (node (node (lf 1089541) (lf 13422362631) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 8855274924974350483510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 9395404812) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132506789224625)) (node (node (lf 7527046286980775231620) (lf 102264782405656) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 8043735284817523802176) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 909834881834975252) (lf 132506252353681) (lf 132506252353681)) (lf 3195157)) (node (node (lf 87421443301523) (lf 7379562406379015110684) (lf 87421443301523) (lf 87421443301523)) (node (lf 32439015923739) (lf 131955623329876) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 1044931881311010848) (lf 15101305045) (lf 15101305045)) (lf 3342673)) (node (node (lf 1319071) (lf 981901273039798312) (lf 1319071) (lf 1319071)) (node (lf 47833655337027) (lf 882780298318872584) (lf 47833655337027) (lf 47833655337027)) (node (lf 1044962122311188646) (lf 108864805060676) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 83571943604235))) (node (node (node (lf 1105927) (lf 1117015862219309152) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 117659958689846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 7305631306099873546252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1859763)) (node (node (lf 7600842271574581133446) (lf 112160387203096) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 131954281152576) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 6493992586751244533782) (lf 14430134467) (lf 14430134467)) (lf 3195173)) (node (node (lf 101715631349911) (lf 123155772080156) (lf 101715631349911) (lf 101715631349911)) (node (lf 1532063) (lf 8855446081551400173658) (lf 1532063) (lf 1532063)) (node (lf 15101321431) (lf 1044926384021225508) (lf 15101321431) (lf 15101321431)) (lf 3318163)) (node (node (lf 87046200935750735069642768) (lf 15704342568) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127008023109831) (lf 5903651732698609958920) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 15570960464) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 10201686040))) (node (node (node (lf 110511187370117) (lf 7895909108658213191704) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131661) (lf 7822320309438543102010) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 12349177868) (lf 13893198023) (lf 13893198023)) (lf 16712007864)) (node (node (lf 11879456905) (lf 8855473066865280729112) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 8486457146985404858440) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 111060741341206) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211569)) (node (node (lf 120407060603027) (lf 963864884028997672) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 136355146301546) (lf 1597507) (lf 1597507)) (node (lf 193520556703776) (lf 108862791794726) (lf 193520556703776) (lf 193520556703776)) (lf 3285391)) (node (node (lf 123708011454609) (lf 8043645201829859950636) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035269) (lf 6494001586253917896712) (lf 128107132035269) (lf 128107132035269)) (lf 1080994218401956012) (lf 117656804573224)))) (node (node (node (node (lf 1335429) (lf 1116992772475125814) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 9150566939844758159404) (lf 12013887651) (lf 12013887651)) (node (lf 129207314800843) (lf 111059801817096) (lf 129207314800843) (lf 129207314800843)) (lf 62129856716849)) (node (node (lf 95117487743109) (lf 1053925882802274328) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 7822320312737077985344) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 10737680404) (lf 123709085573321) (lf 123709085573321)) (lf 3227913)) (node (node (lf 10182728842672787832836) (lf 8855211860285916020764) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388631) (lf 128656551526476) (lf 12282388631) (lf 12282388631)) (node (lf 122610245066907) (lf 1044942876024799258) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 120957017759898) (lf 918844280247222312) (lf 120957017759898) (lf 120957017759898)) (node (lf 117111478853827) (lf 6272523563778688778248) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 15570698288) (lf 1892455) (lf 1892455)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 1080973871060746312) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 8265006136212335362102) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 7231799293808627335180) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367650955440)) (node (node (lf 1302673) (lf 7527136356769936703512) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 117660629778496) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609906966672) (lf 13288128532) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227927)) (node (node (lf 6715326495144419672198) (lf 8855301932278463594524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824107) (lf 9150639019429028773972) (lf 12550824107) (lf 12550824107)) (node (lf 14832803997) (lf 107762877497376) (lf 14832803997) (lf 14832803997)) (lf 3473749)) (node (node (lf 14966579355) (lf 981902372551442472) (lf 14966579355) (lf 14966579355)) (node (lf 56630687948871) (lf 1071931485487005704) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 114362363281476) (lf 132506789404873) (lf 132506789404873)) (lf 702645114081869848))) (node (node (node (lf 581639) (lf 16643981323) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 9150566945342316298294) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 1044925282898968588) (lf 1695823) (lf 1695823)) (lf 958549)) (node (node (lf 3288473613) (lf 9150539907251877609496) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 9150639008433912496192) (lf 132504104607917) (lf 132504104607917)) (node (lf 8043744303020015894674) (lf 91269531746326) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3309863)) (node (node (lf 87971199107208) (lf 126454307012636) (lf 87971199107208) (lf 87971199107208)) (node (lf 1581121) (lf 136354072559706) (lf 1581121) (lf 1581121)) (node (lf 14967070935) (lf 1044931881579446308) (lf 14967070935) (lf 14967070935)) (lf 3440993)) (node (node (lf 106113677910169) (lf 1080992560946429992) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486466157489772093574) (lf 6493974564656153624584) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 129207851638955) (lf 1116976279800709144))) (node (node (node (lf 900799099506311300) (lf 8486204919017992585240) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351106279510458380) (lf 8855337977568157040698) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 122055186694156) (lf 16040714439) (lf 16040714439)) (lf 1941725)) (node (node (lf 14027202705) (lf 9150666008041444212760) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 130851950936086) (lf 122609976533143) (lf 122609976533143)) (lf 3408183)) (node (node (lf 6862900449933387776138) (lf 900819985864507432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 792716005641420822) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 122056931524646) (lf 123709890896033) (lf 123709890896033)) (lf 3408241)) (node (node (lf 8265006124671624773776) (lf 7527172396562072010796) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1044949476249747652) (lf 1044926382142177288) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13503521126143398363182) (lf 126452897726504)))) (node (node (node (node (lf 1597575) (lf 900825487650652224) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 126455380754476) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058124478226456714) (lf 122054918258696) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192107241)) (node (node (lf 95118293049477) (lf 8264916047727113371672) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 109964048269376) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579145) (lf 11006148628) (lf 132505178579145) (lf 132505178579145)) (lf 3244301)) (node (node (lf 47830433718291) (lf 8264961085922410414108) (lf 47830433718291) (lf 47830433718291)) (node (lf 16711622839) (lf 117661971955796) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 90170691190816) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227975)) (node (node (lf 1302559) (lf 1080973869248479272) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 7674476113383164837896) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643271) (lf 127556503666756) (lf 128108608643271) (lf 128108608643271)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 1008923973335646294) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 7822320307239519846454) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301381) (lf 6125012663782550487052) (lf 121510062301381) (lf 121510062301381)) (lf 958547)) (node (node (lf 1433739) (lf 8855301930079440338968) (lf 1433739) (lf 1433739)) (node (lf 62125695672337) (lf 8855419045659984740416) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 1900564) (lf 5839167571) (lf 5839167571)) (lf 3522841)) (node (node (lf 7896026205551422750854) (lf 8043681221830785957916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953542831) (lf 126458199326806) (lf 12953542831) (lf 12953542831)) (node (lf 53332690034775) (lf 1044943975939096608) (lf 53332690034775) (lf 53332690034775)) (lf 3424599)) (node (node (lf 1318945) (lf 1117010363385823272) (lf 1318945) (lf 1318945)) (node (lf 113812943986883) (lf 6272568599774962565128) (lf 113812943986883) (lf 113812943986883)) (node (lf 136355549880550) (lf 130855037943876) (lf 136355549880550) (lf 136355549880550)) (lf 819738704125280280))) (node (node (node (lf 1630343) (lf 702645107438092312) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 128655075131446) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 7453250294686092181516) (lf 6375989323) (lf 6375989323)) (lf 7986798679)) (node (node (lf 5435957257) (lf 9150566928849641881624) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564880044) (lf 8043699260418551283784) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510330785989) (lf 96767089967126) (lf 121510330785989) (lf 121510330785989)) (lf 3457321)) (node (node (lf 1269787) (lf 9150620974244193681436) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 128657893703776) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967038159) (lf 15570599972) (lf 14967038159) (lf 14967038159)) (lf 3408231)) (node (node (lf 106113677893785) (lf 100067101294636) (lf 106113677893785) (lf 106113677893785)) (node (lf 40136939708425) (lf 87970057289736) (lf 40136939708425) (lf 40136939708425)) (lf 1062978719843958954) (lf 963856091224653852))) (node (node (node (lf 221195) (lf 774702701744554008) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 9150566947541339553850) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 10066509844) (lf 53331750395977) (lf 53331750395977)) (lf 3162371)) (node (node (lf 1812111379) (lf 1008892084880736284) (lf 1812111379) (lf 1812111379)) (node (lf 1507506) (lf 126457259802696) (lf 1507506) (lf 1507506)) (node (lf 122060220711062) (lf 7231844337501482516506) (lf 122060220711062) (lf 122060220711062)) (lf 3391803)) (node (node (lf 8043618172539877081226) (lf 12214255656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 101165808132128) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 1044931881982099498) (lf 123709957996704) (lf 123709957996704)) (lf 3506545)) (node (node (lf 2617548835) (lf 8855337969871575646252) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249747592) (lf 96766150443016) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132507192090799) (lf 900814492802809900))))) (node (node (node (node (node (lf 286731) (lf 954863185621057590) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 8855392013067104190508) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 7453367386077380771848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040943847)) (node (node (lf 1400971) (lf 918817891967893528) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 131953878499386) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 936833390257324052) (lf 53331750363153) (lf 53331750363153)) (lf 3449251)) (node (node (lf 12013756563) (lf 7084324429206577840156) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362289686) (lf 9150539935839179931724) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1558297154224275482) (lf 1044923084815204378) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3350935)) (node (node (lf 18143888187405) (lf 12482723880) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 127555160940592) (lf 1613893) (lf 1613893)) (node (lf 7181459523) (lf 12349472816) (lf 7181459523) (lf 7181459523)) (lf 3506547))) (node (node (node (lf 1597587) (lf 918844284475113544) (lf 1597587) (lf 1597587)) (node (lf 30239724199971) (lf 8855491092258906521644) (lf 30239724199971) (lf 30239724199971)) (node (lf 42336231399437) (lf 891789696731086860) (lf 42336231399437) (lf 42336231399437)) (lf 132507057856721)) (node (node (lf 7526974222789667537028) (lf 8855256894083166552088) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433771) (lf 8855355995265201438784) (lf 1433771) (lf 1433771)) (node (lf 132506252353737) (lf 11811553300) (lf 132506252353737) (lf 132506252353737)) (lf 3260687)) (node (node (lf 84022336846697872777953286) (lf 102265050841116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622809) (lf 9150593983432754987092) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 93469226123296) (lf 14832853205) (lf 14832853205)) (lf 3490125)) (node (node (lf 6375596055) (lf 1053954470104891432) (lf 6375596055) (lf 6375596055)) (node (lf 954873085387358340) (lf 747672307484491784) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143297191) (lf 13960151120) (lf 131407143297191) (lf 131407143297191)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 1117012563684425818) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 116560447045686) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 84671790792716) (lf 121509793800333) (lf 121509793800333)) (lf 679987)) (node (node (lf 1433759) (lf 8855337958876459368472) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 9150593972437638709312) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 87970996813846) (lf 14295916739) (lf 14295916739)) (lf 3211553)) (node (node (lf 18143619751945) (lf 9150539909450900865052) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581215) (lf 9150639020528540401750) (lf 1581215) (lf 1581215)) (node (lf 15101321435) (lf 15570567200) (lf 15101321435) (lf 15101321435)) (lf 3473755)) (node (node (lf 53330676293661) (lf 1080987063388209192) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023060679) (lf 82472499068936) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076604459) (lf 122059347443786) (lf 61030076604459) (lf 61030076604459)) (lf 963853892201398296))) (node (node (node (lf 79791760605864921497911300) (lf 7379400274593406222360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 7379562422871689527354) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448519) (lf 882806691430170636) (lf 14027448519) (lf 14027448519)) (lf 206716307161204)) (node (node (lf 11879456909) (lf 128653061865496) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 9150503904843137646664) (lf 3959873587) (lf 3959873587)) (node (lf 14765695172) (lf 107762206408726) (lf 14765695172) (lf 14765695172)) (lf 3326251)) (node (node (lf 102815008792731) (lf 864785690750451752) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953460897) (lf 9150666047623862812768) (lf 12953460897) (lf 12953460897)) (node (lf 193520556818512) (lf 12349390886) (lf 193520556818512) (lf 193520556818512)) (lf 3441003)) (node (node (lf 106113677861009) (lf 9150422824656682041388) (lf 106113677861009) (lf 106113677861009)) (node (lf 128107132035271) (lf 90169080578056) (lf 128107132035271) (lf 128107132035271)) (lf 16175177933) (lf 105562176487464)))) (node (node (node (node (lf 1106053) (lf 1008906381149601846) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 9150548925446248644652) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 108860778528776) (lf 129206375243971) (lf 129206375243971)) (lf 16040911023)) (node (node (lf 80999653353768227677749252) (lf 1008889885857480728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 9150639005135377612858) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858317001) (lf 882793492458504212) (lf 114912858317001) (lf 114912858317001)) (lf 3383707)) (node (node (lf 46731190509587) (lf 8264916049926136627228) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639143) (lf 123158993305676) (lf 12416639143) (lf 12416639143)) (node (lf 122610379350219) (lf 12349292570) (lf 122610379350219) (lf 122610379350219)) (lf 3473729)) (node (node (lf 121506840682651) (lf 1008911876090232872) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412128261) (lf 5903588682303826657288) (lf 46734412128261) (lf 46734412128261)) (node (lf 15772442819) (lf 111062486171696) (lf 15772442819) (lf 15772442819)) (lf 3424633))) (node (node (node (lf 872488965) (lf 13422878792) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 9150422830154240180278) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 6051207673089068548108) (lf 114912724082885) (lf 114912724082885)) (lf 1085498367919587536)) (node (node (lf 81605370723245044590002182) (lf 8855274908481676066840) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1958063) (lf 116561118134336) (lf 1958063) (lf 1958063)) (node (lf 8855446076609906966728) (lf 936856480001851412) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3227925)) (node (node (lf 118207768879251) (lf 8265006121918684200988) (lf 118207768879251) (lf 118207768879251)) (node (lf 172627285393450) (lf 136353669906516) (lf 172627285393450) (lf 172627285393450)) (node (lf 15101305037) (lf 891813892027105312) (lf 15101305037) (lf 15101305037)) (lf 3375445)) (node (node (lf 14966595743) (lf 14227767336) (lf 14966595743) (lf 14966595743)) (node (lf 47834058006599) (lf 891787497707831304) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071984270166769830) (lf 1044943978355015748) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 9060024331))) (node (node (node (lf 73735) (lf 16107233392) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 8486466144289054965814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 7674566187574735667212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1728691)) (node (node (lf 1187857) (lf 8633995044390051610648) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 136352327729216) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 90170020102166) (lf 14430134419) (lf 14430134419)) (lf 3162407)) (node (node (lf 101715094462601) (lf 8486511165991677591580) (lf 101715094462601) (lf 101715094462601)) (node (lf 1499311) (lf 9150593986731289870426) (lf 1499311) (lf 1499311)) (node (lf 15101321423) (lf 93469494558756) (lf 15101321423) (lf 15101321423)) (lf 3342687)) (node (node (lf 88521357631641) (lf 16107044904) (lf 88521357631641) (lf 88521357631641)) (node (lf 7896134315035445444742) (lf 6493947543058389352456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407546245323) (lf 15571075166) (lf 131407546245323) (lf 131407546245323)) (lf 1035911486239457304))) (node (node (node (lf 110511187435657) (lf 8043483061248158040088) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 8043681238323460374586) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 107761535320076) (lf 14966972619) (lf 14966972619)) (lf 2039992)) (node (node (lf 14026940553) (lf 9150620972045170425880) (lf 14026940553) (lf 14026940553)) (node (lf 1466515) (lf 8855392028460266979400) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 114359276273686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244337)) (node (node (lf 120409073885339) (lf 1008900880973791272) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 136355548954736) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 1044943976341749798) (lf 123710025212113) (lf 123710025212113)) (lf 3309935)) (node (node (lf 7084274890716363292816) (lf 8265006130714777223212) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 114912455598217) (lf 7231871349203642138632) (lf 114912455598217) (lf 114912455598217)) (lf 1957999) (lf 117657073008680)))) (node (node (node (node (lf 1597573) (lf 918836587893719098) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 123156845821996) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 114358336749576) (lf 129207314768067) (lf 129207314768067)) (lf 202317723713616)) (node (node (lf 95118293082253) (lf 1080947480969150488) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 7896107289032050409536) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595529) (lf 127554086502420) (lf 132505178595529) (lf 132505178595529)) (lf 3326217)) (node (node (lf 83418980732527781374738436) (lf 9150359765465805717532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 828762948696850582) (lf 136353133035596) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245001371) (lf 1044949473094664218) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 990879889489084556) (lf 954873077803057192) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 6493884492663606050824) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 909834889216999492) (lf 61029808136231) (lf 61029808136231)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 1008918475777507404) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 105565330604086) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849541) (lf 7453160222693544607756) (lf 121509793849541) (lf 121509793849541)) (lf 1085497268139327664)) (node (node (lf 1433745) (lf 105563317338136) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 9150548936441364922432) (lf 26941055115281) (lf 26941055115281)) (node (lf 8855446076609906933904) (lf 936859778536783892) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3277079)) (node (node (lf 7895918115861830975622) (lf 9150449837458353291292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824091) (lf 9150666041026793046100) (lf 12550824091) (lf 12550824091)) (node (lf 14832738461) (lf 1044942876427452448) (lf 14832738461) (lf 14832738461)) (lf 3490133)) (node (node (lf 1302679) (lf 14362001448) (lf 1302679) (lf 1302679)) (node (lf 98530627489893313900199942) (lf 5682272789415183171592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 1044949475913236548) (lf 136904835915977) (lf 136904835915977)) (lf 83571943735320))) (node (node (node (lf 1122439) (lf 16644137080) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 123157516910646) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 6272640659568023879692) (lf 5436465227) (lf 5436465227)) (lf 8121147495)) (node (node (lf 5435957261) (lf 117657945423896) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 9150666030031676768320) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 1044926383081701398) (lf 1744981) (lf 1744981)) (lf 3326247)) (node (node (lf 101165808427158) (lf 131951865233436) (lf 101165808427158) (lf 101165808427158)) (node (lf 175926222913568) (lf 9150621008329054142554) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245099679) (lf 127555698196516) (lf 122610245099679) (lf 122610245099679)) (lf 3490145)) (node (node (lf 123705863954585) (lf 1117021358502264872) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486466157489704943750) (lf 828750301493461000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071986469458690250) (lf 819740903416971292))) (node (node (node (lf 900803497552822404) (lf 8633778871607937433624) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1351106279510409228) (lf 112162668904506) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 15570403340) (lf 16040845519) (lf 16040845519)) (lf 1933532)) (node (node (lf 7674638256168252833928) (lf 774704900767809564) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 8486484168583169130568) (lf 12550824083) (lf 12550824083)) (node (lf 122060220809414) (lf 1044957169407737878) (lf 122060220809414) (lf 122060220809414)) (lf 3424567)) (node (node (lf 8043492070650799079562) (lf 918834384642424872) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 909811794976522266) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095056) (lf 15570616358) (lf 123709958095056) (lf 123709958095056)) (lf 3441009)) (node (node (lf 8265006124671624741008) (lf 7822320301741961707564) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 936859236700815496) (lf 8781397851398063046664) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507192090855) (lf 131950455947304)))) (node (node (node (node (lf 1204363) (lf 963875882433953856) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 128654404042796) (lf 11611185315) (lf 11611185315)) (node (lf 8634058124478159274122) (lf 15570370568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192107217)) (node (node (lf 112710479093893) (lf 94568200896536) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 8855337980866691924032) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 11140382740) (lf 114912724066449) (lf 114912724066449)) (lf 3293453)) (node (node (lf 47830836387863) (lf 100066027552796) (lf 47830836387863) (lf 47830836387863)) (node (lf 136902151184567) (lf 9150548947436481200212) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253801626) (lf 7305658338692754096160) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293511)) (node (node (lf 2214846491) (lf 954875276826345512) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 76974940848136) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777095) (lf 13289062470) (lf 131407277777095) (lf 131407277777095)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 14362402902) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 8043681236124437119030) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 7231817308207136849932) (lf 130306155323589) (lf 130306155323589)) (lf 974931)) (node (node (lf 1695883) (lf 9150449835259330035736) (lf 1695883) (lf 1695883)) (node (lf 62126769446953) (lf 9150566950839874437184) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107603027) (lf 15972810772) (lf 6107603027) (lf 6107603027)) (lf 3277083)) (node (node (lf 1253401) (lf 109961632350236) (lf 1253401) (lf 1253401)) (node (lf 12953542815) (lf 128657222615126) (lf 12953542815) (lf 12953542815)) (node (lf 53332690034767) (lf 7674755349754201849888) (lf 53332690034767) (lf 53332690034767)) (lf 3490135)) (node (node (lf 53328528793629) (lf 14630469672) (lf 53328528793629) (lf 53328528793629)) (node (lf 118210990497987) (lf 6493929528659879837704) (lf 118210990497987) (lf 118210990497987)) (node (lf 131957033582792) (lf 114362497499206) (lf 131957033582792) (lf 131957033582792)) (lf 864774700399067160))) (node (node (node (lf 1122313) (lf 6346382606463792283672) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 131953610063926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 93467883945996) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 3288604689) (lf 123155503644696) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 8265060189303468556360) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 120960574963908) (lf 1044931880639922198) (lf 120960574963908) (lf 120960574963908)) (lf 3522857)) (node (node (lf 50031738724379) (lf 9150638988642703196188) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926222913568) (lf 131956428636256) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967038111) (lf 7674638259462424887334) (lf 14967038111) (lf 14967038111)) (lf 3424615)) (node (node (lf 123705863938201) (lf 8855256905078282829868) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535120453641) (lf 1044923083607244808) (lf 44535120453641) (lf 44535120453641)) (lf 1071985919098699946) (lf 1116978478823964700))) (node (node (node (lf 352267) (lf 819738698689347608) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 123157785346106) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 127553415331860) (lf 62127843418185) (lf 62127843418185)) (lf 3187075)) (node (node (lf 1812127763) (lf 10469310492) (lf 1812127763) (lf 1812127763)) (node (lf 1458340) (lf 128656283091016) (lf 1458340) (lf 1458340)) (node (lf 999917328870719638) (lf 7305631313796454940698) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440955)) (node (node (lf 1286173) (lf 1053942375476805672) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 792724801734443046) (lf 15235342531) (lf 15235342531)) (node (lf 123709823778976) (lf 107763548586026) (lf 123709823778976) (lf 123709823778976)) (lf 3539313)) (node (node (lf 2885984291) (lf 112161729380396) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249731208) (lf 8191147077034557440008) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16175194343) (lf 963864887317676076))))))
set_option maxRecDepth 524288 in
private def p28573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c7604e41810e390271dc0871c7538460798e108833022420c40ad810602b2054c083015108c602d82308837022420d423580b608d2119c05b046508de02d823684cf021c133425f810e097a130c08704c1098e04382629be3021c6f84265810e09921e8c05d07a104d602c81348277016409d413d80b204f2039c05700e501e602b8078814f020c05340a581060292055c083015504e602c8138826f016409b407580ae01d26f1c0851bc505de042817682eb02140ba417b810a05ea1e9c05d07a50f5602e83d4879f01741e74e1d86f63872705c0411c153bee1578eb49df3197c6f94ef780b206ac0a681348397072c0314eaf8b1e00aa356c0db0d5a3aba374c77b0dd13bd606d8eae87af01741eb4ef38bca0a32748c0f3096538ce0208e328dab0a5c06a8e9104da1b52778c0fb0282049a777c02707513bb610382229dd70f1c27d4e0180863802774c057008201d2353c4730b6102be35380ae9dcf01040fc4ee5898237da771c0f508d20332770c0e903351c6638c86909dbf1dfc38a871306c11c8e38d879b0e451076044841c9dbb0b5c06646f1815e1bc4094441f8112107a76dc02f01253b1622b804f06e20f7c1dc46ab8d5602ba095c4eb02551a8635080ae9d2b3a5411646eb8dd60b2a3c1c7a10f06192236ac08f1d8a1b5276cc62d05c13b5e34a86ee9dab09a416d4ea1801a02bc75086808dcb1d343724ed38c463822390c7070e413b4631182e08d471a8c0574729815e122c39486a08d9300c402780d903020194356c6ad0229072e36481ca9d4b081c7524ecf809e034404780651d9b1a5434e4ecb898214f42834e8b80b63a2a126c07f04993b2615a83608dfb1e8437e4ec78dca3b163a6869e9d5b020c07382811d593b0e3c7870c9d830a7c11846658cca3afe339878d0f421e7a36ec77b0db93a2e14f8e8a8e871e843a14ebd87ce12ca740c2bf06b11bee37d87ab1d011e3e3c8878e8d531aa405747318f421cc275dc3590d1f1a3c37d4eb9804a004c75bc22305fd1ab6356879b0d253ad623580cc9d6701640db831102691b4e3c586d28d931b2434ac78b0d293abe029823d1d5d04ae02880af0de204aa758c7ab0df53abe01880628d371e6c34d4df38c9219cc6f987809d5b011405246e180fe014c1008ead049e1b4636886cf8f361b82342c0531d5919fe05780910d421e6434c42c781aa09c416340058d9e1b5433f86850d221c7c00246a58d4a02ba002c00500cd1c763c5871c9d5b080411642c9859202ba755c08f1d530b14753c69b0f361bb235bc6b7015d1ad63c586b48de31ad43c586a48d6f1a9c35b812685931aa416486850de1001600283b88d631e643584e8f815e3a3c3484ea58556016c18782308d7f1db435f4ea38f321b3a038c05700e11c663cc87189d431e6c3514179810a05e274fc0b505b53a7635887990d213a6e0e581150d8e3a663cd86ac9d27021c7494e978d0a1b523b2c7a10ec93a5636a80af0d0a1aa2749c2a704c53a46100822a9d1f1e643504e8d80b60aac745c207046101de02b80768ef31864344c6890ef10fbe02183ee9d1303b416f417d810a05f237cc3990a66137a346c68d0df1084e10882130ca138fe29b8e3e9d0f089466a4e858b6e19aa741c1c30ad13a06384835a9cff02642294e7d82be0622343c78f0d0e39ee38683589cf30ac41ac44ed8cba0ec42764e7785d20bf273ac31d0cdd1a2e3ab868b0e220d6a739ce1f00551a3e34787089ce30afc5104e6f841201141114e6d89861382735c7090de71eac3794e6985d60c9c17e4e678e621e843a94e6583b60652731c4c31cc314d42704e5f86460bf272ec2eb05f9396e29486769cb3048418347858f0a192272bc4a50c651b1636287338f221cca72ac0f306d51aee34586ba9ca71d243ac87028e831eac3a04e518b6619aa727c0f105b539362dc866a9c971a1c37b83068e771cbc3d5873a9c9339143284e4785b20b440664e45804a009c2c94e438a6e02640f181969c83085c15482609c7f078404c81969c7b198409084ee9c770a9c12f47558cc6159c25cc78f0f221d52257c4af017212e271cc655097a1362105c20b04120cea71bc33b1c6b021c10482a704c138ce02b80ed00e138c629781ad03e1381e1bd8e069c5f0224236837b083d1bae36787990dd538b623981b909ea1582715c0b9019207c2714c4fb1c291ade3b686b69c4f0f44712c59d0ca1388e17582fa9c4302fc062802a9c3f082c10686509c3b017423683ce9c3711dc0664e198a5e113a70bc64b09f138560d7856083f303ac02b815100e107ce0fc80b503e5384e2f586769c2315cc707c469096d383617080c703e9382e02b80ed00e93826078836905c11ca63cc87289c0f022423684189c0b15d433b4e038ade19da6ffc08906ea37fa1f7c05701de0fbc03a4e0180ae03bc1f780729bff10bc23284189bfb19cc1ac879f0f421c2a6fdc5eb1bf314dc33b4df7880614146fac6730e8237ce3d5879c9be3083c12f427384e637be33986e90ef61e926f6c5eb1bd714bc33b4de98806142a6f3c49509520332333c6530cb2199a6f2c3210cdd378e08481769bc3192c2d685a9055a08c2334c6530cd1377e329865b0ccd377626384c90055376e15d861a9bb30b9c1974dd78a7a13042824dd5844a0902331c6530cc5374e23f84851621) (q (ReplayFast.packedGroup 6 0x40427ddc4cb1f75405e0248f30a02b400c0668085067530962128423184905960b28328a01f194c75fcebf1bbd3d8e15d8dfc9e2f186467ac6890f2505960b282eb201e05940d681f703de14c4337833b010a05ac77b8f62997f3c5c65f814319ea171c66d4cbf994a171c65f50138bbe178c20c4f638696153433d857709fa11ac7b1500f835a07dc0f78531010e153433d85771df6403c808c05d09f9403e0d681f72006153427e900d88ea19ea763c26d1d8d402e1f08ce69d8f023c763824c82cb06b41a987a7016e07da07fc1a301fe0592804c2a106a5401e15082daa00b1d5c3d15003810e0a9c0665001855608c27ffc52b03310cde08383370aaa05f27fec4451fa53fee3278ff98a9a13e27fbc10702f91a0634086929feb1c2c1ad46f180a21bc27f9c04900553fc62c586509fdf06c4080813c9fdb11cc1ea43ab88da0eaa7f5c1b306720a9c1a94fe9867238ea7f3c28505c7039c05442dd85c602dc16e4fe5850e0bfa7f1c5370146066a7f0c36b1e6e15fa7efc4bd09b53f7629885789fb714b433b4fd9899614727ebc5e10ced0eae1bd83d087430e8400b83aa9fab1e24344861a9fa703a405447378e6e1e8a7e8c3270cdd3f3e191866e9f9b149c26284e09f9713142724fc986460c027e3c4c309c53f16253857e9f871e243b485cc9f83095c19d4fbf8a52104428d4fbd8a563eee0b7851c9f731ccc26d4fb7898a146a7dac5250ced3ece2978ef09dbb0b3c76e4fb18c0a180c06681d3095a15ea7d7c60501993b0e761835a83a7078c0e980cc9f5b03c40f74fab855e18427d4c2570bb13e9e17582fe9f4b1c943a34fa385aa18ca7d0c20904c110b6241842c9f3f071c0c54f9d9d963e6e38f87449d2f1bfc38fc78f0cc51c7623484ad01991a961a284710c21001e029871f0e3a3a5c352800704593e6604180e501993e5e29485209e8f011c053477181e63d1a38dc69b0e351c661dc871900cd1ac601b805101a63e5c3b886b10d313e5e0c3808e9f2b16242eb4f938a62066a7c8cd8d1f1f0f746c54f8d85420d8c76c4f8b807e029a7c4c2a30c4a11ac3084f87810a153c2a380cd003205da2a9c5530996146a7c2c1b1020205d27c1c5151bc51b1e04786c703993e0608382eb02e93dfe26585250a8a146a7bec22305da0bf27bdc17502f2042428d4eaf8b223aba7bcc5a50ca13dde31282e09eeb164c3284f738a6a19da7b8c3d707f13dbe2a68576861b0c341bfc37f06fa19427b6c37907453dae23383d09ed31dac3a285049ecf180c33d4f65854203c41b382da9ec701740664f6185d20bea76cc0f51db13d7e23983d69ebb0f941e84f5b86c60b6a7acc57303ed3d5e0dc81349eab178c2ee4f539cd60d627a8c5e31bf13d3e304867a9e9b17847a5c5f90bb518ae31586769e93032c2584f478ae607d27a2c1bb06a53d0e29986769e83179c33b4f3f8bd20a3a79ec33f01993cee14185dd1e73193417e4f37854206ec7714f358bce37e270dc1bb1c351be626186f89e6717ec0664efb836e016477d46c78d361b1a798c379074d386e1578e1a9d2b037c0c380371d293cbe3a087510acd3cb629984e09d2b09b474a4f2b88ce0f3a794c46709613c9e31386769e4b0a1c33b4f2386623ac43ce4f2186e60e8a78fc02907493c7670f82228c931c143244f1b86e60f5a78cc2eb06750cb61968df29e2f32e40a18cec9e2b1a5403347818f0204d2789c04100e13c461a98f0f855e19ea3d4c3110f513c3623383d69e1717941454f098e2619ca783c4a70c6d3c1623a80cc9e070dcc1f283a69de3178c33b478182060bf239fc73f0f010456047869d0d5e04520e5c19f030200c40e54edb86e60e92767c68d0c913aae074844101513a560478ec7049d38c607981f09c4f19cc389835a9c1b14bc0fa437986f20ddc32847ab808a0a1c22480a88f533acc09d810306761e9e1a982af0f4b153433d47a18f461d5c2b3479b852e08e406a803904e21e6a3cfc0f309611c9e39387a28f3701ec75546d580f61b523ccc0531d291e4602e8e26800b015400246c981fa1b223c5c07b1d9d1e1629b8e308ef703c4706477183423bc23b7c07b1db51b8614c86e080cf013c0334063809e018a032c04f00c9059603e81648457014c115409380f6024a127c07f049d0ee602a83b8811f01ec04743b780aa0eda1ddc055077508b6029822c82530144094412780a2049a203c081080d024603d80908edb120c21544db8caa136a26cc65509b11dae3c887848ebf1e443af473d8f221cf237bc7910ded1b6e3c886da8eb31e843cf46c38f421b0a006c78b00191abe3c586ae8d431e64350467d8f3219f238ac7990ed51c4e38a87128e0b1c5438246df8e2a1b7a35ec7150d791d5e3ac87568e931d643a4473f8eb21cfa39bc7590e6d1c9e3ac87268ed31dec3b447258ef61c92341c7ab0d051d8e3d587628eb71eac3ad47078e0e1dc23a7c7070e9d1cb6383872c8e9b1d343b746cb8eda1b2a340c79b0d011c5e3cd87168d9b1e6c36646738f5219ca3d1c7a70ce51e7e3cf86728f3b1e7433947898f4a19ca3c3c7a30ce519263c486488f031e1c32446838f021922006c68300191a06340800c8cfb19f400641cb81b2013c0e54f01809e067c06d8147047a00c40c081ca9dff0a9c2fc834104cd399629a8e649dfb038c01f80709d83) (ReplayFast.packedGroup 6 0x2fcc5ee87af1081216602e805b07be21646b68841908239443de4bff80ba015c60e83df1b85216602e805907be33a40a28d3a90831f2424287d090470afc6b047f5863a429a3f1c2bf06c11f3e42c82bf1045048e337832702451eee11c823b17f9049602e80571842165c6074123863e048c33787cf00b60c743f181251ae635dc3e487bf018202cc0fb805b1a42071c3d987b7018a030c76c8d61056a0afc3dd87d11c9a3f8c25841258f6e030c05987bd047a39441708d95024a36423f1c05d00b6015c60b8bf30f7a049433c85ae8f9f030418f83b5816607dc02c8057076a2f1c5ee87af82822ec21dac0c1016607dc02c83b5028a051c63e43b580b20ece663814319290c8602d805900ae2fcc66a81451a410c7e192866e8453017402c84c309f5049606280b31ca216dc25b41238cde0c9402c8cf11b961fb406080b3024607dc6a2814500b635d406187cf0f6d048e02e8dc300b635d402c8cf11b960c7c3f6866f0186013419087cf0f5e1f8c0928123108219ec3358f770b6e0fb46c987f51b720a5c06d8229076a0ecc01a8ea0908301746e1831f191a39443f483b10fe91f3e11e8dcf1db2364a3dec7b70f9e1ef23f6c05718390c7e02d8d7500b2017427e87ed0cde0c7c420866b0cf6030c059823d1da2364a420c05900ba13f41b187ed047a364a18fc66b0cf6016402e84fd0cde015c60c907d0c423e342db884317fe1fb442082bf044a207c18f8808991b031405984b71b952f060a08bc098f732340a2814718f532366468143198531fe06280b3096e179c2584805900a08943f3c7f103921f9a407c2391801201640781c9100920ae0a2814718fd207641587c103922072859c05d00b617fc2d747cf844a1f3a858c43d0ced3dde06180b31eed1b3e3678bdea15f09e416d50ad8a5619da855c7cf0f820ec43e350a9847a1eda853c05b00b21cfe174831689db197439f84eca0fb0314059907c800b00141164f159cd60d6a763c64b0c9e0862696c52b03351cae0fe829b0459122e2458f150e55348e01f80e300e51c1e6ee84e28dcf11d41e846d78b12177a367cd2d047a348a354c37508311a8e28a817c8be7084c11842c1852a3b1a15ec4cd056f0e0c328407581c601d202ac0550b2e093e04085c70402093c3cc822d0dc21b5c15e87070be5093e15b824f0dce1b3c38386a3058217ca15bc2b9056e1aa42f950a5812e3e4a851c0f30af142860748f92a13f11c42e88383083542762c486410c7e3e542ec8401048a1414729832ea137074c84550998f121da42e450978e061d2428350958ed21d1a849c05b0466008406650918bfe19ea847c4c30ca13c361fd8f0d07fd423626383a4a11714c42bd5089863639da843c1ad2005421633a81948edb0bbc17f47278e4e1db2841c5f10b061722840c5eb01460a32777c0131ddd41fe02380aca0eb0e1c2714ce582223f7a61cd06d20ea215a61acce51872108c61a4ce5884a109c672507d8c4212da83dc02104611e8624187a0a0f3193c17e5077a00a15a283ac8110cdd41ce0f5836aa0e3126c2bf4f4b8bc23d2a837c537089d41b632987590f1a19a2835c5890c0e177a408c32510ae411432d8810a0d3020c04382d51f71419e33a828ca0cb020c04285350331392e04180851c953ffe04180851ffd3c5e2928f16a0c714b4736474d8bea1aa63a686a8a0c3194c81b505f8cf2177a82ec64f05fd3c5e04480850a8e147a74bc15f1e2d396674b832e9c9714c40f28196908f100c28247d98112021429387d89033198472c473b8cc2048408884ef0e76136a40ac4bf09b51f6626285208c73020c0428198860f02ec00f813520a60c8c05d87d910320c1c00f813d207e19bc3ef8815108e0b9c0af83310e0a392c31c86729c971f6440c83070176007c09e866f0fbe2054173903f1c96211a82dc0bd06a541662cd8650a0af1e243448616a0ab179433b4fb98bd20a32380c7690e011de63bc87889e2f0894685480d851a02f405882e08faf3c5c331430790321f6408d830720961f5a183c7d920a6007c05d81351f7204f481f811b0ca61d6433986f50e0a0cc40af830710193ee61918fb8a07f0224042903e9e9702240438f4a860f196c1835053817a02ec1a9505186b21c343c78668a09f1d6437a4e4b8236392a826c6fd0de9412e173865b060e198c824c68d0f2d410e705836a9c97057c1988e4b0dfd3c8e0af8f22a07b15342bc4ecd896e113a6d2c089010a132c290481b805e0194766876e9033007c05d8135017a020c042835303ba064a40bc6551c4d1f6600f903d0fb2020c04281931dee020c04281990cea14dc295881710320bf404480870c9a177440d84031b493ee617282fc988b061c0c08c449a631a243c44d0f9f721e1a39bc73709b131b66878c6d030634c281ed0432079411e2fc8632a07b020c042903ca08b194c3325043803e02ec09a80bd06460d4a820c18518a140fe26585550a4540f66558d0f030a31b281dc047015140e62398790a06f091c3ce8eb1065d085610a82170ca140d63288217067540ce6eb853d0e861d4c2b45031840e08ca817c0f509693d761b98f5ca05b13cc1be83d6a05706cc19c8174a05303c4813c1ad019940960d780cca047366c1f08da6a04311d41ea501f853a09e480ec20904bd406e0758f12a0330104039501180b2))) (q (q (ReplayFast.packedGroup 6 0x13435b81a7834e1f9a243c05b00ae2fcc061829705362ff47698c208903015c243848101ae20dc5cf81171da119fe03d807d173e06345e84285844e0e24047820507b20a1434e83230cfd1a7604780b3040a089c14283d9018a12c408b88408d330d842a1c56d08c31d5c388428581f6030405980570032003c2b18573202230740d3846109d60a143e386b903be1d3c3ee85430a0205dc5e881850a062e7c60a8435014d089e02b8389011e08141ec80c1016604fc0a08bdd044e302c1ed8c17183e1a640fb857320223074275883e8d3319fc3728e048cff031406080b3096231fc65a422780ae08140a08bdd027e0e2406080b3044e0d940fb4227840a0e2402b814117ba0d941ec86ed011e015c1028389027e05045ee8227182e11643e0805b17e6030c06080b3009a007400781ef02fe19dc6a487f70f5e2ff473683a5052e03846fd842108921ffc5cf811f00f600dc33f42279986381466180c50166049e85884b0801b00dc03d80fb03420244069869d0d321ad400686a1044e049a1c4c0570712300a3dbccc3018a02cc22084b1085f1bb433b4389974a023c1ee8d9b07b200740078cc321620e92142c1a709d604a2047c05d1b3e023c3e8805d0712363414282050f6e1f421d1c01d001e10bc6ff8fcd07451ede85a80fb028600c41ec8bff0d3f3bd43498e990fee135c08c428580ba371404787d100ba0a1434f47b185760d82142c38900ba0f6406280c30166006c7c886e30aea0a144218627096617ac2f18261100201743d88c728dcb0c945fa46e387b231fc142c36507b203140598e05050a12c21c4c3890186352442c46af9b5e0f846e0438980ba0e246e2836901863b641ec805d003a003c1d2869f9b5a0f846df438986d20a1633b8117818202cc29b8e0c811f1f44102805d00b638a46978d1f0f6e34a40478117050a0e241408d1b047602cc00780a700ba0f6406286770fd614c425887f108fa34e21c4c117050a017433b8443088e1a7a08bc05d018602cc00780a5015214dc69e86770c520b7a047c05d006231340688389022e1a740478269018602cc7ad41178712017402c8cc501f6201401883d90d5e045c26b8d3d0fee3e3434fcd3307c234e21c4c05d189a016466280fb006205fc3fa8019018205d419580c3016601741b1902b1a4a3b5402d805d1a3e080414c80d100f60f64026801d001e093437186e5001a1a7c3b7842107120e9469947b78fa238a402e805b1a3e08f4402805700b205543db474d8ac61d3285ac05d00b233a27bbc53507453b4622486769d1f3bd414b8e8e9c5308143e8814700b2015c0aa87ca8e9b15943a64091830e034c04846ed803a003c29686ec9b87181c2d84d93898613926a4c6291c111aae03d829701aa1aaa421c0c50166111442184b2996b37e40f84bf58c4e1712049c27101252e3e5c78676845707f4115481d848e3762102c81d07b2007400782050a5e14b41d18bf4840b081440e83d9018a02cc258843d17eb017402b8bb1196a0f7465847b184da3602000c461009a069c27587b101b608f414b86a10de21a440008062903b015c5d8820507b220741ee8cf11961081602e8bf5040a32d25d2c05d174a367c1ef8da68f8333fc3e04d4587ba36ea67fc3df1b99323606280c3016636ec3168c8d09651a1614c868499e319dc661c0c5016610fc3d784b2991b384c16f4c41887e19da376c52f07451b3636686ec9087003c7e9881f8bd219da3ffc843103e0aec3ff4c13818602cc1704b9d9826109c5ce4c19876208a441e468387ba0f7c1ec80c50166016c6dd8db51ad612dc31686831f1d2ffe02e805b1ad91a0e11e87f0840b0f7c65d4203840a080c3414bf580ae2ec25d2c05718052e8e32584fa901f203c5fa4b8f8c5217125c6cdb520fa36f25c5c3d9018a02cc6e690b3096d216602e8dc4908331fc33b48238a6639b23fbc01d001e0e9a3fac7f519fe061462647f5830e0604620474d8fea031406087e717fe15841ec84850e9a01741f08dad104614a43fb86769047007400783a48feb1fd43f3874d00ba0164411814319d1208e3a6881d80ba32d20a2c14518f9201602e8059198a050c64847f78bce213a3fac7e707c21d341ec805d003a003c3e587f5074e36b23fac0c500ba016402b84c317fe05547e68e288fd310442eb47e78e9a1f4602b805d181d1f3e2f580a308a51d363e781230e9a0f642e247cf87be1f0602b8c1e8e9b0f6c1ef80570e9a302a203c371080d1d3600e800f07b20e9c1ec87af018a03045ff82290f7e1582092c05b00ae2fcc0268c21024a0a6c3a647bf8a4e19da3dec7bd174a2e2c0c18ba28f7b1ef45c7818517991ef60c3818117191ebe00e800f0bce0e9238cc5e70bc2106a38bc00b00061c621c8c03500ca0e4438b86928e370b541b543b38e360242091c31f0f5e3f44091847b01860304059805d00ae07dc1d987b70fd21f9c1fe85b91a8a0b843fb8d2b0c2a19e46a443b38fea03047e880b303ee1f3c3d780590cd61ef43e0881d07651ef606180b300b216e42db82e10f7a0c8411e8cdd028a34aa3dec0b301860b8402d87bf0f7a208c3e847cf8f5e3f4406180c10166016c02b8bf30cde19ac19281f717ba20742dc85b705c22ff418e87bd100a1f3c3f347af9fa2048c3378325063a030405981f700b6016402b8859178e) (ReplayFast.packedGroup 6 0xd82420c49f01991afe266802a8c7b073c066463b9dba18ca2e6c6bf0c7618f42e690950a151afe3ce8fc30e821afa41fc4cf005520f632584f6906f06c40808176900b03cc25b42bd857a107a3ffc5831f851fe607a82e08fef00ac17b87f1899e19423f6c71306b11fae267813309fd1f9e8118c028ea31d043a847dd89261f4e23886328fa30f1c34e47cf9e120d7225cc4b90cd119262c186488f931dac3b385cc8f8f16c42d585b7079d126e24d85768f8b3b0c6ef47c3835203323e0c1c700991ede14e82e08f67070c45b47af80021f6a3d6c6590e3d1e2e10782a504cd122e1f385b10b79037606e848a80ab0a5402a46c781a61b1a36ac0530da90b0606a82c0866f06ec19b467f852a3a520fac0f103e9049623d867e8127179409240398072024a355c0530d551dc66a28dc48edf077c7ee474f854240a239dc4bd0e75072e0a381ca8d93051c364474d805e1e2a185c211061510be024842e8e2f14dc3e747158a563eea388c1af0ee11bc6068876e890306d42404075807e01d2376c1b51f051b962e98e408dc70a946f846cb883a106c262837509c91afe321850a8d73120c2b346b783ca422a35ac207046109d66f78274853f0a7c11b46b38026009c1d3882307490c2e185823483eb0da40fa46af840e08d2356d0130bb11a8e30d8cf50cd1001606d800482cb0d940b246a186d2073234fc0e90155001638b80048d3b132c2aa84f68d3715547ec40ff81fe410468246838a5a138233fc3df0d5d185607682e08beb0cec13c8e368ad7307c67f8dc4890f2f7c5d08bc90d622eca240c1090d4510d60718f8a885f09e41d7c20904450eb6328837907471634015438986e63caa142c59f0dcd08a6084851902f9089e0808eb2840b178c2c7840f0bad073607881ef03ee0b6c17081278a62207a092c2570515031603c80770172005c1e7408f896a0fda000c0c5016601641ec808f000204941ee83df19ce33bc66181270002023c10283d900b204941ee8ce700ae0f7c67787b7187607340aa8cc7030e051c7c987b2839b0f64092805907be33bc1ee8ce719863812092c05900ae2f1a08bc5370335037e17482fe81b306340534091897e1362026d0050ad900f62218f26801b13543284001840a03ec1c4808f07b2016c02c8057007a00c41ee83df0286003400087c11ae636d4376804d02aa19fc34f8d90809b0f64006808f007a0f7c1ee80011b6a1bb43e082050712030c2bf804d0c2a3642026c05b1ae6050c8544001801a081401e8143011e016402b800102aa024406f804d0a9a1f1a026c00d040a00f40a1808f00ae016400081550122037c2b787ad07ba0f6402d804d075e045c6b58c8d1a6a3e3c06c81a11d1d045e047800d040a00f40a1805700b200040aa809101be0f646618e0281ff061c0c08c4681bf0f6404783dd1b72330c21740918a7613ac80887c6800302440068573202215d4102803d0286023c1ee83d900b635ac6dc8c8d00023e3a048c00d0aea0f64678400d840a00f40a1808f0712003406f853b09d6404404887c681bf023c00683d9007a0f74102814307be00c407d8389018202cc02d805900ae048c3e981550dc61f046b98db501fe07d406f817f171e1ab46c840ff80b635cc1b48d91047a1fe206fc0c10166007400781f5022e3dda006c3d9011e00f406280b301fe12c425b800d0d0610f4793808f001a00f41ec868307be00740078b8b109630641d3400d87b2031405980ff09621084047803d040a050c1ef805b009a19a43ca875701be35146bb83a30f6e372463b845b06e200342b640df818a02cc1ec80ff096e184c102803d0286023c1ef83dd00b618b406f8f8f1ad62e3477a829708c6165c34887150be9037e047803d0cd21e543ab83d9018a02cc07f84b1084208140a183df0182016c02687b7087a1fdc7e68e6d0ac2037c1d684eb075e35d463a800d0ad503fe01e808f07be0f741ec8db501fe08a43fb40ff811e00f41ef83dd1b6a0f6406280c101be13ac6e585611f9a1fda06fc205007a050c04783df00b2015c41e87c70cd205543ca81bd0eae15b2057c54d09f902461938844807b081407d808f07b2016402b822701fe2f740aa81a1015e11641d7845b182e1f1c0948c1504521acc1d187c50d36302c1c6803d0f86024421a8b9e815f089c02b820500b203fc0aa87ad17ba0e2404783d901be02bc60f40df80ae01640aa8bdd011e0f6460b83db0e9a302c3e486ed0afd02be0d0805b00ae2fcc07d80c5016601347c68bfd052e037c05786f10d9613ac3f681cd096e41f43098124839b030c06080b300ae158c0e6817f03023e1c5e840ff87b2015c0478285182e0f6c60580ff0dda116406180c1016615dc33c84811f0e2f4403e869d0346121c5fe469d87b2015c0478285182e0f6c60580ff0dda0e243e0867f818618566a48676890f015c61080e10c2a0492240c22700ae0a1460b808f00b603fc1ec83db18161bb42bb854d0cf201740ef90ab0b621fdc0d3c64b09c103fe1c4808f050a1f04243820501f6089c02b8c1708b20d941ed8c0b018a030c06080b3009a07d40bf867f09021a7418183530656069c05786f10d7e13a427587ed01fe38540b78bd0834f015c14281a7182d1a761c4808f050a1f0402b8c1707b6302c10280fb044e11641b28481018202cc0fa867f090e)) (q (ReplayFast.packedGroup 6 0x1cd432a8747119d267685e899c919f23a451090bd139d1d1e39a86550a1237e42f382dd0ace123c7b1897113f6227c03082bf03922ff44678d2a8e6b14246fc85e7165a14246fc85e70ace0b7450188b905762e122b3c48f0a1237e42f382eb155e0d2439a816b02ce04d40ae8acd0cd616fc586867b0a762a7424285670ea61d0c7ee8746961b19e42cf859b09fa194426a8aa78052005c75b4a3381d6066a4f4c4f10b61262e73485090a6e262a4e6c5830cbe17c42ccc2250b31269e0a681948a870e64720448f86960bac7c18e690a1237e42f383490a8627340b78167091e1be43358aaf1406291c59685b7057608dc59482dd135e22e41128b7e891f0574247839911a6291c590873d163913be6f884ee891f269c5518a33091e3a1430849a78cf61584247847308de27a2400c55d078613f22a1c34b05d63e0c7348509069227340b7816b02ce04d42a18aa7134e2004551867b160b11bc2b049a788f621043e589a710412a9e32a8df90bce0e1c7c58ab514163d8c5a04801946619ec2b0847313d1150e0ae86550cd61d1c4008841160a2a9c1c383e509fa14ec2a14b059c5e0af42ae84fc90031f2c3f98821217a2002553c5371466112c33d80990a76157409180cc954711c415b841e9083123c4204a338a6e112c04c89e900ba3c12502c02909a927a629b844b1dfa0fda4e6ce690e6b1cd428448f18786184239ac5371e1114261a085088a8742a47ee45098a1239a439a89cd138223c457a88d9137e2844586847d0a85270655789c11575273647887469383149c4c5c16f1e1123c60b7852b1e111cd673485090e6a23c45958b1515fe14d4731847d1e12270459f48f19cd219544738a1f159642f44e648cf81d601e245cca03135e42f446947358a023ddc73482eb0a121cd445c8b050806280c55789af11a62e2485e48b98a6a139c17f8049102b0de41d247358caa205439a8a9d13f643044cd4815919a2a844d290bd13fd142672685088ee714f42b4473d89821cf23b4c9cd217a239a39ec53d0e7a3b2a399c37f07ad142617585ed0cee14d429590cb02ba0bf41928733160a2c8459585090ee619ac2db8b2d0906185c30d85f1218a2812284c7410ec61422399c2eb0bda19dc17e83250a6a39a432a8733119e23c424188e70caa3414565473385d617b433b82fd064a39a429587330e8f236432a89bf142242f455d47338cd612fc32a82eb0bda19dc86582ff05fa0d2419c8e8d064a05ac7348167026a06440c7815d0a563ddc0bf832b0b6e262c6f484030e8a1d1c3998769102a27a445c88e91ec6227a4f4cced028235024c5c2dd119a434c089898b039234ac6938d2118a20804160498b85ba27a45198aa713162a8c15c90d7844a358286acb330acd434e32a8d0ea1a30e346da8db1084a31ba867c2ad0be543360b790cb85d62b4a85cc48321714326344870e9f3b19647ce5099819212c2808c2b50e952cce2f7901095a738dc17f46a3857e1a8a552c32905f9150e0e485431d91289e0828138940342642b349a78caa3412467ca01134e2a9485e88ce93ab072415f869891e32ccc5138ad311e2275432a90bca18f03cc0fb80c90969431615d82b91319430e15d8fd4a1830ad485f49c182ba3cba46dca131382236c85e8abca17f19546fe50bd839233fe67f8672a17711bc20e50b98572186a85bc2b90c3142d633486a30f1a1e4c39886dd01220f8417f821b048542c626686508ef30aec3bc50ab839241da854c7450e66024284cc7570ef94256241847d153d422e7e18643808e0662284c4031bd214243218c8d8a76323283ec38d0e6d410615d86188eb71d6c3b95029840e16b2811c46f0835404e30184970c5d404629d867aa00b07241b04735897e0e3423e840309b210ac39287349fbb12fc2834fc3832a066407280a89f7712fc6f445cd8806173238ac5550e293e8e15c8fd49f1f0ad41ac4ecd8106022405880bf1d993e2e25e87369f0f37346a385651b9d3e0e04280211b3d34a60798d289e5f3b2c29e8f2e9eef107468dc46f1a353d6e2c185f10b953c2674a8ed5835a0652769c0b90ac10bd617a82f700553b460ed819b01c6055245cc8bd1176420c45c419783ee065a761c0cb01720b7a74ac195033203940fb4e8f853a098273fc0cb0ac1394e3ce87411bd12c662018b189c8314d42734e3d8b5a16ac714c475079d1cf63a2873d1c79383626184f69be31cf43a24def826a13fa6dcc58d0ca1367e19d82a704c1366e2f38f429aeb09147e14d49856a27126a2c527098a01242724d3d856a37f269cc5e91f4534ce25f8d2f897a2ce2694c5371cfd31ce11885b08fdb31cc20e474b8fda1d2a68fc4651a3d349602483a69a3f128420e4d1b88e219ea682c1c9009933fe3898ec88a3314643284cf5818e07ba39bc6550e6d33c6250857a99cf12843174cc5878e13da661c49d0b6a18ba65ac5ef2131323633d85ef0b9131fe02280ac856f0e0415b466d8cda16cc2dc8afc98e7032c05c82db0fa5313602280a6988f071c7134c3b81d2029a3e9c4650fa5306626981730a392ffe232841a97eb0dec236841a974b0fd402183fc971f0cec0d9817690b302d442c4b8d838e070446f4b8b8a7a41da3d9c7b3126121660bb80b9004e107a425c533073e1392199ce530665211632c866490870a74133446188c2) (ReplayFast.packedGroup 6 0x14942bd50f583821b12879c4f7099e3aca878cf270cd543be15f8dfca1db1e941a3834508d6033407a836aa1d704f4874c2ef05f93ad60d682af0aee03cc75a4faf83da439a73ec6031f5d1b1625f811109b61b1473e50e7868e0d14066457b8a8e15ea670c46b0cf532ae0e38568980732ac601814319c143960218076a1c7011c0c950e18dc616c20cbc0850106065a86fc0830112114286ec085011214823b8c771183d436e0998ba2a1b30bc43f850a985ea00ac0b584cf2151433607180a8a19707947c950c988ca12c2862c4c5099205f2860c1a902f942d60d68192a15304bc08550a59aba307c11d8d769af70a3c14882cf04cd31ee24084e097af0ba47f84bc18a8a3f625d5cc7b17ae2f045d54d4f8bee17620cbc0b10176065a663c089198d317e0b5819898a7314c6bd8c6304de354a629cc5304d609c462f4c5398a609b46a75099816202f416d4b2982da2ca2837c4cb0ca140460659010a06b0a7412f5023816a42620d8c1b1026d2e261778b889d3f031c74f501181720b6a7dec20904c93eee0d8810102693c062588632968f06cc0be49df9672277c5a34d719ae2305411e8d8e998f0dd40154145998e32540a28bb0825303ec0944d1385aa0a42663cd13178e051c6634d138282050c5ee4cb19a6a35ac6058d8b19623c0468942c9833e0b227d8c2d505163e9615382669f170e0420c46bf80b206dc08286bf02790c5e18b81b7026d359e6018d87047a359a7c1c47307a13d5e17486509a5f14ac269816d1a5e408c2904d2f8a562e1428e841b02da3882247c48f1a5e2c8a79ec1690a393cbe3e9841c9e0b0bcc17e4edf85e61942764c37305e53afe082865085e70bb4177802a85e30bc41794eab808e3aaa75bc4cb17090bce179802a9cf711a42584df5855a08ca127c29b049d33b66768e949be30c0417f82e9065137a63b682ff05da00aa6edc169039e06526c9cc051b1208f46b44d49899e0bcc3284d418a6a37742704d3d814641ba693c52b02d21482682c0b9019207da31ec1db0c7933b60d78194971305f40c94b858a56146a5bfc1f703252d2e79a86770a56106259fc10309f52c7623e8b1c9657074c85280cc9653134c28e4b2185460b8258ec38d1b692c5604b828c961f0cf479e4b0b812e0b4c146401d801e007402b805d07520fda565c4d108352aee219867695673fbc0aa43bf877e0ff254bc4fb1eae13da459ca97146204844594a5d87fa2e940384a4b8b8a36aa523c16f0a41287e2bb857f0a9e074a50bc37307a5284624c84ad2029282e25383fc93bf100c58549b5897a26d246dc12119c122e62a684908f5b12fc25e8ab28f47153484845678a9a159a3cbc5471f791dbe2f686768e970794298857e8dd3077c0b245678a6219bc3b7857903c60592277c4bd11b613ba2b2c5310ced128e6fa8506892314c47d8867a891f12fc2608b1e8913128c24880cc84ef0bac13b848f16c2194c17e83410d463afc8448a5684ef0d04175827686bf194c42242778692159c1af85350e96194c17f821b1c6e057473184891f3a2ad450587590f1226dc38586e9056a3b2413b81bd0116066a244ce631576284424486630aca26fa2b3c35f098a159a3a5c48f05d60d7c17f8e3702de2d540ae8a230682274456782b51cc62d0c3a58eca8ed3391c1b547498ca20e8e2c583a28e3f0e5c272471380920e9436ec02904451a8e1a483288acb0ad434344898cb2196c52544058b6a277a1c8c4cd1fe10d7e587835f0682271450b8ac10ca634f21afc341161e22e41c8834905d6287c4ee8ddf0f1a1d0c8668a11097e0bfc71b815d1bd23f744ff8f35144227c44ee8ddf0f2e1c4c4b882bf0d4615941af4391961e22e4329839115963afc52e90890ed10e461c883490ca61e8c3a487871d7e0bac2028a5305fe38dc0ae8fbb148a3cd47b18a5e880b1c543d68a4c8723123c1a482eb146e196c8668abb097e1c7c3a28fa71c6e05747dd850b1542101479a8acd05d628dc32d84bf0e3e3e9c10d87770cc61e343c987310dba136417e8329027e264415c861b216a090c244839091732abc329900f148e422445c4b0f891e2cbc1a0848f144619545678dfd056a2742586c5ff212218c479b862e88f3183423c4a0d8aba19ea501c2eb1549262e255863489df198409084ef0a0d10ae7d2842a891f0d042478a03161e285c5ae8b0d164a28345a58ac11316398c0ae8b3b098237a480889c4941b123c5868a0d16492c362478a171582352485f4a03891e2b0450b85371e822d7c15d90bf164a14dc7a08b5f05760bac734854311be0bfc57c821b1cf6271436d8a02941b05bc4c54a0380c2090a4efc3c70b5d270604f8116931714d44c549bb88e619ea2b3c16f0acd262e7348f0891b705740ca48cf8a6a364a026c48300991d1e0a18cdc8acf0bac284d0351b3d123e1a08e69091d135e76f861a891f159c4c5848f0a1237e42f385370692398c7848fef02ba0b7426b88cf11b628844e78a5f168223a415a874691b7236c4dd8a0d11421cf44ef49bb9bfa1e8c15a87491d9626ea467c349119e12144e08a111e5e282a4e0c4850e69233e4fd899b1486231457882bb217a1d1e0908b748e6b0aec6ed90c906b1135e2848df90bce2b3428485370ace3c240ae8e6309ae123c54e89c1156a121479745679316159c2848df90bce)))) (q (q (q (ReplayFast.packedGroup 6 0xf846074847839215a2215c4030856211a8add13322b603328bfc05b22fd383e07a8e0ea30f17c430b518587323212813c16b067609ec0c94d7d80263f0a6aac5e504ae17726a8c22105fd34a60158ddd072e44f2227c0b31a5203cc886844e9a7b17ac69e426f855e409a136c26d1afa09bc6aa426d84e209b46a850b5836642d28c1c047198d46062f18f94a0570ce48158fe902fa14ac79e517f840e3fca8bec2f91fe542be14e90aea2f73e7c74546e18b8e1b82590c623164144fe1b9913ea2f31794148517787ce3caa033c23d00cd45d631284b6a2e70854133517188ea0f5a8b7c1b7027945b61bf83d088bf005c714424f88be093a75fc1031d7d3fce1bc8ff2a2d706b40e6514387e601e21ddc46f22850dbe2cb836f08c60eea89fc3e505093cf604b819a9beb033473e8f67199b11a43194cb7996e302c1ef8db4996f0f6c1ee8c16995f08fc6ae4c2f985e09bc1358c32985f30bc1368ccc985714ac79e4c25984a32ba614cc29196e109c6154c298852108c61445a788ea37d42d3802907ad44ce2a78f66a22701241d4481b81a2206a096c12d021535a62fb91129aaf355c6b4823b18093ee60d9833a83af075c2be4f3f8aea1e7a66bc1d70af12e866329133174114460da851102f1121e65486cf090e335c11e8f3e99af335c62d48fd81d2110c73d48f99f7223f40e481c311f123f64c781c111f93ee64478883038e2172654cca9176608f46504f3f98ca1ac466f4cd78d62335a6bcc10702e911860e484610ad130361ef83db1819325607680789913091c6bc456d890615b2426c24710770aec75d4825897e044426d47df810e3d3207fc0ff19111f6604180871e7d1f563ea884d0fb220ec05d80b1104a07dc0e48083010a064c64a81110fbd3c6605d80b1010602145bf4cc38106021c7794c9b8bce330a624c26f04da326a36bc089010e1b5a2d4c64d0b51309e7588dd897f3020c0438fb897cb020c0428193017602c419381f70a6218e25cbc1c70f9d2e560c28c488feb1fd46134b91972a2f945c8826b172d2f96136826f17c92fde05e80bb18720d4a5f5cbeb0b8e2fda5f1c087010a3c625cacb9517c609c45fc46d18b1244fa342c6d10d09448e26585229f2f009c2688f972246146a8b4c3390519459e07380a6a2cb155433d501981d640623b0c0db047a3bd414b8ed705951a363468760a2c707942bc516187f60ff4071844188823d1a8afc55d1ecd456e256915aa2bb053427c40e381d2038c1fe515b83d215fa1e6c3cd09f945662d585b1078e17128abc5e50b1217628aac25704ba088a2ccc65f0b31454e88f829f0c61454630385d8a29f025c148514d837615828a5cb3f152d452618785b0a28f148c7c284fe84230aac746823104220bea8a2c2ab0be5450e1c08513083d45062cf867a86271944109c5b104260c4a89fc6070b513c7e00a8f1e86270aac1898230a1b30aac18785f29a9b0bb417d4cf787c2362a5f4d0d900552ee6303867a901f11dc2378f948d9b181c2d5429589963e2a10ec21d101e2fa210ec21d047a08ec6aa421d9a9a08fc6b141a58346069467b419f8346067c5dc41ff81b60a540ff803304d608fc16286cd0439433679b867a8eab196429e8754807f00fc8664fd3808a3f4a423c4c1108d146628c833a9a9f16246a7513d8a6a139289dc5f71f2930f60c38181187944e62068384a26f0aa413351358cbe43ee11290faa147119c1ea4ebb9d76376267ecd571b1208e46b44c858a66139a640d0a30aed312e32a8758987f30fc0c28181189530fe61f818719f9309e6428c26984732046114c89985a32240c18c949917320c0c18c8e990b32440c18c84990332040c18c8aa0f741ec0665133847a316a898c023074944be2d690cf0b5144b610a825ea25711bc35443e3842a38ea1c4c3e3071101960178064a25302d406484b2a24f041409e4e0180263802892c2e70661448e0da8174837306e409d4e01804e0e924a7c3ef0afd24ce700857e923b17942b24799929e21d40e48932854b247447e8225129d083e10782a504610ee635a8041016e01c20d8ce9503560652080c101036101ce07581f6801704ec09c80b5002601ca004c46d06f60f5a003c007077200240058798a24317a4145451d8a4a151c28e511f855a08da88ec1b7027543b60f5854d21da15f288dc4a707fd446633d8555222f11bc20c51158c9e13e2889c5890b5544466ee84de8fa71f4c2fd85d6a21f133c27d4f9f863239da7b0c3191ec11b061738f9f0d823ac4198510d8092331a75bc5551d6d001614b8004831b096c1288276803306340d4817500323e62885c5e70bd60b723f0c4f104290ede109823486e3021c04182890fc1098e22d8371076d085e131825f042e175a884c5f90c61441e2fc85d880cf036c03351058b123ea287fce3921fe15b2881c05d00b213f4404510182be3b2a3c1c7830dea0c2287fc38708f60fda6dbc3dd1b6d43f6265855509fd2f7e0a1814117bd1a063408066a1f70b9c18250f98bd20b5431850718cae41127d4c5e51f5137d62d38df49f970c6c17e449b8a5e126a6a7c5e11a9d3cee2979070948f14ac523403981aa00e25e0c52517812ca62958b288f53149c7e5444d836e1ea2225c2791e7508b622686750895000e0318003045939ce0208e72a1ef0b4c16680cc8af7) (ReplayFast.packedGroup 6 0x382c39f81528b53193432785ad219e16a2225c3231cee1c1c61c844a8e0f015c90a444b9f92397c32784e309c214cc1918e5d1cc20bbc7718707221a112a90cc0491ef9485e2eb85dd055244b2225c6750092193411192170bae112c30491f6a42f304490b8e0b06ce056a90bc36b160a0a32608c2a71b95303673d867a824b04946068c10a42b01640ac51c18c9e138a383d1c11e0a0e543834ee385da397a3adc9cd0eb6186270dc34b0c5e18c433d834d1dc509b670d826d0bad324e0dd867a989f313c0c281831925313e6168181189d1f0e04287c2a427149429684d488db11b414a8e1ca423064c13b817c988736ec6e283db1b9901ee03d80811885144e289846f1f15483e15a82bf1451317632a8b2e80ff01fc03d808118b9483615f82bb11ed47562f48f0699d714b42734be9a1622fa255dc43115752ab62608aac87730ee48448e8c999719445ebc4d317ad20fe77584cd107d2f5e268802a87030e045eb4c378c9647521dccea5077130d661a8ccb19d630da1dcce77077133ae2148cea9b0701fc0408d82a41727644b982bb132548263fc80cb080d476e29284cb0cde15148ed84f8835f15fc0d785769d6b3ad42bc52079ebe0fda902c41705e9480e6f18650a40312b43194bcd96920ec45b94bb787621fd20cfc19f179a06845db4ef384ae3bca8ffc17323fb134c08540dd806608ec06e51fb83663e028fcc0b5019212da8fbc36b03ce09ba7c1cf831c2d47d61d98d9ca3e7010c1d451f1899613e2624c5bb1b5504566248c2c81fb03f40c281148e7f06b41b382a10e7e0d4a391c193033614ac5a3440781ea12da131c4070e46098a8f7c64d0b5547b64078560a3d714ec6fb51e9a35216c2276c4c10a7a13b2182c30506b51b160e186c4a3cf071c826c15f0df53d4e7a991349feb3c5489a4ea7a24a413489a464782f605e441b8109004e03241e884fe8a0f05340f943319fea1bf43a183310c8e141a687c4bf1a1d1bee37d9124858f120c30d403980723a9c1634fdd8b6a2c32655c6071f291d467ee8751195516460758ee885e30bc40158591211d44c600891308f8312143e051e5835a3c428f1c23d0765478648082bf12c1477e12985daa3bb1934325813302153e0e7c18ba2a3b715e40a681ab23ad425e0af84bf212e44928ecce071f1613ea8ebcc8103de15e28a1c0ef2285475608583a2a3a7325c664cbdf199135e66bc8e4902e9474632685b0a39f132c2aa869b1f0a13e28dac1b31e2146be47188bd038e21e284fd09f0a3540362fc91649b97193c8b94dc78aba4032081c10322dd1e2e326864f042a1e2c89b85aa98eb181c3564c1d9b8e372c63a8c1d084a206a290cc090a41041e083817aa31314f4215c483085545d68a285aaa0af16248d74f9781e646227accf5120ad2f961928be4881b10347cb4d2f835e3d623e9c5e10fa5116e0128d2e880f116c203513b81ea45d2890c4a918c1441e2f58e5a9cdf09ec73748fd8ade23f26b4c5b31ad11c7e299871e8d9b1624366406581a20192859c2d522413ec62f091069a2717a46894e738bc244ea220c0e90881122e24585c49af7015c7394b4b8bd23ec238cc5e91af5113638c8b4a844f089c2264d2f802634ba374c1e30dd12c368598b0c80ab118c02a424f80a6093a6edc52b1bb51f762f387dc9e8f0dcc1be84e4960b03947a340d981ca036228bc517160936fe297857e9b5b097c10291b5019616ac1e84375808e0dd421d83a4996f32dc6df8daca39b14b42bb51cb89723a0a34cc1c70d3147262998e129f6f1554293869d17ea3eda86ac5e91ee5415e6fd82768f9f0afc3e74cc58eb212143a990d520ad23c666284f7068a23c28e3c1e106d547162ac8f66a38701bc04b80f69e370ffc78d83fca3830e74271481985ce20628dfc52d237a379409b81050d0546f689384e09fc314c47f044a382be128a62ac65518a9458e1e38e0c823f14c48b1411d823e0474750518988d609ba791c2e71e4533c62978cf09adf08946b74dbfa31236fa6a2c4c51a8a3c728ddc5470cf546e664084b30aed46de2bf83ef02a945d62359174a36b099412f858901960f428d9c55b0cf546c62ac8f4e8aaf155c61551af8c0e3e542ef85e50dc530c632a8aea985f0a54328458d8b121634133408b811630bc61851ad81e207da8d5c2ab046d468e0af91249f7f17e42eb4e6b8caa1f3a182ce6b06093b262aa84cb1f7d1d7e3bb875f0b3116862d0911e9d8b153c671c60d0cf5336602e8ec8981305d40bd81b50a35301e6048425180d332e61a8ce28767468c4d2408b811630bc665827119b1035e06b802f07663b128d4c37f079d469e1558f4499eb02dc67a51a580520e9a8d1c9af071a266a055c0e50155114e2298529083e08b28d0c0ed1c66407c857919f864639728cec46508310f9e1f38f28a33701140cc50fb816e0d4a2a5c54b0afa119c27e468da1f61a342cc4c57844a315a347c37f07a50d766ec868f06b915262a48c2a8fd3178c3f442058052097c13282a9040946662d98b0ca32f00940098222a32b010403b51938bca095c14751918906185a8c7c5e71bd546362f482d50c6d3cce2fe8f32a317162400b80150b6208c410780cb0d5940961108fa698c307a42be4c558222343a136c08908de4092135c26d18ca31541358c60960b06d45825189996e)) (q (ReplayFast.packedGroup 6 0x3b3c89a40b394de24940598fd111551c968f28cf08e3b19341768e3b1f611c162ff85c08e07035479a85868dff161c8c780d48cdb178c8a84587865e0c7c197858715de03545368ae9186219b44fb8f63152919b66fd893b0f3a057c75891250c8339d451e4587865e035461886410b0e2c0454e85cb9ec627ea2c3c2690bd637ac2c38a990b96311c57945878bd637ac6fd858712822bec3628fd1118d161e6fd879d0b0e3ac48d1892d21de23ea2c3c5eb1bd609a473a8a310b0e29044ba81c7057e39aa332c93f15f21b147e888c48c8329d453387590e1619047b189e48c8317ac6fd8deb124a29c40e387e3130918ee38291248b9727e46fd893c8b0f276c6fd891a8a7f403c52145058bd6028c147432fa0da2c0a196c2bf1335084e1738ef881ab2b84575821301aa0cb42828c3115ea29cc57f84bf080614fc1978343148514fe192866c865f160c19745058bf217847a5867b068e0d14200821720aa34e4216853908d20c940b0432d865a2b82216c00122661c7431d4217854e085c5cc83e2865b0cb4575432f85ce197c3b58f690ece3232196c21301aa30c457a84bf065a4244124853b1bee2bfa196caf5097e2bf41968aff0b060cbc8f5867a865f100c65a432d95fa29cc54e8af50bf219ec0dd853b0802091419682a70c8219741a9832f15e21c0c6f287a50eae23144238af8865b17e433d853b037612fc73a832c88033d343f98fb0865b29cc521835305ce0a9c19685811f61084e06a8c3104262b640008add097e29ac4138ae715c6424429d81bb04922b943ce84a31d6224e482286410cb61964197903714762b6c12289f5069e457c2f48edd162a0332124c5ff0b120924739432d8ed63da437f8401065e09147a643218bc21624739880f1c0e10640148c72849708946bb421384262bd2124ce0717320c4a109ca7301aa30c45758b03097e084c57f84031ca637dc29d909115fa195c2c1832d0ffd084e58184bf0bf217841098afd212239cc29d84010a0a42747cd42138cae19920b1cb990ca1035606a8ae082c300041a390e721ee471a06ac21314e630c45758aff15ea100c25f8b01106220b43ce87891ca637dc75887630e4a1a240af816102c614ec841893f0cf62bf42f785cb06421724125824915f2161c393853f085a0b1c1c780d51d411b466ef8a4286430004419867b1d8a0abc84d81d3214212ca109c2130c96193c3688b990e8e2ee43038cab20ae41ac19085e51c760dfc3f084730f8d1d1e3a386d0940b009450246d19416171436886cd1c0e415a5cccf8b0a263d3a109c2130cea2e643a382130cea282c5ccc5890c0e32ac427ce070625084e4278e071732346c20c83830e8e194430382129733213c7038a0b0b8a1b42427c84f20d61d1c427906b14152cce2a68eb50f492b8e573907115c5282e5818853a0e22bf2427c2a70cee1794896484985ee04bc8ff44db9cce136a417c525100520862fc867a9027000475748038002151c78b8eb523751fee2aa91f08f63181c882470f8e1e1ec23f9c58f222d1f6e2f091088f97178c72d470f8e1e1a2482047b78bc218ca322c53701460ce40cc45cb8cf617bc19786450b951ebe860819a8e8f16fc3354707867205e235cc36722d51a8607887b6876b3afc09b43218b12179487085de847f301c5cc4059897a434a02bc6b916664642000c0010e0e016402b8c030f95073641782fe82470bfc327913c81873f342b040c185fe193c270400180020c8c3e5800106ca1eba059c1111a1d016e7eb82768037044463c400f8a4a3f5a000c01b02461fcc000805700b2214c0a280c1016607bc41080c3001e073402d82bf076a088c093884e80bb3f9433b405b80b2015c5fe801d8e8e329a000c7f30246429c06180c100ae00745f3823f00022ff200ec01d0fe6048c85380c3018208f402e80018d42000200ec8530fe6048c06180c100b60c846a581cd047e3582000c3b5102600040618c131db23f14867852f00390ed642980c102460ed23d7c05900ae051202ec7f300b6354c11d8d608003214c3f980c30166016c02b87af05b632a450580b301861fcc3d782db1d46000441082bf056a1fec02e88028f5f214c06181230fb603040e687af192e016402b8cc88f5f208442981c91092070466f85e90aca01743d747db99be17a442987f30002208402d80571d463c1c31b8e050d9e07042b287daa1ff1b3c0c38ba09d47214c3f9812310420304059805b00ae21240fb81c90d9d337e02d80570fe6030c05982e110a62084654884f057e282e02c80571802050c66f485382461f2a033cea30d22019a417c64f09c9017602e8057141508fe02d8057047e08e45f94123a14e0c6c0918813800220ba25cd05d0d05048e091900f0971202e05188098bd60a42403c70d0ccf1b6c6ea44b98972214a2b4c2251a41048e091880909720d7c40944b9864e429a091c12309d2486a091c12300ae01640aa4123909206f433391030a76048c40984b90ad1199e85381bd1092199c19388128ccf017402b86670f1a1e5439887570ee6202c7e690ff100d486e404854d2205485683c913ca14f429c06180c11cba0d4a6e1c5891b85481611f8bf2a19f14b47e24dc182de37047e09205148d37063278bd704ba0cea6dbc4c51bc5306e33a9216824b049460d8db71b813b8e30685b08e7f) (ReplayFast.packedGroup 6 0x12042e4870f1eb239b42578ae315362a4c84a8e69069222cc29a8add19dd2b8e5808ae30e1e12047ac84af13f62be457082bb0906430c16e8b828e1f1c3c54e47fd8c7203340e98ee106bd1c3e007870f0aa2120441987fd06962bb6244835e8b9317242404ae58a6a077c0cd857f1d5639024f2c535014606640b58639204a3e9c10f89e495c7120400785350c7240947d388359cc2087c40147fd801e1dce29a80c11c821a0c024908c8e1f14d433d91cd0af21e1c64085ef08d606f441a84b30e1e37ec3fe44818ee6003c29a8e750cee12047e88ae318f633b2535c1c91e2a2062240c5350d06030472084c700920e9421f8449239a12040cc4773801e41943b946438c860e923b9c00f14d61dcc29a8ae50c96193c26284c309020bfc67681950332466c73290891c2a39bc4018e4108ee087c3d585d914e62bb457f41cf82b605640e7813c95db2c0454e8a43109a27ea575c2471d752ba685a8f10836304040d84ae785f24862572ce61001d2b767dd81b094d7003c3b98ae50a6a29ac8448adc95cb003c29a8ae394d63c4256ece95218a138256dc64b0c9e47a256cca3b03a642840664a6b83663b523b9c00f14d641943b985350a9e151c2a88ad9069e074c4558df1032a465c5a34ad98ee62b2e7308a9f8c9e2a92535c00f0a6a41943c3ca6b0cf51dce29a8e6103be15e424081948d1705dc8cb8fa68b0f457c4c2416383da15fa007c00f0682058a1afc5310b0d058e575816315390cb61a585f91e96166433d834d0d15058e196835f02c61dcc8af800f069a3d042948be3069603343c38f5918622be44cd893f13f6071c67f4787894a179c5f182eb1062026c31982911de62a8c1108f3104591a2e34585608ee70d7c196800f02c63d647a0852904d91a2e05c901113b509b657c8af1127e2bd40e3868b0ee5058e1af832d0f0e058c1364a9986fe1a720b1caf902c624fc0e38c311c4d058e4cd915f001e30c47348715118a2bd40b190bd13f5058e570800f069a2f8c1a580cd186217a40b18831012e287c57f828d15fa100c2c18d7484db1e1c196899b15e2003c1a6834b1cd20d24462813b148604847288afd046e3a1a000c00104d92a5600091108f8700043e14a758002332a538c00117ad29be0008e1a94db000461b4a6b80023ad2533c00117d120fe000883e948300048fb42f180020bc251fc0011f2d28f60008fe09477000484d43a380020e8a3a4c0010e9128c60008ede943f00048cc4a118002456a505c0011e6527f6000918293f300047f949f7800245f24fac001221909be000826e93cb000469449db800237d23fbc0010fed267600090cc9333000483d4997800243da4c2c00121cd25d60008fae92830004876493d80023c1249dc0011cf924e600090a88c7b000431e492d8002331a492c001161d246e0008d408923000424842f380020bca244c001091123ee0008a10917300046f448ab80022caa420c00110811da6000876885eb000417a43ad80020eb2429c001210d211e0009002908b000480a474f80021d3a418c0011db920b60008f9883a700040e9482980023cda413c0011c8d033600080cc901f00046f3402b800200aa401c0011bb91d960008de08e4b0ce40c945c996060d2429f45998bf23ea412b864d1e9a0cec28b867a86bf2a74007832d06be200c49f8fd1231e266c4628ae1022207043928af10f4a1e8c1a491db0bde17e457e8a4315ea2bfc2c184030b3217243aec7650eb91c967ef87390d7a0524090872490070d2c298866b1e4e2f8c2c3435f86be2a723a3c001100515262fc8257080219ea1afc32d001e2c0c1af893f0e8e152446248038a9a1e941a68e7d095a31822a4cb03001e30c42a4877d80020bac8af854d06960d345088c6120291d1e0e083490e8d0d7e581832d001e0004419834d06be22e4578475789060afc30d877d0adb1d5c2b646a38d463972196c32d15391ffe15f82c68fe70004599478f83820d823c4c58f2161058e000902517c60bac2f282571f8237040b5881302c61772196cb0118620cb46fe47879606003c61887870f1e377c392c349148519060e3804c8b9707242b645878002287a2a4c84515e1147e5fa841b09fe009c09a400f801e0c7c3c440b38a8e1474565851e801f003c0598c31153a24fc4178c4715f1003e3c4831f0b0e02cc2958a731862003c40f8a9d15f227ec7eb8aff048e1e747588dd91486266c85e8640801f000429591c50a8e3c5c00784911e1e172c0d9854921361c9428f84d117fd1f8e2e087e1995616243e3ce1d0b611f162958fd68f1302cc2c38b0306be2bc42aa909110a51d1e3e28a428b9700041a884908b0f0cbc18f8747065e02cc61885870b962a7c57d91070f11172e54e8c310b9602cc88387468f1327f4337899d064e231a2c3c7470b0e02ca3b5c31122391d1e3a38767863e0cba3a8cf7b0a3d1d1e0598c31153a2b8458087590eea20bc57c832d058d1c0e2a385768da31e1c3c783430da11bfe0008ec521cd190684488c480af1d4c3ba80568b0f14a440140d58bce396a059c32f063e0cbc06a858701662ba453680011e6a24ec0af85e71052466457689971d4e1902332c53d0ea102ce38186ff065e03542c385e7186202cc73a87470cca2a6449e8af315ee266451f81c71fe90c1611283048e8f000482991988e4f))) (q (q (ReplayFast.packedGroup 6 0x40e18a8102823b131c38f405180a20472371c6e31b591a3632f868c889f02642274ebf8ca62562340c04f0d013ad60d9902a884b0bdc81340d7884a035a757c0152349001611e8004946b24c443981c91299246648c81c314693aae87481388d3715343d381b72229120629484cb0aaa120434d4ea38c9e47ec28e41d383a6065240acd5110293a1e1e384c3152d39fe30689848097027c0254bd787462f5a6d2cddd05fd1d266d284cb0e9139f604c81169cd7193c38f884a9ccf13142a391b50a39212e42582f28d93346465e8d470d92307a556c34d06962112555caad155539961ce8e5790061a0a3d5c55d13090e4e2c583c10726134489c46d18a6a1b440608ceb03ca432c67f86771e7a1eaa72ac1991a0a1f0a51dc5471d8a19ec3078a3a85c70a04171476580520df43b24e53827213243414e47878e368c17e498d92d60aec4c649798cb625e270dc54d06ca15f270ac60f0b5507ae0f58f3a9bef07ac0ad4df5892a12a44c24ce188d233826f7cfab0f49308e1758c228be7193c2f991ee9bd30e742734cf98abe19ea04ac221012a0a42639c3fd07fe0f041d44c3d8bd231cc8594c23906209e47dc4769a2be161c05a81e10ed12e566118c3d172a33e26f3c8270c69155e2ab85551e21379632b9044949f08246ba46578cae293a6f0d21505fa37761ce839505e537662ab84cb165237ba6e0c027099a2a5a6d1c64f229536660dd81b709f9365e1a28a9d96ea18d41b1882704222a726bac2ed05fd3526814876498c30f142b0469f8d3e3182527c6590cb6293a671c52519c53506639828a9a5338f41e780cb0461343e79585ae989b03a4146417181d23132096c171025934065a381690a8e3c4267fc74b1d56432a18dc2e7063533c631783890b5d33b60f3876899cf1c3c2be4ce38c96151c84f91ba99bf01cc66bc03f0335332e2a780cc999345c47af867a998f01140cd4cb586e638f264bc06f02a9323605b80cb09692656459899498f740bc72a84b498f306f4696447588ea2972470c7990382071c4704c73989a0a32635cc5311ed055e0ac859102ad31a687c8a3f2319124e25284930199319e43988cd011a227a630d07f007e0ffa62ac3b907f530de7228d48986320c431b4c138052005c1114c07898613fa5f4c1d10a5605a40ca45578996155a5ebc8030ca12e7626691f2973707840ca4b8386a20d3c5ba4b7b898a19425bac49709560332599c63d019a20c48e14b2ba32e135257fc2e906220bf257ec56b001d2be678f89f895eb004c04e872295a7179c6734a9f8cea18c254ec60114e70f142d74a4388ce46a20b1c80f02c6033251ec1e904dd27ee1bf83fa933712f462a47eb82da47f23e3c60f0c1a03323b9c7eb07451d9e26687488c87307c8528caf1d823652275cfd9099612067dd84f88667083c2d543318c86028c275432f83ca392c51e811e865b1f1c7ca431b848e0cca007c767001d016e10a8264801f0cbc73a800f06360cc402d8527103e0bac136cd4505fd016e1978fd106620cbc18d800f04da016c8af866b0986398c175834d0d1614243c4879109022a5a02dc26d06620c6c00782eb069a1dcc02d868b15a61784196477386620d3418d800f1b360bac136852d1fae1dcc54f426d86620cbc18d800f103e3944299854904da457c33584c305d619447228a9706fe1e42136c31b001e207c29690d504da2a7210bc5f90bc2085a1acccf506a50cc6198831b065e2a7453989fb13360d6473a8a4286b30ad41ac8ebb0e1a091412386f715fe44d46a78afc95df2bbc8484af18ac23c42570c15f1d4d20ce2fc867b03760d4c15384008c8f413c89a433186622bfc54e800f0636435449f8b2b15f2071c19785e91066287c5398d9b103e1efc5708af51eee057c20186fb148637940f990331a022bc4288864686630c6c2f485f90cf614ec54e800f21aa24fc5958af9038e29cc3df8af502be0cc2595c00f06362c3e296881e8a170b6472b4333880613040af83330a15231629688c480b7435402d4b0188e646a2462c78f11892bde024880280b714d402d4a9f9f4e28463458e36918b0d2c508478f8aa2335a39ed091037647b2368ca9f0d05085e10b84008a7f057c39e431b86360c7c58186530da20c6e18d8a9c89031acc7e3431b863619bc193848086372bdc2408e5d063614fc581448196021204587800f03e624fc4628af90382266c15f878f09ae1c2c241875915c22dec2998e1305b92c3e5878af709022c0449f88c5001e418c29688330f0e15448df854f03822bc41a58e75019a290c4cd8121057e1e3c26b870b08f61d642bf80f116e92c3e3518af7953a0cbc3378327065e003c7e684811cea2bda57dc1c10f9d2bde539893f118a2bd452181c120992bce29391ce919341b44644aef837639fc1a94ae389ca073426484c70442087c015470f817203240f7448189020d043874add8336011c7f34ad98aba0332275c5351f9a138426487ae84c713ac13148b391662b64212842318cd2b666cb842918d108fe11f8b9d084610a45cd48b398d6368c2138d988e1f003c459870e95370d0c5fb8984916722cc7304a938aba338a459c5350cee131426487af089239023d7c7af03311c3e321800e8b9f3adc2e791648c8714d47e684e109ce132426383a50c86011c3d745c98c122b62240c00f0a6a) (ReplayFast.packedGroup 6 0x31a431a8aa7197f38a457e4c6982a60cf45ff867f05f2300c61dc771001d300e5538f2a908b06b4079884503e12ffe0a98daa867b054c017803510d246342f4833d103d00765cf823d00392e7e64f814319a91e160078705874232da0a9c02f06ca054a127ccbf0b8d054e4348035005e1e1418f824f035a232475587050bce187417e85c101560e84327864d0626054c0078c031c3a359c44490d1110d1c164348035005e0c7c12781ad11921c1431948c98c4e0b023c2c24f005e00d4434821f044217a418f85c10cee0cf469c859f0f0a0be47988863996e003a3c2ce5d20290cf670280f31c561e1425842c19c0a38c2127c367005f00d44348863064a3f6417c802f1dae1dac7528145067a0b0431a8aa71c52093a422c49915350b06434803510c63f64192802f1dae3a943b58145067a0b0485188c90ee219fe02486dc858321a476b803510c63f640178ea50ed6051419e82f90cfe2112018ccbd1b0a351c60f8c771aee3654100818700620b02422c8690cee187c5538d0e8cff21a433a8b0c867b463410f82210bd2207c87c82af08d60cf47d2828d088630ea19ec5e906aa0cfc492849301d2409a127c56b119100be1a0802e83f733dc6c8402f90d23b5c01a8863064a3f6417c8ea50ed605141628e3506aa07ec0098017009201142e0800f0b2a00bc65b8e1d079e08b4064817510cd00be30986211e4e3cac5ff8755005e2f745fe8bc717f6308460a81a1049d07ee434803510c60c947ec82f91dae3a943b58145058a07ec2e086dd18d2003c05280ad196e167c28541fb806a218c192876b028a2324434803510c60c947c88f270c423f6417c8ed71d4a1dac0a282c50dba38d4309835504462a9c0fd8f2b17fe1d540178bdd17fa2e7c5fd85c70cfe2ec2162c21f0442170480a833d067e088410f90291a7218042cd9059108a0b146f180f704f60cea814c33f0bd20d547c88493204f45a41d08866a02b17a40078fa51fc20a347c88cb70b3e34e27c8c03d18753b5e1b1886298d31b740079197196e46a4064817510ef03fc439486385fa0b944348e5d23f60dac75680351d562eac38d866f01fe21ec43b886320c2217a081c323020525166d3800e8e7f41a46344591887a3db2218c431219100d6191803503ab16441804159928a2fca031c43d074100d6191830106461cfc1b581d51cee0562017cf91052e018c01780348e7f0c8c8bd8e771cba0bf4177873e928b35ac1f08d72884f109c4a24bff88622ffa3aac75517e50b2e5f98d6d07be35ca031c0db047a0b2c76b80628d2b0c8c34a8300a007002c65e4ff386463e7c0ad81d502b343ac0ac46dd8dba0e9a39fd16f0e7d369e6dd8c1f0ee20f848518dcc8017050c005486f847a3652435c3e11e563732434d06d1b4d219e07f8cb110ce21ac1c6886890db3e4411e87559ad60f746b646ef90da1d5443746d3816e031c0f8469586461642162cbe305d629d2001c0db052e0b1437786950da6000a755ce771d553f9e1e78cb69fcb167c65b45918b22410a0a9cf9f1d19040e17e810302a53f861d08e13088e419a73fc0bf1cfe19ec2398312806300c40178c2c8b8f2fec61085c718293f7e1ea8cb697d72fac5f84c6f80920c0201ac03518dd3f6618c88109a93192c6a44c33811a30ca6d4d1a908e615da602cda9180a0f846ce4de1872e37827d7c67b068e3eba7e7c319102222e27e2d19506013ebe23980c29f5b46547d4d0e51f37470417f4f998ee215ac257843f1e8536866028da907be36827cbc38505e53dfe7f690210cf5369e6d3831f1e2a0c6488e85c51ef723ac6798f77968604845304f15863e292a6d3cda7064641cc78a8e0b060128261238a089ed325645448a61212e2d526d3cfcf06463c0c6d38b6116de12140074f0399c2101c402836a9d1701247814a018b620c4c745864f05f5186e500861a9d07160c2f8868c89b70c7c5b644bb82220f1c27e84fb0a7612ec26d8e829e9f20044ba42a38546184279bcec51e6737d44ba857e9e2b0c8c6fb4f079c5620123afc75f23211d462538fc5035e3eb220dc3510a4a0d242a391bb0ea211c420d80b3004e05d25a9c95702be2d4a2abc7150aad3c165c680a70e313be6043880d810620323bec5e91fb91a6e2a6877d0176075c253869a8efb15343be8f108d3744cc3d1854d0e8e3c4434d916d1b313b8e35f84fc8a8b3dfc2a284cb17ea13da62dc22518b53b862c987f696672dd459947d98fb220c48a780cc9567077c2988f931566065201fc03f02a93b7e1778d0094db29b41e28ee2870701f45388a4714ea0e0c0154ab3807e2aca4f2c80309c10cc68c289e506613b767518650955700241fb47ad8f5a2aaa76ac21f11713b3e6758e65043e12e26f0c84b05f936b666c8da29b0f39ac17e4d3d838627ba697c1c11469202e15c8d868d4304844b643cb87962a5a282c80b0d421412421c28f10860a42496c525103d1c5e38b892d1a793176180921924292e362f480b705ae372c1454ad98a621fca51dc55f15b1002e679813b001606ac65e8c1f028e351a51ac935039225423d9ca35171a1ecc560484b8c9e212a17bcf17147504b617b812c8a17179c2854a9b86822a6a608d0651bc11c1e0d987068e3f14d4060440d8a52103222dc0f31a5d01f6013845a80f701f403d43358ca6317218ac3351821)) (q (ReplayFast.packedGroup 6 0x168431947e38bfe16c23cdc6210f1740042d8473f996e33dc1e7471b9f36002a300c00f001600bc3008029064a1c6c10682070b8a1cfc78f85331c7a285c620856a8e7f00bc19286010b8a00a4350471b805e1804382c029002a3f3a0a9cc771b2a357460f8cf304e232bc0a946a19b761dc44358c1e8d2b25dc09089a08c0318040074643918e230424188c28c03002c01786430c023f6434a804910061a0c27085331db63e6234ac00b005e190c3008fd90eda417434a8a170ad61a840158683073e12ba350c00b005e190c3008695142e15ac82e83970d0612ba34ac02f0c020c6434a801705fe193469485a88d2b00bc7ec876d0c86180418c802b06e616a417f46718bbe17b2321c02f1fb2002c32182cd0026005c2718c8509ce484c257865b8b22003a321c02f0c030c942e2402f8016112c7e2802e85cb0b94471847f119500be0178300855b17044a2402f805e002c16885e11fae0ab426e8e5d05fa193417782ed0cde27d473992170b8217ee39f871a805f00bc18045919b76307c1f08dcc805f0b440058d9b005e1c4c1564431886232fc31744319e5630ea168c66f149500be180800b05a22c3c01785bf0ce2312219ecda1001d0b4610f800b08960b4416a85e90e3606b43698e2b03e220b4079828d1dfe18ca168c02f0442002c2df8945142e003c2b584af0bd614cc1cb8ecd12790b3640184e2805f088410f800b089600bc16690690bd21c6c401873f1fb606b42f486d31c5607c441680f3051a18cc18a9058859b00bc110821f00160b3416885eb2262200c341802f059a0b4411085eb074a0dcc257866f0b8a2bf2172c47d090a2342168c2210cde17147cf8e5d05fa1e2c2d4828d01063362166c00b059a19d483c84e4859b002c7ed8221043e0b3433785c5180a003a166c00b095e14cc86f8a94805f087c166802f055a3e7c17e82310c9a32d42d442ad801641e4271402f85aa0cf2005c02f001601d41568695232a01e46ba8d1305fe3e9c05b864d04be3ec2156c00b00ea0d5415691951f8a439406280791ec235d419282ff016e02d407580ed01de003c2e282311f0235740318c771b2a03fc3cd42ad8d2a002a055cdd316362cdc58e8b6680c735b46b583db1ae5002e017800b01561f6c03183630601018e055802f00163f5c2f08063055a0da454f86370bf617dc8518f3f087a30ea156c06301563fcc017800b0bc20ab4422863680c702ac7f9802f00163f5c2f0806306d62a7c31b82f90bee1dac75290a3028a0b443b88885183e21bc6bb42d180921642031c0ab005e002c16a82d1055a0c642fc86b50bc218bc031800e855b002c01785f9001600bc2f082ad0682407a156cf390bb102ae7f9802f00160ab405585e10c0102ae15680ab1aea00bc00582d506d2388c18f903508bd0ab67f9802f001602ac6ba82ad08621dac1928f6120021eec22f824505fe3e9c0a282e51116226444086591cb110c6017800b015635d4156832505aa117c7d39034855b178438d836b05f6388c3119035055902ae005802f0862190c19283690bf23f5c2f0863301e6381405585c08c8710c47f9800b005e17843008e5d001600bc80f866f08bd18060d682c1208d10c6005802f0bf200bc0058431064a3a942f087e288bf353c2e044318bc20dac3118e5d05fa407c156c64d0bb102ae2f085f71ce610c4319400b855a02ac0058d75015b3d8432180ad11210ab60058fc8815b400c60f400b81563c5419180ad06d20c64017800f183e365465e800b112208f46bb86af041e1ad42c482ad0da6177c7d98e1d07421dc21bac2a904bd02b6055802f1e2a0c6419182f9001e307c6a38cbd001621cc0c38c77008a39bc1ba845f0bba3d542f280ac88bf16247988da686eb38741ba8770867b19bc2e240ab863e171201ac225172900be434802f006a02ac6918d131aea3d847e28079064a0bfc7d380b505b203ac7c0826501fe314c42f891712062434482865b0cc6412440c40ab81560d9419e415392c61a8443e40ab805e3e9c434802f1ec235d480080ab1696429422f81530c6e179c1d083b31b75054e01a8869005e02ac6d58f611aea40045a5845f0ed609945ff8869005e02ac7b08d7520022d2c007877102a617fc851445f805e02ac43482d9001e4294031856b08be0e841b98a170bce38a4678445f8ad638746dd83b30bce08b4317845f0149018e312862b00c6054e3b8846707aa47bc60140ab805e3e9c3008153006a00bc6ba8f6110d2099419e83690e0a1eec007897118a6039405580a5231e00f400b80471c563f9a382c2350462168c06386d3001e23248c787048c030d0430047bb912a1eec5f3823d1aa522566b092051a9513b644c88931102222c44a888f10fe2234329858305ce13b2300caa7067a0c940a9802f1aea3d8443485c1001e31a48008c090742179c33b8633088e180407b8a9a981300d4434876b06aa32dc70e859f0c6619d42f38cf7079e2b6c0138017181202b4687c14510cd33de2398f6698d30d8c19e4bff8882314c17f814523f603fc42f4aa7805e3e9c01a833d10d218b43b58153005e35d41328aa722ee300c00b91fb1f22051407f8c5310bd2a9e19e83250b8200bc7b08d7510d2400431091d1005e0bfa19ec02f0601054e434802f1aea0d045a5402f806a4654434802f02a60cf45ff82f906d2) (ReplayFast.packedGroup 6 0xb61b2802c833f19d482c863280c3089443a402d88da072c17c8fd906460c9418c800b06aa17042e286131d1a00b41d0806104d2087c11085e9058a207c37581450a72166c2ce883d1f7618cc28788fd1cf632c407f807b019e0ecc49f875510da014c6108bd117fa303c5ee829b08c60b22030c3a11d1a465c6098eb3028a31fc43381b302ee132c8f89039152d00b60e582f91fb200b402ace0115f100b600584c30632072c19285c51d1a170423682f9064613a41aa87a909ca19d4797908f20b2167431990230c52004c016804504423acc0bb8e35180e39ec00780cf0306015447f806110e501560cf836f00aa2fbc5f88b9317d6109a02ac6dd01f601540a08e9a80ab2f545ec8bdb17c201545e946dd97862efc5e28bcb00aa2ef2314c5c50986139433a85c120b218cc70f82231f220a341a08fa483071fd43de83dd187e30b43148183190511b6191861f08da38ac3cf86dd0de30e8432d446d8c3e072c17c831900161b741d0846d0d5e35dc60f8d9523c636ea236c5890ca20ccc6a484af09e211b46e48dbb1f0e37342c8842315bd1b760e582f9064a1b7400546eb8fe21d9c01546dd8b82171473985890fa630ba355cc29184a32b21b7cba9185a2e9c5da8bad175e118c1b787210d5518a664783dd1921187e0e5800b0bef0be42fb8601902a3f1a2fbc7131f8d034e0698e9a8be7162484744ed8bc217dc31941cb8646072c00582ff05de3acc7fd42078f4617020e5c31900160bfc1918325040e3f646d182ed08420d5480087bb0396336402383970b8a31dc60f8d951aba35dc06882710de20a5c75443978bce19dc21e8637227e18ca0e5c32506460bfc18c82ed20021eec0078355072e17142c88cbd183e3c1c8fc8d471f02072c68c4397864a0c8c1038fd905fe0bbc00585e70cee3acc1cb91150cf22a7a23fc027074d11f62e2865a872f179c2e0800f065e3f94319432f894a161a18fc31f08fa12144d4431f938e11fc4d1420785fe081c1d0864f06aa0d948fd90d919621eec1d942078632002c17f83231b460bb4177864d0c9e3e9c7ec8fcd09c2138c0bd8e070cea336480080470522485c13283650f7603fc63540ad8cf213e2005c207015a002c1808e0b06d6077480c4207815a002c191919500ee01e403a8fa70026078439140ad863e02b2081ccef20162f1a056c103015a01240058601040e0cbc1d3837309da17cc007432fa0ca3782103c6010206002c10381e51fc633fa103c0ad1fb2002c30084ed02060cbc6fd80490dba003c0248537072e138448d864b040e38f450b8f988be715ac21f8df8815b002c2f9871f020613b475780ac8c03002c08185fb88620e848988f1f0e3e2bdc27045f3864607740ad411f937646a2081c00b023e37e4081813b8e961114865410389da196c08184ed0016047c29b8e130c01040e19791f9023e002c0818df9088a13b429b8e131ec2003c09d877108ce101c0a9411f80160cbc2f9811f0e9611a425980e9219517ce19784af0cb613b62e2832f865e002c27685f30e3e1f8c27045f3865e3d041d044ed865e002c218c5350a6e0e82197cf9f0c3e10c400584ed0bf619dc197800f180a17cc521461f89da30ea2fdc43109da17ec40f860198261a8400745fb8632002c21884ed024619dc2f3800f0ee20bfc327864d05da17ec851861f22e917ee3b88dbb076617ec8528ec10c6917ce2f390a31e52187c05b85f28bf7169c85244ed89da10c440f8f2718261cfc00744ed8862002c309835502460c7c33b8f270c5218742f3800f01b732dc2e085950b461eec0ac83b31ab2302c6de8d8b0e560a6c06d86ea82070774081418f831e0512218c7050c0217ec2768675182610c2300c6010e0b1c14276800b0a6e39dc17e8e8d0c9a19bc2e0800f0fce1884316879b0b620dac1e48f3e908b088c26a8e1e8e0b13b4005852b0a6a0c9417c85c10e0a003c65b859d0b3e19441bf8d3916551c1600585310c420c94276852b0cea1c14422821f068214c429b86751f4a2c2c60648458a6e14c4811852b232e3f4c1b292108e0b1cf42e044ed860213b4300c6751fb221a2276c301063e002c33a85c1001e137c65b859f06c618ca26fc2ff0c9a193c7d3831f0b8214c429b852b0c4218b48118ff7062614c429b853506aa168c1f387bb03c20ecc658402f8c9a193c189400b8016112c7d6802e87131dac085402f89be00bc024860100160e2427084c70e350e26017800b09be1c1430085331e3e1c4c87c918d05aa110477f9066805f00bc25c800a805f002c82e84e1001600bc30084df064a112c82e8d9b06321db409c87050cea149c17f8fa7001e0e242b5837310890e26007864d08820e246ff90231a2616a490b82c122a6051485284ec90df2f7c5e4486b9c3a347c09244df801621ac38284df001e131c350486b805e3f6430087050cea21a65868944908b3cac714862e866717dc1998d4e8fc7131c024871b9b360e92382c02f0e0a0be43008fd9064a002c38d87e3103e002c30087050e36366c38947e38092170429984dd1c020eb238dc00b005e0c942e084e7005e1c14005852d09c61804325871a8f3718848bb85b08e3717fc7d78ea50b611c16017870500164174270802f064a1704300800b0e360c6433a852d05fe19343cd88450fc644fc7d7479b87121e6a422cec11033))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4845a442c983561e02162c3d707ed0aa63048a0c853729644a99097169d0a567b48b2e84df15548b28a712246105c2e88a3084231b1450941ff881e3d520f3c3c106f231542d641d9a33a381c1fa41d5882a154a0e5c4b518e504a61e285890d5902b68b88f8907ed002e32686090cf611bc2ef40018002002c0948319064a0c8c8ca90e500f201d403b80b7016a03ac07680ef1f4e0bfc00a8013002e04d432787231f02067c12f80ad0172003c0ea85c107a2072c31a41d58bfe142c88c84e318a603fc0ea8908815b02b409441d5a1a2242a0cfc289052217948b940ad86320c941918001232a01e405a82ff00ee004c326864f026a005405b8231002e02e400580ad07a22a5a056c5c5015a16aa094c1d50001036e1bf84fa80033e7c00040038602088449e400181b6002c61c800100061da206dc00305a100067cf80010006002c06d812918720dac0f68586825304a406dc0010006002c3378295033e37b474685c501b6364c83183a123e9036e001800b000219bc14a819f0b8a37b416982831fb60e8406d419f852a0004001800b1872067c839836b03b21e0417e864f0c9a13ec6e38e8d18260f440f6866f1cfe09bc8ac419f8002000c6fb800305fa0bbc14a8ead054247ec1b382df016a04d45d58c6d10e5036e0078c05096611ac3d24001800619bc7cf80db033e07fc61c800b00020e5c001836b03ce0eac2c384a501ca08b20f3c00b01b6067c61c81e7212107fe094819f9872000400182fd02763c0c23e400181b6000c0058c390002067c0f3c6790a161eaa000cc3903fe000c00585c3052a00040248221001e049414d81e6800330e40ff800300160aa400081e786d638440cf4001842230e40ff85c3052a000c06d82fd05de0bb411185eb0552003c005864f152e19340928fe106d60d1418a81e70002067a154c5c30552383c89d867a8553000c19e429b9d86101a14ac003060107fe00181ff05fa002c32782ef152e0a540f38586852b16a4326836b0c4628020ffc00303fd084606d80031872361a0ffc5c50b520bf20fdc5c50b51036e7cf80030cde036a0f8c4af07660c7c6da41cb8cf213fa0adc1e702b5036e06d84af000607c42e182fd1872003c0e5813b1809072e00181f101b6170c0e5800e83e3000c06d82fd0b8a16a417e84af001e3014637913119b1072e2578da081b73e7c06d419f85fa193c27b413b98de336206dc0db02530b6409440db9f3e000c1b580db03ce04a60058c390b0d036e1a1800306d606b40f880b10016036c6378dad05f9036e005800306d606b436987811c561e7c41682111ace1fec8ec87e7132900be0fd8bfc800700bc00180db027637aa06dc02f000614dc7a083250b8a036c1b486771bf6003c76184070b22112408b40db81b60c9401780030a6e3d042e2800b1cc6365460f8dfb0cfe0c8c18c800b06aa35747578fa705fe07fc3278d851b4644b415486e281b70c9401780030a6e3d042e28df9001e16443b8844508ce201408b402f805e0da400180db08622b7433b40db800600bc06d83690a6215fc2bc80f50c5611a425940db805e0c940058003119e04a42e282c4805f000c2fd80030016398c01786f1064a1714309802f0b8213b400580031cc61d2c1aa836510c6167c3198d390cea09dc00780db05f2465c66381950e922d1a017c00b00063f6456c800b0006398c811831906aa0d94017819f1e5203a40e58e8d0591072e00182ff1f4e34b45c4419f987600be1b2819f095e408c001832500163c9c2e086210c4e14ac739802f07ce167407481cb05f21fc40c9872322d248420e5c00309be12ba017c36500060c8c18c800b005e0bfc74685b1174620f47dd88fd0325067e257800306460c640058465033e072c1bd83d117ea353c2ea83328397002c18c8323000612bc61d819f88ca0a54793852b0832381c0138a9682533f6416c858680070d8c1b28002805b20ac8e940038632072c746819f005a002c1aa88230252004c0139197074e09a40078c1f1b2a32f46bb8d470b221dc411e81471ed6165400141298646002c0e583191d1a067c2748eb3028a307c6ca8cbd1aee351c6798ef5034204a20cfc3250b8a00b419185e70cee17040e582f900160a6c319819f0b3e19e42678eb309f90a6e19285c5005a3f64197800a840f15ac7908590805b0d9401641299d3a04a2016c02d0016418c1d08207001e16440e5817106320c8c005802d1d1a081c7ec836f067e087c14d82f906aa15142318fbb20c60e8465e8d47183e051c4334463a252152c25980e908c6133c085834102f1118e83183550682118a14dc29b23190cfe191802d0396465c7598c7f06de0c64746800b20c60be41aa854508c638dc19f868a88c70e845a38d0e86df081c0e5800b005a418c1d0831905f23f64191836f043e0884007859108c61794701846d1d661afc0138f6b107a1942236ce1709fa42c47b544638b121baa1b7c2070396002c01683191d1a0c8c8cb8c131d660dba213d0ff19510dbe2a586cd07a202ba14dc4ad093230f44928fa4840f00b40058325040e1712016c3650c3e00b40e5831906aa0a6c35782c9858a351c60f8cbd1b2a35dc30981470ec10a6e191861f005a11b40e58319058a0a6c2ff90f8858b12bc378429b98fe465c1d083551d1a38d4759814510ce06cc0ba832b0061) (ReplayFast.packedGroup 6 0x294229431b856a2e5c5b0401b86363f3419a801b0e0741b418f4485922e27cc6238a1a8037006c191831b090a1c0c287c5f90a1e3f5a381c8471e991bf649b86f1922e0ad44334699856a3aea30fd06d0c3e25ca242c01b06360da61918de51f9a0d8619a847c814b029459b873f16cd029615f80a5038e1a641b0836918961c2a052ca1b14b22d940528b10867f1494381431b80360c8c242831b067e12762f3849d20da1f74836800f0b82454c20386fd132628e456886f1156d1bf60d089d1056a219c5b081c70da51bc61d88d6e893b179c2fc84a10b82127431990111d3e19262b0867a894317e43ed862f01ea401a19fc21720da0cfc378431b890a463c24284a120da192400d8323090a128483686f103420c6c15a84650b82433c0de83570e161bf442644a18bc217e410b84a115a618cc2e08f651e75219e495892315d6257a18dc9c313ae24044de898313120c6c4d54781938626cc4808983212e26220d0c1a112e5187e4eb89b31306262412386550f01121600d83231bca187c5b08741159e121400787dda30a14f2242cb6f090a1cd45114741867e2b3a30fc01b064637942de84650a7f0cd43f144658d0614b426384e70f1e3c448de854f1ebe46dc0a887111e362bf2229d0bf128d06864f08a2513ce245c5708a14814b08940468c588077054470283f680370bf4052801b05fe00ec06a8c7f0652465c0d08de512b106861b280ff068e05d2069c50f1e9900ee052801b06520bfc7e6800106aa465c60985bd027233cc65e803b0f963ef46c28de5075500ee07d8c7f222631dc7868dbb00763b9c6a381410342061c069437587ea0fec232837482c717c42c1875e814b02140088083016202ec1838c3903de01c41948bab18da1ed200dc2fd05fe0ca4357800102c623046f29197182604e426a861f112a1f747a0849d118e006c29f8741070e0294229453f8a7e2352229c5e708a51d06048872f15121d04433453f964e29ec5248b1f0a7e251a00dc01b11b91f7610b88be8c3f463c10b87aa88a7114c11683630fb9029677e80450c3e0292463c49d1e9a002421b8d7b07ed0b465488b5912c20b44461c15f1981230617e82ff02c616f48cb8c13065213540008e1f13f235ec786401b9646270c52a8b571672252c1128121003522fe6f287aa82c70bf4194800102c63794451ca8914c225644758b6116aa14fc5a14895868a40720b1c52d0f0e153c2a8834502c51e9e244822c89d714ac27541b3978206cc3d3483b96de288c1d58acf151220ec530486f8eda3a1a1aec95916de288c1d58b61159e2a2453081c705760d72371c60722ae2ee412986e281673b14059447d88fa288a434d1a70b551b762a286cc8167151c29291b501651b0636086dd0de11f4e49a8abd0d8a2b12390ca5f11d204845a04701891238622bcc5370a8e1c842bc45bb8b761c043e9437b866a29ec524837b0f01192619a8a8916d62cbc53085bb16da34cc32f82e70c9114f65aa8b43052a14f45b0486792b22d545a1910116c121364ac8a8914c2468c5aa44e989d227ca423ce9310570a9c3f347f18a620bf476f8fc286670ccc58147e78bf217ca3f1ca8912b229847918b548ec70cd43ce87630fa72db45b78b6b07563d6a2e6cb1716da2a244ac8b550756057c2e643ab87562db22ddc5bb14c11eae58b8b6d151225645308b5514460c6c5a145bb96da2a2440e8a22830b0e8400785bb066625646598d15030a31c2055c3a1001e12bc055433f962e2a244ac8a6116c22d54511808d067d1e6e2ee85d70c1640723c0cc270f391da65fa8dd88ecf0d2c15480cc8ec3003c1e887708e97003c25783d118851d262678e488e7f1954623472b987e322c61647218a8e479228ec5471652193c28e4705a1461dc2276c4ed1292254c5c5894a89d327842748a1a8de327cc49b8a3915522adc5348abf06362b52371c55106a51b764ac81c10da72d544ac8a89209a2982360c8b111ea228c45488bf109a23ca26fc4df159d1476680851c8d7f2a4447a8ad714ca2d245358b668d572e642ef44df89be2d8233fc2a70c8717642ed858f083118ae0d981788c5314dc72a81168ab7156c615461f81720b122f9cf450cf50b9617286428ba3045464c400d86f200322d6d1b90192475a2c8c3fb1875143e287867a8aa70d34423454ba22e19ea27fc1c909fd15168d38bb8836f15543fd81b71e21085e2fc82170cf5142e46f88d71f3a236227fc1c1121d13b60e481c112a513a64f388a314d6283a26fc8eb14c22a245358b4285b322fc16c893684c3031c1308fb8896723ac5978b431336256213ac08d04e907366ee81cc818319d406044a5878e368c2f9423f8d5608fc0a18c348117022c0a18b9088fb2dbc7b18ace88db23ac5978b551512256487a8ace85a30b4447a446389660f9a016c02d10de2eca20acd351a860f845ee40ab81560ccc6da440f9c4e41dc5634407a042428c31743e7835e07bc2bf43ab9512091c511439786fe3884399438d8f5e02a405a817c86f72cd45048a7a86eb03bc25a436f9a4615aa102c58f040a07fa0ebc1bb03ad0da65938b3709062c1a19fc15f0d810cce1998b2e863f2a245308b6d05ce0c7a19ec5e31eaa0dd42eb4333871a2c5a197cc1b0a410c7e544903714450c662928c1885bf195446942d98386070456342d194ca)) (q (ReplayFast.packedGroup 6 0x18ca026d06d016612740dc8029220e2a245b7833516c22cbc4ac8a6116862c5c026867300b2060431d41cd839a226224ecfcd037341b4059853d20da02cc0dc88a316c225645308b550896057c16c8ace837341b454440b38052002c6f6846f093a3c5c05986ff000212a40dc449d893a0cd483687e2893b002c014906d1bda11bc24e862b1d8a10745b68a8912b22d5458b815f08062ddc3f1449d898a338c76e446f9bda16242f28607177232ac7da8513109d0dd653f8a2b124e29dc4568ddf038615b43ca42598b1217943038cab0bb2083c366832d0b620f943d491851c0d030e3f287b911b61fba014c00b04b2000461c82d5018600a41684367866a0c7a1b1d06d09650d8682281ed8cb225e20dcc57b03da1bfa014c2590002030c00585890c0e2ee429d81bb068a00a41ae8a9b0ac21fa41b081b907f241ac28991450ca20c4c36683eb06ea2744232836306ce2eac475437586ea1194158836306ce2eac46f88e90c36120c46644659ace0be43dd43f984be40746ba436180020c8c0adc06f02b50d76303858907f100a63038bb90b1200047628547021e00a41e0878a84b3030c0058259108e353c168c3350e0509660618129a0da0d82087c58918ea38ec12c912d004a1352061c00b021e42442ff8bf70376030c00083450b6a2a72061c10f001642440dd83530196030c005810f212206ec1a980cb234e17fc29681a70d0616ac2da8ada821f41b4094810f08963f3445141cd9392260c4c489bd14d6264a087c129021e0d72094c00b0a5a04a4005810f0a5a3b1483681cd0f1e46f434184e71e22192c8db81e905a221a48d385c507ca16c2168c60f10ae03320e6ce931cce18ac0e682dd0652447436091850b8a0b446c484650572279a232c2d11b120afc229c9f315aa0ae464441cd85ba25cc4eb89891202482c4e1824702be3432087c00b021e073216ac5ff0b6a0d1c6cb41cd8b12181c36b82d5000219ec1a381cd0ac20fe61e2846f20ae16c20e6c1cd16f50dd6329900f130225ec3d0897685ab002c16a88471a9d0b5600581bf8c0e16242a285b10dba17141e083e5078a1ea463a8a4f1c7504a60008c391e6d043e2c4860717721544094886906a6043c2da82a708bd04a630386d70a5a3b147998000821f2ee42a8860723761624434854506a617142d882a7078204a2005cde506ea002c0df810f18720b54036860307f20c8c52044178b06272a208d0830eba27321c7c4bf136906fe0df81eba0da29820dfc00b021e07ac83681bf151107ae836892d03d50dd6005810f103e149c18d41c5a0da0712197c9d102c72db45b78b6116d629840b18b16821f41b408781c593a207145444305846a1abc6a642b3844a43bc56841c596da2dbc5b58e8314c10686407857e821f002c2f281a11f6a043c7a585f900da37945448a61037f054c17389d116d612141828ace80db01b4000410f86ea37940a9800b03420cbc53085e51f6a441c173833513a22cbc5b0885112b22dac5a1885516de2c5c25e84830e6e01343d080591be63f541c5838f037e07142a0810f0b0a0acc75043f99512054c59789d112b22dac5a18a6111d608941738ce51eee1cbc3798308834337940d083759bca2a221b4c64d0fce094c7d8433d859e1f9a0d0cb5503422742197c00b0bca1efc18dd06d03d50b660e386fa84cb071c16c41eb96aa274454481a192b22dac5708a60814b17e4036c345068e2dd469c401b865236aa005c01b0c9e0bbc0528c3903d6002c735806d1bca14f20a9c15314a2197453141538cbe19845a2406d800214a406a8e5b0a4216f421c800908660fd2005c0a51872006c32783b705da3794005806d04ca06841918153068a16f44e8831b19fa3a246ab431b98fe21320d0c2ed04ca193c1db82ef02721bc44e8400b9bca1eac6f281eb014a30e4000801b05da1c7471d85bd00160c6c0d04153868e4714676898480db07ac0528c390002006c17782ed0c9a193c38e91b1065e16f40048417005607340a9832300da31ec63783f882a704e41ba869f174a444c8f9902f02a507366a285270399068663d81a083d70294000801b1d460cf40f5918f1bca0bbc0bd81390b7a114a19ec01b1d4637943d58de5014a30e4000801b05da3a8c38e8e3b0b7a002c18d898512ea12a41b580ed1e350c6e2de82ef02f60c8c09c845283430bbc327830115ce304c6bd8f70814b006c32780a5034241b419e83690a52103486e884b06350da605281a1067a12741ae433d814a463c0d08205a0da16ea0d0c0a500360bb4326871d040a0cf404484110816212c71d86ad066a17bc8368acf16de1de40d040a580361194052906d06d21cfc8e286cb0637187c19a831b159d1b2e177864f0a4e1b2c290436988ca02941aed06d06b90296232801b0c9e0edc38e82dd0b7a1cfc1b48de51f9a029467e89d086d30da4194473f88ca37943a0446580363a8c232906d0f55119600d8ea30e3a0b742de84651bca2b3c0d0873f16dd119600d871d0b7a3a8c1948465066a37945678b6f1ec60682426c3ab162e25645b58a611446023462b47dd8b7a36aa39fc2bb1b111bc65b58b4314c223ac1d5822502423342229c45311d512165b08959038e2b3a229c95916aa2a247bb88c28037006c17e431ba0da1bc418d8484814b1abc63f8de5159e27445b782dd057e) (ReplayFast.packedGroup 6 0x96600580b30a860002109ce5f03ba0c8c7e482ef06d61c8c02282e283f702cc00083c71526128c6e08418839b000473190650a6a3dcc0df85ed15c636941ce8834837f2ee41ae914c836f3f0c8458123808a048a09dd1970ed9044622586d08167002c0598f35022217a409390d520da06dc8488aef0376457c1a980bd016e0a8409d41b7866a27441098a88822304440d9d06d159e27445448a6107561a645114111801602cc79a82168167002c83681110a6e02cc0518fe3066206640de815d16de06cc56783350f9d06ce0db8992822341b4088802993a200a45674111816641b400581110366073473190650a6a0964571838716de2d845aa8b17168646245b6410f93b226ac4e489c3137a46244eb40b3a0da06fc19a831f0366162430385450d9a02cc2d885c507820f1408741bfa0da06cc0df883a839b14c40ef8f93032a340417782ff1e4a465a0dbc9830df626220d9d06d159e41b40d9402996de0afc01441b38b7a2dbc4e882bf1bfa2e1c5308b6b053e08945c0415b8caa0afc39b8fd507c23002088c00b065206cc79a81cd1e3204448488aef1526157c1a980b7054207dc09d90851fee0bf209dc5ff02750446088800b20da06cc79a81cd065206dc18284df22be10740ad81fb066a084e3ac86f514c244d45b541fb866a274c4c189b31386275c20b8212839b002c19481b31e6a049c18091970a621fc402287ae836f435462e41b38222002c8368329003606cc0db8537066a073478c831f0146000c01387ae839b002c088906d003606dc0d983290aca37b4749910b039a07ec56b41cd866a0ca471381bd1be227047be41b78016006c0d9906d06520cd40db8f190156137c0e6800308f907ee5348453132507361e38dc0836f41b4567800b20da006c0d989d1066a06dc877885a836f044400d8ec5001615942f68531036641b419480030b1606dc2e283c10f0e1544455860f055616c20dbc58b0eca19442d483c106e60ccc6ce41b38652317460890650a6a2a940018f4703f5044600581111e6a20ca088c1110166006a088c3290016044479a8f4b0bc217e410b800306d2163c15b85d68223002c56583290036162430385450d9a1b5c2d885c507820f14001810e80db073435f832905ba202c274401b8b7a006a005c00b00da044413281b7036509968af8c390b0e0c8c05a8cec83670444036800b0d3641b418d90910a76157c1a980bd016e0a8414a85ff22be208c736867502773f74780411180da002c8af8111099615548069091027603541a38d790a3e448a09dc00b036e0446005806d22be0c6c84885ff0abe2fdc08880010b0e209c2da898a8223002c036831b2122157c29d85ff02760ca41a991a7016e0a8483687810222326c03c8d668223002c036831b0f4604ec848855f06a60a9c6a7906d066a14ec29c881f03660dec088829a849717848234111a0da0ca4315861f02221bf210aca4f1f49056e53c8a8d131228bc53e8a8f044a100c6b2413b80162fdc579806d0016130c831915f063642442ff855f228a056c19483531c8e02dc150813b0c66366c73d41b394d224ac6238a828277130c33a8f39211e16c409d84e482b7000441385b5153e39b20a4c2151f4904460f9826519f62df40af8c47157d01b6005806d000206cc0888323060e002c03680010366056c088c00b00da00040d983c706ea092c37c8481022241b424e4111801601b400081b3078e0dd412586f9090241b4458892b150629ec53e81c30222209439c86bd0292046c25d41b380da06cc19187dc8367002c125826f1d9206ca137c5bd001601b4000824b0df230e416491ab20da12741374213897e084a137ca8d131228bc4958a7b116208940888ca0849701b4000800b04961f44036800b08e209bc000824b078e0dd41db849d1511129688982fe89471624303905722b112764ac8b6116aa2cbc36288ea88e309bc334878d066a1d621dbc00106460edc183c30720f23baa1dbc00102b72a4c191815a86eb1534164830709f909be005806d04962a4c00090630986112c8b18eeb094a39b4743886f1f6e14ec2af90bb02360c1c33a8025232e3e944cb828d1a8205c4072826f09b62dbc5b08959162e2d5447584830386100c69f426f84de0dd48258a5e86eb2a0449491cb115d09be1ba904b123e194c822863f0946294a125c06d001630e416485bd049611c48d5906d13a22a24137862b093a0edc4918a591492295436288a8893b2d5c4778b3112ba1b145b243b7844a342c2598958849741b42de800b09862bcc1db862b04962dcc5ac8a651522258474b89d8849701b40058af30c5641b426183b7089630e416485bd093a2a24530844b0b7a092c5ab88ef12ba2d940e1815f1a220d94683424b8b7a092a259c15f16a912763158989120226ac4e489c31132070c241815f1a0e345c0d68e3084df06cc1a387fb1f0a04d4012801304dd11c6000832302b60aa42ae8dc719c219ec47883f5173a0ff20adc15b13090b2600087a50a9a0abc1a3880f1c3615f44a082c91e9d06e62418fa28367132c2aa9165055e18446e38471228d01b68368acf001641b403681b7090a1b4a059c5890c0e15148ac406da0c606cc29f404d857227ca014c3351bf9002e0058029009a42442ff881f037601641a98c3900d901662f480b7059e0a9c6a0828d0886))) (q (q (ReplayFast.packedGroup 6 0x16f40018fa718fe1abc10d82dd1bca015c02e824500350176175833b1f721a2a02bc2dd12e624044d5920b011a319200dc01b126e2aa45688a3913e6023462d401b803628a45328b73056a08946b1401b857e358c5c3827305662782005cad5147210445548ad508062afa002ca030007002c02b80051e6a000c2aa8ec90036017472f813b00d9017600580570aae000a00dc0570016000c2aa84ea8007002c0028f3500ae030c02e8ddb1ffe04ec00d80031fc604f4282821f04420e8c01581ed0726055a09dcfff0002397c0ee839313820bca00dc01b036502668cb89c1022e027c1d18eed01320f1470a80cc813f465c4e0811707463bb404c87c70b6101760028057220e030c005800500ae017404f800107260d1461c852b0276193c32682f31382466c0f08e7f0f8504ee8cb800107260d1417e813b0ab6387c6bd8161108227e41ff413b827618344c283651cf905861c9855b1c3e35ec712884113f20fda04fc00b00ae030c02e8c39000200141c98345013d052e6798dc51b92098c6e7413b8cf6156428a8e3f1535027e00082ff0c9e0bcc2ad89c1013e0e6c42081e1045a102406640c3800a015c883800b0036001479a8204813b387c7ba406d8c9e19ec3528b8480bb002c0028f3500ae41b42bc806c803700143e58056800b006c02b800b000a084c2ab401b8016001410980571ffe14ac00d881f0372000c061906d00ba02ac0e2813b013a087c1108a7100560e8c1e0912e8277002c002821300ae14ac00d881f0372030c02e81c520da02ac6ed8003027a3ffc768809d043e0884538802b07460f040f681cf07e20ee41c285b10826183c066409d8016001402b852b1bb6084c00d8003027a3b4440f81b9018601740e2906d01563ffc17f864f0c9a0bb404e811185420b8204ecf110292156414480cd013a183c01583c10625017600580050426015c29581df0a3a01747c940039ffe14ac01382ef02da000c4d387ea8187002c00282130222006e00d81b905a102ce0aa80a5837a0cd47138ace8037002c02b852b000a3f5c05986dd0b8a15142c48ddb1ffe006c09e8ed1000e16c41f582dd014a1eec23286510186048e8cd8fc28187145433d40b38b7a0b740528d9501661abc6bb8dab047a307c0a88cd681670bfc1808d5d061608e46bb40a586c2274200dc52b02da35f2003c60b0c120332002c0570016029409180b30016015c052812300fa14ac40f81cd027600040f58005000e00440118083011202c405f883910220ea425a88b2800f00140058057014a048c03e81391ef6002c02b80a5024604ec00d82590c1a05841a2859b03da0bfc3278dcb0ab6265c06680970511001600580570a560294091807d02760d1433b8139000a008400880b121ba204411880710c9e030c6b3828305f500160528123039a002c02b852b00fa04ec00d83450272207c12c85ef0c1a058433487930f2a1a2435d800519e6001c39085ef0002186430b82b1048e11ec10785a70d6a0a2477e83fc800f273c44880070c2d00162f7807d0b2a04e42cd85a10b3e00140f681fb11d21c8466a8ccf04762f1c0a58efd18f107ee30c82b10f763bf482e819e83db087c11082f914e90016000807d027207b44e788910c2e1f5c0028007938a120c34a400581c20f6466a8ce9052e11640038005033a2f1c0668efd00d607e469641eba0ca07aa09dc1cd0275006e0e6800b00ae0294091852b103e16f400d8c3904b207ec19742598a5619ec2ac8161130a0d9479e41fb800214ac40f911f03f6091c6ca82d305463e2423a42479aee14ac11c823d1b56357460f8f251dce34b20fdc5ef0cae198c3c98689139e185c4e28dab08f619e41b28f8683d72b8c1ce83951daa00aa0e6c0571e2e151c00581cd04ca00020e6c00b00ae0ca428e82fc8247002c088c0570bca42b2052c057001602940888555177202ca088c0a500ae002c088882f024604ee83684de824714ac000867718722fa41a285ed16ea17fc2da91c51bcd044600580570a5602947eb860723763f340f240a58016015c0888123014a02cc7e68a8911d629845b582e702a608945b68583066a2cbc5a18f77097a1e0a052c1230222002c02b80a50f8a3f3409d412393a20446005805702461f1408841b99f9a015a091c00b00ae14ac33b85ed0b9e3792088cde501673adc2aa8768814b20bc02bc00b0166015c72f81dd1f92084c17689c11fc6088a02bd06d0016015c29b8dfb1de209641b340578166000409180a500ae30e43be4057801602cc088812320da02940dc8b17066a2d845b7875900ad06e686a81cc814b002c059906d0222048c0528c39037227445448b2f066a2d5425f8a6116d62db4173865f0b061c9a0dcc5351cda4354571838702c7058c08740a5822202cc00080a5037e09240fd40a5a0da2c5c059906d0222048c0008c39014a27442de8b6114c22dac5b78225090635dc6e68c8d046d048e8368a2303d6002c05981111872048c836800103720b545448b1716da091c19a8b55080629845b58b2f05ce160c32f84bf0f9107ae10b800b0166044409181e5a0da06e64e8813b866a2d845b78b170372288a091c53502761ebc09180b502fa2e6a091c0a92076048a088c1eb001641b405981e50a6200047258ad9022209bc29d88eb16aa2cbc2778b4284df392c132cdf50d6d) (ReplayFast.packedGroup 6 0x37ec8368acf13a22dbc2b2910b1cba0ca40ef8ae51f263cec5978075001e17140ad400b8006001429882eb05fe002c79285310d46077c0cd400b8006002c002401b8c7a325c066400b9cba2acc1944005800a000c5f18fa71d1a002c00d918f212217fc6cd834b069a15842398c9b092602e42d8800f1dd2162c6928cb68037002c0018005007641b400d40298c1a29ca00dcfa70442087c5f1801b005100ee0018fa71d1a0bac02e91971826082401d85e30b12181c328832d230a1352005c0031f4e0014175800b231e013c2cc80d100063e9c027827904f60944002800b20da3a3472e832913a22b3c6cd918f0b3209a42f3813f05d62f8c1a684930c6618dc33c893b0b820194551806f07b230746b8850316a901965978b6112b22d0c3328b54809f0014001800b0bce3e9c5f1805d041239bc1d7803b00920104250825b069a17042498aab0459002e0018fa705d6013c005806501a30cec7dc81771bc6009c04e4065a0da16f413c89d1159e365415f8b6e803714cc4f2400b8006001402785eb1bd616f47d382eb17c6095c7e08fb9001605741a58de30b1e024403280fd003603442f5821b01f21b643858119051a043c1588ad11baa28e208cc5eb013610ec00385da821f39e4146401b8036264a07ec003000a013c12b82eb1f723f046f18f2c81f31d0c5b08b431d962d52032c5eb012216f47968065070e034603f884107e90246004816280ff003c1e98945188603bc77440658cae198c3c6873100ca01fc04887ad09b22aba048c2bf0d0d01fe5a08e39165901964d78091137d013e0018fa700ba16f460983af009201047868944803726cc48089c3137a19944e4400b9f72480a002c003000a006c1758be31f4e087c110804f103e42441a5877d069a002c29c8803102a138a027c003000a006c8368fa704423a3472e8329009e01fc06880651f4e0bac5f18ec5069a0d2c06681e901f2203c0378c7281f3003c19991a91a6e32cc0e28c71030e256203fcfa70442087c5f1880309c63e9c10f822117c6200c1758bd7025a395c09f87b1070e205408783d909c219d41a5807f0c1a3de406680cf00de0ff451f80f901ea038c14640f99f4e09a413d8279067232a45d08037084e03f449b91e10e9a2f3a03fc5af18c219ea027c003000a006c83682eb1f4e088472e832917c61714027806500fe034619a8acf162e2dbc4ac864116c101fe762834d0696033440781e900de05541fb91271c4901961758be31dde12941bb83ac809f0bac3d88fa70442087c5f18e571006416427183870cf614ec5b68b1716862dbc5aa842b16c1006e00280031f4e006c84885ff069601741908e348037000c74682eb232e304c02e8209075e00ec366801b0b8900ee17581b31b3d006e2c486070ca2462c26a8e071bd219d4655400b8bd219e421640058006001400d902517c63e9c10f800b103e00ec29c8803009e138c7d3821f204a2f8c40f8539100617a40329013072a308c01586310c6e04b4255893a80cb0bac40a404f80063e9c10f902517c6207c29c88030a920bac2e084e3072a027201dc0030036002c2a4906d0bd23e9c0028be3118a00ec027800f0742101c1998daf00ca36cc7978e0b10d501964ef83b116ae2c645b8404f8bd22f8c8ea9013184500ee0018be3000a002c462801b20da054c7d3821f05d6397481285c102ae274401d83eb06fe152471784a707b2123c19a85630bd2184c10d8269027e00ac8b883d7027603e43198455037a0ac48b382790bea01fc0ae8959159e0d5c385870d0e121b0c36d818b0312090c1208037009e034440d806504061a4434986970cfa3a643968119091a0e2c6da403b894e17a45f1803b0afa153c33c8c230c65055e77789f68017006c0ab800b0a7241540a8d06d065d04961708d408017055c00182eb003616f47d386af1cba0014812812520da05b44e8800b030a06740a883bd039a01bc55641cd87fe12a455641519e1a3d7c0a883e90af9067617583fb07ea01bc24a8aac830b06741ea83d30172032401380a702ee06120cec00f06660cd46d790ef179905b61758eef094a0e841b989d1171e3e9c72e8269027e2f8c128827d04f209ec0b683ef02a201bc0eb8ccb0af905b62b18ca917420ff401b8e05101e1b3c213819d0d8d04961758fa717c6095c7e085e51f7205dc1a580271dde05b400783d3038a3bcc30a87f90249071621a8171024905b640783f503b2058e8b885da82af000c00d8fa7043e00148128be31cae200c0ab907520da058a0abcbe31f4e087c8128e5705d6095c7e085e5106e0d2c0ab877b0c2a05520abc28d01b310d406c81548277129c903857c8037006c0018fa702ae04ec0b6853882af0bac7eb81c500b904ee0018fa700360bac09d8e9f1422000c09d90111f4e17842fc805d215e4684256862f085e055a09dc13b00ba3e9c17581c59c6e08240d9416d800601740018be3000a006c462816d1d3e40442b08fa704122084747416d800605b402e41b99f1e0d6c48b81c7143505b6001801b1f4e0bac104816d1c6e06ce130868a82db000c5f185e10bf21f6c12d8633069a02320abcc13058a170209dc5f90bc21f6c31992010932129c2a9845e818718cc8088648811b2dd42e0406d92e626cc48089ab2416195413a4057a41e2e1c6fe400ba0da2b440058ad68037)) (q (ReplayFast.packedGroup 6 0x1e2402b834b067605ac8cf82ff1d1a1c5419586511c3e013c6bd881313f201bc0228ef7022e0aa420c8f4d05ba16f401840c39eb212ba02bc005007601b400182eb05fa0bfc5f1820900ae409413d8939004e133406180da80af00ec001800500da0bac17e8069031a0bfc1048be300ae192c26684cf0fee27e4737804100de030e77b872480df05540ed863d1476457c40083cd01f901a629886e92079015e17582fd17c6194437287a5031a39bc39281db1476457201dc005000601a401d8341140640947d3821f05d62f8c4248a99005500ee034800500060bac5f1806f06820cec7dc8837069605dc72e8013065200ec8af85e910620334146809b01b100ee00182eb000a01a40378fb906760d040bb8013004a20dc01d8be300ae41b43a4883f018602aa02bc00300de0d041758e5d06520cec0348fb9000a378c328834b106e00ec5f187b100ae13e40aa8a3b0ef60394779406f800601a4128825504ae00ec00282eb17c63e9c110827b00da01bc1a6915f103e0af407c837913f2133c09787491dd6030c1d340f99f8e14e4249822c80df01a40018fa704420bac12a800517c601bc1c886eb0056192c09783390215030e411860080df000c175806904ae467c8368fa704f2088472e8255041e00ec0028be30e9200ac4e884cd00de053c06d406f899a16f424286cf0a0e036a034c00300d201b48cf906d00763f340554069800601a402e405782ee009c41b80571f0601bc51d406980060d2c0348fa11f4d01a6001800501860d345f1834b22be033472e820f00da00ec175825d0bf21784537867b1f4e465c11189f900d203e42c489e9009d03e62fc867b0bc202342e081f51052055427a83f68187001400182eb0672030c26585550a4619442ea85088187000c07c80c30cf2083c002810f0b124562087c00305d600143c4825d17c60d2c0618a3b00da467c01d8fa7232e088c4fc806901fa16f41ff83fb0e2238b40aa40fd8b8602ca061c003018603e671a8fa68187083c00280c301ef162430391588187000c17580050f1209740368be30186192c26787f71f4e16f44fc804101660ffc1fd83c3205a2ab407981548167003c05987708187000c5f182eb000a01b472e87890672194427c84f7025e3bdc0a785bd10263e9c02480b307b21b22059cf6b0cb501b60018e5d06820ca201dc00500060bac5f1854d069a00ec0369025105e015c3a3833b0a9a1e9412b825500fe371c1bf8def0b4a1fda03fcee309ed01b6002800317c60b2450140659f821d2201dc00500062f8c164882f00761a6c501403b800600141a6854d05d600ec19d80579bc620dc27c403b800600141a682eb06962f8c164854d06722a9401d9121101e1d9c556857d1c6e20040a68e22807700140018be305d6418c16487a50dca2a943f9852f21620ce4107824505ba153401d8ec50c0e2ab451e906d1c6e15f403680ef0b8a087201dc00500062f8c3f9852f20c615343d282eb0b861b9c27e800f094a310c3b880ef1df50016001834100060bac5f1800500760bfc0b7852b0676082c8cd8a7514e21e5c52385d51eb20e0a01dd06d007602ac7e680048077000c5f1805700760884002821f14e20bac2a385250632146c015841300c9015e83680050006015c06180ab0a520d345f18547069612242bb405780ae41b40618003000a01fc055c33516c225646238ace814b1c2c0dc407f869a0bac7da85ed069623ec19f4057800a000c17580571f8217940b98fa7044201fa02bc0050f96000c175803b1d1a31fc05985e105ba030c07c906d0156015c2c486070d9a16c424583c507d62ab405280f680af0b742de8acf00ae274207cc82f0009030e0028d45007502362fc87db011a18ca059c005000600ec3df919700fe3974836832900820d3409e80b280ff000c1758be322aa204c28c85dc80cb3204556404d8b2e1e6201dcfa70005006e9078ad70017483c026400580060bac5f18005069a0bfc005803b20da006c79a881f00ca01fc5014065800a00ec00d85e9103e000c79a82eb05fe019410f902500163a3410d834d17c60cec0b5819100560a3415882d7184624ec06183a3079216c2061d06d13a2030c068cb1716aa100c5b640c3a0da2d845a18b5514c22dac6eb8dd50db61d1203fd0d50bd2063413c80c300fe42442ff8ccd0ac1030e2f48b751666180c319407f886217041998dba8037001400182eb05fe00ec10f9025003614dc0518c5f0e2e1914840834b0ff1006e002800305d60bfc01d806520da002c10f90251d1a0d345f18e5d065201fc055815101860cec0b58fef069600ac1d183c10b62183400d40c3869a063473780c3084a05ac31e814d14d9030e01583a3078216c4306863d019a3ad40c9407f843e40945f1891a80cb087c001902505d62f8c7e0816b0056204c15b8d548077002c0018005007609dc1a68be30bc217e4250873d069617045ba80c28077000c005800500763d4413b403b8016000c72e832905d600141a682ff232e04f413b8c131d1a00ec26a84a5009e3c74020803e809f162430386cd1c4a16c201fc5bd1e1a01fa01dd197069a2f8c29a803b075e204c027803f0335013e0ed80070d56398201dc0491c81002e00182eb000a0bfc00581271826465c2988e5d0652077c5728cc71089002e002800b20da2d0c5aa84c10006) (ReplayFast.packedGroup 6 0xc40018f9f05d200ec01680431cee17ac17f807f1bd607cc027881f0622366c88380ad0c5605141a78351014a419c07f82b110f6414443240a58bd60a0404d89da809f013c83688ea809f000c1748043006200ec325802d1f3e39dc17f85eb00fe37ac110821f009e07cc0a283b5017607b4059404f8a6646147668802808700b401d864b0062000c7cf82e900860d3c7d8918f0bce013c84885ff02560eec1a88c9b045e00140488b7b081a14a41118d25008a1142027c03b008600b402780051826465c06a84d4809f000c7cf803b008600b48c781f305d2131464291850c5643942e0868f001e351c65e8d19183e37140c0814707be21c4377887a8087010c0018f9f007600b4052804f20da02aa027c2dd0c96131c6429185073e43942e28e3d009e365460f8eed195d02960018f9f01fa010e016803b0c9600c400182e9105e02943368043140a0bfc60980f4808700ec0168003105e0d447cf852f23ae153c325834f076a18ac1748c85230a439400785c5235215ac220857300861222056c01f00461352052c82f007604f40018f9f06a200b429791d70a9e0ba4399803b0c960ed4417862b190a46141cf85c1001e01dc2b584411bfe10fc2b9834f00861c02016c00305d202b417f8e770076192c7cf812d005a02cc09781ec805b000c7cf812d03e60ba4056803b005a0bfc10f82210c9613142648bd702f6020c052412d80060ba4056803b005a192c7cf882f06a218ac1da80b305fe087c11084c917ae14b404180b109ce07bc4998042825717fc84885ab0b6216d458041258e26139a056c0ad06c503668ca80e2815b00c401d802d0256131409240a5816202ec03883b5008703fc0a287b4805b00ec325803100063e7c17480a51cee0bfc110821f005a010c07e881f0bd214e403f81ed09a613442868bf9072e0ea433d862507ee03ea021c21f0442192c00182e9098e13142648803072e388405880bb0ac201c40218fb1103e2fe433d84dd164202b44a240438442000c17485bd01b212d452e8814805b000c0528f9f105e02cc001803b0c960d441da82e905fe087c1108e7704d23e7c18184c7099214b44018fdb1c42139c40f8f25016202f414180430b7a07bc849802d090e1ee2052c0031f3e04b40a8906d159e0cd44e887590149054609680031f3e00ec26284c9027631fc0bd81f301fe3afc83688eb09da24da0a7c2191005015e02080568277037c001412fa0da1f52096c03b00060ba4417812d02760bfa096c003105e00ec09691331f160ba41a78031025e3e7c264852d09ce00148188713062e1d4402180d1a0da27440688d70825b20bc01d812d027b001409dcc13165504be1a8882f0c963e7c5cc85dd0bbe19d433c91d6825b000c01d864b06a200c47cf852d23ae144c82f85ed1fb504ae5dc851320d5049683685cc82333bbc006403b80763cb41b1410f869e210207ac82f06a20d3c7628ded083e088c008804500921e9a034c145010603fc3da403b800600c4034800500760d8a071c00f0b8a1a82069c5b51fce003a01dc2e91fe236e47cf8e771f9a1a0c27184e100920e9433a8223007601fc82c860f1ef217fc8b083fd024a03d4146409180de158416d80bf13b501a600182e90ca200c47cf80e3000a387c0348091044203f440f85e90a7201fc8e2873301a6027407c802301f6042e5c183f681a717e406940fd83e616f4067c7b31a8d02466098223019e444c2c98041007e143c7a640698006001470f80e305d219440188f9f1f9a138c270837900920e9433a85930446024403f80690b7a45841fe806d051901fe77e807e81f701dc15640f986f20ea400a859281c7000c7cf882f0d0602ca06cc00305d216f402b83fb01f9033e60982232226164c02082170b7a3c3407e40b3a0da11b203fce33051901ee1bc84a480df02d4769403b8cf600ec1a88e210ac101b664687f880d3163c2fc854b1e99015e8ca804d80e202e4077804c809f07cc47c8d46809b1ccc1fa4043808607e44a7403180060d2400182e905fe08247d2803100060ba417f827d0442082473780871f3e0134325804f08de181c65581f3070200ac084810501fe21cc0a283b900ee1b341f585b0809f00c4129800305d20bfc13e8279010e013c1a8808c809f000c174803105fe082412982330442013432582791cde09a47cf83030b7a013c0f98d471aee32f463b8d9511f21ac411e8cf3183e0ed405a8070809f000c17480310b7a0bfc10482530466021c110804d14e2192c13e82791cde0c0c1a88ded0c560ed45cc807b0bae19e430480070e66033c6bb8cbd1b2a372468c8cf31b9e371407d829708ba0694095404d8062094c00182e905fe09f413c8221041239bc73b80871f3e19442c685d30b1e204c119803b105e46cc0f9808d0cf616f47af8d471aee32f463b8dd11b8a061c026403b8c560e22018c003069200141048e3a800b000c7cf8df08007000c5f182eb000a00ec036919f05fa0bfc02b833b02d60d2c0189025043e27e449c8391099a0dfc06d807f1dee053c51d80971e7a419c16b87f90b7a32dc1df800e8063000c17580570696001401d806d05fa01a47318715069a2f8c13b87890062192c1548fb118ea033431e85bd1eb22e6425285dd0cea3b440cd84f3029e038c059403180062f8c1758005007601b417e806904ee)))) (q (q (q (ReplayFast.packedGroup 6 0x23a027c00b0276087c110891b0009002e018800d0006001484482e91f3e002c1368057009e0d3c1a880df1826444c609852b032e471406685ff2122048c66f85151e3a331c72780f301a618d202bc0a50005013e001800b05d209b47cf81288017000c002800b211200c40428f9f01760342005c00d009e00fc00585ff2122457c00182e9072200147cf90891cee37c40558311061e19d407e8405161a192c3c884fa807f000c7cf90890026133c78e8df0801700c40018f9f001a0ba40278005007e422473b8df1066a2d1c005867b0a760c3c8ac83a3008a064c0de906d081d002e2f780031f3e0014174803f066a1d64836800a809f000c7cf8031001a0014844804f069e42441a8806f012207dc33a908502fa004c054819a809f013c0018f9f2112465c6f8404f80063e7c00290891be20ba401f8031001a304c88984d501b23c746bd8045008619ec037835103ee1c8a021d0591ef20fea01fc53505fe465c055403180060d2401880050a6200347628003069e0d4431c88aa806300347628003069e0d4400280310276465c01f808502fa122417b403f8a62466c721822300420332018c5650a62037c0348c13232e013c2f690910f46151c26a8b4723363c72006c003069200140068537007e04ec00190891f3e00c4021821f01463f8c0cc81a903ee02dc07882672101010e01880031f3e00140068f350b7a14dc01f813b21120ba46099197013a010c02b84cb011b0d44095405786a2135428085371d2a04dc28a8229084219ec1a7861122e202e4235814b0c5229741b7404386a2431474a40318006003400283510a6e18e41a78aec801b000c002813b007e010c1a79089001a009400f8013004e30dc8cb83511f4a43542f4807f1dde03ec5ba83f71ebe3d9c1eb400d80063e7c002813b007e010c02b834f21120ba407b86750a5614d40468221043e3e9403f8031001a0d448af8b4701a220c458a80cc801b0e5c0068f310b2100c60018005211203dc33a813b011a00fc021821f1f4a01fc11085350a563e7c02b834f05d217040068351168e00c43258a6701a3020c0588b7e8063194404e803101f20dfc5ba83f6801b0e5c0688651001a02b408540d1806203e4085408d800a03dc29a852b0cea000c7cf813b007e010c02b834f206242241748c130fda027425284d506a2457c046811901a2033c3b040d18b822dd406841199dfa01cc90840d18b820fdc278867b0c46034207bc0031f3e001409d803f0086015c84482e9103e19dc09180ab182605a48e28d45013a129466f8515099619ec399861d0b21033e5ba83fe80af0ba41a881271826465c04e85310c72048c05585150921010e2de803f0276000c00290891f3e0464110821f00ae19d429585351f4a01fc40680431c8a04ec10f822100060ba401589f906fe164202bc13b0232087c11080031f3e03dc2de803f000a42240cb805700fa3914067804280af0014001908901ee3e7c0cb813b0232087c11085bd05d200ac4fc837f056e04b475b80570b2104b60028003211203dc7cf8197023204ec10f82e913f20884015837f0b7a1ebc77e8590825705f474a4119800a00fc08c853520da1d8a08cc03f0edd03de01f813b0006001417485310aca17b4110821f1e4a14c431c819901ee2d1c0138109013903de6718a74811b020c05881f7242100fe001834902760014001803f069e3cd47eb85e11e9617e429583510cf6023480f8400807f00147a8800500063e7c01f813b00d24224067833520da2dbc059c7590ea602ca021c13b000642241748a67023203ec021805713f5033e09d821f04420014832891a81672d8458b88eb0b962b3a01fc005000604ec0348f9f0b7a42241748c13232e02cc2958fff1a8a048c252816919be00fc83781d510261d2c66381f701e60ffa059c003000a04ec8cb8069015614d40f240ab82461ebc022838c80d315947d985e5232e0d44298863902462d1c2a391bb0c161722027d1970a6235143d78b47036d006e00d920a80771dc43108cb680172dbc3ba86190016482a016c0870075001600182e91f96000c1a4800500060c3c73b40058276013c0168005016617fc20291952122207c28880030aaa0d0c3d181f30442087c17483911cee02ac1888068816704ec0278221000a00b400182e9019e0f1c059906f0aaa40fc3b940b3805a001406783c700063e7c027813b043e088407b80b302560ba41c880ab010e020c05880bd017e0b84038828d0bd6129404740cf80063e7c0168005009e04ec10f822101ee04ac0f985c5019d04ae7cf82e907220d442a6834f1bda085420d80ab010602c4170906723ad02ce001802d05d2001409d804f0442087c1c88f9f01663f3405540b3810e020c05880bd05c2419c736404f827600b402780b30005013e261804f1e3903f64f48f568077020c01d40f59dfa450c11640d5a32a30ea055c02b0156299a002c005000600b4059c0a51f3e02ca052caff0ff50016016800305d2423c57984c3000a0bfc10680ab014a3f1c1bc89f513f21f7c04e40a58006029401640aba3ba0d440bc40a585d20bfc6a884c315e6423c7cf8fc706f2027431591dd05e202c405e82e119850016016800305d2423c002820d0446013e0248fc6809b053c3284043809a3c3201dc26b043a0dc2018c0210046164a016c0030692) (ReplayFast.packedGroup 6 0xf40f9800f021e428c037c7b300c734d469d83dd17b900f600282f9232a0004095800f002a04f2002c0050e3e00f2026c96f12da258c4b38a6b12c900f60028fa9000a3e6c01e8fcd1bfe03047d3806300020ca4095806f0a660e7c7358e131e5a192c33586210bae46ac749804c80df408c0378f10807b00040318005001e04ac7d38f9b0182285c2b5803d0a660e7c7098f2d100602844238ec681430a7c40c403d9f36285c7e680c11f4e00040f98e011e3e04e40bd8235028a028483f803d01f102867d382ff0142011c782916704950286148833d1085018e25c8005801e04ac0028f3502020e84031814b214600ec3b88f270a5601de33d806f80de39ea031c12b000a00041948f35074204040078061824e14c42b28f350002005417782eb0cd63c9c0508cb6802b043c3138118800b003c7d38137000a3bf403c80c500ee439405b80b501da03bc0758015002608dc12f81750156314c031890311ee08944894005826e003c0008329025604ec002403d9d3e4022002c00103e63e9c6ba82ff046a0bbc3358139028a053c2f38f41000a14a4083803d088e10f407f80e305960184430403d800202cc65b8465007a038a0a7c66b07420544793814b9efe32da09dc00f00020ca409580010296463c1d0866b027a189c65b41379f4e003c00083290256207c2f481371aea0bfc326814f0cd605447bf813b196e111c21b8fbf0e3104ee2f4813a82a30e8429c8f7f238a32dc81190fb0961053e09585e9000237b41d0813d829632dc01d813c82973fb41ea90a319cd04f6701867a827700f43168290826f17a477e807905ae0a42091c5d30b25031e8d680c70245040677e807902023e9c17f80b501d614ac5c44133802611fa04cc099110504be15b8418825b19544d7412b8b7e04a6000866b0651048e07882e082331c1408740c99a0a2012050cfed07aa0f4c05085770192005c1c68e94822b02dc7a4410f8d1e32da085c7bb021321f44418735112d040677e8a3300f103f642f873510c903ee3dd80d8815b02b41a9400b83e605141728c171ae6356c0058d4281b3036444240f98f76038a07bc45b0aea1e1a071c8851116224c5db885c81bf21fc441888110ba0b6444740a58f7a02941ef87f4815b03242a880ac81b3222c44688871112130483e40a98a62247477880a881af11dc35340d59322224447f898721ea26fa069c0d3056a39c2069c9710576273a068c89710fa0aec4414005a1460f548108004816740443168fde815b3eac33d40ab8e561fd41ed80a5989e340c6278c45190d028e29681a081433fb400483d306fa146a04dcb750135027e69890b681371784505862e8133225c3e0885c812f30b408a82711945024679683a509c5023e06582af079e16c2027c5e304ae464c050809b009e020c17a8fb9155a001c20585da811b120c26b407d8f621b8a006c00d026901b600a8ed480af0ba46d1404f8b1e07fa021cfd1000500fe29887fc806f14c40e940318d1605e2014c35511c1006e15086b880330fb42bb400d899e2cfc328400b847623e2002d0110c65000e00183490062000c0029089001614dc0068f9f032d00360058005001a028c2f58003068614dc01890891be23f8c0cc821f035207dc05b844f01e204248408f5122e50036006803f00060ba41a18005001614dc01890891cee023483785550622385a006c0030686002c00290891be2003477e901b022d00360018e77061e000c002908900163cd4174804304da00c41a18df1001a14dc0d887eb1826013c16e830306a20d3c74a810f0032058428a8229003645041fb4019a03a05fc04c8029003231dc60f8cbd1b0a35dc6ca8037047a1b5200dc2dd0b2a05fc745809f08f20064836801b1b1e36346318bfd01ae3642027cd2501b1010e0018343000a002c29b8031211237c48cb808c801700c400180052112002c021852b103e01b4021800b00060d0c0068005211239dc6f881ed04420e8c2c4807c8087002c018800d00060014021804f069e457c84885e904920d443ec821f1f4a015c2f4915f147620c458a404f801600c400180052112013c036c34300d3021c0cb86751019015e05d808521123e7c068404f80060ba4002800d0016010c7318343072200c48448df10442087c01586eb099e04cc86d8eeb1c4a465400784af040d010e0058031001a000c002908905d2010c84890d506a201bc2b08d5100e202fc23984690efa003c7b68cb6808700c40068003000a422417480430022008c05880bf20ca02b42528071096a19440718c730b3a0fda021c003000a0034018800b0276013c84480571dde009c06c8043043e0d44034806d0cea19ec7d2856108d201fc23983f680db002c09d804f00060014844803100ae3bbc01380d9001a010c1a8833504420d0c74a815d020201b40fb8071028a142c05988f480db01bc33d4069806206fc00640439cee087c110834321120ba4306860f0c0e44dc0348043016a01c40e540439dde08840668097008619d4833807f00da31ca021ce951e7a0424773804280d3183c306905902120d4474a80cd012e064c704906680af00140018e770016087c11083430062003484482e9074600ac4fc837f00d24524306860f0c0e44dc02b406986fe079c06a40578b8a015c33a807f07ee3b6462684b480af04ac3d780b51dfa)) (q (ReplayFast.packedGroup 6 0x22c04b85d0819b34ec5ee83df1a85032e18e80c2818b19bc00140c3864e006a060c0d3159a264415c89f0816744ac6ff857681570a5c11c822a814b26440e489c481434654080409b8cea0a3c148829d0c2902461f890e4805304fc3cc802903862b0a047ca35038634bc5624087914a22b444f881d11cd011643c8b97117900be001866b1f4e000c18082ff064e0bbc7598045010e193c19285b70b66006c007805715261fec27c8ff90b462d1c2af803d00fa07dc03c84b7028a023c4e090e315ea0b94017805d0211023e232888d1102037c0af885c810f0c9482982f2808b0bbc3278003064e01141e5801a808b16dc1e085a8800b001402285b9000501161d780410092001488d83af008a023c1048005012206340438e4d0141021e043809b1fd2064a04dc1d103c2026a050c0a1014a0ebc0208049000a4224682885309560ffa052c08f031a0ebc02280410092001404380aa8143023c0c683af008a01040248005010e028405280ab8326059c06740a5865218f424b83fe81433974047409989e21e42048c2771f7900160028002811f082412f901f1f7a17f42f08630800b0ebc022808f0122001405b8fa1203a092c0788724800b39d41078001002e082404390af000a097c7de85fd0f6d001673a82771cd239742f08d69000a18cc3738d99141502462988fd71c69023e1d7808f012214c487840919cea083c00982090122097c7de80cb0bc237e425840919cea09dc79a8e691cba35a47948e7b2046001409a84fc811f0ebc02280b701e61c9480e4085808a3c94111407d816e02d41a940778b3e4082037ca051c3d017602e889b057e0ad4450406180c20afc15c89ea80c3281c15a8ab080bb0ae415a88bc80b70dfc664404d9362267c77289ac80970fdc2bb84730e6500f680482a1016a0b8200dc0010652002c002801b0a6a2f9433b871f1cc2069c7208fcd05f2131c2648049074a45fc21f8449033606643d78f59239a078c04780d70f85006e000832900360be480b866b00020ca400285b300360be48ca800b17ca012c007804d196e00f4061404b8b664654000800f009a32dc01e84af23f214dc6fc84451e22116c0cd403d8aca14c407b8f93198e0a1c7fe401b8252002c17f82ef05da193c0808fa70002006c21885fb0cee37ec778910b0872112402d87af0336349c41781f718a602dc11887bb0079006e0008329000a16cc00582ff05de04e4176864d02023e9c0258e1d0b46167c00d800f00ba01bc18a8c9320121eec096806111be331444b406f88ce12bc4028df9088a045a02ec5b31f2a46042ef85e503e240d43dd401b800a012c2cf85a31c3a000419485b300160bfc177813902023e9c5f285950a62003c4178ec51a021ebc1e781950036039400b80f710a602a40ac802f0f7601746fd80d100c3040c12789b9024225fa02ecfc304d20ecc06c80311b7a1b846d8404b80020ca400285b300160bfc326864f02022f9402e800f196e12bc0258df908663e5a02ec0010652002c17f82ef02023e9c5f28531001e32dc68080f70329005606a89ae80170004194866b00160be48ca80010652001400a81f300c2003c02e81450272289c0098027012101767e6800103e64654037804906f20e9404891c91e8613241d78449087e01740bd804d014a21ca037ce51190a12bc0268cb680c30054002800b05f2003c00081f3232a01bc6098d2500c101be00081f3232a0884798806180de01362cf811e802b000400580151f9a1a0c67584c70a5a012433b83a5087e47246df81af075e33d402e8352806332945fd814319b500560008329000a002c17c91951ca21654007876b105e3b148d4804d010a18ac1958e8d06960d346e1803102ee03346f182691bda04cc42c9059002a32dc4ce81451fd61d544738061053208042e3824d10da1a12030cbfb1b020f746bf404d9d8a46a4417800f232a39440008061232e304c69284d5196e416478e847b0cf6011422d80ff028a0132030cec52352003c8ca8e51000208846f68f31002a32dc0a2817110ed005638780611d220052030c70f0aea46a465b400b80020ca43358fa700020bfc32782ef00ee07cc0058efd00f202dc05a80ed033e05d41fc80ff00f9002e000807705fe0bbc09c82ed0c9e0ca40028e51013201840608f43095e40040054061800239448a28060813300047d38e51200202642f584af0015026600080a102920262050c6070fc101de17f82ef0c9e3e9c03b8efd00f203148729143016e02d407680eb033e05d41fc800f015601f6629891080ef00047d3807d0b4201da03ec2ff05de04e43278001065200147d38e5120a620bc03e82dd07c60284059847b01ee051408540b39f4e0004059852f1b7e06bc1ac40b380020b7400784b9074217b465b86770b3e19ec2b8814501f502868358e1d1b8501f6762800106520bb43278e511bda01f40a480990cea16b42a88353016e118a04cc8430516039c0884077a34e19ea030c00f03e60b740a287bb05be026446f404d81fa21e201ec04d10f900566d48cb6800b001405d8be30002416a002c12b000a00f479a801521aa14d4092405589aa027200ac12b000a0004194803d1e6a0e8417c9195001e043c08c801500c218848568076807b001417c812b0142366c02a803c8143001417c9017007b001417c91950002) (ReplayFast.packedGroup 6 0x22b2031c00111d100a60018e75001e4474335800b012216dc8d5866f064a07cc0a288910052018a032c8a70ad223b2031c8e50ad22292014c0030cde0c943d94021800200f2007c00b000619ac1f2805705fe000c005866b07ca015c34e800f1cea37042db91ab0cde0c9400080650c56008426191851cda03bc847809d09f619d42ae85810236018c03c85ef00522a1c000895714be2d7c5668b5305b100a60148075930e23fc4be8991138a479c4df4029805229fc5428a2b0ebe29da014c0750052296c4aa8ac9209a2d4203ac0750f6628dc52b8757148901e633f85f280eb07cc17382250cbe0c2437a87b316f21d62031c891115a018c73786430bde01d446f88e5114a1d7c4664075914e1a344764065800619bc34e80571cea0d345f18065221e05dc10589f680cb3acc7dd8065232d0086001866f0cd6002c1f2805700f60c9434e800f03e639d42db91ab000218ac01091971c26111c031807500f2273a03ac1f300ea03fc47f4079811e00d407f8079126900d65168a8b006a24a203cc0ff12423fd44ad407583e603fc48f893112aa249c033c2bf1ea5018e0f9889100b32394439803511490086001866f0cd6002c1f2805700f60c9434e800f03e639d46e0809100023acc0a28ba305be018c33b843700b23be401089f680b31e6c02c40638bc617ac02cc79d1d62021a007ce6305fe01ec6fc8dfb0a6e3d6422491970f5d002e001866b000216fc0018e750cde006c0058e6301420c9433580011526003c01782f9202e00ec65b84af019239f425b403b87222a4c2cf80988073015c17f4015800619bc1928e7504ee0d4a008c0030cde051417f82ef1d65002e001866b000216fc00580030cde0c9473a801b00022a4c007802f03e6006c17c91950022405c3d98415241212dc05b86b517ba34ac11e8d208023208c2fb400b800619bc19281f31cea224447c800f000a00bc001866b1cea19bc00d82f9232a051475984cf0d6638940314005800619ac2df80018006184c00080c5064e0c74002801101b216e42d9801b001e46ac8af800b03e600ec47c8059002a350c68e8d2b1a420a5c033807521ca314469a84290071019e0668f5d0829005600180c5064e000400880d9063a16e400d800b007618848b280670be604546cd801480cf00147d3400b8b7215343d286210015016600180d90b72003c062831d064e000431680ed192a033417580f88077000c062832700020c7406c85b3235616e40028fa701da1eec03e8078805b00b442f889b038e2272016c4ff1a7a241a011c029044a24640e084610549004601d8f35000a000c062831d064e0004033867700b214d40088023016202ec05e80bf17c6426403889990be600b431085b9050a1e12033c00300ce19aa049c557168d019e2f0867500763cd400180c5063a0c9c00085b90c4e187400d80a100ce3dbc3c2867b04ee01f407c8337019e034202cc0050006031418e83270002159433b80d30a6a3e9c17f864f05de3acc06c85b901da006c05084f90a761194448812d132242ac4e2403b800600142f4881f018a0c7479a80ab00023e9c17f87e70be60c545c6828b164219aa002c003018a0c74193800105f2016479a8be501be035c00d919501f2457c2b380fb09621e7c074819b0cea287c00280f5012600ec007400581f6035c02c8f350006031418e83270036159c8af84b101d21e7c81180010aae00146099197089a3d3490840fb8006031419380d705f203e48ca886301bf031417c80df00050166062800300b20be406fc3791c9a012406f405981fa016407d817108863d0207dc003018a0c9c07e80591dfa035c06282f901f503f606282f900060c9c0008ee7035a07bc0798e4d01f7003c07c8cb680b3000c02c8e4d00060314193831d1f760be400d80f921fa18ac1a6910f02ed016606282f900060c74193805906960d345f180d7003603e407d88fb092603647938fc70d3a14e207dc0c505f2000c19380d701f2465443140598006393406282f900060c741938001232a03e40078cb7030619ac01d8f270be601648cb8eb3028a21ca07cc003018a0c74193801b22be0dfc72883d081db188c15085f2815717a405b8f0f059e181431986310ade16e473d4077a0ca01da006c54d035a20f400684fc812b14b473284e68127207c2f4867b037602542f9900901da0a9c31985b90125025640f867506960bac33d81bb01f2006c3a4915f14763acc41880950c6602ac47e802b043e0a4207cc6750b722dd48098c3081eb39342f4915f0bf219ec67c88310c6623f48338ef3105503c660b8cef028632ea059c52d0e3e41947e68e411bd23b3c730866b01660ebc32585b9003219dc33c867081df383489f867a81b7119c75e40c3812203d2036c82f168d0086010806c80b30abc02c40ab899a036a033ce6321aa030c62e40338066019c05540ed8cf206ec8048630812723f4146408b92d6022c444404f9136024c02782b1058e22d2073c57323c9038e29787f281bf1c6c6924099813219ea06cc66b0005035e72680028003393400040d58be20afc3ad40d3943e46aa040c08108ae108c39440d1a10a19da067c1ad03ed025e04791ae80ef14d4571400b8aee14c42be8e75008619ac337800b00ee13dc27e84cf1ded01de03b82850cde009c26684f9029a06ac18681348117))) (q (q (ReplayFast.packedGroup 6 0x2d7c5ad80d5005a2d7200ac003000e39d452b4007800639d4000801514be005400088e9002a000c335800b0b6e00045b48001000619bc192800f0026005400f8035139e08940034035812e072403b8ab0803f000400a80030cde0c9456680150002205c0e488e8800f004c003800f000639d4335800b0b6e46ac3378325000234840d680c700e607cc8638bf300d20fdc00e8035003d0056001866f064a005444880390caa26440528e2680730054009800f000619bc1928e75135e01dc3d4802b00e900b62f290551f4e095c7e0807f1f76063a015c013001e0bac5f18d510056087c166402b801e3e6a00ac007002a00ac01681c9119900d61a5834d05d6004c003800f000639d4335800b0b6e46ac33783250002031c0398d05218e20b43dd902507ee3bcc10f805b06fe3b82016c015000e000c73a8a4500560afc00a8007000639d4335800b0b6e46ac337832500022c4c1128d21018e3582015c015000e000c33783251541005600380031cea19ac00585b7235619bc19280010906005401c802b146e08946b990c7228634845f98147193d00ae001866b001616dc33783251591005600980030cd6002c2db801504362394001866f064a39d401587770dee229489a80788057120c13487ff058e46448c382b10bde22ec785867b009e094c7a24015800619ac2db88e5000619bc1928e75114a22dc15f80408027001c0018e750cd6002c2db866f064a000416e80130436465c7598015005a011401582b900b2017424190b90eee1b6c1208243044a00d4452405d919a0ae455090050e1a199c5224059805a0004001866b1cea19bc192800b0b6e001c009821b232e3acc00a804500560b7458982b9090642e43bb86db0486239401ac05f006a3642015c891000619bc1928007002a00b40158991134a0294046404592e227fc0608a1d13ba01066ea82c70dbe1dfa01cc48313a900b600a80031cea19bc00580130436000433585b7064a273c510802d159900d68638144805b0ad44748b6914be201c802401580022d7c001866f064a271401682b9002900b6001866b0cde0c9400585b70002271473a82dd2356295c86b8b5a8027004c001866f064a000416e8e750cd6002c2db91ab0f7627140018e750cd6002c2db91ab002619bc192800105ba1eec00389a5000619bc19280011cea19ac00585b72356004c16e87bb139e22440158007090636448638010803f3acc88e84f502623c4200ac2bf13dd004e001866f064a007c77e800f1cea00047cd80230056004c88e80148057000c337832500020302011cfa7000619bc1928e750336064c57482ff0a5606d47fb401f835a01ca00ac2dd03e6015c16f8dfd116d004e00580030cd60fac01c4007801e000c005866f002a3acc1778eb9000619ac2db8e75223a19bc75982ef0e92178c26786510262009c009801f1f760c947e088b91e2213d401183f71576127c420800723bd008e2f180c30baa01fa00ac00b000619bc192866b0002019477e83eb0186022403080150bd60a34404820905f2010401a82b7221e00aa00ac0231122000c337800f0cd601940618d1b010e0b7c000832500be017400a821b04861d6436c4015800619bc19280231122000402e800b001e19ac03280c31a36021c16f80611cea00541f58efd0b6e46ac02280390059011602288e2805b0b7c0f98063013e17bc33d851700b1008e00180010cde0c940328061002a3bf40f98023006a202402b802d011d018677e82dd1c2638cc04d40579a5633740a08ca6805b008c001866f001619ac0328efd064a00540f98e750b6e46ac00082b1006a20240168d210472347201ac0030cde003c33580c31a36021c77e83251cea0be402082b700e202dc05a8035220e17ac146841f04ae2bc201ac223075e0834037851906a5008e001866b0cde39d400a806500160fac0618089001e346c0438efd064a07cc2db91ab00021fec02b84fd1b8213ec887853b0dda0bfc0208e330056087c105808f00460184049803501320ad43e940999432084448a409385720afc48389ef13da1b144f1402d812e0ae401640239a56008c6b0408f83e623e40608d2a810f1ea408e85331de2107a032c0030cde0c9400a81f300ca05144484065800619bc192801503e639d4335800b0b6e46ac0008087028a0194001866f064a0afc45b4065812e0192043c003001619bc192801503e605142108e750cd616dc8d583d9011e09a404387b317ba348440d823b18a23ab468e408783e6021a047c0030cde0c940f9800105ba021e3d98d2a80c707cc0168d2a802b003c001800b0cde0c946fc85371eb23c2400a81171dfa05140318890802b000c3378325035a07dc05b801480c7000c3378325221637ec73a866b0b6e46ac08b844507ee1eec17c91970126016a014c7bb1121003e00580030cd60fb40488e750b6e46ac33783250002003c88e802900c605140d680c703ee02dc00a8087011d00566fd8f510029023e4e78b4116d2297c0908225173e2eea043c087136e2cec59e8a4d156a2c2411282bf0906357a043c08716b62c4c24180f0810f021c4e28a571582048411282bf19a5021e0788483134a2914550801d044a0afc5f640638052000c73a800b0cd60fb42db91ab0cde0c94448806311be239445288b7044a03544738f51119a120c6b940799f4e) (ReplayFast.packedGroup 6 0x19ac18e8e85003600ec057400b8006001c41780c50012005405c80b1008619ac0088021001600042df80170032008c00e8efd1dce01ac2bf857d0a9a01bc11190670e0e03fa00ec00d0022000c335800f003e0072011c0b501621a0c04a8db70415007e00a8011018a00240018007008619ac00085bf105e0be405c812f00420c9403d83f700b615346f78e171aaa030200cce330e9e051200bc003018a0054192831d00f9002e062800905f2000c003866b064a0c7400f804906f20e94889801707da1a0c00581af099236dc058801913f1007600e8bfc803f010c4398011018a002417c8003000e010c335882f002a02e40978021003e3bf407281448043450c0798144803f031400480030086003400883250002007c010823f128500867738e3300ad007e4ab82bf1261003600380c50006010c3358011001a22440a291430afa15340488ceb002a14ec05b80b9016a00fc18e89b712fa26bc39d88fe8023031400482f90006001c021866b064a0c7488e8eb3020a1e9401280270ca241640918226801b001c0218891002a03cc0728009018a3b9c05c80b1000619ac18e882f00221e94071800d23b244fc11f89a48023001c0218891002a03cc00480c51dce02dc001866b017202d401f80b105f20c9418e882f019616dc02d83f700221a0c04a8db70033082c03e401180de004200bc52d0a5e129200ac0c500120be40018007008619ac18e882f002a19d4298852d002e032c88e806f0b6e004402d8f13028a0fdc0d682c0802f001c00a852f018a000c021866b063a00042a681650afa450c06d90f3028900560628003000e010c18e801502ca40f200ac00b0012000c0038043018a19ac17c8325063a20bc065911d00de16dc0088013228612540a281ad01ce07bc1a5803e802715fc773804a802301241bc84a51bda088a005c0c50006001c021866b064a418c67580cb07320fb405983e6801300240628003000e418c06580430cd60c9438f852d00160f9c1f68f9a8017000c003800920c60314021866b0196461418e8e530e3e003c1928001016202dc05a80a31c12039407587bb112226dc00580c112fa25c447f89a5024230ca005c0070012418c00180c5019602c476740098006001c02180c50cd60c9418e800105fe193c17682ef05d600bc759806d1ff2032c00483f31dfa002c00f8e3b002602c405b80eb06be005400b80111159005644880c100ad004e0628003000e010c17f82eb063a0bbc0368eb300123bf4192800b003e000400a80230026273c448899100ae03fc9064013818a000c003804300123bf417f82eb05de01b400a802305da0c7475983250016007c71d80010026005e02b8c5301fe24549068906802b000c0628325063a001c02181ad23ca07bc2b881988027000c062831d000e010c17f82ef00120c9477e800105d622b4017806d0046004607f80148013000c0628007008619ac17f831d05d6003c192800901ce004444887bb000603147c6866a8013000c06282ff05d60c741928001007a03140018007008619ac17f864f063a0bbc7598ff901960f64175806d005e0bb400783250ac600040098009002e10846f68deb1f6638ec22480ad07ee0a4c66487bb06da273c448801901e2327c64e8cb91762115c06e40198062360c078802901c22634086811300562fcc5e38c0b182a2f440298020802f000c335800f0f76000c062800700860bfc327831d05de3acc7fc80170026011c1c382eb064a20bc448812d028a03948f28b05015214ec4db804d071e1cda00bc0c50006001c021866b05fe0bb4177831d005e193c7598ff90196004c004808307b20bac036800f064a20bc00083f71992005c1b683bd003214c42b280371f861e1c13f8293123a14ec3dd89cf112204b44db8991009a00c46c180f1005a327c64e8ca718fa2ec40908032805b04340898029058600ac5f98bc717ce30540fe845700a100ae5cf82010d0100a666e814317f900860d180808033000c021866b001e029c072801100510056432886110f2019c43a4009801227f41fb4013818a000c003804305fe193c18e82ef1d663fe406582eb00da00bc41780150026002468d86a907ed00560628003000e010c192831d000214bc6df8fb3033233d405640138006001c02180c50cd60bfc17682eb0c9e0c741778eb31ff2007c71d80cb00da193400780150042485c33a87bb0332006429d80128043000c0038043018a19ac17f82ed05d6193c18e82ef1d663fe400f8e3b005e003c1928001015a17b478785650a761eec009401f85d60bb414491791f4900560628003008619ac17f82ef1d660bac176800f1c761eec4488c53047e25a2009c8910116314c4b1896d0e7623da007c003018a0c7400380432356168474287a50035001e0018fd1000d002e000802106961852003c001000619ac00585b7001e004c0038015003e01dc3d4802b14fe00b45ad89c51d4e44d437b870d1d0225440af8b4c805b001c00f802b14fe000c00787a9002601dc315866f064a005473a866b001616dc8d5898f158624bc55c822502be342200fc003000e19bc1928ac1000e0054001866b001616dc000801f14fe271459286551bfa191c15f8b62803f001c59286550002007c4e288df16be2bec4a6401f800e27141758015000e004c001866b001616dc73a800111be)) (q (ReplayFast.packedGroup 2 0x2f94059807b00de004c04280f71f25000600180c50086004400683250002002c00788b7057e23a2007c0010022002c0038043000603143358005001a002410d800f064a0c7400a88e5114a1f346ea8ecf0db20b7c3ac401585ba31fc47288a5044a319c62c4005800a004600880c500120be400180070086) (ReplayFast.packedGroup 1 0x3882f018a002417c8011000a00046f6918509363ecc8cb8c130a9a0152000c003018a001c02180050022002417c8325063a20bc00085670a62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28573 : (runProg 6 (evenMask 217) (s28573,get4 s28573 0) p28573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h50 h52 h54 h61 h64 h74 h84 h90 h94 h95 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28573 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4230 u50 50) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5264,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z6837 u52 52),Z1871,Z1871⟩,Z2857⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4754 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5569,Z1114,Z1114⟩,⟨Z2043,(R Z7055 u74 74),Z2043,Z2043⟩,Z3319⟩,⟨⟨(R u65 Z424 65),(R Z4919 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5695 u50 50) u114 114),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2295,Z7301,Z2295,Z2295⟩,Z3594⟩,⟨⟨Z653,(R Z5099 u84 84),Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z6441 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R (R Z7669 u44 44) u108 108),Z2507,Z2507⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4446 u50 50) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z907 90),(R (R Z5300 u50 50) u114 114),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1924,(R (R Z6880 u44 44) u108 108),Z1924,Z1924⟩,Z2910⟩,⟨⟨Z292,Z4781,Z292,Z292⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5602 u50 50) u114 114),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2070,(R (R Z7105 u52 52) u74 74),Z2070,Z2070⟩,Z3382⟩,⟨⟨Z503,Z4963,Z503,Z503⟩,⟨Z1430,(R (R Z5762 u50 50) u114 114),Z1430,Z1430⟩,⟨(R Z2346 u125 125),(R (R Z7419 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3651⟩,⟨⟨(R u7 Z710 7),(R Z5139 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u114 114),(R Z6729 u52 52),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2646,(R (R Z7752 u28 28) u52 52),Z2646,Z2646⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4602,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5447,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1963,Z6925,Z1963,Z1963⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z327 71),Z4838,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1201,(R (R Z5632 u50 50) u114 114),Z1201,Z1201⟩,⟨(R u57 Z2095 57),(R Z7186 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3451⟩,⟨⟨Z547,Z4999,Z547,Z547⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5804 u50 50) u114 114),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2406,(R (R Z7475 u44 44) u108 108),Z2406,Z2406⟩,Z3733⟩,⟨⟨Z770,(R Z5169 u84 84),Z770,Z770⟩,⟨Z1794,(R Z6754 u28 28),Z1794,Z1794⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7825 u52 52),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z4002⟩⟩,⟨⟨⟨Z161,Z4736,Z161,Z161⟩,⟨Z1072,(R (R Z5497 u50 50) u114 114),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R Z6980 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z344 7),Z4884,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1233 u84 84),(R (R Z5657 u50 50) u114 114),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,Z3519⟩,⟨⟨Z615,Z5054,Z615,Z615⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5841 u50 50) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2449,(R (R Z7584 u44 44) u108 108),Z2449,Z2449⟩,Z3792⟩,⟨⟨Z798,Z5220,Z798,Z798⟩,⟨Z1831,Z6792,Z1831,Z1831⟩,(R u126 Z2800 126),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4334,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z6858,Z1899,Z1899⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4758 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5575 u50 50) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2050,(R (R (R Z7064 u44 44) u74 74) u108 108),Z2050,Z2050⟩,Z3335⟩,⟨⟨(R u65 Z431 65),Z4926,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R (R Z5719 u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7328 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3614⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5113 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1713,(R (R Z6657 u44 44) u108 108),Z1713,Z1713⟩,⟨(R u121 Z2544 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4476,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,Z5310,Z932,Z932⟩,⟨Z1937,(R Z6895 u74 74),Z1937,Z1937⟩,Z2917⟩,⟨⟨Z296,Z4811,Z296,Z296⟩,⟨(R u71 Z1171 71),Z5606,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R (R Z7126 u52 52) u74 74),Z2074,Z2074⟩,Z3388⟩,⟨⟨Z515,Z4976,Z515,Z515⟩,⟨(R Z1445 u84 84),(R (R Z5774 u50 50) u114 114),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 Z2382 126),Z7437,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3689⟩,⟨⟨(R u71 Z733 71),(R Z5145 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1763 u114 114),(R Z6737 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2660 u123 123),(R (R Z7761 u28 28) u52 52),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4650 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,Z5471,Z1038,Z1038⟩,⟨Z1969,Z6933,Z1969,Z1969⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z331 71),Z4847,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,(R (R Z5638 u50 50) u114 114),Z1206,Z1206⟩,⟨(R u121 Z2119 121),(R Z7200 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3471⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5027,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5814,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2431,(R (R Z7485 u44 44) u108 108),Z2431,Z2431⟩,Z3739⟩,⟨⟨Z777,(R Z5176 u84 84),Z777,Z777⟩,⟨Z1803,(R Z6762 u52 52),Z1803,Z1803⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7838 u44 44) u52 52) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4022⟩⟩,⟨⟨⟨Z178,Z4740,Z178,Z178⟩,⟨Z1076,Z5519,Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z6995 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4891 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5664,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,(R (R Z7274 u44 44) u108 108),Z2189,Z2189⟩,Z3531⟩,⟨⟨Z629,(R Z5062 u84 84),Z629,Z629⟩,⟨Z1649,(R (R Z5854 u50 50) u114 114),Z1649,Z1649⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7595 u28 28) u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3806⟩,⟨⟨Z802,Z5236,Z802,Z802⟩,⟨Z1851,(R Z6804 u52 52),Z1851,Z1851⟩,(R u126 Z2813 126),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4348 u50 50) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z5286 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,(R Z6867 u52 52),Z1905,Z1905⟩,Z2874⟩,⟨⟨Z269,(R (R (R Z4762 u50 50) u84 84) u114 114),Z269,Z269⟩,⟨(R Z1128 u94 94),Z5584,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2058,(R Z7075 u74 74),Z2058,Z2058⟩,Z3351⟩,⟨⟨Z453,(R (R Z4931 u50 50) u114 114),Z453,Z453⟩,⟨(R u95 Z1373 95),Z5736,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2325,(R (R Z7360 u28 28) u52 52),Z2325,Z2325⟩,Z3618⟩,⟨⟨Z687,(R (R (R Z5121 u50 50) u84 84) u114 114),Z687,Z687⟩,⟨(R Z1735 u50 50),Z6717,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 Z2551 121),(R (R Z7723 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4491 u50 50) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z5431,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1952,Z6905,Z1952,Z1952⟩,(R Z2926 u128 128)⟩,⟨⟨(R u71 Z318 71),Z4824,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5614,Z1182,Z1182⟩,⟨Z2078,(R (R (R Z7148 u44 44) u74 74) u108 108),Z2078,Z2078⟩,Z3422⟩,⟨⟨Z532,(R (R Z4985 u50 50) u114 114),Z532,Z532⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5781,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2390 126),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3708⟩,⟨⟨(R u71 Z742 71),(R Z5153 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R (R (R Z6744 u44 44) u74 74) u108 108),Z1773,Z1773⟩,⟨(R Z2665 u123 123),(R (R Z7804 u44 44) u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4685 u50 50) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5479,Z1051,Z1051⟩,⟨Z1975,(R (R Z6942 u44 44) u108 108),Z1975,Z1975⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z335 7),Z4856,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,Z5645,Z1217,Z1217⟩,⟨(R u121 Z2126 121),Z7215,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3500⟩,⟨⟨Z589,Z5039,Z589,Z589⟩,⟨(R u127 (R u95 Z1598 95) 127),(R (R Z5823 u50 50) u114 114),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u127 Z2437 127),(R Z7510 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3758⟩,⟨⟨Z787,(R (R (R Z5181 u50 50) u84 84) u114 114),Z787,Z787⟩,⟨Z1814,(R (R Z6775 u44 44) u108 108),Z1814,Z1814⟩,⟨Z2757,(R (R (R Z7851 u44 44) u52 52) u108 108),Z2757,Z2757⟩,Z4038⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4744,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1088,Z5525,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z7014 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3123 u108 108) u122 122) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4898,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R (R Z5674 u50 50) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R (R Z7287 u44 44) u108 108),Z2226,Z2226⟩,Z3550⟩,⟨⟨Z637,(R (R (R Z5067 u50 50) u84 84) u114 114),Z637,Z637⟩,⟨(R u1 Z1672 1),Z5864,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2484,(R (R Z7619 u44 44) u108 108),Z2484,Z2484⟩,Z3825⟩,⟨⟨Z806,(R (R Z5241 u50 50) u114 114),Z806,Z806⟩,⟨Z1860,Z6812,Z1860,Z1860⟩,Z2826,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4392,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z5295,Z859,Z859⟩,⟨Z1919,Z6875,Z1919,Z1919⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z288,(R Z4766 u84 84),Z288,Z288⟩,⟨(R u7 Z1141 7),Z5590,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z7083 u74 74),Z2064,Z2064⟩,Z3372⟩,⟨⟨(R Z464 u26 26),Z4953,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 Z1421 90),Z5745,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2339,(R (R (R Z7393 u44 44) u52 52) u108 108),Z2339,Z2339⟩,Z3642⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5130 u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1749,Z6723,Z1749,Z1749⟩,⟨(R Z2635 u52 52),(R Z7743 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4548,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,Z5441,Z971,Z971⟩,⟨Z1956,Z6912,Z1956,Z1956⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z322 71),Z4833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,Z5625,Z1195,Z1195⟩,⟨Z2082,(R (R (R Z7159 u44 44) u74 74) u108 108),Z2082,Z2082⟩,Z3430⟩,⟨⟨Z543,Z4991,Z543,Z543⟩,⟨(R u95 Z1487 95),Z5794,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2396,Z7469,Z2396,Z2396⟩,Z3715⟩,⟨⟨(R u71 Z749 71),(R Z5161 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z6749,Z1788,Z1788⟩,⟨Z2709,(R (R Z7812 u44 44) u108 108),Z2709,Z2709⟩,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4698,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1062,Z5492,Z1062,Z1062⟩,⟨(R u7 Z1984 7),Z6960,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4877 u50 50) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,Z5653,Z1228,Z1228⟩,⟨(R (R Z2157 u44 44) u46 46),Z7227,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3509⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R (R Z5045 u50 50) u114 114),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5835,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u127 Z2441 127),(R (R Z7542 u44 44) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3763⟩,⟨⟨Z794,(R Z5190 u84 84),Z794,Z794⟩,⟨Z1818,Z6786,Z1818,Z1818⟩,(R Z2767 u125 125),Z4068⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4748,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1103,Z5540,Z1103,Z1103⟩,⟨Z2024,(R Z7040 u74 74),Z2024,Z2024⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z387,(R Z4908 u84 84),Z387,Z387⟩,⟨(R u90 Z1316 90),(R (R Z5687 u50 50) u114 114),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2238 u108 108) u123 123),Z7294,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3579⟩,⟨⟨Z649,(R Z5093 u84 84),Z649,Z649⟩,⟨(R u65 Z1695 65),Z6297,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7633 u28 28),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3829⟩,⟨⟨Z810,Z5250,Z810,Z810⟩,⟨Z1867,Z6818,Z1867,Z1867⟩,(R u127 Z2853 127),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4242,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R (R Z5271 u50 50) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1879,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1879,Z1879⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4755 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,Z5570,Z1115,Z1115⟩,⟨Z2044,(R Z7060 u74 74),Z2044,Z2044⟩,Z3321⟩,⟨⟨(R u65 Z427 65),Z4922,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z5696 u50 50) u114 114),Z1341,Z1341⟩,⟨Z2310,Z7302,Z2310,Z2310⟩,Z3595⟩,⟨⟨Z654,(R Z5100 u84 84),Z654,Z654⟩,⟨(R u65 Z1704 65),Z6513,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R (R Z7674 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4450,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5301 u50 50) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1925,(R Z6888 u74 74),Z1925,Z1925⟩,Z2911⟩,⟨⟨Z293,Z4782,Z293,Z293⟩,⟨(R u71 Z1165 71),Z5603,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,(R Z7107 u74 74),Z2071,Z2071⟩,Z3384⟩,⟨⟨Z509,Z4964,Z509,Z509⟩,⟨(R u90 Z1432 90),Z5766,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2347 u125 125),(R Z7421 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R Z5141 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R Z6732 u74 74),Z1760,Z1760⟩,⟨Z2649,(R Z7754 u28 28),Z2649,Z2649⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4610,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5448 u50 50) u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1965,Z6926,Z1965,Z1965⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z328 71),Z4842,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1202,Z5633,Z1202,Z1202⟩,⟨(R u121 Z2112 121),(R Z7192 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3452⟩,⟨⟨Z548,(R (R Z5006 u50 50) u114 114),Z548,Z548⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5805 u50 50) u114 114),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2423,(R (R Z7479 u44 44) u108 108),Z2423,Z2423⟩,Z3735⟩,⟨⟨Z771,(R Z5170 u84 84),Z771,Z771⟩,⟨Z1796,Z6757,Z1796,Z1796⟩,⟨(R Z2717 u84 84),(R (R Z7827 u44 44) u108 108),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z4006⟩⟩,⟨⟨⟨Z162,Z4737,Z162,Z162⟩,⟨Z1073,Z5501,Z1073,Z1073⟩,⟨(R u7 Z1996 7),(R (R Z6988 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4886,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1234 u84 84),Z5658,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z7266,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,Z3521⟩,⟨⟨Z618,(R Z5058 u84 84),Z618,Z618⟩,⟨(R u95 Z1637 95),Z5844,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2454,(R Z7586 u52 52),Z2454,Z2454⟩,Z3801⟩,⟨⟨Z799,Z5222,Z799,Z799⟩,⟨Z1845,Z6794,Z1845,Z1845⟩,(R u126 Z2806 126),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4338,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z5279 u50 50) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1900,(R (R Z6859 u44 44) u108 108),Z1900,Z1900⟩,(R u127 Z2866 127)⟩,⟨⟨Z247,(R Z4759 u84 84),Z247,Z247⟩,⟨(R Z1124 u94 94),Z5578,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2052,(R Z7069 u74 74),Z2052,Z2052⟩,Z3337⟩,⟨⟨(R Z436 u74 74),Z4927,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1369,Z5723,Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7330 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3615⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5116 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1717,(R Z6713 u74 74),Z1717,Z1717⟩,⟨(R u121 Z2547 121),(R (R Z7708 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4486,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R (R Z5425 u50 50) u114 114),Z938,Z938⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6896 u74 74),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2920⟩,⟨⟨Z297,Z4814,Z297,Z297⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5608,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2075,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z2075,Z2075⟩,Z3390⟩,⟨⟨Z519,Z4977,Z519,Z519⟩,⟨Z1447,(R (R Z5775 u50 50) u114 114),Z1447,Z1447⟩,⟨(R u126 Z2384 126),(R (R Z7440 u44 44) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3691⟩,⟨⟨(R u71 Z736 71),(R Z5146 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1764 u114 114),(R (R Z6738 u28 28) u74 74),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2661 u123 123),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3881⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4654,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1041,Z5473,Z1041,Z1041⟩,⟨Z1972,Z6938,Z1972,Z1972⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z332 71),Z4852,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,(R (R Z5639 u50 50) u114 114),Z1207,Z1207⟩,⟨(R u121 Z2121 121),Z7203,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3472⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5034,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R Z5817 u50 50) u114 114),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2432,(R (R Z7497 u44 44) u108 108),Z2432,Z2432⟩,Z3741⟩,⟨⟨Z779,(R (R (R Z5178 u50 50) u84 84) u114 114),Z779,Z779⟩,⟨Z1805,Z6763,Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7843 u44 44) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4026 u50 50) u114 114)⟩⟩,⟨⟨⟨Z180,Z4741,Z180,Z180⟩,⟨Z1077,Z5521,Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z6996 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z365 71),(R (R Z4892 u50 50) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5666 u50 50) u114 114),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2207,Z7278,Z2207,Z2207⟩,Z3545⟩,⟨⟨Z631,(R Z5063 u84 84),Z631,Z631⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5855 u50 50) u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7608 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3818⟩,⟨⟨Z803,Z5237,Z803,Z803⟩,⟨Z1854,Z6806,Z1854,Z1854⟩,(R u126 Z2818 126),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z5289,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,Z6869,Z1908,Z1908⟩,Z2878⟩,⟨⟨Z270,(R Z4763 u84 84),Z270,Z270⟩,⟨Z1129,Z5587,Z1129,Z1129⟩,⟨Z2059,(R Z7077 u74 74),Z2059,Z2059⟩,Z3352⟩,⟨⟨Z455,Z4932,Z455,Z455⟩,⟨(R u95 Z1378 95),(R (R Z5738 u50 50) u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2332,(R (R Z7373 u44 44) u108 108),Z2332,Z2332⟩,Z3619⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5125 u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1739,Z6718,Z1739,Z1739⟩,⟨(R Z2556 u114 114),(R (R Z7727 u44 44) u108 108),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4492 u50 50) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z5432,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1953,Z6906,Z1953,Z1953⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z319 71),Z4826,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1189,Z5617,Z1189,Z1189⟩,⟨Z2079,(R (R Z7150 u52 52) u74 74),Z2079,Z2079⟩,Z3424⟩,⟨⟨Z535,Z4986,Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),Z5783,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z7461,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3710⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5155 u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1779,(R (R Z6746 u52 52) u74 74),Z1779,Z1779⟩,⟨Z2697,(R Z7806 u52 52),Z2697,Z2697⟩,Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4686 u50 50) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,(R (R Z5482 u50 50) u114 114),Z1053,Z1053⟩,⟨Z1976,(R (R Z6955 u44 44) u108 108),Z1976,Z1976⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z336 7),(R (R Z4862 u50 50) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5647,Z1222,Z1222⟩,⟨(R u121 Z2128 121),Z7216,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3501⟩,⟨⟨(R Z593 u74 74),Z5040,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u95 Z1600 95),(R (R Z5825 u50 50) u114 114),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2438,(R (R Z7518 u44 44) u108 108),Z2438,Z2438⟩,Z3759⟩,⟨⟨Z788,(R Z5185 u84 84),Z788,Z788⟩,⟨Z1815,Z6781,Z1815,Z1815⟩,Z2758,Z4042⟩⟩,⟨⟨⟨Z189,(R (R Z4745 u50 50) u114 114),Z189,Z189⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5526 u50 50) u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z7018 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4899,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),Z5680,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R (R (R Z7288 u44 44) u52 52) u108 108),Z2230,Z2230⟩,Z3572⟩,⟨⟨Z644,(R Z5071 u84 84),Z644,Z644⟩,⟨(R u65 Z1689 65),Z5866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,(R (R Z7623 u44 44) u108 108),Z2489,Z2489⟩,Z3826⟩,⟨⟨Z807,Z5245,Z807,Z807⟩,⟨Z1863,(R (R Z6814 u44 44) u108 108),Z1863,Z1863⟩,Z2848,(R (R (R Z4166 u50 50) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4408,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5296,Z864,Z864⟩,⟨Z1920,(R Z6876 u52 52),Z1920,Z1920⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z289,Z4771,Z289,Z289⟩,⟨(R u7 Z1148 7),Z5591,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,(R Z7084 u74 74),Z2067,Z2067⟩,Z3373⟩,⟨⟨Z493,Z4954,Z493,Z493⟩,⟨(R u90 Z1423 90),Z5750,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2342 u125 125),Z7404,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3644⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R (R Z5132 u50 50) u84 84) u114 114),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1751,Z6725,Z1751,Z1751⟩,⟨Z2640,(R (R (R Z7744 u28 28) u44 44) u108 108),Z2640,Z2640⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4584,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,Z5443,Z973,Z973⟩,⟨Z1957,(R (R Z6913 u44 44) u108 108),Z1957,Z1957⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z324 71),Z4834,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R (R Z5626 u50 50) u114 114),Z1197,Z1197⟩,⟨Z2083,(R (R (R Z7163 u44 44) u74 74) u108 108),Z2083,Z2083⟩,Z3437⟩,⟨⟨Z544,Z4992,Z544,Z544⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5796 u50 50) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2401,(R (R Z7470 u44 44) u108 108),Z2401,Z2401⟩,Z3716⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5162 u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1791,Z6751,Z1791,Z1791⟩,⟨(R Z2713 u114 114),(R (R (R Z7813 u44 44) u52 52) u108 108),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,(R (R Z5494 u50 50) u114 114),Z1064,Z1064⟩,⟨(R u7 Z1990 7),(R Z6969 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z340 7),Z4880,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),Z5654,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7234 u44 44) u108 108),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3510⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z5048,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5838 u50 50) u114 114),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u127 Z2443 127),(R (R Z7557 u44 44) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3784⟩,⟨⟨Z795,Z5210,Z795,Z795⟩,⟨Z1819,Z6787,Z1819,Z1819⟩,(R Z2769 u125 125),Z4074⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4749,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5549,Z1108,Z1108⟩,⟨Z2030,(R (R Z7043 u28 28) u74 74),Z2030,Z2030⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4909 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5690,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z7297 u28 28),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3589⟩,⟨⟨Z650,(R Z5095 u84 84),Z650,Z650⟩,⟨(R u65 Z1698 65),Z6305,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u128 128),(R (R Z7639 u44 44) u108 108),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3830⟩,⟨⟨Z811,(R (R Z5252 u50 50) u114 114),Z811,Z811⟩,⟨(R Z1868 u108 108),(R (R Z6825 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2854,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4318,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),Z5272,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1888,(R (R Z6846 u28 28) u52 52),Z1888,Z1888⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4756 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5572 u50 50) u114 114),Z1118,Z1118⟩,⟨Z2047,(R Z7061 u74 74),Z2047,Z2047⟩,Z3326⟩,⟨⟨(R u65 Z428 65),Z4923,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5711 u50 50) u114 114),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7303 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3596⟩,⟨⟨Z657,(R Z5103 u84 84),Z657,Z657⟩,⟨Z1706,(R (R Z6517 u44 44) u108 108),Z1706,Z1706⟩,⟨(R u57 Z2522 57),(R (R (R Z7683 u44 44) u52 52) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5305,Z926,Z926⟩,⟨Z1928,(R Z6893 u74 74),Z1928,Z1928⟩,Z2914⟩,⟨⟨Z294,(R (R Z4807 u50 50) u114 114),Z294,Z294⟩,⟨(R u71 Z1167 71),Z5604,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,(R (R (R Z7114 u44 44) u74 74) u108 108),Z2072,Z2072⟩,Z3385⟩,⟨⟨Z512,Z4967,Z512,Z512⟩,⟨(R u90 Z1433 90),(R (R Z5768 u50 50) u114 114),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2377 126),Z7427,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3675⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5142 u50 50) u84 84) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1761 u114 114),(R Z6733 u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2651,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2651,Z2651⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5458 u50 50) u114 114),Z1023,Z1023⟩,⟨Z1966,Z6927,Z1966,Z1966⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4843 u50 50) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,Z5635,Z1203,Z1203⟩,⟨(R u121 Z2115 121),Z7195,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3454⟩,⟨⟨Z551,Z5008,Z551,Z551⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5809,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2428,(R (R Z7483 u44 44) u108 108),Z2428,Z2428⟩,Z3737⟩,⟨⟨Z773,(R (R (R Z5172 u50 50) u84 84) u114 114),Z773,Z773⟩,⟨Z1797,Z6758,Z1797,Z1797⟩,⟨(R (R Z2718 u84 84) u114 114),(R (R (R Z7828 u44 44) u52 52) u108 108),(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩,Z4010⟩⟩,⟨⟨⟨Z163,Z4738,Z163,Z163⟩,⟨Z1074,Z5506,Z1074,Z1074⟩,⟨(R u71 Z2007 71),(R Z6990 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4889 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,Z5659,Z1235,Z1235⟩,⟨(R (R Z2187 u74 74) u122 122),Z7267,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3524⟩,⟨⟨Z620,(R Z5059 u84 84),Z620,Z620⟩,⟨(R u95 Z1638 95),Z5845,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2463,(R Z7591 u28 28),Z2463,Z2463⟩,Z3803⟩,⟨⟨Z800,Z5223,Z800,Z800⟩,⟨Z1847,Z6795,Z1847,Z1847⟩,(R u126 Z2807 126),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4340,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z5282,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,(R Z6861 u52 52),Z1902,Z1902⟩,(R u127 Z2868 127)⟩,⟨⟨Z267,(R Z4760 u84 84),Z267,Z267⟩,⟨(R Z1126 u94 94),Z5579,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2055,(R (R Z7072 u28 28) u74 74),Z2055,Z2055⟩,Z3339⟩,⟨⟨Z444,Z4928,Z444,Z444⟩,⟨Z1370,(R (R Z5726 u50 50) u114 114),Z1370,Z1370⟩,⟨Z2322,Z7332,Z2322,Z2322⟩,Z3616⟩,⟨⟨Z680,(R Z5117 u84 84),Z680,Z680⟩,⟨Z1723,Z6715,Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3859⟩⟩,⟨⟨⟨Z35,(R (R Z4489 u50 50) u114 114),Z35,Z35⟩,⟨Z940,Z5428,Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z6897 u44 44) u74 74) u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2923⟩,⟨⟨Z298,(R (R Z4820 u50 50) u114 114),Z298,Z298⟩,⟨(R u71 Z1174 71),Z5609,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,(R Z7146 u74 74),Z2076,Z2076⟩,Z3413⟩,⟨⟨Z520,Z4979,Z520,Z520⟩,⟨Z1464,(R (R Z5776 u50 50) u114 114),Z1464,Z1464⟩,⟨(R u126 Z2386 126),(R Z7442 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3696⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5149 u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1767,(R Z6740 u74 74),Z1767,Z1767⟩,⟨(R Z2663 u123 123),(R (R Z7799 u44 44) u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3895⟩⟩,⟨⟨⟨Z88,Z4668,Z88,Z88⟩,⟨Z1044,(R (R Z5475 u50 50) u114 114),Z1044,Z1044⟩,⟨Z1973,Z6939,Z1973,Z1973⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z4853 u50 50) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R (R Z5640 u50 50) u114 114),Z1210,Z1210⟩,⟨(R u121 Z2123 121),Z7204,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3489⟩,⟨⟨Z578,(R (R Z5036 u50 50) u114 114),Z578,Z578⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5820,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u127 Z2433 127),(R Z7499 u52 52),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3756⟩,⟨⟨Z780,(R (R (R Z5179 u50 50) u84 84) u114 114),Z780,Z780⟩,⟨Z1808,Z6764,Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7844 u44 44) u52 52) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4028 u50 50) u114 114)⟩⟩,⟨⟨⟨Z182,Z4742,Z182,Z182⟩,⟨Z1079,Z5522,Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3119 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4895,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5667,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2210 u44 44),(R (R Z7279 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3546⟩,⟨⟨Z632,(R Z5064 u84 84),Z632,Z632⟩,⟨Z1659,(R (R Z5858 u50 50) u114 114),Z1659,Z1659⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7614 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3823⟩,⟨⟨Z804,Z5239,Z804,Z804⟩,⟨Z1856,Z6807,Z1856,Z1856⟩,(R Z2821 u114 114),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1911,(R (R Z6870 u44 44) u108 108),Z1911,Z1911⟩,Z2888⟩,⟨⟨Z285,(R Z4764 u84 84),Z285,Z285⟩,⟨(R u7 Z1132 7),Z5588,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,(R (R (R Z7078 u44 44) u74 74) u108 108),Z2061,Z2061⟩,Z3353⟩,⟨⟨(R Z461 u26 26),Z4934,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u95 Z1379 95),(R (R Z5739 u50 50) u114 114),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2334,(R Z7375 u52 52),Z2334,Z2334⟩,Z3620⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z5127 u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1740,Z6719,Z1740,Z1740⟩,⟨Z2613,(R (R (R Z7728 u44 44) u52 52) u108 108),Z2613,Z2613⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4504,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z5436,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1954,Z6909,Z1954,Z1954⟩,(R Z2929 u128 128)⟩,⟨⟨(R u71 Z320 71),Z4827,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,(R (R Z5619 u50 50) u114 114),Z1193,Z1193⟩,⟨Z2080,(R (R (R Z7154 u44 44) u74 74) u108 108),Z2080,Z2080⟩,Z3425⟩,⟨⟨Z540,Z4988,Z540,Z540⟩,⟨(R u95 Z1484 95),Z5784,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2393 126),(R (R Z7464 u44 44) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3712⟩,⟨⟨(R u71 Z746 71),(R Z5157 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1782,(R Z6747 u74 74),Z1782,Z1782⟩,⟨Z2698,(R (R Z7808 u44 44) u108 108),Z2698,Z2698⟩,Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4687 u50 50) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z5486,Z1054,Z1054⟩,⟨Z1977,(R Z6957 u52 52),Z1977,Z1977⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z337 7),Z4866,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5648,Z1223,Z1223⟩,⟨Z2131,(R (R Z7223 u44 44) u108 108),Z2131,Z2131⟩,Z3505⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R (R Z5042 u50 50) u114 114),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1606,(R (R Z5826 u50 50) u114 114),Z1606,Z1606⟩,⟨(R u127 Z2439 127),(R Z7520 u52 52),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3760⟩,⟨⟨Z790,(R Z5187 u84 84),Z790,Z790⟩,⟨Z1816,Z6782,Z1816,Z1816⟩,Z2764,Z4044⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4746,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5529,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R (R Z7031 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z370 71),Z4901,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R Z5681 u50 50) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R (R Z7289 u44 44) u108 108),Z2233,Z2233⟩,Z3574⟩,⟨⟨Z646,(R Z5090 u84 84),Z646,Z646⟩,⟨(R u65 Z1692 65),Z6189,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,(R (R Z7627 u44 44) u108 108),Z2495,Z2495⟩,Z3827⟩,⟨⟨Z808,Z5247,Z808,Z808⟩,⟨(R Z1865 u108 108),(R Z6816 u52 52),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2850 u63 63),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u26 26),(R (R Z5298 u50 50) u114 114),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1921,(R (R Z6878 u44 44) u108 108),Z1921,Z1921⟩,Z2905⟩,⟨⟨Z290,Z4777,Z290,Z290⟩,⟨(R u71 Z1158 71),(R (R Z5592 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2068,(R (R (R Z7091 u44 44) u74 74) u108 108),Z2068,Z2068⟩,Z3375⟩,⟨⟨Z497,Z4959,Z497,Z497⟩,⟨(R u90 Z1424 90),(R (R Z5755 u50 50) u114 114),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2344 u125 125),(R (R Z7407 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3645⟩,⟨⟨Z705,(R Z5135 u84 84),Z705,Z705⟩,⟨Z1753,Z6726,Z1753,Z1753⟩,⟨Z2642,(R (R Z7746 u28 28) u52 52),Z2642,Z2642⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z5444,Z976,Z976⟩,⟨Z1961,Z6919,Z1961,Z1961⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z325 71),Z4835,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1198,Z5629,Z1198,Z1198⟩,⟨(R u57 Z2086 57),(R (R (R (R Z7168 u44 44) u52 52) u74 74) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3439⟩,⟨⟨Z545,Z4994,Z545,Z545⟩,⟨(R u95 Z1581 95),(R (R Z5802 u50 50) u114 114),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2402,(R Z7472 u52 52),Z2402,Z2402⟩,Z3719⟩,⟨⟨Z758,(R Z5163 u84 84),Z758,Z758⟩,⟨Z1792,Z6752,Z1792,Z1792⟩,⟨(R (R Z2714 u84 84) u114 114),(R (R Z7814 u44 44) u108 108),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4733 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,(R (R Z5495 u50 50) u114 114),Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z6976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z341 7),Z4881,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1230 u84 84),Z5655,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2167,(R (R Z7244 u44 44) u108 108),Z2167,Z2167⟩,Z3512⟩,⟨⟨Z599,Z5049,Z599,Z599⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z5839 u50 50) u114 114),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u127 Z2444 127),(R (R (R Z7562 u44 44) u52 52) u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3786⟩,⟨⟨Z796,(R (R Z5216 u50 50) u114 114),Z796,Z796⟩,⟨Z1822,(R (R Z6789 u44 44) u108 108),Z1822,Z1822⟩,(R Z2770 u125 125),Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4751 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,Z5564,Z1109,Z1109⟩,⟨Z2041,(R (R (R Z7049 u44 44) u74 74) u108 108),Z2041,Z2041⟩,Z3317⟩,⟨⟨(R u1 Z392 1),(R Z4914 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5693 u50 50) u114 114),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2240 u108 108) u123 123),Z7299,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3591⟩,⟨⟨Z651,(R (R (R Z5096 u50 50) u84 84) u114 114),Z651,Z651⟩,⟨(R u65 Z1700 65),(R Z6309 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7641 u52 52),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3831⟩,⟨⟨(R u1 Z814 1),Z5255,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1869 u108 108),(R (R Z6835 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2855,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4330,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z5274,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z6857,Z1893,Z1893⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4757 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5574 u50 50) u114 114),Z1121,Z1121⟩,⟨Z2048,(R Z7063 u74 74),Z2048,Z2048⟩,Z3333⟩,⟨⟨(R u65 Z430 65),Z4924,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5715,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7305 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z663,(R (R (R Z5109 u50 50) u84 84) u114 114),Z663,Z663⟩,⟨Z1712,(R Z6525 u52 52),Z1712,Z1712⟩,⟨(R u57 Z2524 57),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z5307,Z928,Z928⟩,⟨Z1931,(R Z6894 u74 74),Z1931,Z1931⟩,Z2916⟩,⟨⟨Z295,Z4810,Z295,Z295⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5605,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2073,(R (R (R Z7124 u44 44) u74 74) u108 108),Z2073,Z2073⟩,Z3386⟩,⟨⟨Z514,(R (R Z4973 u50 50) u114 114),Z514,Z514⟩,⟨(R u90 Z1436 90),Z5772,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u126 Z2380 126),(R (R Z7430 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3677⟩,⟨⟨(R u7 Z723 7),(R Z5144 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u114 114),(R Z6735 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2658,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2658,Z2658⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R (R Z5467 u50 50) u114 114),Z1032,Z1032⟩,⟨Z1968,(R (R Z6928 u44 44) u108 108),Z1968,Z1968⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z330 71),Z4846,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,Z5636,Z1205,Z1205⟩,⟨(R u121 Z2117 121),(R (R Z7198 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3470⟩,⟨⟨Z557,Z5019,Z557,Z557⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5812,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2430 127),(R (R (R Z7484 u44 44) u52 52) u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3738⟩,⟨⟨Z774,(R Z5175 u84 84),Z774,Z774⟩,⟨Z1799,(R (R Z6760 u44 44) u108 108),Z1799,Z1799⟩,⟨Z2735,(R (R Z7837 u44 44) u108 108),Z2735,Z2735⟩,Z4014⟩⟩,⟨⟨⟨Z164,Z4739,Z164,Z164⟩,⟨Z1075,Z5509,Z1075,Z1075⟩,⟨(R u71 Z2010 71),(R Z6993 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4890 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5661,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R Z7268 u44 44) u108 108),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,Z3525⟩,⟨⟨Z628,(R Z5060 u84 84),Z628,Z628⟩,⟨(R u95 Z1640 95),Z5850,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3805⟩,⟨⟨Z801,Z5233,Z801,Z801⟩,⟨Z1850,(R (R Z6802 u44 44) u108 108),Z1850,Z1850⟩,(R u126 Z2812 126),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4342,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z5283,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,(R (R Z6865 u44 44) u108 108),Z1903,Z1903⟩,(R u127 Z2869 127)⟩,⟨⟨Z268,(R Z4761 u84 84),Z268,Z268⟩,⟨(R Z1127 u94 94),Z5582,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2057,(R Z7074 u74 74),Z2057,Z2057⟩,Z3341⟩,⟨⟨Z447,Z4930,Z447,Z447⟩,⟨(R u95 Z1372 95),(R (R Z5732 u50 50) u114 114),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2323,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2323,Z2323⟩,Z3617⟩,⟨⟨Z682,(R Z5120 u84 84),Z682,Z682⟩,⟨Z1730,Z6716,Z1730,Z1730⟩,⟨(R u121 Z2550 121),(R (R Z7719 u44 44) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4490 u50 50) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z5429,Z958,Z958⟩,⟨Z1951,Z6903,Z1951,Z1951⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z317 7),Z4823,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5611 u50 50) u114 114),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2077,(R Z7147 u74 74),Z2077,Z2077⟩,Z3415⟩,⟨⟨Z523,Z4984,Z523,Z523⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5777 u50 50) u114 114),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2388 126),(R Z7446 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3707⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5151 u50 50) u84 84) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1770,(R Z6741 u74 74),Z1770,Z1770⟩,⟨(R Z2664 u123 123),(R Z7801 u52 52),(R Z2664 u123 123),(R Z2664 u123 123)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4682 u50 50) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5476,Z1046,Z1046⟩,⟨Z1974,Z6941,Z1974,Z1974⟩,(R u121 Z2963 121)⟩,⟨⟨Z334,Z4855,Z334,Z334⟩,⟨Z1212,(R (R Z5641 u50 50) u114 114),Z1212,Z1212⟩,⟨(R u121 Z2125 121),(R (R Z7211 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3498⟩,⟨⟨Z580,Z5037,Z580,Z580⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5821,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 Z2435 127),(R (R Z7508 u44 44) u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3757⟩,⟨⟨Z785,(R (R (R Z5180 u50 50) u84 84) u114 114),Z785,Z785⟩,⟨Z1813,Z6768,Z1813,Z1813⟩,⟨Z2748,(R (R (R Z7849 u44 44) u52 52) u108 108),Z2748,Z2748⟩,Z4030⟩⟩,⟨⟨⟨Z185,Z4743,Z185,Z185⟩,⟨Z1082,Z5524,Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R (R Z7012 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4896,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5669,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2212 u44 44),(R (R Z7283 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3547⟩,⟨⟨Z635,(R Z5066 u84 84),Z635,Z635⟩,⟨(R u1 Z1663 1),(R (R Z5860 u50 50) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z7616 u52 52),Z2482,Z2482⟩,Z3824⟩,⟨⟨Z805,Z5240,Z805,Z805⟩,⟨Z1857,Z6810,Z1857,Z1857⟩,Z2825,(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z5292 u50 50) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,(R (R Z6874 u44 44) u108 108),Z1914,Z1914⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z287,(R Z4765 u84 84),Z287,Z287⟩,⟨(R u7 Z1135 7),Z5589,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2062,(R (R Z7080 u52 52) u74 74),Z2062,Z2062⟩,Z3359⟩,⟨⟨Z462,Z4935,Z462,Z462⟩,⟨(R Z1391 u123 123),(R (R Z5741 u50 50) u114 114),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2336,(R Z7390 u52 52),Z2336,Z2336⟩,Z3633⟩,⟨⟨(R Z702 u94 94),(R Z5128 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,Z6720,Z1743,Z1743⟩,⟨Z2632,(R Z7742 u28 28),Z2632,Z2632⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4526,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R (R Z5437 u50 50) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1955,Z6911,Z1955,Z1955⟩,(R Z2930 u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R Z4832 u50 50) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,Z5623,Z1194,Z1194⟩,⟨Z2081,(R Z7158 u74 74),Z2081,Z2081⟩,Z3427⟩,⟨⟨Z541,Z4989,Z541,Z541⟩,⟨(R u95 Z1485 95),Z5786,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2394 126),(R Z7466 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3713⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z5159 u50 50) u84 84) u114 114),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1787,Z6748,Z1787,Z1787⟩,⟨Z2700,(R Z7810 u52 52),Z2700,Z2700⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4688 u50 50) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,(R (R Z5488 u50 50) u114 114),Z1058,Z1058⟩,⟨(R u7 Z1981 7),Z6959,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z4870 u50 50) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,Z5650,Z1224,Z1224⟩,⟨Z2136,(R Z7225 u52 52),Z2136,Z2136⟩,Z3506⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R (R Z5044 u50 50) u114 114),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z5830,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2440,(R (R Z7529 u28 28) u52 52),Z2440,Z2440⟩,Z3762⟩,⟨⟨Z791,(R Z5188 u84 84),Z791,Z791⟩,⟨Z1817,(R Z6783 u28 28),Z1817,Z1817⟩,(R Z2766 u125 125),Z4064⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4747,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5536 u50 50) u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z386,(R Z4904 u84 84),Z386,Z386⟩,⟨(R u121 Z1280 121),Z5682,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z7290 u52 52),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3575⟩,⟨⟨Z647,(R Z5091 u84 84),Z647,Z647⟩,⟨(R u65 Z1694 65),Z6269,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R (R Z7628 u44 44) u52 52) u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3828⟩,⟨⟨Z809,Z5248,Z809,Z809⟩,⟨(R Z1866 u108 108),Z6817,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2852,(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4434,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z895 90),(R (R Z5299 u50 50) u114 114),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1923,(R (R (R Z6879 u44 44) u52 52) u108 108),Z1923,Z1923⟩,Z2907⟩,⟨⟨Z291,(R (R Z4778 u50 50) u114 114),Z291,Z291⟩,⟨(R u71 Z1161 71),Z5595,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,(R (R (R Z7103 u44 44) u74 74) u108 108),Z2069,Z2069⟩,Z3378⟩,⟨⟨Z500,(R (R Z4960 u50 50) u114 114),Z500,Z500⟩,⟨Z1427,Z5759,Z1427,Z1427⟩,⟨(R Z2345 u125 125),Z7416,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3649⟩,⟨⟨(R u7 Z707 7),(R Z5138 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,(R (R Z6727 u44 44) u108 108),Z1756,Z1756⟩,⟨Z2645,(R (R (R Z7750 u28 28) u44 44) u108 108),Z2645,Z2645⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4598 u50 50) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z5446,Z982,Z982⟩,⟨Z1962,Z6924,Z1962,Z1962⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z326 71),Z4836,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1200,Z5630,Z1200,Z1200⟩,⟨(R u57 Z2089 57),(R (R (R Z7169 u44 44) u74 74) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3446⟩,⟨⟨Z546,(R (R Z4996 u50 50) u114 114),Z546,Z546⟩,⟨(R u95 Z1582 95),(R (R Z5803 u50 50) u114 114),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2403,Z7474,Z2403,Z2403⟩,Z3722⟩,⟨⟨Z762,(R (R (R Z5166 u50 50) u84 84) u114 114),Z762,Z762⟩,⟨Z1793,Z6753,Z1793,Z1793⟩,⟨(R (R Z2715 u84 84) u114 114),(R (R Z7823 u44 44) u108 108),(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,Z3998⟩⟩,⟨⟨⟨Z141,Z4734,Z141,Z141⟩,⟨Z1070,(R (R Z5496 u50 50) u114 114),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R (R Z6978 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z4883 u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),Z5656,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z7246 u52 52),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3515⟩,⟨⟨Z609,Z5052,Z609,Z609⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5840 u50 50) u114 114),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u127 Z2446 127),Z7583,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3787⟩,⟨⟨Z797,Z5219,Z797,Z797⟩,⟨Z1825,(R Z6791 u52 52),Z1825,Z1825⟩,(R Z2771 u125 125),Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4753 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R (R Z5566 u50 50) u114 114),Z1112,Z1112⟩,⟨Z2042,(R (R Z7051 u52 52) u74 74),Z2042,Z2042⟩,Z3318⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4915 u50 50) u84 84) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5694 u50 50) u114 114),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2241 u123 123),Z7300,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3593⟩,⟨⟨Z652,(R Z5098 u84 84),Z652,Z652⟩,⟨(R u65 Z1701 65),Z6405,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2506 u108 108) u128 128),(R (R Z7663 u44 44) u108 108),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3832⟩,⟨⟨(R u1 Z817 1),(R (R Z5262 u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u108 108),Z6836,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u127 Z2856 127),Z4218⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28573 ok28573)
