import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38876 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211615) (lf 7453367386077380771848) (lf 155653)) (node (lf 774711505958748292) (lf 100066027552796) (lf 792724799251415078) (lf 774711505958748292)) (node (lf 8338874188302428700867) (lf 131953475846196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214755541699262988326) (lf 1130485979237498892) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1269899) (lf 85771235917852) (lf 7453223273088327909388) (lf 1269899)) (node (lf 95668988559498) (lf 8264961092519480180776) (lf 8191327250706466537534) (lf 95668988559498)) (node (lf 113263389532298) (lf 1117004865827602490) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503516619794991923246) (lf 1103492969715548186) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 1008906381418037302) (lf 107757508788244) (lf 12013723795)) (node (lf 106114751766673) (lf 8486313016404165951532) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486509076) (lf 117661435084876) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986667575) (lf 1130511271360757822) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682637) (lf 126453166162020) (lf 7305631313796454940698) (lf 121506840682637)) (node (lf 991285) (lf 9150666019036560490540) (lf 991285) (lf 991285)) (node (lf 50033349713947) (lf 16643981402) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 6051207670890045292552) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3424615) (lf 8781559980984648679432) (lf 1597575)) (node (lf 8486285992611741450374) (lf 9150503880653881835548) (lf 8781559997477323096102) (lf 8486285992611741450374)) (node (lf 1630279) (lf 7896125297933001785398) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 137999044263956) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552868493) (lf 11274616839) (lf 765694402843820052) (lf 112711552868493)) (node (lf 130303739125925) (lf 8486367057400671240232) (lf 972886377069412422) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 1035951066443415610) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792259289136) (lf 1130531060557086752) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 118209782145171) (lf 9328869434) (lf 7453178242589612261398) (lf 118209782145171)) (node (lf 3959840803) (lf 954857684640153644) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151126) (lf 9150666036628746534988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007707) (lf 1130525565549002822) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 1138794) (lf 7969903251635556663322) (lf 1318945)) (node (lf 4362575931) (lf 98962757861428) (lf 4362575931) (lf 4362575931)) (node (lf 105784551419033653416149022) (lf 136347495776356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 7305604282303086018568) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 855760899175251980) (lf 9463472261)) (node (lf 2751766537) (lf 9150620974244193681436) (lf 8781541985277836836906) (lf 2751766537)) (node (lf 5973352519) (lf 117659958689846) (lf 5973352519) (lf 5973352519)) (node (lf 8121032805) (lf 16844980244) (lf 8121032805) (lf 8121032805))) (node (node (lf 81605370723245044590002182) (lf 94567328989228) (lf 747685501624123412) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 8265105207707556298792) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 918839883811356736) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1130511269750145062) (lf 811059) (lf 811059))) (node (node (lf 270357) (lf 954875280517398604) (lf 8191120063133374562326) (lf 270357)) (node (lf 1499191) (lf 105564659515436) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 9150621005030519259220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 1130531064717836382) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 9150341751067296202780) (lf 7453376406470775062560) (lf 1335331)) (node (lf 11732412989545260630046) (lf 9150503893848021368884) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944728738332016672) (lf 137999045009434) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3547567) (lf 8560027915313891016712) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139273) (lf 3539325) (lf 7969669056758351577100) (lf 139273)) (node (lf 1044931881915957412) (lf 94569274638376) (lf 882809985938522174) (lf 1044931881915957412)) (node (lf 12101532535098593296452) (lf 9150666024534118629430) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 61030076604459) (lf 1130514567211335702) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 98965375451188) (lf 972868784883023892) (lf 2214731785)) (node (lf 1450033) (lf 9150620980841263448104) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 12885721152) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 1130514568553513002) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897477251082) (lf 14362435670) (lf 891795194960723990) (lf 85232590957989897477251082)) (node (lf 1107989974220161174) (lf 1116987273641672748) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794713) (lf 14362165334) (lf 794713) (lf 794713)) (node (lf 3227925) (lf 693629111150739464) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 810733700873879580) (lf 7453340379872779288612) (lf 1351717)) (node (lf 12953567408) (lf 98963160776756) (lf 12953567408) (lf 12953567408)) (node (lf 57731139018789) (lf 1130496974085505032) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 8560054936911655288840) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 8560172030501967134728) (lf 286731)) (node (lf 1368103) (lf 85767947239452) (lf 7453340380972290916390) (lf 1368103)) (node (lf 5704884293) (lf 963870381587251254) (lf 5704884293) (lf 5704884293)) (node (lf 135805726957799) (lf 1130494775330652172) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 24740152582149) (lf 1116978478823964700) (lf 7453250294686092181516) (lf 24740152582149)) (node (lf 26941055131661) (lf 100066832859176) (lf 8781695118660283990078) (lf 26941055131661)) (node (lf 44535388921925) (lf 1080980466318344250) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317645164718) (lf 1130525562596212762) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1946329107) (lf 1035927979182309430) (lf 972886377069330452) (lf 1946329107)) (node (lf 132504104607913) (lf 98967589650476) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098999269854716114) (lf 9150593979034708475980) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16577781975) (lf 1130522266477199422) (lf 16577781975) (lf 16577781975))) (node (node (lf 120956816408716) (lf 136348770959460) (lf 7010510430214329516058) (lf 120956816408716)) (node (lf 991273) (lf 7822239241346715402292) (lf 991273) (lf 991273)) (node (lf 15101305045) (lf 9150621011627589025888) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 7010438362724686807048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3457387) (lf 1071931485487497224) (lf 1335443)) (node (lf 1384489) (lf 954848890023739420) (lf 8781695105466144456742) (lf 1384489)) (node (lf 118211393151171) (lf 918834386655871030) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266164902) (lf 137999849668628) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6346382602072256233604) (lf 810742500255236140) (lf 82468740972564) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 105564391079976) (lf 8781695125257353756746) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 15033172026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990184) (lf 1130500274499485732) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117659959222406) (lf 126453166161978) (lf 7969714098252183502870) (lf 117659959222406)) (node (lf 12148170899) (lf 1035922479140782124) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 963886875604074580) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056429) (lf 1130522267282505802) (lf 2056429) (lf 2056429))) (node (node (lf 53330676293661) (lf 16644104312) (lf 7453223284083444187168) (lf 53330676293661)) (node (lf 4362575925) (lf 7527136372163099492404) (lf 4362575925) (lf 4362575925)) (node (lf 123710025162959) (lf 16643981412) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424565) (lf 7453205256490795139080) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 76971182817292) (lf 13221601413)) (node (lf 7046766601) (lf 131951865233436) (lf 8781559999676346351658) (lf 7046766601)) (node (lf 5973270537) (lf 12214550582) (lf 5973270537) (lf 5973270537)) (node (lf 8121032745) (lf 138003608223764) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695889) (lf 11543830572) (lf 891800691847462932) (lf 1695889)) (node (lf 7449600047) (lf 1008898681950912552) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 963875880085143616) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 137999850012710) (lf 2056437) (lf 2056437))) (node (node (lf 270345) (lf 1117004867103031372) (lf 7231979443291280621590) (lf 270345)) (node (lf 34638307680295) (lf 112161729380396) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288983) (lf 14227947604) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 5534653800828964536328) (lf 3514795) (lf 3514795))) (node (node (lf 3422871587) (lf 7084324429206577840156) (lf 8560262115688654241824) (lf 3422871587)) (node (lf 12886466734) (lf 954862083760619572) (lf 12886466734) (lf 12886466734)) (node (lf 123709958095064) (lf 138001460928574) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293511) (lf 7305658325498614562824) (lf 3293511) (lf 3293511)))) (node (node (node (lf 756683911430455428) (lf 774704907143184412) (lf 7010456379322219577356) (lf 756683911430455428)) (node (lf 1400875) (lf 7822230227550390878248) (lf 7453376422963449479230) (lf 1400875)) (node (lf 1663051) (lf 105559156588602) (lf 1663051) (lf 1663051)) (node (lf 13355992207350703931434) (lf 1130525562327777302) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 5436088337) (lf 1080962875944468532) (lf 972870983906312212) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 9150666016837537234984) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107619411) (lf 1080969471202246720) (lf 6107619411) (lf 6107619411)) (node (lf 958565) (lf 1130531061228175402) (lf 958565) (lf 958565))) (node (node (lf 10403070090) (lf 9329000538) (lf 909809593470238742) (lf 10403070090)) (node (lf 4362526773) (lf 8855446056262632734764) (lf 4362526773) (lf 4362526773)) (node (lf 136903762043093) (lf 123152416637018) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162395) (lf 765686706262409224) (lf 3162395) (lf 3162395))) (node (node (lf 55528894341157) (lf 810733701947621404) (lf 7969885242734605287460) (lf 55528894341157)) (node (lf 1597507) (lf 9150593965840568942644) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 1130512367248523272) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391829) (lf 792708306576998408) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7969885227341442498568) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 10469457948) (lf 882796791798988838) (lf 88859811120685952419553286)) (node (lf 55531042086981) (lf 100062672142390) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 1130512367516958732) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42333143932933) (lf 810740301231980584) (lf 7231979437793722482700) (lf 42333143932933)) (node (lf 26941055082509) (lf 92366090747944) (lf 909834882237677636) (lf 26941055082509)) (node (lf 1495239061920104516) (lf 14362001466) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 1130494776672829472) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 1080963975456096310) (lf 122052099571732) (lf 46732801187861)) (node (lf 8855301943827497320616) (lf 7896026213243641315372) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1761367) (lf 1080976068271964236) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 1130512371275055172) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228128799) (lf 1080990363466727526) (lf 7453250302382673575962) (lf 4228128799)) (node (lf 33539064422427) (lf 819754095341912116) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832803997) (lf 15033253984) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 675614716265152520) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3309935) (lf 8781695088973470040072) (lf 1089541)) (node (lf 3288670247) (lf 117658213859356) (lf 7305766430581369323562) (lf 3288670247)) (node (lf 1035941177349128326) (lf 7896161326730020814902) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 138000520839188) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980775231620) (lf 918828891312324652) (lf 738675003700232212) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 918826689671823400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465223) (lf 15435874362) (lf 5436465223) (lf 5436465223)) (node (lf 132506990739632) (lf 1130514568150859812) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 188437) (lf 136348770959418) (lf 7453232285785140805654) (lf 188437)) (node (lf 3557187621) (lf 11543199788) (lf 3557187621) (lf 3557187621)) (node (lf 122609976631495) (lf 8855446078252865290324) (lf 122609976631495) (lf 122609976631495)) (node (lf 137455329968348) (lf 138003205521488) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 106113677893777) (lf 6715371533333206204444) (lf 7969786161343779700768) (lf 106113677893777)) (node (lf 4094074909) (lf 8265006135112823734324) (lf 4094074909) (lf 4094074909)) (node (lf 123160269340878) (lf 9150666050922397696102) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359035) (lf 6272631650169745866760) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3187075) (lf 1071933684510261260) (lf 188423)) (node (lf 97318121824393) (lf 774711498777133096) (lf 7969849220534656024624) (lf 97318121824393)) (node (lf 5436383241) (lf 1116992771199893558) (lf 5436383241) (lf 5436383241)) (node (lf 136905372803241) (lf 1130491477466808342) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1695879) (lf 98965375107124) (lf 999887084514967572) (lf 1695879)) (node (lf 16040468655) (lf 1008898682219397160) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434573) (lf 105559827890240) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056439) (lf 1130534359494672422) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 1008922874092453972) (lf 8191210135125922136086) (lf 32437673631771)) (node (lf 105015642841239) (lf 954857686116761644) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901719) (lf 117654455795798) (lf 8120901719) (lf 8120901719)) (node (lf 3244301) (lf 6124949611188743929864) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 774704904928591900) (lf 8560036937906308562980) (lf 12013838499)) (node (lf 4362592317) (lf 9150539922645040398388) (lf 4362592317) (lf 4362592317)) (node (lf 6913040483) (lf 1130480481410842632) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 8191102041038283653128) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92368641532038) (lf 85771235573788) (lf 6051252709085342334988) (lf 92368641532038)) (node (lf 90067113590792198824411146) (lf 8486313014205142695976) (lf 8781541996272953114686) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 105560230330426) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957301805228) (lf 1130493676758532122) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 11879456909) (lf 12080734260) (lf 1044931877552914452) (lf 11879456909)) (node (lf 97318524526761) (lf 810742494819418156) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 136352327729216) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 1130512369932877872) (lf 2007253) (lf 2007253))) (node (node (lf 33537319477275) (lf 1106010) (lf 8191327228716233981974) (lf 33537319477275)) (node (lf 532535) (lf 1116987273641754668) (lf 532535) (lf 532535)) (node (lf 123159866687700) (lf 126450951569498) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293467) (lf 891787497707831304) (lf 3293467) (lf 3293467))) (node (node (lf 99517145063587) (lf 7084369465202851627036) (lf 999889283538616356) (lf 99517145063587)) (node (lf 13624713411) (lf 1080962874132430900) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1130522262853320712) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 7231979435594699227144) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 909801896888844296) (lf 1335429)) (node (lf 127005338443943) (lf 105563585773596) (lf 8191246172719034187814) (lf 127005338443943)) (node (lf 954875284410613892) (lf 8855301946572114755638) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941383) (lf 1130525561656688652) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017446539126980612) (lf 92368305684520) (lf 8560262104693537964044) (lf 81000834017446539126980612)) (node (lf 11068316686594672459788) (lf 7896071247040891846696) (lf 8560262135479863541828) (lf 11068316686594672459788)) (node (lf 112713566560397) (lf 131948912263226) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 1130512368859136032) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838659603) (lf 12214951990) (lf 5903651740395191353366) (lf 5838659603)) (node (lf 1466419) (lf 9150404810258172526636) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 8855473095452583051340) (lf 65427317907527) (lf 65427317907527)) (node (lf 1121531563521933528) (lf 1130534361507938372) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375596059) (lf 15435874315) (lf 7453367395972985421850) (lf 6375596059)) (node (lf 94905178124558541550665770) (lf 954862082686664756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034767) (lf 1080990361923141732) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457325) (lf 8781325793804024987656) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 738667307118788620) (lf 1409392645)) (node (lf 7046766631) (lf 1008892085149630492) (lf 8781505956480817807402) (lf 7046766631)) (node (lf 5436399685) (lf 116560447045686) (lf 5436399685) (lf 5436399685)) (node (lf 8121032807) (lf 134703462531092) (lf 8121032807) (lf 8121032807))) (node (node (lf 253959) (lf 94567060422700) (lf 882790193923571732) (lf 253959)) (node (lf 3288719399) (lf 954855486690852904) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 16107044922) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1130534359360454692) (lf 974931) (lf 974931))) (node (node (lf 188425) (lf 105560230330375) (lf 7231889371298733047830) (lf 188425)) (node (lf 134152566751396) (lf 864785693166534700) (lf 134152566751396) (lf 134152566751396)) (node (lf 8191327264458147414166) (lf 1080980466318475348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 1130525566756962392) (lf 3227907) (lf 3227907))) (node (node (lf 105563922071696) (lf 756690505345335324) (lf 7969849211738563002400) (lf 105563922071696)) (node (lf 35738356211743) (lf 105565196386356) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 16107044970) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 7453223270889304653832) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3416479) (lf 6493929530858903093260) (lf 1237127)) (node (lf 128104984289445) (lf 8264916056523206393896) (lf 999895880608383024) (lf 128104984289445)) (node (lf 7047159889) (lf 126456051843126) (lf 7047159889) (lf 7047159889)) (node (lf 1117024664621465768) (lf 1130500273559961622) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1140957193) (lf 954862086377865268) (lf 909817289648668692) (lf 1140957193)) (node (lf 12819226791) (lf 1035920280117870632) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 1035933474257403968) (lf 5436448785) (lf 5436448785)) (node (lf 2056419) (lf 1130511270018580522) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 1008923973604081750) (lf 882787995705966614) (lf 50031738740763)) (node (lf 135802505322647) (lf 963864884297777196) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901717) (lf 123159664394326) (lf 8120901717) (lf 8120901717)) (node (lf 3244303) (lf 7231754255613330292744) (lf 3244303) (lf 3244303))) (node (node (lf 15235080355) (lf 7084360458003596869660) (lf 7231916400593078714404) (lf 15235080355)) (node (lf 35738356162593) (lf 963869283015376948) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1130488177992351752) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 7231889363602151653384) (lf 3342667) (lf 3342667)))) (node (node (node (lf 221195) (lf 954848892238331932) (lf 7231844329804901122060) (lf 221195)) (node (lf 783720904639398026) (lf 7084369471799921393704) (lf 8560199081786545356862) (lf 783720904639398026)) (node (lf 99740291233317385788735498) (lf 954875276826345530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 1130500273828397082) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 954863185889493046) (lf 104458973855764) (lf 1204243)) (node (lf 132504104607919) (lf 7896017206044386557996) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308436063486623812) (lf 8855392030659290234956) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147479) (lf 999895882152001584) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477261) (lf 15033491552) (lf 6125039693076896153626) (lf 33537319477261)) (node (lf 532533) (lf 126455380754476) (lf 532533) (lf 532533)) (node (lf 136354476007636) (lf 131948912394330) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522845) (lf 999873890375335944) (lf 3522845) (lf 3522845))) (node (node (lf 99517145063557) (lf 819740900799725596) (lf 7453250308979743342630) (lf 99517145063557)) (node (lf 14161600707) (lf 126455917625396) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780423) (lf 76973665845260) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359067) (lf 7969849198544423469064) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 882780299124572168) (lf 286725)) (node (lf 810740302977712260) (lf 864776894657544220) (lf 8560081975002093977638) (lf 810740302977712260)) (node (lf 1613893) (lf 136351522422836) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 1130488178260787212) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1400971) (lf 85771235967004) (lf 7969732107153134878732) (lf 1400971)) (node (lf 1417261) (lf 819747497869492264) (lf 8560262132181328658494) (lf 1417261)) (node (lf 112163810721930) (lf 13690830906) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192058063) (lf 1130514567479771162) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161207443) (lf 100064618643510) (lf 972885277557686292) (lf 14161207443)) (node (lf 132504104607917) (lf 810742498040643628) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 1117004865827717196) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 1130512370872401982) (lf 16712130791) (lf 16712130791))) (node (node (lf 87971467575436) (lf 131950455947364) (lf 7453205266386399789082) (lf 87971467575436)) (node (lf 532521) (lf 131952938975276) (lf 532521) (lf 532521)) (node (lf 12765696389844703002698) (lf 1080987063388242016) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211559) (lf 6124994647185017716744) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3359083) (lf 972852292208951304) (lf 1204363)) (node (lf 8486322021408760414342) (lf 112160655638556) (lf 999890383050244134) (lf 8486322021408760414342)) (node (lf 6912794691) (lf 918834385582129206) (lf 6912794691) (lf 6912794691)) (node (lf 9076870068535266394278) (lf 137999446966292) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293049477) (lf 11274616843) (lf 855766396733407252) (lf 95118293049477)) (node (lf 97318390243469) (lf 864783494545932328) (lf 1044943972181082182) (lf 97318390243469)) (node (lf 990904631520952460) (lf 123152416636986) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192107241) (lf 1130534359092019232) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100065692762246) (lf 123151745236999) (lf 8191048005539336503318) (lf 100065692762246)) (node (lf 3959840787) (lf 94564040261676) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 131955086458956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007675) (lf 1130531063107223622) (lf 1007675) (lf 1007675))) (node (node (lf 6509830175) (lf 1117024658043895920) (lf 8191264180520473935898) (lf 6509830175)) (node (lf 4094124085) (lf 98963160514612) (lf 4094124085) (lf 4094124085)) (node (lf 12913153249393756454942) (lf 868452) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309873) (lf 7453178234893030866952) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3506547) (lf 882782497342128140) (lf 11074084997)) (node (lf 7046766629) (lf 126454307012636) (lf 909820588586516522) (lf 7046766629)) (node (lf 7047094343) (lf 1035927976699183158) (lf 7047094343) (lf 7047094343)) (node (lf 7047258153) (lf 134704670638100) (lf 7047258153) (lf 7047258153))) (node (node (lf 1187979) (lf 1116987274648551468) (lf 765699900402040852) (lf 1187979)) (node (lf 7449468971) (lf 963862685945610280) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 9150503900445091135552) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 1130512369261789222) (lf 679987) (lf 679987))) (node (node (lf 172041) (lf 112159514902604) (lf 7231916392896497319958) (lf 172041)) (node (lf 4228309031) (lf 7822338316140471222316) (lf 4228309031) (lf 4228309031)) (node (lf 1777753) (lf 126458065109076) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 1130534363252768862) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 92369446043676) (lf 891800692518862880) (lf 2617548835)) (node (lf 106115691372719) (lf 112162266251316) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401054597152) (lf 137999850315814) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211591) (lf 6272640657369000624136) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2751602697) (lf 3383707) (lf 6051225687487578062860) (lf 2751602697)) (node (lf 1044928033423917192) (lf 6715425583125804515368) (lf 7969876249829001691198) (lf 1044928033423917192)) (node (lf 12101532535097922191368) (lf 131953610063926) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 58830516477995) (lf 82471224475670) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473609) (lf 1035926879670681652) (lf 1044926379994693652) (lf 3288473609)) (node (lf 62125695672337) (lf 126455112319016) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 1035933474525855808) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 138000118448170) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 123154631229530) (lf 7969885235038023893014) (lf 85232590957989897410068490)) (node (lf 1107986125593821334) (lf 11543461932) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120967257) (lf 131955757547606) (lf 8120967257) (lf 8120967257)) (node (lf 3227927) (lf 720650709317615624) (lf 3227927) (lf 3227927))) (node (node (lf 29140078370853) (lf 8264952078723155656732) (lf 8781505953182282924068) (lf 29140078370853)) (node (lf 12953567392) (lf 1116991671688183860) (lf 12953567392) (lf 12953567392)) (node (lf 13134604255219359170628) (lf 1130500272620437512) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3178833) (lf 7231916385199915925512) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 8781532959386884407304) (lf 286739)) (node (lf 56628540153895) (lf 1008892084880883740) (lf 7969849215037097885734) (lf 56628540153895)) (node (lf 6778626117) (lf 100061598400566) (lf 6778626117) (lf 6778626117)) (node (lf 131407277777095) (lf 1130496974353940492) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 24740957921293) (lf 10470121500) (lf 7969759128750899150860) (lf 24740957921293)) (node (lf 33538124898341) (lf 864783491727310888) (lf 891820483728162884) (lf 33538124898341)) (node (lf 44535388921869) (lf 1117009263874179130) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436039342) (lf 1130531060154433562) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 3557007381) (lf 100064618692662) (lf 1044943972181000212) (lf 3557007381)) (node (lf 132503030800529) (lf 7084369473998944649260) (lf 132503030800529) (lf 132503030800529)) (node (lf 1098997070630109380) (lf 123158993305676) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781943) (lf 1130525565012131902) (lf 16577781943) (lf 16577781943))) (node (node (lf 120957017759884) (lf 1138788) (lf 7453232287984164061210) (lf 120957017759884)) (node (lf 11511308769138041061416) (lf 7896026217641687826484) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 15101305037) (lf 126458870415456) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 7231799291609604079624) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3162479) (lf 8191327221019652587528) (lf 1597587)) (node (lf 26940786663461) (lf 8855392004271011168284) (lf 7453277332776530870314) (lf 26940786663461)) (node (lf 127008023044291) (lf 8855355989767643299894) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 134701583253524) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 819749699509993516) (lf 972859988789870612) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 7822338313941447966760) (lf 999917870841004112) (lf 792728653582860428)) (node (lf 1062970472097415308) (lf 819258) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1085498367919587504) (lf 1130507971080994852) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963870385950048390) (lf 7114014727) (lf 8560009908611962896406) (lf 963870385950048390)) (node (lf 12282388643) (lf 94565114003500) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 9150548947436481200212) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056413) (lf 1130525565817438282) (lf 2056413) (lf 2056413))) (node (node (lf 6509830161) (lf 16644137080) (lf 7453232291282698944544) (lf 6509830161)) (node (lf 4362575917) (lf 7822284277342989189172) (lf 4362575917) (lf 4362575917)) (node (lf 123160269340878) (lf 1080990361923174502) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473717) (lf 7969714090555602108424) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 972854491231715340) (lf 13221798021)) (node (lf 97318121824421) (lf 136349911810076) (lf 999892582073499690) (lf 97318121824421)) (node (lf 7047012361) (lf 123157516910646) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803303) (lf 134705744510996) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433739) (lf 11543863340) (lf 909815090625380372) (lf 1433739)) (node (lf 11879702699) (lf 92366091010088) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 8486466149786613104704) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 1130522264866586662) (lf 2007267) (lf 2007267))) (node (node (lf 729121) (lf 13691347020) (lf 7453340372176197894166) (lf 729121)) (node (lf 34638307581975) (lf 8265096202707324796972) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 9150666041026793046100) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 5682227753418909384712) (lf 3383707) (lf 3383707))) (node (node (lf 6644097059) (lf 7822194192156302082076) (lf 6494001601647080685604) (lf 6644097059)) (node (lf 105565935550638) (lf 8486457135990288580660) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709958095008) (lf 138001997799494) (lf 123709958095008) (lf 123709958095008)) (node (lf 3342663) (lf 7453232278088559411208) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79174032212100) (lf 810733703893778460) (lf 7231817308207136849932) (lf 79174032212100)) (node (lf 58827831877675) (lf 810740297943646248) (lf 891817185193279550) (lf 58827831877675)) (node (lf 50032947060803) (lf 1008911876090232890) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177933) (lf 1130531059885998102) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 1116991672695062580) (lf 1044928579017981972) (lf 5436219409)) (node (lf 91882494649641645491191824) (lf 131952670539816) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430150867) (lf 1116998268758081600) (lf 14430150867) (lf 14430150867)) (node (lf 958549) (lf 1130534359763107882) (lf 958549) (lf 958549))) (node (node (lf 1286173) (lf 136348502523994) (lf 972859988790345750) (lf 1286173)) (node (lf 3691421737) (lf 9150593961442522431532) (lf 3691421737) (lf 3691421737)) (node (lf 136904298930391) (lf 15033172058) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195163) (lf 792708304429285384) (lf 3195163) (lf 3195163))) (node (node (lf 88253503491431971867082756) (lf 8855247889082935050268) (lf 8560181053094384680996) (lf 88253503491431971867082756)) (node (lf 5033730115) (lf 123157382692916) (lf 5033730115) (lf 5033730115)) (node (lf 13134604255219358924836) (lf 1103492968507588616) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3424597) (lf 8191147077034557440008) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 8191246156226359771144) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 864776896402423836) (lf 8191237165519779430438) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 12214288438) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 1130514566540247052) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217805837) (lf 819747500218302504) (lf 7453340366678639755276) (lf 42334217805837)) (node (lf 11068316686594672508964) (lf 1080956277062320168) (lf 8560199085085080240196) (lf 11068316686594672508964)) (node (lf 1495239061920104460) (lf 123151745499194) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913489) (lf 1130496975696117792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980840616371454885892) (lf 1116992772206690358) (lf 127550328799252) (lf 83418980840616371454885892)) (node (lf 8855234388183685070992) (lf 819749696892747820) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 1117004865827799116) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456473) (lf 138001863278660) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375612447) (lf 1080990363735162982) (lf 7453277323980437848090) (lf 6375612447)) (node (lf 34638576115739) (lf 9150404814656219037748) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832738461) (lf 9150666047623862812768) (lf 14832738461) (lf 14832738461)) (node (lf 3260715) (lf 7969669054559328321544) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3342703) (lf 675616911396077580) (lf 872488965)) (node (lf 26940786663433) (lf 1035913683048022044) (lf 7453340383171314171946) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 954863183272247350) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274597) (lf 138001460477972) (lf 7047274597) (lf 7047274597))) (node (node (lf 253969) (lf 954857688331354156) (lf 747682203089190932) (lf 253969)) (node (lf 1062946280693858444) (lf 918826690074476584) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 131948912394298) (lf 6376005711) (lf 6376005711)) (node (lf 974965) (lf 137999715794980) (lf 974965) (lf 974965))) (node (node (lf 5972877333) (lf 1138746) (lf 7969741119849947774998) (lf 5972877333)) (node (lf 4094074917) (lf 7822284272944942678060) (lf 4094074917) (lf 4094074917)) (node (lf 118211661586583) (lf 9150593983432754987092) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 138003608223824) (lf 3187075) (lf 3187075))) (node (node (lf 123705863938193) (lf 756690503197851676) (lf 7231979448788838760480) (lf 123705863938193)) (node (lf 4094009373) (lf 864790091213045812) (lf 4094009373) (lf 4094009373)) (node (lf 14967029966) (lf 131956831289446) (lf 14967029966) (lf 14967029966)) (node (lf 3440955) (lf 6493992579054663139336) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3219847) (lf 5682272791614206427148) (lf 319495)) (node (lf 128104984289447) (lf 7084324435803647606824) (lf 882802289357127728) (lf 128104984289447)) (node (lf 7047159877) (lf 12214632502) (lf 7047159877) (lf 7047159877)) (node (lf 136355549880550) (lf 1130493676490096662) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1695919) (lf 864790093830291508) (lf 792723697592205332) (lf 1695919)) (node (lf 11745452199) (lf 1008898682622050344) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 105560230543424) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023651) (lf 1130500274902138922) (lf 2023651) (lf 2023651))) (node (node (lf 50029859676187) (lf 1117009264881107028) (lf 8560145016600784257046) (lf 50029859676187)) (node (lf 100617327796375) (lf 8855392013067104190508) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 14362034262) (lf 6510288981) (lf 6510288981)) (node (lf 3293453) (lf 6272523563778688778248) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 8855211860285916020764) (lf 7231889378995314442276) (lf 15235063971)) (node (lf 35738356260913) (lf 116560312827956) (lf 35738356260913) (lf 35738356260913)) (node (lf 7181475939) (lf 134699301371912) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 8560036922513145774088) (lf 3490121) (lf 3490121)))) (node (node (node (lf 92368641532036) (lf 864776894657298439) (lf 6125039685380314759180) (lf 92368641532036)) (node (lf 90068884478223274941366282) (lf 8855247895680004816936) (lf 909831583702794302) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1080969471201902650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1130494776270176282) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 100059450884103) (lf 1071953475719790612) (lf 10805715081)) (node (lf 106114751783085) (lf 7084360466799689891884) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 8265096220299510841420) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 1130514568956166192) (lf 2007221) (lf 2007221))) (node (node (lf 15944730714125) (lf 1138778) (lf 8560262110191096102934) (lf 15944730714125)) (node (lf 8120705079) (lf 11543543852) (lf 8120705079) (lf 8120705079)) (node (lf 1117015867454570708) (lf 1080990361923141722) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391773) (lf 909801896485748744) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499043) (lf 7527091322972686172188) (lf 1071946878650286116) (lf 99517413499043)) (node (lf 14161584323) (lf 1116991671688265780) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1130525561388253192) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 7305766411889671651336) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 7969903241739952013320) (lf 1597573)) (node (lf 127005875314855) (lf 8265060165114212745244) (lf 909818389563260966) (lf 127005875314855)) (node (lf 112163408068740) (lf 9150449851752004452406) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726941351) (lf 1130531059214909452) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017453136398098442) (lf 1035920280117379083) (lf 693636807732150292) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 864783493472190504) (lf 8781695121958818873412) (lf 97318390292645)) (node (lf 130305886871693) (lf 136347495645242) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662138960) (lf 1130514567882424352) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3691241495) (lf 112155286781959) (lf 6051225692985136201750) (lf 3691241495)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 9150621000632472748108) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905574121688) (lf 1130514570432561222) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 4228112407) (lf 15436177510) (lf 882790194729222170) (lf 4228112407)) (node (lf 94905178124558541550665754) (lf 963869282075623476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034719) (lf 1117019159478976612) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522861) (lf 5903651732698609958920) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 747674506507747340) (lf 2483134469)) (node (lf 57727112241161) (lf 123155772080156) (lf 7453367404769078444074) (lf 57727112241161)) (node (lf 5973270597) (lf 963870381855916086) (lf 5973270597) (lf 5973270597)) (node (lf 7047274537) (lf 134703730999316) (lf 7047274537) (lf 7047274537))) (node (node (lf 385055) (lf 94567328858156) (lf 891797393312530452) (lf 385055)) (node (lf 4228259887) (lf 8855392010868080934952) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 16643981370) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 1130496976098770982) (lf 1007715) (lf 1007715))) (node (node (lf 5972877321) (lf 1116998270033264704) (lf 7305676347593705472022) (lf 5972877321)) (node (lf 16376045746) (lf 8486367059599694495788) (lf 16376045746) (lf 16376045746)) (node (lf 9076798002144061571222) (lf 1117009263874310228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3252619) (lf 1103509466550960216) (lf 3252619) (lf 3252619))) (node (node (lf 123156108116112) (lf 8264898035527627112476) (lf 8560145022098342395936) (lf 123156108116112)) (node (lf 96111964126363120197550110) (lf 7822338320538517733428) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315920) (lf 16643981418) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277119) (lf 738665111048454152) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 3441021) (lf 7231799293808627335180) (lf 1368199)) (node (lf 128104447385737) (lf 774711501595705384) (lf 8560262124484747264048) (lf 128104447385737)) (node (lf 5973352457) (lf 1080963973644107830) (lf 5973352457) (lf 5973352457)) (node (lf 136355549880488) (lf 1130507970141470742) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 2214731789) (lf 963869285364187188) (lf 90165322481684) (lf 2214731789)) (node (lf 16040452263) (lf 1080956277062664232) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 105560230625344) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 1130512369530224682) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707987) (lf 1035945568885194763) (lf 7969876227838769135638) (lf 50031738707987)) (node (lf 135801968320663) (lf 117659287601196) (lf 135801968320663) (lf 135801968320663)) (node (lf 729173) (lf 1117010363385938006) (lf 729173) (lf 729173)) (node (lf 3260687) (lf 7453115184498247565320) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 7527082315773431414812) (lf 7453277329477995986980) (lf 12013887651)) (node (lf 4362477601) (lf 8486466143189543338036) (lf 4362477601) (lf 4362477601)) (node (lf 126459072495778) (lf 1130491476527284232) (lf 126459072495778) (lf 126459072495778)) (node (lf 3375437) (lf 7305676339897124077576) (lf 3375437) (lf 3375437)))) (node (node (node (lf 352267) (lf 963856091493089308) (lf 7305631306099873546252) (lf 352267)) (node (lf 783720904639398026) (lf 7527091329569755938856) (lf 972881979022901310) (lf 783720904639398026)) (node (lf 113813212455107) (lf 112156226453562) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076833871) (lf 1130507970409906202) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1812111379) (lf 963870384875814966) (lf 1044939574134423572) (lf 1812111379)) (node (lf 106114751766697) (lf 810742496966901804) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308436063486623764) (lf 9150539935839179931724) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147447) (lf 1130525564072607792) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478020867438799962132) (lf 15033171979) (lf 6272613645666841002010) (lf 10478020867438799962132)) (node (lf 8120705077) (lf 1080958476085968940) (lf 8120705077) (lf 8120705077)) (node (lf 52232909905995) (lf 136347495776346) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277089) (lf 1044909887320129544) (lf 3277089) (lf 3277089))) (node (node (lf 99517413499013) (lf 8486322014807327686684) (lf 8560054953404329705510) (lf 99517413499013)) (node (lf 15235342531) (lf 1116991671688314932) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780391) (lf 134699569807372) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391835) (lf 8560145008904202862600) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7969876220142187741192) (lf 548869)) (node (lf 810742502000967812) (lf 918820090991296540) (lf 8781442903887011250214) (lf 810742502000967812)) (node (lf 5167947843) (lf 864791188308705334) (lf 5167947843) (lf 5167947843)) (node (lf 128108608643271) (lf 1130491476795719692) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1663115) (lf 1080949681804935196) (lf 7231871351402665394188) (lf 1663115)) (node (lf 26941055131685) (lf 8855256902879259574312) (lf 8781623061066245931070) (lf 26941055131685)) (node (lf 113263322349706) (lf 1008922871206674490) (lf 113263322349706) (lf 113263322349706)) (node (lf 131957436235982) (lf 137999044706330) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 100064887078966) (lf 1044942872669356052) (lf 12013756563)) (node (lf 132503030833297) (lf 8855247897879028072492) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237829) (lf 13690945612) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130775) (lf 1130514569895690302) (lf 16712130775) (lf 16712130775))) (node (node (lf 120957017759898) (lf 131950724382820) (lf 7453223280784909303834) (lf 120957017759898)) (node (lf 8120705065) (lf 136350985551916) (lf 8120705065) (lf 8120705065)) (node (lf 12765696389844703002650) (lf 15033204832) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227943) (lf 6272568599774962565128) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3391851) (lf 999873890375827464) (lf 1335435)) (node (lf 8486322024707362447494) (lf 954848889621086236) (lf 1044926379995037734) (lf 8486322024707362447494)) (node (lf 6912925767) (lf 918834386253217846) (lf 6912925767) (lf 6912925767)) (node (lf 8781695141208057757862) (lf 137999715434516) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112710479093893) (lf 11275427880) (lf 891795194289242132) (lf 112710479093893)) (node (lf 130304007577765) (lf 8855301938875533361192) (lf 8191327255104513048646) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 1080987063388209210) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192074417) (lf 1130494776941264932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117657878806662) (lf 123154631229498) (lf 6051252714582900473878) (lf 117657878806662)) (node (lf 12282405043) (lf 1008900880973905964) (lf 12282405043) (lf 12282405043)) (node (lf 122610110882003) (lf 136353133035596) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007677) (lf 1130534361642156102) (lf 1007677) (lf 1007677))) (node (node (lf 4362346525) (lf 1117024658312331376) (lf 8560199061995336056858) (lf 4362346525)) (node (lf 4094124077) (lf 1116991671687921716) (lf 4094124077) (lf 4094124077)) (node (lf 12913153249393488019486) (lf 1117024657037197412) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326257) (lf 6051252706886319079432) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 891789696731086860) (lf 13221568645)) (node (lf 3288670217) (lf 1116978477548781596) (lf 7969903260431649685546) (lf 3288670217)) (node (lf 5436399625) (lf 100062672404534) (lf 5436399625) (lf 5436399625)) (node (lf 8121098345) (lf 118755510910996) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 855771894291628052) (lf 1187975)) (node (lf 4228243495) (lf 9150548923247225389096) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 954868680830386240) (lf 14966972619) (lf 14966972619)) (node (lf 111830139851395718072385586) (lf 1130514568285077542) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972860937) (lf 1008918476045942860) (lf 7453277321781414592534) (lf 5972860937)) (node (lf 4228309015) (lf 8265060173910305767468) (lf 4228309015) (lf 4228309015)) (node (lf 5973401685) (lf 1080980466318524500) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 1130534363923857512) (lf 3416479) (lf 3416479))) (node (node (lf 2885984291) (lf 6641602571436743295004) (lf 909815091028377632) (lf 2885984291)) (node (lf 105565935550638) (lf 954862083089530932) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025179297) (lf 138000118751274) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227975) (lf 6494001586253917896712) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335881) (lf 100064886702087) (lf 6125012663782550487052) (lf 335881)) (node (lf 1044931881915957384) (lf 810740295796162600) (lf 8560172060188781084734) (lf 1044931881915957384)) (node (lf 12101532535098593296392) (lf 136351656640566) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 13355992209000575549514) (lf 137998776270870) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 5435957257) (lf 98965107064884) (lf 792726996127137812) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 1080956277062713384) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 8855473088855513284672) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 1130522265135022122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10470252682) (lf 9328951386) (lf 8191246163922941165590) (lf 10470252682)) (node (lf 1107989974220062870) (lf 1008900881242652716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 991321) (lf 136353804124246) (lf 991321) (lf 991321)) (node (lf 3277079) (lf 738665108095533064) (lf 3277079) (lf 3277079))) (node (node (lf 55528357437477) (lf 810733701544968220) (lf 882795692287361060) (lf 55528357437477)) (node (lf 106115624206496) (lf 12080332852) (lf 106115624206496) (lf 106115624206496)) (node (lf 13134604255219359170596) (lf 1130507969201946632) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342673) (lf 7305703361494888349704) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3473761) (lf 7453376393276635529224) (lf 548883)) (node (lf 88858040197222780681601030) (lf 85769020981276) (lf 8191210143922015158310) (lf 88858040197222780681601030)) (node (lf 5167947781) (lf 1008906378532044854) (lf 5167947781) (lf 5167947781)) (node (lf 131407277777063) (lf 1130500272888872972) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42333143965709) (lf 774711504212951080) (lf 7453277316283856453644) (lf 42333143965709)) (node (lf 24741897609229) (lf 92365017006120) (lf 7969885260326791331908) (lf 24741897609229)) (node (lf 42336231399437) (lf 14227767354) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317645164718) (lf 1130534358689366042) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5704491029) (lf 100064887128118) (lf 111056043720724) (lf 5704491029)) (node (lf 132504104607889) (lf 7527091331768779194412) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098999269653364932) (lf 1035940071327170636) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 1130531062570352702) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846491) (lf 126450951569415) (lf 8191102050933888303130) (lf 2214846491)) (node (lf 34638710399019) (lf 819754094939258932) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101304989) (lf 1080987063388291168) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 7305586267904576503816) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3244399) (lf 8560262102494514708488) (lf 1597603)) (node (lf 2751782949) (lf 9150539909450900865052) (lf 7969786166841337839658) (lf 2751782949)) (node (lf 127008023109831) (lf 9150503894947532996662) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 138000118136852) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 94567328596012) (lf 1044917583901540372) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 918826689000734760) (lf 1044953867785797712) (lf 1062946280693907620)) (node (lf 1695823) (lf 126450951569466) (lf 1695823) (lf 1695823)) (node (lf 132507124990128) (lf 1103489671851704356) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214780949) (lf 9329000506) (lf 6272631657866327261206) (lf 2214780949)) (node (lf 12282388627) (lf 1080958476085575724) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 1008922871475208276) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007277) (lf 1130531063375659082) (lf 2007277) (lf 2007277))) (node (node (lf 6510092321) (lf 6346436651858344083484) (lf 7453250305681208459296) (lf 6510092321)) (node (lf 4362575901) (lf 7896071253637961613364) (lf 4362575901) (lf 4362575901)) (node (lf 15034212566) (lf 1117019159479009382) (lf 15034212566) (lf 15034212566)) (node (lf 3522869) (lf 8191075019440519381000) (lf 3522869) (lf 3522869)))) (node (node (node (lf 882795696314450053) (lf 3473785) (lf 999876089398591500) (lf 882795696314450053)) (node (lf 92919941079177) (lf 6641602578033813061672) (lf 7231979457584931782704) (lf 92919941079177)) (node (lf 5973352517) (lf 100062672486454) (lf 5973352517) (lf 5973352517)) (node (lf 132506789404841) (lf 138004682096660) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1695883) (lf 819754097288069172) (lf 87966299193364) (lf 1695883)) (node (lf 11879702695) (lf 1080956277062582312) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 117660629778496) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 1130525563401519142) (lf 2007251) (lf 2007251))) (node (node (lf 729097) (lf 963886877818667092) (lf 855766397941694486) (lf 729097)) (node (lf 65425170161703) (lf 954857685714108460) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510288983) (lf 131955623329876) (lf 6510288983) (lf 6510288983)) (node (lf 3178765) (lf 5903588682303826657288) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 774704903854850076) (lf 7453232293481722200100) (lf 11208532131)) (node (lf 12819284142) (lf 954862084163272756) (lf 12819284142) (lf 12819284142)) (node (lf 123709823844512) (lf 138002266234954) (lf 123709823844512) (lf 123709823844512)) (node (lf 3408201) (lf 747672310303211528) (lf 3408201) (lf 3408201)))) (node (node (node (lf 756683911430455428) (lf 810733704162213916) (lf 7305604284502109274124) (lf 756683911430455428)) (node (lf 58827831894059) (lf 8264952085320225423400) (lf 8191246185913173721150) (lf 58827831894059)) (node (lf 58829979623499) (lf 105559827677242) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 1130534358420930582) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940489) (lf 1116991672963498036) (lf 909823886718533652) (lf 9731940489)) (node (lf 91882494649641645491159056) (lf 136350717116456) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295916739) (lf 12885770304) (lf 14295916739) (lf 14295916739)) (node (lf 958517) (lf 1130507971886301232) (lf 958517) (lf 958517))) (node (node (lf 18143888236565) (lf 136348770959450) (lf 999881586957221910) (lf 18143888236565)) (node (lf 450613) (lf 123156845821996) (lf 450613) (lf 450613)) (node (lf 136904298930389) (lf 131948912345178) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 855758700151996424) (lf 3244315) (lf 3244315))) (node (node (lf 88255274414891845003001860) (lf 9150395794262824747036) (lf 909817290051633188) (lf 88255274414891845003001860)) (node (lf 5033746499) (lf 1035926877187637300) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1130514566271811592) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 8560081958509419560968) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 8560181037701221892104) (lf 1138821)) (node (lf 100616656707747) (lf 864776897476165660) (lf 7453376409769309945894) (lf 100616656707747)) (node (lf 117111747289221) (lf 7527136373262611120182) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 137998105182220) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 92368305602600) (lf 8781505939988143390732) (lf 80999653353768227677749252)) (node (lf 11068316686594672508940) (lf 11274764328) (lf 972885277557784644) (lf 11068316686594672508940)) (node (lf 1495237412451287052) (lf 6711623738) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856913457) (lf 1130500274231050272) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 1116992772475125814) (lf 999917870841004052) (lf 1237015)) (node (lf 8855301943827497320592) (lf 8486322023603420708908) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470535) (lf 13691027532) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905708437736) (lf 1130522266879852612) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2080595991) (lf 1117019160485757030) (lf 7305766421785276301338) (lf 2080595991)) (node (lf 34638576050203) (lf 100067638165556) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 131956428636256) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 8191029983444245594120) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 693631310173995020) (lf 1409359877)) (node (lf 57727649128487) (lf 85769021243420) (lf 7969849217236121141290) (lf 57727649128487)) (node (lf 1035945575865442438) (lf 8855392018564662329398) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642343) (lf 134703328296980) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647185) (lf 963864887586111532) (lf 765696601867108372) (lf 647185)) (node (lf 1433647) (lf 8855355982071061905448) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 868410) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 1130525563267301412) (lf 1007735) (lf 1007735))) (node (node (lf 2214780937) (lf 105562445135936) (lf 8560036930209727168534) (lf 2214780937)) (node (lf 3557072917) (lf 864785692495446060) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 123159530176596) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 138004279394384) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454621) (lf 7084306414808068325404) (lf 7453340377673756033056) (lf 123708011454621)) (node (lf 1564735) (lf 8486367063997741006900) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 136354877866086) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 7231862342004387381256) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3375485) (lf 6051207673089068548108) (lf 581639)) (node (lf 128104447402121) (lf 7822194198753371848744) (lf 891809488611885104) (lf 128104447402121)) (node (lf 5973254153) (lf 1035927976967716918) (lf 5973254153) (lf 5973254153)) (node (lf 131957033582760) (lf 1130494776001740822) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 927837190414745734) (lf 918833289358835764) (lf 882795691481792532) (lf 927837190414745734)) (node (lf 12819226795) (lf 8855446054063609479208) (lf 12819226795) (lf 12819226795)) (node (lf 6510223437) (lf 12885639232) (lf 6510223437) (lf 6510223437)) (node (lf 2023635) (lf 855777395541000234) (lf 2023635) (lf 2023635))) (node (node (lf 50029725442067) (lf 1117009265149542484) (lf 7305793441184017317910) (lf 50029725442067)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 1008923971389489238) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 6493884492663606050824) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 6715425576528734748700) (lf 7453250307880231714852) (lf 11476983971)) (node (lf 4362592305) (lf 963869282344288308) (lf 4362592305) (lf 4362592305)) (node (lf 7181492323) (lf 137997836255240) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 8781397851398063046664) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 918820095219302428) (lf 6272613637970259607564) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 9150395800859894513704) (lf 7969903271426765963326) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 1116998268757737530) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 765696606900404250) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 100064886734902) (lf 882809985133166612) (lf 11879456905)) (node (lf 106114751783081) (lf 7527082324569524437036) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 8486457149184428113996) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 138000521101360) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 123154631262304) (lf 8781650060673777647638) (lf 33537051025421)) (node (lf 450601) (lf 8855473077860397006892) (lf 450601) (lf 450601)) (node (lf 136354006221012) (lf 1117019159478976602) (lf 136354006221012) (lf 136354006221012)) (node (lf 3440925) (lf 74772159561736) (lf 3440925) (lf 3440925))) (node (node (lf 99517413531813) (lf 7822239228152575868956) (lf 6494019617145101828134) (lf 99517413531813)) (node (lf 15235326147) (lf 12080414772) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365639) (lf 1130531058946473992) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424599) (lf 7453340364479616499720) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 8191264170624869285896) (lf 1204359)) (node (lf 127005875298467) (lf 8486421093999130017820) (lf 7969903258232626429990) (lf 127005875298467)) (node (lf 116561454579844) (lf 105565330604086) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143297191) (lf 1130534357749841932) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293082253) (lf 1035920282600914984) (lf 720658405899026452) (lf 95118293082253)) (node (lf 97318390292621) (lf 8265006128515753967656) (lf 8560199086184591867974) (lf 97318390292621)) (node (lf 121509793800333) (lf 737338) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792662138928) (lf 137999447359520) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5838921751) (lf 112159514787898) (lf 6272586621870053474326) (lf 5838921751)) (node (lf 3959857203) (lf 864785690750566444) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907479) (lf 126457528238156) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056315) (lf 138001997496390) (lf 2056315) (lf 2056315))) (node (node (lf 6375596055) (lf 131948912394247) (lf 7453376403172240179226) (lf 6375596055)) (node (lf 94905178124558541550600218) (lf 98962086772788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938767) (lf 15435874404) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 6125012661583527231496) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 765688905285664780) (lf 2483200005)) (node (lf 3288670245) (lf 10469802012) (lf 8560172049193664806954) (lf 3288670245)) (node (lf 7047012421) (lf 8486466144289054965814) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642341) (lf 138002265882644) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647199) (lf 94567060504620) (lf 909811792090447892) (lf 647199)) (node (lf 7449485359) (lf 116559507521576) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 7822338327135587500096) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 1130500274633703462) (lf 1007699) (lf 1007699))) (node (node (lf 729111) (lf 12886007872) (lf 7453250300183650320406) (lf 729111)) (node (lf 134152566751396) (lf 864785693569187884) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076770979996205891734) (lf 14227898452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 1130531064315183192) (lf 3260675) (lf 3260675))) (node (node (lf 123158188531868) (lf 756690506016423964) (lf 7453367399271520305184) (lf 123158188531868)) (node (lf 11732417495893935505438) (lf 918833286741590068) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457315872) (lf 136355548954736) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309887) (lf 7969732104954111623176) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 3473789) (lf 7453160222693544607756) (lf 1630343)) (node (lf 128104984289417) (lf 8486276985408123666472) (lf 7305793463174249873470) (lf 128104984289417)) (node (lf 7047094281) (lf 1116992771199942710) (lf 7047094281) (lf 7047094281)) (node (lf 61030076801099) (lf 1130511268676403222) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288473613) (lf 98965375369268) (lf 999889283538255892) (lf 3288473613)) (node (lf 16040583343) (lf 1116985074618499112) (lf 16040583343) (lf 16040583343)) (node (lf 7584096337) (lf 1080969471202197568) (lf 7584096337) (lf 7584096337)) (node (lf 2056371) (lf 909820591069544490) (lf 2056371) (lf 2056371))) (node (node (lf 85231410240267290920763402) (lf 1117010364392734806) (lf 8191237156723686408214) (lf 85231410240267290920763402)) (node (lf 855784546461073558) (lf 1008900880974168108) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901717) (lf 14362116182) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 630578719991365640) (lf 3293455) (lf 3293455))) (node (node (lf 15235113123) (lf 7822230220953321111580) (lf 7969786163542802956324) (lf 15235113123)) (node (lf 106115691323553) (lf 117659824472116) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139264581) (lf 1130493675550572552) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440973) (lf 7453250292487068925960) (lf 3440973) (lf 3440973)))) (node (node (node (lf 614411) (lf 85771235835932) (lf 7453205258689818394636) (lf 614411)) (node (lf 95669055742090) (lf 7896026211044618059816) (lf 1044939574134571070) (lf 95669055742090)) (node (lf 927853687049044106) (lf 1035940071326974010) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110620845065368920025317422) (lf 1130511268944838682) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812127763) (lf 100064886997046) (lf 891820483057057812) (lf 1812127763)) (node (lf 97318390276241) (lf 8264952087519248678956) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974708232082422267924) (lf 116561923440716) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798679) (lf 1130531061630828592) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478020867438799912972) (lf 15033524320) (lf 7010483408616565243930) (lf 10478020867438799912972)) (node (lf 434217) (lf 1116987273641803820) (lf 434217) (lf 434217)) (node (lf 52232909905947) (lf 868442) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178789) (lf 5682272789415183171592) (lf 3178789) (lf 3178789))) (node (node (lf 6641602578041397330052) (lf 819740901202378780) (lf 8781415882289246978086) (lf 6641602578041397330052)) (node (lf 14161633475) (lf 12080463924) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 76974068498444) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 8781505937789120135176) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286727) (lf 3375457) (lf 8191237149027105013768) (lf 286727)) (node (lf 810742502202318980) (lf 954848888547131420) (lf 7231979452087373643814) (lf 810742502202318980)) (node (lf 55531042021443) (lf 918834384642457654) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608643239) (lf 1130493675819008012) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155085) (lf 1116978478555529244) (lf 7453232280287582666764) (lf 1155085)) (node (lf 33538393350187) (lf 9150404808059149271080) (lf 8781650082664010203198) (lf 33538393350187)) (node (lf 1679437) (lf 116554944118842) (lf 1679437) (lf 1679437)) (node (lf 131957436235950) (lf 1130522264061280282) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 945853788618670227) (lf 1035927978913873974) (lf 108857020432404) (lf 945853788618670227)) (node (lf 106114751733905) (lf 9150395803058917769260) (lf 106114751733905) (lf 106114751733905)) (node (lf 9003002018649834406084) (lf 1008918473428697164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 138001460625470) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489084556) (lf 136348502524004) (lf 6272640667264605274138) (lf 990879889489084556)) (node (lf 991297) (lf 819754092120686644) (lf 991297) (lf 991297)) (node (lf 12765696388194831515674) (lf 8855473106447699329120) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260711) (lf 6493929528659879837704) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3441003) (lf 1044909887320621064) (lf 1597579)) (node (lf 8486322024707295297670) (lf 8486457122796149047324) (lf 8560262118987189125158) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 8486421108292781178934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 134701314785300) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552966797) (lf 810742499986800684) (lf 909809593067159572) (lf 112711552966797)) (node (lf 130304007577741) (lf 9150449844055423057960) (lf 8560262136579375169606) (lf 130304007577741)) (node (lf 1062970472097464460) (lf 1117015860944044090) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057856689) (lf 1130496975964553252) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870385950048390) (lf 9328951354) (lf 7010483406417541988374) (lf 963870385950048390)) (node (lf 12148170915) (lf 94564711350316) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 8265105231896812109908) (lf 119311441748119) (lf 119311441748119)) (node (lf 208915397509180) (lf 138002265931850) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 6509830173) (lf 16107266160) (lf 7231862355198526914592) (lf 6509830173)) (node (lf 4094124061) (lf 12080070708) (lf 4094124061) (lf 4094124061)) (node (lf 12913148743045081579550) (lf 16107044964) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 7010483398720960593928) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 909804095509004300) (lf 11074117765)) (node (lf 7046832169) (lf 10469851164) (lf 8560199070791429079082) (lf 7046832169)) (node (lf 7047159879) (lf 1116992771199811638) (lf 7047159879) (lf 7047159879)) (node (lf 7584161833) (lf 138003205521428) (lf 7584161833) (lf 7584161833))) (node (node (lf 1433745) (lf 11543085063) (lf 882793492458504212) (lf 1433745)) (node (lf 7449468967) (lf 117659019165736) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 116561118134336) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 91267317497894) (lf 2023669) (lf 2023669))) (node (node (lf 729109) (lf 1117004866834595916) (lf 7969786155846221561878) (lf 729109)) (node (lf 3691307031) (lf 9150503889449974857772) (lf 3691307031) (lf 3691307031)) (node (lf 5973401685) (lf 1117009263874359380) (lf 5973401685) (lf 5973401685)) (node (lf 3482023) (lf 630578715964833800) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 774704901707366428) (lf 1044923081460154400) (lf 2886000675)) (node (lf 12886466742) (lf 8265096207105371308084) (lf 12886466742) (lf 12886466742)) (node (lf 123709890961569) (lf 138000521404464) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260743) (lf 7231871349203642138632) (lf 3260743) (lf 3260743)))) (node (node (node (lf 92918464454789) (lf 9328607239) (lf 6272586616372495335436) (lf 92918464454789)) (node (lf 1044931881915941000) (lf 7084360464600666636328) (lf 8781532989073698357310) (lf 1044931881915941000)) (node (lf 12101532535098593280008) (lf 954868679756480570) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 13355992209000575549482) (lf 1130522263792844822) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 3288604689) (lf 98965375500340) (lf 909820588183601172) (lf 3288604689)) (node (lf 91882494649641645491191848) (lf 11275157544) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6107603027) (lf 126456722931776) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 1130525563669954602) (lf 991349) (lf 991349))) (node (node (lf 85772310036618) (lf 7114276871) (lf 8560181045397803286550) (lf 85772310036618)) (node (lf 9076653868811560468630) (lf 1008900881645305900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 123152013983834) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293463) (lf 747672307484491784) (lf 3293463) (lf 3293463))) (node (node (lf 55528894308389) (lf 8486313007608072929308) (lf 891802891542118436) (lf 55528894308389)) (node (lf 12953452704) (lf 1008905279289163828) (lf 12953452704) (lf 12953452704)) (node (lf 107598678058756990325784612) (lf 1130511267736879112) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375445) (lf 7453277314084833198088) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 891787498379329544) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1116978477548388380) (lf 7305793449980110340134) (lf 88859811084653856798556166)) (node (lf 6778691653) (lf 1035927976698921014) (lf 6778691653) (lf 6778691653)) (node (lf 135805324288199) (lf 1130507969470382092) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 24740957888517) (lf 810740300963545128) (lf 7969786150348663422988) (lf 24740957888517)) (node (lf 33538393350181) (lf 1008898681950650408) (lf 8560181070686570725444) (lf 33538393350181)) (node (lf 44535388872717) (lf 117653784674362) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 1130493677161185312) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5704687637) (lf 1080963975187660854) (lf 1071967769371164692) (lf 5704687637)) (node (lf 7084346957107568115856) (lf 7822239236948668891180) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1098999269854716100) (lf 112157300392012) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2039929) (lf 1130534361105285182) (lf 2039929) (lf 2039929))) (node (node (lf 2214846487) (lf 126453166194790) (lf 7010528444612839030810) (lf 2214846487)) (node (lf 34638710399003) (lf 8486322028001467220020) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832804045) (lf 1117015860944126048) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 7453160220494521352200) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 8781650052977196253192) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 116558702215196) (lf 7231979454286396899370) (lf 22542605918217)) (node (lf 963883583311200390) (lf 112162400469046) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243941) (lf 134701985955860) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046286980976582794) (lf 864785690750451719) (lf 1071939182068416532) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 8265060171711282511912) (lf 1071984262045827152) (lf 1062946280693907596)) (node (lf 5436465227) (lf 1080990361923141690) (lf 5436465227) (lf 5436465227)) (node (lf 132507124957360) (lf 1130512369127571492) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1543675913) (lf 136348502523962) (lf 6493992586751244533782) (lf 1543675913)) (node (lf 1482805) (lf 1116987273641410604) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1008922871877861460) (lf 135804250415255) (lf 135804250415255)) (node (lf 1941725) (lf 1130534361910591562) (lf 1941725) (lf 1941725))) (node (node (lf 87046201075363972919820304) (lf 6641584557038233780252) (lf 7453277327278972731424) (lf 87046201075363972919820304)) (node (lf 4094074925) (lf 864790090541957172) (lf 4094074925) (lf 4094074925)) (node (lf 15034212558) (lf 15435907174) (lf 15034212558) (lf 15034212558)) (node (lf 3277113) (lf 6125057697579801018376) (lf 3277113) (lf 3277113)))) (node (node (node (lf 73735) (lf 3506553) (lf 1044912086343385100) (lf 73735)) (node (lf 128104447402149) (lf 6715389554328785485864) (lf 7453340386469849055280) (lf 128104447402149)) (node (lf 7047094341) (lf 1080963973644058678) (lf 7047094341) (lf 7047094341)) (node (lf 136904835915945) (lf 1130488178931875862) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1433735) (lf 819754097556504628) (lf 972865486348091412) (lf 1433735)) (node (lf 12819243183) (lf 11275026472) (lf 12819243183) (lf 12819243183)) (node (lf 1071978770998051014) (lf 1008911876090445888) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007219) (lf 1130531060959739942) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 116557561413716) (lf 7969849206241004863510) (lf 1269787)) (node (lf 105015642841255) (lf 8486457131592242069548) (lf 105015642841255) (lf 105015642841255)) (node (lf 729175) (lf 136353669906516) (lf 729175) (lf 729175)) (node (lf 3195149) (lf 6051162634893771505672) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 774704904525938716) (lf 747687703466000420) (lf 11476967587)) (node (lf 1581121) (lf 8855392017465150701620) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 138003608412254) (lf 1859683) (lf 1859683)) (node (lf 3424585) (lf 7969741112153366380552) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92368171745412) (lf 819740903416971292) (lf 7453178237092054122508) (lf 92368171745412)) (node (lf 58827831861283) (lf 810740298614734888) (lf 8560181067388035842110) (lf 58827831861283)) (node (lf 58829979639883) (lf 1035933474257109050) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 1130491477735243802) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 12080701492) (lf 972874282441244692) (lf 10805715085)) (node (lf 91882494649641645356941328) (lf 6715425585324827770924) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14295916691) (lf 131954281152576) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 1130511270421233712) (lf 2040053) (lf 2040053))) (node (node (lf 18143888236557) (lf 737287) (lf 1044917583902015510) (lf 18143888236557)) (node (lf 8120623157) (lf 1080958476085919788) (lf 8120623157) (lf 8120623157)) (node (lf 1117015867454570708) (lf 819290) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277083) (lf 882780298318872584) (lf 3277083) (lf 3277083))) (node (node (lf 95119098552483) (lf 98966515908636) (lf 972867685371740196) (lf 95119098552483)) (node (lf 13356277955) (lf 98963160858676) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 137997836746760) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 8781442887394336833544) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 8781541966586139164680) (lf 1204357)) (node (lf 100617059377319) (lf 9150449837458353291292) (lf 891803991053746214) (lf 100617059377319)) (node (lf 116561924366530) (lf 864791190053584950) (lf 116561924366530) (lf 116561924366530)) (node (lf 127008828350631) (lf 1130522263121756172) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 92368037249064) (lf 909804095912099852) (lf 81000833945388945089052676)) (node (lf 11068316684945203691532) (lf 7822284270745919422504) (lf 1044942872669454404) (lf 11068316684945203691532)) (node (lf 1495239061920055308) (lf 7114276922) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856716849) (lf 1130507970812559392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691175955) (lf 12214919222) (lf 1044953867785797652) (lf 3691175955)) (node (lf 8855301943827497287824) (lf 819749697295401004) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232641470487) (lf 1035940071595622476) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905708437720) (lf 1130525565414785092) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 7453340374375221149722) (lf 4228112411)) (node (lf 32439015923739) (lf 864790088797077556) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 136354475212896) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375405) (lf 8559964864919107715080) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 720652908340871180) (lf 2483101701)) (node (lf 2751782921) (lf 10469720092) (lf 8560145027595900534826) (lf 2751782921)) (node (lf 8486466157489704943750) (lf 9150539923744552026166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161895) (lf 138001863180308) (lf 7584161895) (lf 7584161895))) (node (node (lf 253963) (lf 94564040146951) (lf 855768595756695572) (lf 253963)) (node (lf 3288719403) (lf 112161460944936) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1117024657037197370) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 1130531060825522212) (lf 974947) (lf 974947))) (node (node (lf 270359) (lf 1035933476740448320) (lf 6494019608349008805910) (lf 270359)) (node (lf 93091568025196665124454420) (lf 8265006130714777223212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 116555346903124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 138004682096720) (lf 3219847) (lf 3219847))) (node (node (lf 123708011454609) (lf 7527028272577902870556) (lf 855771895499833376) (lf 123708011454609)) (node (lf 35738356244535) (lf 8855301945472603127860) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 1117024657037197418) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211583) (lf 7305649318299359805448) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122439) (lf 3391869) (lf 6272568601973985820684) (lf 1122439)) (node (lf 97318121808009) (lf 774711500924616744) (lf 909823887121399856) (lf 97318121808009)) (node (lf 7046995977) (lf 8855473083357955145782) (lf 7046995977) (lf 7046995977)) (node (lf 136355080093864) (lf 1130496975025029142) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1187857) (lf 954862086109429812) (lf 891802890870751252) (lf 1187857)) (node (lf 16040452267) (lf 123156577386536) (lf 16040452267) (lf 16040452267)) (node (lf 7583965261) (lf 123158187999296) (lf 7583965261) (lf 7583965261)) (node (lf 2023603) (lf 1130507971483648042) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 117657073041494) (lf 7453367393773962166294) (lf 50031738724379)) (node (lf 135802505322663) (lf 116559775957036) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 9150593984532266614870) (lf 6510288981) (lf 6510288981)) (node (lf 3211535) (lf 7010393326728413020168) (lf 3211535) (lf 3211535))) (node (node (lf 12013854883) (lf 810733698726395932) (lf 7969759141945038684196) (lf 12013854883)) (node (lf 4362592289) (lf 8265105214304626065460) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 1130485978969063432) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 6494019600652427411464) (lf 3293515) (lf 3293515)))) (node (node (node (lf 106507) (lf 954848891969896476) (lf 7010483400919983849484) (lf 106507)) (node (lf 90068884532267569981440010) (lf 98967321215016) (lf 8191264200311683235902) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 12885426234) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 1130496975293464602) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879587985) (lf 918834388870463542) (lf 909831583300042772) (lf 11879587985)) (node (lf 132503030849705) (lf 7822230229749414133804) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 954875278302806092) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 1130522265537675312) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 15033171975) (lf 6051252716781923729434) (lf 18143888187405)) (node (lf 991287) (lf 9150620983040286703660) (lf 991287) (lf 991287)) (node (lf 136354476007638) (lf 15435874394) (lf 136354476007638) (lf 136354476007638)) (node (lf 3490077) (lf 972852292208459784) (lf 3490077) (lf 3490077))) (node (node (lf 95119098552453) (lf 7896026204447548293148) (lf 7305676356389798494246) (lf 95119098552453)) (node (lf 13624729795) (lf 9150620987438333214772) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 1130534357481406472) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490135) (lf 855758701360300040) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 8560199052099731406856) (lf 1335431)) (node (lf 6715398561535624495238) (lf 918820093004709916) (lf 8560199068592405823526) (lf 6715398561535624495238)) (node (lf 116561924366468) (lf 7822338321638029361206) (lf 116561924366468) (lf 116561924366468)) (node (lf 135805189808295) (lf 137998775795732) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479126669) (lf 1116985075625295912) (lf 738672804676943892) (lf 112710479126669)) (node (lf 95119232770189) (lf 864783494143279144) (lf 8781560015069509140550) (lf 95119232770189)) (node (lf 130305886822541) (lf 123152013983802) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792661942320) (lf 1130525562998865952) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517546408279781031942) (lf 6040272903) (lf 7231817313704694988822) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 918828887084318764) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 13691076684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007723) (lf 1130522267014070342) (lf 1007723) (lf 1007723))) (node (node (lf 6375858207) (lf 136348770959466) (lf 909811792493494298) (lf 6375858207)) (node (lf 94905178115550791936065562) (lf 1008905279020417076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909938719) (lf 131948912394340) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211569) (lf 6493947543058389352456) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 792710503452540940) (lf 4630683653)) (node (lf 57727649128485) (lf 1035913683316555804) (lf 7453376411968333201450) (lf 57727649128485)) (node (lf 4765294601) (lf 8855401025763917086774) (lf 4765294601) (lf 4765294601)) (node (lf 7584161893) (lf 16442327060) (lf 7584161893) (lf 7584161893))) (node (node (lf 647215) (lf 1035922481624170540) (lf 738678302235164692) (lf 647215)) (node (lf 3154468903) (lf 963862685274521640) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 8265060184905422045248) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 1130507971215212582) (lf 811091) (lf 811091))) (node (node (lf 2214764553) (lf 12886040640) (lf 7969759134248457289750) (lf 2214764553)) (node (lf 16376045732) (lf 8855301941074556616748) (lf 16376045732) (lf 16376045732)) (node (lf 9076798002144061472918) (lf 1035944469642133588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 1130534362850115672) (lf 3293443) (lf 3293443))) (node (node (lf 123158188531856) (lf 8855193845887406506012) (lf 882793493264105504) (lf 123158188531856)) (node (lf 11732417495893667069982) (lf 8486421107193269551156) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457250336) (lf 137998776573974) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 8191093033839028895752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3506557) (lf 675616915288408076) (lf 1122313)) (node (lf 792726454291169416) (lf 774711501998358568) (lf 7453367415764194721854) (lf 792726454291169416)) (node (lf 7047159817) (lf 12214681654) (lf 7047159817) (lf 7047159817)) (node (lf 61030076801067) (lf 1130512368188047382) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5435957261) (lf 98965107015732) (lf 909818389160312852) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 11275108392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223377) (lf 1116998268758032448) (lf 6510223377) (lf 6510223377)) (node (lf 1859795) (lf 909820591472197674) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 14362402902) (lf 8560172038198548529174) (lf 85232590831888008332066826)) (node (lf 1107989974220161190) (lf 94565114265644) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 126458199326806) (lf 8120967257) (lf 8120967257)) (node (lf 3326223) (lf 675614712372822024) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 7896017197248293535772) (lf 8191147092427720228900) (lf 8338730055520019054755)) (node (lf 106115624206496) (lf 98962758123572) (lf 106115624206496) (lf 106115624206496)) (node (lf 55531981545509) (lf 1130494775062216712) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457357) (lf 765686708812726280) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155211) (lf 1008892087766876188) (lf 7231862344203410636812) (lf 1155211)) (node (lf 94569476931722) (lf 819747497198403624) (lf 1071961172301447230) (lf 94569476931722)) (node (lf 927853687049044106) (lf 1080976068271767610) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503521126143398363182) (lf 1130512368456482842) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 909834881834975252) (lf 10403111059)) (node (lf 132503030833321) (lf 810742497637990444) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308434414017740820) (lf 963882476483821644) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 1130534360165761072) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 126452897726564) (lf 7231844337501482516506) (lf 88521223397517)) (node (lf 8120606761) (lf 11543593004) (lf 8120606761) (lf 8120606761)) (node (lf 52232909840411) (lf 16107044954) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 5903633718300100444168) (lf 3227941) (lf 3227941))) (node (node (lf 810742502202319010) (lf 9150404801462079504412) (lf 7453277330577507614758) (lf 810742502202319010)) (node (lf 15235375299) (lf 9150666023434607001652) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 137998104690700) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473755) (lf 7305793433487435923464) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p38876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9a05bc0b91dd602dc4418b591dfe0a2470e80ef01723bac4418b591dfe02dc1448e1d050a3ae445b8e4d008e050c0358df6a6774c1424c8f251e3210e479b52e981821dac5b9c8530ead2d6616783dd0791220e75181411c990cf619e875c90e31cac03f8081030e220c135887095e3010403648b98102059245bc6dd0da2016402d836326b502de45c80b70452231c0ff8eb9045a08f47688eff116e0f741e68ea306aa04dc73648c78dba1b2419d48b9879222de05b82d9059e3b441188efe816f02dc05c8eeb00f61b4436488c7116e2d7c591826f04da2dcc1e383c9166a0d0406380d305b20b3c7688eff041a1e1439d875907b63a8c45c8b59037e0e1c99d8b60917322e445b85110b663d0c9af8af101812dce1e780b91dd6231c5918b5f04da22dc05b807b16e523269748ea2918f02dc05c8eeb00f6231c5988b7f04da23241e78b7396e60b3c9b848c98da21b241e48b41018e034c1678eff26da0f6c75188c916b606fc1c3933b1709232646593691d1a232428885b31e8615fc7978485005604929b6c3c905b24cf41e352d390c621025b9c0b91dd62cc45bf826d04de232c46388c914c202dc5b9807b26e60c1c1ee8ea3079a03541a084ad25a63b4410687850e761d649b652d38d92086c1298b791e8a18c4969537581ce4d9a9b9c3cf01723bac5988b7f04da231c03d80b726e33bfc9b1d3631e6d02e604180b8a6db0304974c0e91e6d2bc606e80e31c3a37dc446c04100d5209604292e8867b0834103c7410f11054642c882482671e2406087410eb902e616a827c816f02e405d936f1d4602dc74681951cda081c0999371079a0f243ce834106aa0f743998ed11dfe1e04106936d02a20704775888d2615081e05b8e8d16e608a436e86c9067a0cec0ffc1ff0032081a19ec6dd0d923ae419e81e715f6056457840b7a6de3a8c05b80b3010205940b4816b02fe005c07f8e4d1c3a39b401c80950e9e1cdc3cf9371045204bc9a98df6a6e34dbc75180bb016604cc1e483cf07ba0b9477f536f831a063c7468e6d26d702049b44151845204cc1e483cf079a0d0405d80b701660b8417283e70f3a1e7c39987370f021d3c0a880cd04fa4dac7758f43098a3cdc797936d1da20d5473681951d1a05940bf8e4d1c3a122c01c8098a6db02ec05c8717838e08320a8c1511d1a06540cc8e6d1e8616cc29585351e6e3cfc2208f2482a302049b6936b0b5e3d0a099c0bb017202dc05980cb01a60b6416782d526d63b4477f8eeb1e86071c2d985af02a20f1c1a0820d0f021e0c39987370f3a1e3c17282710e2e3a340b480ff1cda39340c78ea30266171479f47178da21b240ca81591cda14ac38b838716c1054605d80b701660f3c9b682e51d1a1e740c687331d461e340da827102b205444e6536d82ca05a40da80ff1d46063c736536b833a06647368e8d26d303fc0b4536785ca4d96060879d10a21d529b1c0eb05ca1e743998755018212bc258935ca6c305b4726535f897a12e49aecf25260a3cba9adc0cf07994d6606383cca6af016c16c9355839a087a9a9c05700dd20ee02d82d9039a08823a3c74710754d4606380f5269f0f9c1e4534d808a01b29a5c6d90da2086c311534981da01b29a3c0f300d14d160408168a6871b6c36884310866132429d534187de1cac218933f8992172299ec6dd0da20d8a99dc56b0e2d4ce616e83c8a66f1ca499ac3090d614cce37885690e2d07660eb81d90dc9027e2c9809e8e931d2442753318de21cc2997c6f70c721c42996c15702f54cae38886e70e8a211a42bc6f310ad1d2e3a5932990aa1c9a98fd3230b75147e37e84250a3d215e192833a8b7f1c9c2df931f10ad4c9e383931ca64b16f4991c8090e8b1d1442b8726a6431bbc27585690a114c7e42c8808a63b1bbc38b47758eea1fae42587eaa6371bbc32587030e291fe643187f8a63303dc1875317836a17323f8c7e710c61fc23d4c84b0f514c5618682f901a94c4e014802b0bb5027e0d8809f030d1486380854d023a148213dc2d304f54c46424884b10154c3e375854509ca13e2986c083039e4c2e16a827a8a6314d42988106a613015c12d806ea60f162c0dd447d87ee11f2982c08509860fdc24253038de60ce297fd2ff26034c04317863d1a354c0669086311a314bfe6898d110c6a343297ed2fd2046110c80852fda5e6409c223900ea5f70ba497cc78125ef21443ce52f5819206ea979c45908824052978c0f300d51f1e3e3882f0ec9183e21886058c0a183c37252ef819a034401752ed8dd217ac0e9c727102e212c42d41d183a2074c37252eb80ba130c21752e9898a1212973c0f303714b9626680d4a5c7162c25352e18e061c6296fc4af09c14b7607981baa5b703cc96cc05700d54b5e2c584aaa5ab19bc398471b8dde1c6a969c6d10e2a2e12968c65b0caa1c0c38b52cf80ae03d412b806ca59b015c12d806c8a7f0b44346447d810a130c23e45398a7e1b5429c52cb9bda15fc6f952c98b261cc2963c72108da160c39387f9258b218c42a52c385ae09f2960c847102b216440a46cd8db61b3495fc66f257b162c39852bb8e4211b42c352b989da13bc01752878e460c7c1db83a1073149b6943926d0bfa483295bc1d505a6089a95ac7210b2e13a42c152b38a92135495847118dce1c42684c4d709ba3422958c42508c1) (ReplayFast.packedGroup 6 0x32ba9b4c6dd0da20d8c1f383c6a6b70fb428d84268f4711d403f80691d7a02dc9e793d11da64f4c06780d30f464d6c9e547a3838e4cf4163805304524dac73c87a3041e17b42fe8ef1260a4ee477980c10cc21d5c39b87d5273e3bec2bf847907d210c23d1d36b1cf24cf416380530f0a1cec3ac80c126d2066474a8efb0f463bd29e9c0691d7a02dc23a93d11da6071c03f93cf267a0b1c02982290dba1b6436883cd068222dc9be8363041a03549b587851cf21cec3ac80c103323bec26484c50c563bc477985fd0cc232b40ac8d70a7a301fc16a827d053e0a0400c801f26fa01ac12f53cf80f201ec73c8ed3268a0b549e6c02905014f2e72c933d058e014c11480c10eb21cec3c2834700a6083438b81c11da64e4616a8280a6b701fc9b493a9105705fc74a4475816e4cf40348ebd058e014c11493791c1a02e403b8ed310560f1c9c8935b01820f3406580d326d23a5423a8e592752067445c8efb279306d42d74475838e0b1c029936b277239e477881990bfa3bec10784751de94da60c6818f1cf24da472c53b9a6d639e40cc8efb273f14d42d9535ba6b6071c03b82c700a608a43ab87590e6e1cec3c787850e2e083c2f885fd1dfa3bc49828ef30cc209cc1468ea904b6378c1a38e59029a04a42968ef6a723383406f8ef4a69f0114035482b80d202dc4158ef4a67b12ec25f8b839de64c14778482b9d7a4de405c8ed3038e0b1c1148053068208343c2873b0eb2383403b80df096a030499e936b1cf206640c68efb1d2a11d603b84b50f061cdc3ea87a3098a13247798ef10cc2122c1f684748f4716bc2d985c50a6a3bdc2208ef080d302dc16c882b26f201a49cf87a307920f341aa93a5079e0b0c03d93b905121ca43568b830d2e1a547328f35032a093c12a8e851d6622e40b593908f4702dc9cf8069045220ac9bc80b905b2016c9a783c9079a0f3c1aa93a5279238043d182851c0e093409c8dd08f47380402882c300f61e8a9e4c3cf0512001c25684b50982232c06a81b70b5e3cca9a7c2d9269d001e03d828901ba001a9e3d3051e414e7e415937901720b649cf406990564de405c82d900d24e7e1e68355273d4f0607c80fd268a39da034c2d900d24d3a9dece7f260a3a0a034d3c1016e20ac9bc82d907920f341aa806927734ee4700539581e64e523d1c7a31c294eee02192cc8f4703ac25a87a285d70bac06053b9826237fa034c28900d22984572c05b15ca08f40798e53272b010c036406985120f3c161807b00b601449ca819514c2091411e806901e64e6e9dd84b51bdd01a614483cf00f64e6c06a8015010a230433080691bd94e6e0ca8131277a01a40218e24a72b016c9ca8a61048a4e6c6ec8e7101e6010c9dc5395879e1b7436493451172005c014816b03620cec03481fd272a4e4606e803b27224f1604a82e50e9e4f0e429879ea7830b641e6835527494efe07383db26cd4ece1ed8e9ea75f016c03653a18ec64e76422875890570b649be939d008e01fc9b7805b016e0f241e680d5079e0f9c1aa817f27420a0c9d6882b04524ebc9df93b31cb14efe114805b00da2b9412293bd80a212b49ddc2bd275637bc3d1c0c10d2e0bae3ae82eb0e831d043d153b9845239e4122806d1bb14ebe11493a900da2b940ca82451bb12b961228dd6905712b439493af016602ec9d393a905ca1e74399882b276e132426286ad15ca06547328e610d2e198465981591af12b967428e831cfe1a5c3308ae50cfa093c2f78e8aa76f4ed4744819d1c9d4ed60ca81991cd14ebe9d78e59276a09349d853b580b64ece03693b18272378a9d7d3ad095a001c9d7824d27554ebe02d806d2755001e15e82e526ce1e74003805100aa1ccc72b8e5f0f1a4c1413986611cc14eb603c807b1ced4eae07580e31bdd4e860e680470dba1b2419d8204a73b0b6403f936f00b602dc39486dd0d920ab41e483cd079e0d5419c937d07ce03540bf939327424e7458483351c62387c71082bd032a01e4256805126ce03ac0988e40a75339e40ca8e58a74f39dc0ca8e56a7434e949d0939ca74b39649d1c1311c614e86142939fa70e395a9cece53272b04c47125393a72a01049c9539b847a39e29ccc51b023d4e5e417876ea72b08a416c805b26fa01a49c9d3911d5209146ee5391847a09046f15387826238b29bec0ef269d220e1358a94816f1ca405b937d00fe4e1c9b682d911060ab49b7c1d505014db69c38eb91da208b49c38eb91da2070c02980b705061ca49b680b301764dbc7518b591dfe0ab416a83cd07924e361a083cf27054db69c38eb91da2070c029937d00fe4db405b938d1dfe0b3c14e8eeb00f60afc9c883cd068208343c28845116e1d6406a84ad01814e469c68eff16b223229c7c2fb00d94e369c38eb91da2070c9be807f016e0a0c39482e1055a0b541408029268a3a3403c938d271603ac79b538d85aa4df403f8281003e4db425680d4a7170ae402980c126ce1d641e7873b078e1e141a0820ca7131c5c1e78341078d05fe0bf88b8a70f4e1c6fb81431c994e1e9be804700ae4db4035538587b60b929c1c2e525f208329c0c8510f014dfe02b8068a6fb02dc9bc888396b2220a9bdc8530ed54de63949377855e0acc04182d526e14db605b87290186031c1e4830126da0abc9b9c2b326e3073c140536d816e031c1e4830101de)) (q (ReplayFast.packedGroup 6 0x57a446c69728211cee03482e3131a0b5436886dd06c64ffc02980b7097601f423a82bd04520d1c09c9409111a378438b87850e761d649d580c0911b263416a86d10dba0d8c1e383cf26b222dc25d82290e52096c156888d270e19840038b1728370a1470354098e521b6436886ab0c46317c3308ee90d2a17c462b53ff816e0b8c23a80690e521b7436c86d10d9239549628ebb0cc20d8c9f181391bbe096c35586231d9e1c5434a8dab1b6e18c46cf53c9832a06747398ecd279222e29f1cebb0e521b7436482ad1d4a0ce41428b0306da2c5a962c2d5131b1b74368836307990b8e03493e305c517d676285fd1e350b8e171936b016e11d415e822900d21ca49d693ff0bea4b144c68ec5260a4f7476184bf2842502433a86ad2835508e429874ea83735fc65c826b02b24d969b282e8a81301a423a9421016e4c1476185ef1d9e506ca04542181d63b22a04c0b700d24c1476184bf27ba11d415e82290e525084174879d0e6650243568d78a8434c1476182851d4a096ca0fcddf283b1114764541b8d2e3b22a09c28916fd263605b806926d60b8c2fa92c527fe4eb423a82290be2504c982898d1e5a0a14758825b282f37b40a18e3ca82702dc2fe81c700a611d415e82292826505c139878d0f1e1ccc39b879d0f061c5c1a083c7079e0b9ca0cc6971e39505e05b85fd0cf619d423a82290e521ab478e8d7f197203ac0ac938aa82702dc2fe85f11e4611d415e82290e520a14757825b0d5a3c749d584b50d2e50441358cb8a823071c0298d79196650440ac873301821e743ac82ed0e760f3c3c283c7280f0d0438b52c59ce63a0c2fe93051cfd17d69ff936b08ea02dc39486610bea17e43568db88bf31a5c74245f5816e4ffc1718069258a1984a038ecd195e3b0c2fc85f51b8619846be858128260e4465a5415a7a24b72a04c7550f1a09cc13a81c502b23a94060825b01c6377a962c0b727fe198417184750bf617dc2fe940928160a1c6be8581258a504e38e8841072e32d2962cdcb195e373a420c6c50e4e4b1442054118eaa1e34060815904ed503e78e8caf1e6550367088caf1c31502e2f885f70bf61984394871d16fe35f465a82ad03ea16041cb81e117fa368c37685e525a71b149698812a81302dc9ff8661280f15fc6be540583a6179242dc85b0e4d4ffe9b593ad05c602dc23a82bd045201a475d8e7700a617f476d9305195e50147708ee7097606642bf80c10eaa1d5c3ac87330e6e1cec3ce87d50f0a4ffc1068341078e0f3c17686751af94ffe2fe8edb260a3b8425d8729001e11e433a86ad1afd2de602380a885c74dac05b8475057a08a40348b79260a32bc17193e31d763b9c73b8ee1098201f4a028053195e3b9c0cc93ff01824d9c3ac83cf0e760f1c3c283410421501602c80d701c603746f09403911a382a9ffccaf1dce15fc0cc807d00a64dac14193ff0182035c07180dd1bc2382ca00d3d127d54ffe141807d00a61d5c3ac87370e761dac3ea87850422083c1a0800b001e4d641e6815f08e6032c0b58487012602bc70553e381060b5413e93e326f24ff602c896780824fb2171cb79195e4dac05b8475057a08a403482e3131a19849fd8e7312ce3b329fdc07b00a6071c3d182730f062d7e429878e92cf02dc034822908ea2de4171898d0cc212ec134807b057a1ca436c86d1033215fc4b38d7116be188c32782ad03ea35ec12d8be127560dec9b3498d80f632bc982936b00b23a0c7628f2b0332071c260938b01ae1a0607180dd1bda223470942e380f632bc982936b057a08a44c6869705c61a047418ec51e56066402987a3098204ca9ced39d0f091a063308f330d02014c9fe89668d0308a425d86610d021cec3c287a31d9120b60da83e68d0320b4340498d995e4dac15e822927f612ec330867d105a1cec3c2898d1d9a267602987a2931b08a4394899d0d5619344c693ff1ae126764ce8d7927ff1e8c9fec57f1ce54fee03d8caf260a4dac15e8e831d8a3cac02987a3098206643c2873b0eb203040758f26995f13249cf4b7980d21b64368862b195e2de49efccb104d636ba5bcccaf00d24f7436886d90c564dac05b8475057a08a43948b791ce61e8c3c087330f3a1ab474280eb0d2e4f7a5bcc729195e09a45bc82ad00f601a436886d90c5602dc23a82290d5a36cc34b869519623b2478e8f35038e12fc12d93ab271605646bb53f99d8a37b43d180e325f52de603486d10db218ac5bc53f7897e3c729fac18d02de030404b93f38eaa21443a64caf995e01a49f193f19bc23b6c9f7c4451dc54f8e04182d504fa4f8c9bc4caf80b232bc04182d504fa0a049bc801927db03b403553eb80fe010405453d180b24d3e0358d738e5601040c44caf816e3b6c25f936b275a01a49ee86d10db218ac02c8475057a08a439486ad1dc603ac34b8d73195e4f4421c80c7269e3b629f4c4bb097e3c6a3a1c0c10e861d7a9f3c73b27cb1d6406053e380fe0b5413e829f04bd4f8642287c4a7a34dac1e483cd079e0d04176879d0e661d543c080c104224f429efcdab195e09ac17453dd80a6015476153d182b239ca9d8c1c105011e8e0e3820e88eb11d43d180d72762016444693d0a7b701049e953d99de24f5e2fe93d587da109a9e9c05900d54f466f193cf81ca3bd29d8ce59276211d43d180d72797015c44653b984d6) (q (ReplayFast.packedGroup 6 0xd8c19d83c9043650e4003943b1da61a1c1469337049e3aa2a1cc08102ca0a0c05c943f074a1cac5ac818b010e2ff46d181e905312156a2587b110c621541d28dc128715136a268e7b26d6396c0988e32a8b73c1425d8f0ea8af0204a2b4bfb8e2a2feaa2cd4410799515e13f8029268951560e0827ea8975134a25545186762e42a26d44d28aa5142675c63119d5514662f9451076a1b74368835f049639e41f083d519d95156a2683b719da51441da83e10496514e1a18e72a8a31b74738930317fa07a46d1544d876a1b74a2683b719da5144981836d17f9514636486dd0da20f8412c87151b760ceca27c38117f951369b583b50dba1b441b08c5ea8970e9436486dd0e3a0e6c18e833b17f951261428e70a88f010407692d8a88b04bc7195443829239baa20c2dd059e001aa1dd43b1c1950fe9b586dd0da20b8400382dd079a0f241b1821b07ce1a1c0bf9337049e1ccaa1ec135025e388c0bf8dfea87705fc1f3474b8e961ec2a1cc71d0e4d0bae05a82eb14c14d4673b86611d050bae17082eb00d202d445b8231047a09147528ddf008601b4572c0f326a10bae05a82eb15ca08c411e82451d4a377c9ccc04326a54e4e9658dd896b708c47664ae5816a2982175c2dd07920f3405a88b701720d545ad86870d1e088434884ad099a00a40e69345275a4edc53083cd06aa0b841e483e7079e2b949c98051047a3a9c7038eb3056e037c1754b5b85c20f9c36886db0c3a1834a1b854114c22b949cc8b5b0a36091c79154378e521334358868aa86703f41715399848e3d0205ac2e1000e0b741e680b905de0b8400382dd116e1b74368834106c60f241e783e7016a132c347860b04ca098407987d7808601aa05ad36b275a4f0411493dd2732035c05a80dd01d63b8ca0f80cd098e13349d58ec91c2a3a147998f271e3a1c5c02080ad07da15fc3c48487100a1f5c239541f8db21b44347868b0c9a189a9e0c2b705723aea9ccd3dd26d64eb411486d90da20b943d088450efe1e149e093f10e2e39cc9cc862701e608a412d8ea5038a01ac0188e29066a07aa9ccc68f285a13349cc53f1a7ba08a475d8edb042208342f981c31dd2096c75353c184520b943d088450f0a4f749e0871727e14f06a0f8ec2a73306647665339899a16ba177c2e1000e0b741149339079e0f341a0821b06aa1a1c3478691266e132c266824f04aa4eaca1982ef0f42211439c876327320adca1b539980a23b9c76d93c1033a4e62a1bc05105ba1a3c26684cb098e01eca1693b7033a4d147908df31d6a3cac07c81c5006e50d61f68010a867399472f84451bad50c607693eaa85f50bca188dff02da380aa18c17702de3882a17ce231cde05cc7024e259c4a04b4729542d8d0e1a3c34884ad05d550ae16e82b900a6071c9c584ad0d1e1a2c2f6869125f61e8aa14ce9b031e3982735ce6b1c9e063472854279d2606340c78e7726d6395aa12c0c116e61e3aa0dc8510f191cce399941b1c154c260219308a84304d472f54139dc24c1476d4883838e4e2c4418ae6a823020c16a827d05020a0c0e0938aa7bf071c2fe8212a793014c38b82110bfa3b6a9d0c0c126d34e7438b4e5d908a1e1239dc22b04663772399c29105123a9a340c4bb097e11d676293051d850b8e02880c12742047a003c069016e08a423a82e3000e1a0476293051d8612fc72a805128420af436e86d106c64da41e3898d079e034c16a93c91d7601ec06087551d921ccc34b879d05d91a0639d82e3016e11d403486dd0db21b4445b8363078e4d644c680cb01a60b543409305090a18ac00d83f127be397c72e843f00d6375aa05c0eb01814f7e1e78229068e4f7c09c806b1bc14f7e02982bd0e2e1e04399879d281603aca0485fd18b11a0603482e30da21b741b183c7079e4d6445b80530e76001c05b8475057a08a473093df068e071c10687810e661e74340940b857a0b941358c12a7c7218c3d852c58be217f4791473b85c601a439d93e3258a395a9f1c73b000e0b8c03480b70db21b449ef93050c564f8c9628ebaa7c74c1436e86d106c60f3416a940b1db54f7e9628ee08e77001c171873b1cc204c471e473b80d20b8c36886dd06c609a400380b708ea1b64982862b0e764f7c72a93e304b604e46ef53df8da21b64982862b27bd502e2fe93ff868e31529efc2bd04524ffc72f85fd27be4fea9ffc6d10dba0d8c1a38c5e8e771b4436e83630e521aac62f93ff068e1ceaa04d3051e394ffe7628ecf260a1a5476185ef1b554e2607380e31bb51cde0e3805304e61e343c787330e6e1e743c1938905c94e9e0e1820e9cd7063c0ca8e6e97c31e3c446d3c305d11cee39486d90da21aac3118e6b0d2a17c46d54007a7fe02dc25d82e308ea08a403486dd0da20d8c9b483c726b226341e780cb01a60b5439d8e570cc222340038e0102fe393c9d38283050a394c02380a9036a16bc734857f17c231129d3c661057a08a4a0593fa97c31b74364833b06da2f82446c0b705c601a49b4898d05aa1cec72b866108ea22340bf937928263802446c0b3016e0b8c034898d05aa1cec72b866127fe12ec03e8475057a08a43948e4f0d5a2234732473b80d20b8c9b4898d05aa034c36886dd06c60f1c9ff8475016e1ca439d8195033a0d1ca0493a70cc21ab4742869718b5502645c81b50b5e04c4724538782d6) (ReplayFast.packedGroup 6 0x53b6a308edb291653b2a78d4f105820b0c781948b1e1d53c6a308ed71db6522ca4454ef908a1ce2a76d41309763baaa72d48929c95086a108e98a9d7522c79084b31e3953a67818f0b260a15fc78254e7a82615fc77354e59dae0b0c78754bfa97e3a4aa71c43f07e23c02a70c51b1aa5531e0a494c6a9bf094c35454dd9d2605b471654dba8c24fbaa6cc5b91951535e112830f06820f3c1dd54d5887e3c62a69c6db0b2a1b442108541193a32442bf851b1cc153463a794cfa6a23a32a66c66108f1532e2bf8a36a9130b04a4454c9887e3b62a63c1391ca153163308cb48a3b0b041ca800d001e058c23882768a2f03f42bf865d02c6169c1c9851d0a2e2102a61d3051e55530628d82e2a97f04d472b53e9a7d23c9425b8f2ea97b1d5406054bb87b20e5458e54b9a91a0aec76b54b781824d943aa88510f3a521c76b82851d5552d69d68e77038e04ca9dec4b9097a4ef2a59cefd0c163bc2a58c16f0b7226eaa57d4af058e0b2475f54af9da20b1478753c7a78e3caa78bc4851e420fc421f8f16a95b0f6466a4519887e39f228ac5190a2a2102a55ced9087e504aa54c4451e05529e1a68349108152963308c96826704cc10754a38cc235f2a50c237041d527e25780c0a90312ec25f9480a937526c108549d8cc23b5aa4dd2f905d94c4604a93110f1152660e38395050609c2a4bcc49292b0edc64e5493872a0eeaa48c5ed0d1d523e775829b1d71523616082b71dd9522e30e868ea9130b24775548787b20bb2a42c3451e094d7e260935ea9074e741084ea19d421a9475154819d364c1474c547f905e1eeaa3ece9305363a3aa3dc283061d51e625c80c0a8ef3bb41a58e58a8eb0b3c1e6547397f631c25b9c01101822dcc39a54718d4a1a1a9b8cea91da6020c9b8546ba8d63a3214dc1cf053551be296862aa8db01642958124a8d70e547755469832e01e4a34429d80fe0a7413e5469877605743de88050ee1519e9f980c0a8cb1d5c06054639da60e5477654618106355214dc083053609fa42ac6d90da22152a2fc39504e1161627485970b09517602d8c5aa8b30b3c1e4545180f609c2671cce30181513634187290d510596040872b059a0c3c078818b02c9512e0a2813b1c3d50f639482b3056250ee1658280a87320bc3c94e2181020594395818b010e4daca1e8e1f027e3942472c8e51c414ec65ac9442a74b1b74368835e8e9f01943a7536f84e602549aac795262320143a952f780fe03c41518b789b732d6473c47438e861f926d7c0570e5606246b993489aab07541698280979b28a45e6810d13d128a6085810f14512396463874f06fa1d3c11488e5028605046ec8e6f01e601c239fc8050e7d33b6166821e99d7005c020818b02cd338e417875a8e931d243f74c5b859a4d52581d3110b79212642486c90dba51441be874e83fb2d6436486dd268a05fc19d8029002e4de40fe488d8c220892424c3750e9d1fee42c87fa8fd3212c42447b18eba03023cbce7b26d6396a3c6cb5926f11d3e05a8ae6842f21643f440b58f2e2e4405a821726d61e3472d874f1d2e063c0288eed0f621cac0b48165005200ac0c58b031dae223462d8f0f19c612b425d84851e09338e15b807b277d316e74b8e5b0e561b4436d88c1099a132c7838f0b0b963c0c2a085b90a363552460c7290d161a3c32686b0911b3bb476b82b700f6039c3d880d3090a3c1446082db1d7e4fec0e385ed04e61a143c78691111923067768ed7056e01ec4608f0e96074dac72d818f00a2515c14080a701a60ad416b84811e1e3c1403e88c189764efa3a7c7b10f1a23049b58eed02d205940bf802902d6383c719807701ba00e404a874f10a61e7c5818281056a0b5c1748f0f162f1a5c7834b038d921b743688729055e2cf41b0833b162e0da458148c19dda0f3c1f2816902ca05fc014816b1c1e38cc03b80dd007202543a788530f3e0b9415a82b705023b5a3c6d36b11821e3436e86d106c1230636e86d106c22fea10bc0b51cf6085c4608bfb879e2fec65a48c1816a39ec10b8b910f1b0f8446047378f1a4bdc17242178e6e02d436e86d1042e0d7a626c69719651cde05a8b910f2e313439b8e72989b1ec49b78c4d04362dfc73c8e7b0d921b4439482ad049e0f8438a8e8b07aa336c6758ce2989b39e473d83e107aa23065fd8c708e6f2e4405a820907c21cda3d8c729010601fc15788c08e6f2e4473c80b51cf61ec405a8e7b0dba1b441af8bfa85df014c38b820d276239da05ad44107922e443cb8c4d1cf20bbc73982b900a602d49bc807f000e51041e788b726fa0f3406a8341098e3a0c742807d01d61cdc1728e770f420a0442281c10f0a0832177c0b526f201fca20936f05dd3136a2086dd0da202049b59459268a00a41b1828105de4e925c8c797172251045bf82fb07912e4665a86dd0da22e4473d8b7f05fe0bec5fd8db906be094c10d8e8b1b5e18bc6d14bfb98be0edc6764b91a6d62e4417d8b7e97232e4417f8b7e972333b436e86d106c232d45c883b718bd2e4636e86d106c21b2472d8bfb1722096438a8f0d189a317431e8c5a97231b2436e833906f22e425fdc6c90dba1b441a3836906e63afc125825306722fea42ac6230c4e132c34547978f2e32d23d8c3d518e11e5e14186c90dba1b44a2587b110c61e5ca2680b9288221549b59459287e)))) (q (q (ReplayFast.packedGroup 6 0x35541408ec5003e00b40e081cf058e3ac411781330bda10c42fa415b8afe3c9c07281531e5e4d7c0cc8079009e034406484cf0842056c77082c301821d643ad8845105e1e143dd888d29d20f341a093b51d8a0d544dd53b5809e08dc38b488d8afe3cbc1618f2703321ca41ca83bd07820f3c1a08f17276a1ab4354825311194ed665c86970d263bcc7968253062d3c5e1ca819905860f042bf88c186863b120adc0d1019a054c2bf8f2f26be066403c804f1aaa0a0476280290382073c1638eb1018208bc3ac88450f0a08341a08123079a53dc1a58f0482a723040a98085260a131c78b415391823cac2c08dcf02b601e4027871d1e660394257815301a60ad416882db05ba0b5c77d8ecd1e163b9c11981c7032e04cc06085ed0eae1d643428853108a1a443c7878526ca09dc38b82870cc6529a0a9c8c11e563ccc25780e5009e52ac345869102a63b9ca9280bb032e4ed40c68f0b1d3e0f341e48b5906820d541e78efb1d9a549e11982ed25f21c5aa92c68f0bda230479584af01ca01e402784451e42522c3058ecd1e820afc0e389b3847604ca0a9c68b0d221a3c4608f3301ca056c03c804f0e52020c6aa827d05023b34141801f039e035475a8305045e3bec35882b305724d94326809d02a626caa55c8c11e66132c2228f209ddf013c25e93e71ddd4e2e07180d91c193bbe0278785087e3b0477781c70466083a4dfc57f2955230646082dd2a2a230416d82d1056a034c065857d0afe06640ad8079137e4e2ca69d305090a0fc4a699523888a542e2288f10a9a7548478e54b7838e50d61198132a717013c38e8dcd1e4e3bcc76280e50966071c11980c102661d543ab87590bda214442988450d0a1e743c787850d220ba413b820d050e1754a5349bf91820b5c2bf950a91834e2c0ad872b0e5252dca6989bf010a4c142408485005a008400d83f101aa12ac05080f111820804a1a84452a4310fc78949bfa9a61a3c345815b271652dc2bf819900f21cac78289bf1e4e0f24a8f8b592a22172c74d89258b722492a8fc7290d6218344c6551d826a3a6aa88c8b72629534e0ad938b296e15fc0cc80790996131c78d89bf29a552de2bf819900f252dc34595112a26546e7718445282554467828f271dc20f2407284b30106355413e8ec506063bcc1199410a96f01e40a7872b019a12b42638f051e4e3b841e480e51aaa09f41408ec5039e3ac411794111de60a745ac82fb1c263a6c0c3816f136550862258ee8a71752dc1da872b0e524e2c13482c12a22021498284c709021214345868f005a008400d83f10d22035425580d701de028407888c10d621834100951b284154469c582c1296e15fc0cc8079009e53dc79380e5096603043ac88450f0a544434785ed088a3c6ca458ec50696071c10955199c260abca5dc289297552de02c83b5033201e4027872b0e524e2c13482c12a32021498284c70902121406a868b0d1e00b400d83f101ae1a4425580ef014203c435888c10c1a0804a8d8f1d1d863a6477884b3046652daa8dc19900f2013c25e84451d663b2474e8ef5045e52daa8cc57f033201e40278f2701ca12cc0608759108a1e14a8c868f0bda111478d948b0c163b14796823b0f4554662bf95119e4e132c2228f1aa71715fc0cc80792716544ca85d50b28254e2e77080831aaa0a04a8481c1039e54420adc15b2716545e09c8e68aa1f008406a538baa1e4e2c16e95159e0e1114a74538b8e524e2c04284c709021cac24283f10956006c010802d2a264c14a87815b01aa03bc05080f111820804a5f9435088a3acc78393a11de950d6a748eaf1de24e8614282eaa717056c4ddc13929ed056e0ad815702b201644dd938b1e160b741e683551d9a08dc16e83cd06820f24027872b0e523ccc07289b72a2a3caa4dbcf3300f212bc4db8ee7057e4e824dbcf33095e11a403c814f0e561ca4041827d28223bec14e8b5905f638642538187091626da9c5c079072a3b9c0418d5505ae544c1408ecd1e5607040e782c51d6a08bc01b8f33009e03942578133018217b43ab868f10a6132c39a94351e4126ee02c950f271653a416e83c90afe056403c872b0e5226ec4df9515810a131c240848501aa1a2c1f8830d26fa12aa4dfcf27096626fa4ddd38b2a1e15fc0ab81591376539c25995131e4d4e2e0ac81570afe543c25e89bb27160b742228f06a7171ca403c81590afe12f44df8085098e1204395848507e212ac02c80d501e211149be8f06937f013c7828f2705ba03941e6834106aa3b1415f833d838e08dc19e80c09377016439587291376021426384812a26121476b83f105ba12ac06a80f126f926ee03c814f0e561ca47708f051e4e020c16a8d5504fa0f2407282811d8a0a0c0e0823727163bcc14e830316b20bec0c384a7137e172c4dd84db136d543e2bf815900f20e54a8794e70106355416b82810382073ca88951381060b5c140802d098e1212a88c04f1e363c9c7628eb10996039425982c5045e1a3c2f68132aa1f0e54a85550d85ae3b8aa85c57f2a1202142638485005a111477182d7050154262228f26aa0f522c78e55059e86146c7365503a9463c12a80ce5b1cc21474a6654ff8eb620bc4018e931dce168c2dc8ee2a9fb0e5464e54fb8ebe0302a7cc395298953de734857f1cc153d67a1857f26b953ce73684bb1cc1) (q (ReplayFast.packedGroup 6 0x20c7708ebb1dc6395c16284af02a703f41a582e28137026c0a993051e421114799415382a6026c7a18f2b05ee038407180d91d3e3bec70c8b591e160a74188446b9d9a3d0c36c86d11e420ef631583938bfa32b214ec2cb05390bde0a9809b1e863cac25d82f71e160d34773866107263b340348b5902923a7a1c9c15301363d0c1a68ee705860cf477d800704662b9a19ec079009e0b3c5ac83cd1d3e0d040c6833c869b01e402780831aaa0b5405c8ecd05020f341e48283058e07040e78341079e3ad4117820d0f121e0440288510eba1e7406082e5031a3bec5ac8e9e85ef054c04d8f4305ee5184188d4f91dcd0bde0a9809b1e8612ec03c8197009e0b24060875710a61e3c76682f71dce19841ca81c704ed0bde04d8ecd02a63d0c25d8079032e013c16480c10eb620bc3dd85811b9e1c7417b8efb04660c441e083bd196a0d341a483d30cba2102188c079032e0b241c9838f0bee072a17bc0830eae214c39a875510a21d3404d8079009e0b2c14e827d0502386414181c10066056e524809508d605560aa80108137026c0a9815b05ee0c4475280692a293a960a9809b02b60bdc18894c918b73c1c2fdc149294d0c460cc8079072a0c4416693cf06220b34160935f009e0304780875b105e1eec2fd4311a60a0c4407180e51e6e3bd462d80e500b64c1478e80e31dea17b42f78f3504a6088454a81cd04823aca62dc6d90da232c4310825300c62a52188c2c104d24d7c02780c10eb620bc3dd83111e0217ee1de85fb07aa3bd22fdd3050e521ab465c8697088a3bc2188d35f009e03043ae880510621d6c41787bb00b64c143948f01196a0f041de8341079e0c442f68675044a537c65c431180b61b6436887290cfe32c434886210bf6094c0788c5b05620c4217bc09b02b6054c78b82f71d4a038c0728f07059e3bd2752c15302b6026c78b82f71e1e0214069848507e20ad4982935f033201e475282cf29aa3bbc760c5fd087e3b02752cea529d10bde04280d3090a0fc415a86d1260a1b64315826926be066403c804f076a0e5416f82f701820394a048f3729c732c499dc5fd1d910bde15a86d10db218ac0cc875b105e1eeca5583c1196232d433a8cb92a460bdc54a820b1d913c5e78b933b29b3038407180e51e0e3bd4a53cb591d394cee04d81531e2e3c3c161815b260a4d7c0cc8079009e03043ac88450f0a529ca6a8445267553567818ec31de2001c9da54a782a64d7c03c819901363c5c78782c3009e03043ac88450f0a056c98294a729934c1422294bf9e0652c65ac81491d31529e99d8f1ca7cf0524748533b8586013c7648f07038e17f41e6834104253c5e0a986d102b64c1436c862b0136066403c839505823c046588f1701ca4cea78bd35f009e03043ad882f0f763c5c1e053c987e203c42554f178da24c1436c862b19623c5c2fe941c9e2f0d0c7614f01a60a3c94521c4451e6d26fea8784848137054c04d89bf28c23b5c16c83cd00d20d545ac94be937f026c0ad8085137e290c06982d5090a538ca744ea5887e3c02521c9bf02a6026c787815b010a053c3958f1704fa0a040e78a43295e0af416383c91d7a3a9476482fb053a2d6470485cb030e3a4412094b094870214140802d0906121c13e82830da24c1436c862b26be066403c804f01821d54428874d1492529c24c829d14854cee76485fd1e393c3e05b8f0e937f026c0ad930502a64d7c0cc8079009e3bac75d8ed7058e26fc78b93e7267526fe0ad808501a612141f889bea6771e1416383cd068208dc9e4409b82b6021404d80d3090a0fc499d94612992539a99dc15b010a026c0698485005a4cec16594d504fd4f3e07193cea9ab054c368815b260a1b643158085090a0fc424094ab14871cac39484ab0d5a029c5218157196a32c433a8cb8a9575354792409b9e2e026ca3094db29cd3c5e07180d901ca3b8c77a829d1c29026e0a983b5295e1b440ad93050db218ac042935f033201e4027872901821d54428874d1e2e4cec13e8281050600b424184870136055c65a8cb10cea32e4356829d294e292601980988137121c141804f01821d54428874d0da21b6431587290136529c14e80a70d5a290e5248a470cea290aa53ce15088a384299dd3ef29cd3c5e04280791dd609f41408283005a073c2418eb9090e4cec01b80991c39197e060875b105e1eec1ea83bc839703043ac88450f0a04cc10881cb069a21022fdccb50db21b4418b8cb904a619d43108cb08afb3cbc36c86d10cbd056e0a9857f0afa4d7c0cc8079009e3c9c072815b056a03043ad882f0f7617ec7708f171e0a0b6416794411d8a3bcc9dac23311053c5e2bf8f271e5e1ca41ca8f17059a4ed278bc57f1e2e3cba32fc62b0bea32c22fdd35f00f2066479380e5009e0ad4060875d100a20c40658f2f1b9a1c7439482d51aaa0b2c7828ec50d5a3bcc34b8cb90cfe0e4c1c785f78bf617dc420415b8afe3c9c07281531e5e15f49af819900f2013c0ad888d1dc20b0c06087570eb21d6c4298845105e1e3c3c287bb0cbe016ca538f05079a01a41aa8b592a3a53daa53cf271e5e1ca41ca893301aa26ec07b93b58d5a3bcc34b8cb893773c9c39585cb29b23a6a32fc2c31d8a197c78283cd06824ed232fcec5038e0b0c6e6819900f21c741ca827104ee0ef41e083ab0cbe529a446c04f0106) (ReplayFast.packedGroup 6 0xe5470a807f00c61264a6d940929a5537e1a586611821534e24c83b50b2a1b743688f1d1e4e503c9a18ec900ba0d9c1a5831b1822198479b449989923c72031c09b02aa038406c80e51c2a01fc0718ef529920e5406b80630b5e536ca6984811d3a12642e28f14a9b7016c16680d480c7026c2628062a9a710842fb83bd9e4e3cdc33083bca993385414e8ee2a9573bac14e8e1c8bef1b6436885f680c7055407280d901c6026c26681c91e4e3bd470a829d1dc60e5433083bd01c6039477a806308962a441298f34877b108436c86d1077a3b22a45c729096a36fc9ae4f29810a131424283f12a413c56224843f1e29055604d8155098a0214a694f1f810a12141f8802109021ca416680d501e24b5a760c45b1e3d055604d8155095a16cc7808ec11e3632bc2948f291cc13cc616d948a9d83026c0aa8f01095e12b42d985951e3a14a49a1813b1e6116061ec8c7086371b6436882d10d161a3c703858082ab055404d831b1d8253e478d8caf099239842d985291e5304ec7944ec186360554160809b148616cc2888ecb283a072c7608153294f3c6c6578e60a83b0b6c3478f2328331834a1b4ecb948616cc7928ecb0a5204ec79f4f23859a541ca45868b0d4a11747914ec18136290c2d785b50b6614440aa82c100f2065c02780c10eae214c3c7875510a21f8c1ca85950396071c13b846d02a63b2c7608ef70d0a1a4496f9343a81e399277bc04f0bda04cc119823b29653b061688ec09d973c946578e6c82a7065c03c81529d83290c02780c10eaa21443f183b50dba1b4476089b31e4a01746578e0706ce39b41a588f49367013c345868f0d4a17b44d98f349d83290c2d785b50b664b7c348845b0d163cfc2948f24948713242668f248637055418d94f92a110f4e11b81328637026c39483d30636290c79784cd1b7f0b6c345868f0c1a1ac2521cdbf05b6290a18dc3d302aa0b0403c8197009e03043ac88450f0a0c6c7628ef304660d0c38b431b82aa0b0403c8197009e03043ac88450f8a1d5c429878f0ed61d54428879d04d20ed404d851d088a072418d85b30b5e0b7c2888427089217b434286911d923bd479882330b8a521c74e43d387a60b34a848dbf82aa0b0403c8197009e03043ac88450f8a1d5c429878f0ed6026c28e844506350f4e210809b0db21b441e98f2f099a17de168868b0d1e1606352862687a705541608079032e013c0608759108a1f143ab88530f1e1dac04d851d088a0c6c1688f368637013c0e485b30a22109c2f6868f1e6d07262668f3682ab065c04d807902aa11a404284c5090a0fc40e4815b2a260c6c9ae84b528110c6e98284bf2955072626285b30a22021424283f107d200840169305076a013c0ad8d552a260a04a5782cb01821d6442287c5295607242fb8ec28393013c760842682b711a4a8d4155a992055425a84bb1e4d055604d815528c2536c76d8caf0992395c2d9852902763b920aad4c9059201e40cb809b27de05540ad81cb03923c6c65784c9294e39820e4c09b032e01e40e585810391072e7618caf099239542d9852902763b2a0e4c0830592013c0608759108a1e143aa88510f3a0ed436e86d10e3a0c6c06780d30b6617dc657852906ce372c1198ef704fe0a0c17282e907a62fec33a8133042207241a58dbf03953bde3ac88450f0a013c01681c1041e17b49a14dcb9dee04ec72c45f781061d6442287850eaa21443ce82c9009e3bc411985f7050609fc01481c1041a0d041a581231cbd17de164941905d10c6e041872b0e5209f41408283003e07040e782b3063613242d985af01aa14a407785cc86371d6442287850eaa21443ce877d0592013c38e8dcb1de23abc119803703d6083c172820d06360ea42fb415b81060b2403c8197009e03043ac88450f0a1f14210815b1d8a17d47798233041e08440e0800f06820d2c14084271cc2033c288812882b701e4a0e83ed0106013c0608759108a1f142fe8445084e14442d980d305023bd40e0943482ab020c03c804f0182026c165829b053a09f41408283003e07040aa8e0702b63c6a703c72b099216cc2d780d50a5203dc2e6415b8eae214c39a875510a21d3403c804f1d5e384401b815a82ab01e402780c10eae214c39a875510a21d34703803729be3b1470483ed02a9537e02785fd045e04ca703c75710a61cd43aa88510e9a01e40278eb11c0e0fb4019815582aa02529f7c2c900f2065c75d93ef1db632bc26494a71cad532604d83111e5e5324a6ac4af1e6d532677580831aaa3b441da94af032e01e45218f25195e132473694a78b6603f41a5851105c550863ac88450f0a3bac0418d551da20ed4a57804f291e0b2c11781c30502083400f802906820d2c0918e6c86231334188946105b6522c3478edb0c1a5082188c4cd0b660bdc7778311279e32bc2948dcf29233b9409d8e56a79f3c0478d8f17895e3c72780c4b709623c9a777c2bb058a3af2188c2f7099a065c03c804f01821d6442287c50f0a0c447528edb0cba0b5ca484ea5899a16cc288819700f232bc6e78ebb02a6395a6e7c72905ae1a2c347860b0d6119760278ec31db63bc404182d7050208cc0e0820e862313342d98511009e54241f684270bda1114a86868e85ef13342d985110b5e065c03c872b0db21b44168868b0d1e1a94313805d195e14a42e680f701aa))) (q (ReplayFast.packedGroup 6 0xf4c9ad84271cca04ae288812a87a717b42f986870d4a3cd2002c00507a63b042d984452a113b0626494a89d5f1f0c6e1c8530fa900161e98063000a12b425884b5095e0bdc9ae4005832e0f4c0318079009e1cac00285b30b5e144417b94af01821d5c429876b0f1e1f542228dc31d96072c02e9305195e14a40a995010b9a4fbc07b8083059603526e1c5b30a22111476181531cbe14ac7604c5b810a120217bc5f705a201749828e0705ee2a4e1ca8920800b0f4c26484cd295e00142228ec2800b01e40cb804f01821d5c42987d50f1e1d54428874d098a132406980cd00c611145218f1b1e2211dc2398661000a52621e9c06300f2013c2228a931c36370c7858ebf1e06066402e93051e0a316ca578f0f01821d5c42987d51d5e0fa400784310bda0f4a62dc2d10d161a9462d4e1b896612bc9e34dc3832e2a4c222806300f2013c70d94af01821d6c41788031d6e01746e18ecd193a25cc2d183950b723aec74882cb01ee03526e1d30500f2065c02780c100c652c4a7e875b105e200c3ab88530faa065c03180791b8552c602e8079032e013c0608759108a1e141f4800f086217b4a51c34304253ade36c86d11e4a18ac6bb8c9d1afa25c433a83951afe3b6c16594a09c3717dc168868b0d1e017498286a50bda528475b94a3032e018c03c804f058a03043ab88530faa11747968ee908e6122c1ca8e1b124203c406a4eb79d6e528e22e8ecea943020c13e830501a93ce607b81ba9d6f003c0cb8079009e0b1406081330eae08ec11788531e5a3adc3b5878f0a3a0a6c7744a93888a018c03c804f019a034c2568a931e163c0c0cc930509963c14a578f0f01821d543ab885110a61d343ea8eaf000a3ce4a518ed69e730a7413e8e0f0506122c04c4eafa99a11cc76b848b053a383a549c4ad088a018c03c804f032e52c4a5780c10eae1d6c429882f0faa200c7579305152653f46e1c72b0e52370c2d184d508e63414a09829d094d370e7958ee708e60a742458e18952711140278063296212b403c8197295e0304757875710a61dac3ad882f10064c146e1845b0eb221143c280d107d200340078163072a2a4c28884330bda5282549c197095a034c06880cd02a6169c7348ee71e720a042968a92a9671d5c429878f0ed6065c03c935d28421474a594dc3832e12b403c871d1b863b347628ed10b4e32746be8511071e145c4418e54a9671d5c42987d50ed6065c25680c9019a018c03c935d284211cc1ca84870912122c0b08f191c3a05ac02480aa9d5f034c06680630db21b447618f250c5632746be8d77072a19d476d8d7f053609f417f8eaf045e2b3aa58c197095a034c0668079098e132c78d8ec3058a03043aa875710a2214c3a6876b0f1e1f547888473000a1474a4ccedb053a09f4708828301313c4616280c9019a01e4243848909163c44708829d00923b6ca4c80aca8673aec14e8e08a833383c14e8ed6952700a4092488381a21f2e36e86d102570d7c094409b81a21b74368809b06be04aa04dc19701a6033403c802901f20a040b1815f072a5372031c06329b2026ca5f88830f96546c16c806928321a3a3e5ca930f96026ca5f85af0b66018ca86872b28663c72441ca930f96026c2ca94b12a3652cc339800700f23b2477a8f1d268608cc98281951e4e12ec44194111dc552cea8d809b297e538aa58ca930f96026ca5f85af0b66018c78794b12a363b2477a82b9293552c639585f72a1a50ce29485cc95271f2ca5f8063152652c4a1980692a3550ce03194bf013616cc2d787cb152652c478784b528c2144403c872b059a546c1e68b5906820d54a8a85cd0a523b6c72f82c3286552c639482db1e621a2c3478f030c1a52c43584a938f96026ca5f85b30a22018c39494b31e1e12d4a8d94e30d5a0554003951d195e14a44c682d52a421a5ca91819502b239541198a92aa4712d403c81cb08b608cc4418ee4aa4301e40a78ebd2752396407e834705c5547639486ad1d863bc4119869715d5538e2d785b30e561b7436882cf16b20f342e6852b06c552ce3e594bf00c6026c39494e32a3a0ad4345868f0d6218b430594b305723b0aa8ec09b00c652fca7187cb2a36526e027872905ba0f241e6868b0d1e0f3c1a086910d6217b4316860b29663b0c119949aaa371f2c04d94bf0b66018ca84cf03195e14a472d813b1e11538e2d785b30e5617dc16885290d1617343528b5918b7117478647cba97e018c62d84450f9636fc0348f069b7f1ca46df47cb888a316ca5f8063013601e402787cb1e1e12fc99d81550f8a21143ac80c102b21b4421086d90c56538a789c5fd19611f2e2228c5b297e546c3e584b7087e5424042848507e23c4aa8dcec905723bd23e5c44518b6026ca5f85b30a22018c0278f0705ba0f24345868f079e1a442f6951b1d923bd421382330f960bb43df87a4aa370fa41f694d31e4d54560a7818d1cd63a5c1aa83ccaa1f5184771550d96b23c1a99dd33b07d20fb4a8494d3810a121299dc4bf0b661444027933b084d52fe031809b0e5213242668f0f29a63c0c24c94bf1de21ab403480070d2e3b0c1198aeaa97f018c04d84c9297e534e031809b099a3c3c26486d90da211147838c5b1dea01a40038ec90c5617f41198ae298b7018c2228c5a82ab0af41638ebc80c7026c0aa80d701c603640728ef52992) (q (ReplayFast.packedGroup 6 0x135c239465da6be3c922fdc0050e520034356844500c63bb47788eff1d9617ec4468efb08ea1972446c5b30a6a14a46e5465d832e01e402782c901821d7440288310eb620bc40180630b46137433f45fb800a020c6aa8ebd04d20b240cb806300f2013c069828126e20704117813308eb35f433a8d7e801b1114002800d05ba0f3423a8dbf06aa3c4223ac00508ea17eca4d93c10572373c76145fb85ba0f341a08079009e13342658ec31e4208cc15c8199282203049b48eda88eb3bc42658dcf1e62526c2fd8ed2801b11140028063001a51846df84cb1119003622293ef283a00340cb819509323c0c9cf8e5a801b11149f7941d000a018c03c804f001a3c0c75f93051b9e08cc15c8f051dae03040e387571dee214c34786850ed61f5406580c70d224d941418289050a383c7558047015a02a4243816b08ee09ac0b0400d80c653f40028729001a1ac403c804f088a4fbc15d80c10eb221143c2941d08ea3b6c02e860b08a210c41f78ed888eb0b5c6e7868f0bda1972006c079009e11149f782bb01821d5c42987d50ed6507400280630d0a51f41ca81631932003400584d71dee11cc23a547d888a4fbca0e86850bda1a2c16b8079009e03043ac88450f0a001432e860b28431174774541d800a018c03c804f019a034c26684cb09323b0c78182c5046603043aa875910a221143ce8785283a17b4343869126ca0bb4141949704fa0d0438b8edaa83b3b0c02787a30cb94fbe00280631de2132c6e78ecaa6bf1a5c6bf4f1f9e0a19846bc4ecba8c63272566cefb0a36396244ac697048a2b320aad4af02aa4db22fdc2bf1d790016002805b28c20b342fd84ad112a3c7ca76950726be4fbc78784bb1d954fbe9af806326760e5478e89211c0d3c7e44a84ad096e12f4765cf331e4e3c7c2d74895895a12c425a84af1c364d742d78f311e3e3c6a2fdc8950bf63b2a9f3cf37270f132c78e4f358a825382791c4cd1e653b2e44a8f0700c653f444a950f00093b0678394fd1dc5225600282cd112a3b040cb81952a2a2d6424c8e5b0b6614d4a544ec19d8200141668f349d83225400282cd00b6018c2228ec11e463b2c7878f0b1e064c1470382f71e093b2e166946100b6018c99d85b30b5e3b2c78f9387072a325c49086611c0e3c6a9c3cedb0a6a14a4a48533b9e423b9c7a19305072a52947954f239e6250747904ec180f2013c44a8005059a1114a7880c128c2018c791933b1d813c8e44a8f2300094cee44a8005059a016c031933b01ee25cc06a533b8eb620bc401800528c2018c64e85a3072a16e474949438916250a44ac005059a225479acb59079a0d54a634f1189963ade09c8e5e912b111444a8197093213247814895888a0014a30889500c63adc760ced71e063c3c98295029d6f0014a30889529ca01e402780c10eb620bc401875710a61dac22280c900c652cc28b94fd1b8b3b9c2648eda8a2f518402d80790e3a169c64e8d7d0b4614441ca838f0b6a16e4a098dc50a2e3a4c72b8125037603e49c34895800a518403184cb088a223678194fd1db512660cb81991e150d3639581a10b72172c6b5433d9d2e0b0474940058dba1b4400282cf079a0d8c19e84ad069a22342fb8caf0931223605b935f097e503a1a6c4ad0962538c70d433d867a3b2419e800516b23b040028063111a22541a680b6912b0b3c44a83c8867b22340028b5900c61caca7185cb067a3a445648ecc867b2d643be82cf07920ed4031833d1e1e22563459511061208dc44a488d800a2d6475b888d1d83063474e4eb7819a001416788b716b21114446818d0efa381c74c488d800a223405b8b5927ce0d3603c804f058e03043ac88450f0a0524760433d858e01e402780c10eb221143c28ec116b21cac2e58eb7067a0d347734ec1859e0f341a08b59009e08dc1068717038651f275bc063159316e46b5488d819a001416783cd06820f245ac806300f2053c027872b099a132c3be888d1d923a7478e823707a626cc15f94c91dc6021c0b7827d030e0bec4dc49b3a9060302446c00516b2133439585cb0996033416783c900c611147908ec31d3216e411b8c931ad22b2417d827d16ba09ac76d477d8332063474f41cb857e1c5a002c00503963c1a17bc083293a25a20e5c00500c61b7436881cb095a1df417b888d1e3a4c14657836729e63b2c340834b1891223625f8f368efb12b424c935f1e8612fc25d94c31d6d126625685f7260a3ccc25c8f268397065c002806300f2013c3be849905ee52bc0608759108a1f1479b933b03961df40028499032e01e4027806305ee52bc0608759108a1f1479b933b0b6614442ca81532685126603186d90da2132426681c909323b243158f348efb0014764819700f2013c002877d136652bc06080631d823cdca7e93050842065c03c8f331e22504c165888c9e23017403189731e2203541658ee29e23053c39580f101ee532474e818702de532a760c0630db21b443158eb71e6a3c424d9c5f705a21a2c02e94a11d923b8c16281c713651df60cb800500c601e402780cd01a63b04a5780c10eaa21443a6877d1d9232741ca8ee329920a6c140827d00663acc0e08283045e07ac04a810b1c813cd62fe8d769e23018ca7e94209d83034c0688197000a01e402786dd0da2131c2658f271e663b2478e83ed058a03043ac88450f8a) (ReplayFast.packedGroup 6 0x290c70384c502b6198478d538381a6033401b936b02d200a4140935126e34c1475b5351800a1d3c2fd8f350cc238f201bc0e5095a034c06680050e9e013c73f8e8d260a4d44741829b053a09f403e8e711c060a0c060803709164fcc04c53698c42094c99ec36119d94cee3308e569e6b39b4788c12f1c9938f671e8e609ae33a8c0bf8e1c86373bac2fe8eba860b3aec72b834b18b1059678882d1000a1cac79a8d711e6a0c6c16880051e7e11140b285f7267601747038e1a82cb0b44345800500b63cc4a6d93151cfe03dc185830502c94cee1688f350d161a9434785ed06363bc4002804f0dba1b442fb805d1c0e528498a80bf19320d9c9b58e731d160b1411d94b49e7f1cac394808100fe021470184a712863a0a79ac31b000a1b4436d84cd09963cfc2228e851e464dac79a8e649e7f00142658ec29e531b743688361044d3c7e1628eba9e331a94745431b86363c460028f01a88a1e5a18dc2d1000a1cac765831b1ae33a144a5c081117205a400e8d7101a90c6e76580050e56111418d8f311cfe020445c8d7129b50c6e76580050e9e1cac39485f7260a0c6c040807f1d06129c1e9c46d12950c6e7788ecb0bee4c1402e844505a21a2c35283d3058201ec002804f0636035405f8e1b01ee03043aa88510fc63c0422e8f2c9e031a943488ef10ce600143a7846d25be11747a085b91d413bc600280e101b2039474e8e1502fe3a12765c00509963b2c2228e8526d63906732812f1c813b2e0028ec39cfe4dac75b4e3d825e38f26aac34b29810f4e1e994611aa935c607880f7031535560028e7715974dac2fdce570a2f04bc71643d385a20f4c2fb868f0d16017430594a128423b8a1e9cacb05a2001406684c7099a132c2fd815b0a2e02fc16283d29597036407294c887a701f425682d1000a013c0608759108a1f142228e851e460f4c9b5935b1cc9056e0028e7f02b63b6a2fdc0051ce6056c75d4517800a3a0c770815ba79a05a205fc19b033e39a49b58e8880c73afc78786d90da218ac78185fd1ae100160308004801b0bd41af8c98800b018c00280bf02b6003405b8069000e0c442fd8680817b013ca93400d800a003405f815b0a2e12b416e868b0d1e02f403180790e523bd46df86b11d921934119942b151a09ac56545178a2e3bd20adc06302b653f46aa4dcb87b231a26aac0bf1aaa0034a2d8f0f260a4fda6bcd3a507c232626aac15b017e12b4006800500c61b743688f071b7e0e547648d551e3a4c1479384b92686503c1a583671815355605f800d096e12f47938f291e653266a4b8cd482b7056c05f800d1e6e12fc25d851d9e3a4c147934311a67a3bfa0adc0bf000a11d476b815b282611a425c83111dcd056e0ad8f0088eb12b4a898dcf279d02fe0028063017e11d428e8007048a2b3a2fdc233159d145e77182d50a2d147623a80bf001a001416e83cd0a3a0adc2fd834100f23b241aa8dbf1cca4e1c79180fd032a53022fdc0bf0a3a0adc23a82dd079a0d041e483cf001a01e402782330e2e1e243c0880510a21d743ce80c105da06643488f230d15147623a82dd017e003428bc3cd06820f241e7804f1dc6020c6aa80b905023b2414181c104660ae49c14475801a3c1c2fd80bf000a11d4a3080631dae0f841ea8cd488eb003423a85fb1e0d11d60068f07001a3b24006851d00f2013c28b94af017e001403182330e523b8c3568f3708ea020c060875510a21e744d9813306820704a4b827f112b0a0c172488d84fe0a0c9b245fb80c653f228ec1971e0d145e28b8005001a018c36e86d11e0e0e541af83e1292e31a228bc0bf001a3b247718f07058a020c16b828104fa065c0e082831b9502fe00680051de9003600280630dba1b4400684ad017e12c425a84af1c364d74a45949b0a3a4c146578f051d8a145c188451d896212bc2568f1b010a12141f8950a8a2f0d9c7308155872a0d2c605400d800a018c394800d0d5a145c034936d000e22542228005001a145c034936d000e54740aa87290d5a01e40a7804f1d7a14740608199275232bc77d451d809e1d5c3ac8853108a1f543c2851d1da6020c16a8281079a4dc40e08341045e083228ed3051de6018c03c866108ee135c6bc4517800a1ca400686ad00c617ec9af800d0a2e5184a728079009e018c22280050e521ab42fd8c99032e03043ab88530faa1e3c3b5814f0a39145e00685fb000a1ca435680630a2e4d7c787465d8506515228bc00d0bf6001439486ad00c64d7c00694af00c6111400287290d5a17ec32e805d0a2e3b4422d84511e7e3c641f7842f0a2214b40a98e6c8a2f17ec0028729001a1ab42228063111a5184a728c99032e145a64ccf0f1e063b5c34b93051e3d145e03c804f01821d6c41788030eae214c3ea878f0ed6518406480050e520034356844500c6053c64c84c92676145c28e4c999e4a3b6c34b8395193122362fd80050e520034356844500c61974264849900c6111400680050e521ab42fd865d260a52bc06980cd00f2013c4468f0f1d7e3c1434b82331af24d94330828304fa3b5a446c063001a001439486ad01a60334446828104fa07041418dcb26be3b426e5c079009e03043ac88450f0a018c1199367292a0832446c079009e03043ab88530faa1e3c3b580050e520034356844500c6053c9af851da6ba3baca35851d1932))))) (q (q (q (ReplayFast.packedGroup 6 0xde00280371e010c162668dbe827712b425b8f311e0500de01b800502764c1418294610a32145c1a49305010a11a4002804f0da21ca436d848126ba2e0c73f941301c64dac0b4807b0056121424184ad098a121c0608f1d0d5a4f1c2a087550d2e4d7c4288d630fc6165c270448189024dac9a84517898e36fa1a4c0bf098a16cca69937107e24dac2958f151cfd0c1609d9305000a3b0c09d9305010a1b7436886db26a24dac0b483670056121422284c51cca3b24799854106960bf628d8c4082b74c1400284c729a600ac1f893451cfa10fc73f413b8276056ca30851d26d638f409d815b28c214749b580050e9e518417e415b82b604ec01b8005295e0c149b58349033602fc72f84c90af50d2601b813b02b652bc182936b1c7a04eca57803702b60c149b586dd0da20d9c1a485170bf312eca6a4517a8ae20ac9b58f350dfe38a403e804f01821d6442287850eaa21443ce874d050600143a7823305d24d9c33a949702660844236800303860d2c04c8e53053e38021a4d36b0cfe3cd2182c0051d1a147473c8e831cfe39cc03e84bb060a066c05f8caf1c9d0c1611980e3010600143a7804f01821d543ac875b10a22114417879d0f0a200c1828e4f069626cc106867503822232182c23301c6020c0028305005209fc14185f905d10c160028caf1d12017409285110a5a16942b08e8682b704ec0ad94611ae2147217ec1c90a2e198478841c9a67639b20d9cef31da6198477f415b884204ec01b800503924dac0ad80bf03664dc20adc03702760724040816900521b449b584210db60c140ad85b31e5216ba0adc13b006e07249b58e29027600dca5781c926d617ec040816901f21b743688367105610849f4815b05fa515c14183488bf71b6c36884210a821b64315807d1e5e398479585f50a36256a1a4c23308421b4436c862b009e252c9b385fd19620edc4d942fd9de651dc72c8acd00fa0b8a0adc1c926d620ac21093e9009e29f40ad82fd1de601ec0e385f528690c1606983048393108436886d90c5600143948e8d1cf239cc2fe86ad1d0a1a5c6d941b3888a072209dc0371d9636fc0d98ecb006e001409d936b0692066c05f93710af716cc294944b1ccd0d2601b8ecb036604ec9b58e291d9600dc0d9813b01024dac0b4801d00560d242188eb686933b2c2bd85b30a2200dc0d9813b01024dac415816906920b5c07c8eef009e17b46e082330bf61e8c03d81c70f123bdc40287671b9e39841a5811e9b9f12bc7204dc1806e1bfe72c812f1c6115ee01b8ecb036604ec9b58e29006e3b2c0d9813b01024dac4158169003a0d2416b802b1dde17ec75b84311c7a071c03d8ef70972545a1a4c7290d1e1a2c358860b1d6d04ee77780051d0639fc73983490b6614d42948e4f02763a1a1a4c0051cfe373c73b81c70e9e198c03e8e790466038c6e0804f0e3a02fc74493bd0266030477b87590d0a2114348878526ca1c5c143826b0dfe0d2464e857b108106ce76580371b7e3b2c210935126d64dc401b882b0dba1b441b381b305ae29f471e5371800a1b4436d819b032202fc72885b30b5e4da62e2853c90570384071882b271529f61f684b700fa3bbc9b5804f01821d5c3ac8853108a1cd43c28acb14fa38a672a812f1c5129f6040816901f24dac02781c7002200d47188e1f04660d2c38b41b3810205a400e802911724dac210868f283e035414085ed01ae29f42d781b31c4129f67778421000a1b4436d80bf0a824da47798ec51cc23cac119851b069629f29b4c04f00fa12dc2228ee31d9252dc77a5351800a11147424519a91a52e47694481888a39020b2c4cb01b33a142228e7e806f001478081650e561ca401b80d928c20b34418851d010a120424293c929b5036601b80050a3203640429305090a39fc015816881b314640b294af006e036441882cb1ae34dac17e8e3d0cff4dac002874f0cc217ea17ed36b1e690366002874f009e39fc7468e731d06147402e807d0976020c14d829d059609f4a508e071ce2380c06a80bf038608bc06c82fd026619d45754519806e001428c80370cfe16cc28885af08420594a5786d10db635c49b58f298a7a17147104d7188424fa4002804f1d1a39cc741851d0bfa0fb414d84271ce21f240e1822f100a1e24107467f806e001433f8519810a121401583f1268a146233fc6d102ca1b64210862b295e00dc002874f0dba1b6c9f4844526a24dac41883670a820b2c0ad807b129619842fa8f2b0cfe39824a5c08102d203e49b58005017e39b4a828ed106960b8c07080d91ae120c6395894a8a3b0014a684037800a1d3c01b883128c23ca49f38ee30cc21472794c0d301a205949a8936b019a05a40148f290dba1b64368842126d14d460028e849063001401b81c901a603340b288311d0a4dac0b48029050250249a841c981a60334002874f039213147428f2702d2198401482811dc520c636881650db210843158037000a1b6c79b8e851d923ccc2fe936b1cca150433fc51b1abd0c16140935082b71b4436c84210c560c6c182403781a603440668165000a11140ad80bf27065184a44803726d605a40148f2926e217b4a309489000a02fc07284ad0e9e013c2678611284201ec060875d100a20c479a86611e5a1a4c33f5383800a11140ad80bf02ca52bc9c1415b81a6034406680050e9e) (ReplayFast.packedGroup 6 0x16820b2c57f099612b43ea816503fa3c1c78183ed08e6122c707848180824b6a0fec57f29f905962bf800529fa379204dc2d100b202ec002872b0e5205944728e831bb23a1473780f501d2026c2fb80d5195e01fc79f85cb1d12129c23685b912890596168800d01764eb40b285f70d1e32bc2f6860b03fa3b347958e9f1e663d0402981c7095e08e4074813283fb1cac65785cb08420b4402c800503fa4e4ca74857f01ea0e547938e9b124a03520fec72b195e172c1688059000a32741ca8de51e0e3a5c07a85b912c603520b2c00d0176133404d80d90356059474f80e91e4506ae79380e91d3505961ca872b0b9615fc64981ab09be3a7206ccf0701d23a5a01bc0051bb603a46f7400d80b202ec9d680051bc23b8473b8ebb01ea014c06c8eeb097600dc0b281fd0182003465785b31db63b8c28883ed0636037c2138e0b0f9201049a48805259e08a43c493a71d4d00360028de101ea39dc7708ed700b23b9c2bf897301aa01c436e86d1001907f67708eeb09763aec02987590eb6211441787c5100612040fe8ee6890300146f08ee11dd612ec73b857f0b460d262da941482cb00146f08ee11dd612ec75d80531dae016405d86dd0db21b44394816501820d242ca8caf1b8a18ac771831b01be382c020934904ba0d7c3548ee906861a4c62b4349800a378407a8ee100b23b9c2bf8ec101be500a0b2c0051bc23bac25d8ebb00a603d402c87590eb6211441787c5100605946e283ed0636109c288806b002e04920b2c4bb0afe169c2888882806f3b8406c8eeb09763aec02980051bc203d473b805901764eb4749803702ca030406d8e0b00fe0354177c04101ea01649e8806d05e24faa0b2ceeb09763aec0298759108a1f140b281fd995e16cc76d851107da0c6c21341659dd612ec773857f29fd00de7498ee11dd612ec75d8053017600dc06080e91dc500de77580051bc203d401b8dc51dc610e42218ed91dd201ce022825d00e500de3ad882f10061d5c429876b09763b5c2bf80370b4d03660028de101ea016416880d9026b035400a806a81b33b8477184af05a23aec0298e771dae00146f080bb275a1b7436c86d1019a13342658ee70afe036406080df1c1601049a4825d06be189c64c83090d0d03667708edb07da39dc773857f095e00146f080f5275a1d5c3ac8853108a1f543c28473090e12242458ed91c160114056934905f604d49f840bb81760b0415f8ebe81773c7c76b409b89964f7426684ad275a030404d83e301b202eca298e7a817712b426593dd01821d644228785099a001405d8229026a379475f8f0304ba1e8c2f98f0c826b0d0464c88c10afe0d0c76640bb895a132c9ee80c10eae214c3c7876b099a03241688317061e1a9414180bb072a03867838f0308863c3206cc4ad09964f740608759108a1e1406480cd05a203647398e7f05de071c10982290be63c6418b40d9895a132c9ee80c10eb221143c2875710a61e3c3b584cd0dba1b441af80d904521c5c75f8ec51d9a15fc64c40d989964f7426680c905a20c5c18786a5050602ec1ca8ebf1e063c340e385f3042502ee138800b038e058c762857f1d9902ce42a868681371d6c41788030eae214c3b584ad1dae3b8473b8ee31dce3a4c2bf85b90b4200de288809a800b00dc070800505b20f341aa80b301b22d6473580bb098a20c206cc0b3000a145c01b40b3806e001416c83c928c202cc06c83e702fe4de409a82eb287e07f43994135800a00dc06c80690166020416c805b11720f241e683e703620354266835501c239640ce8efa81b302cc01b800505b20f341aa946116b220c40b280bb099a02da059c037000a0b641e6835528c2038473593b70a3a2d641824005806e02cc042800526d605a4015848501a62632002c00501664c1406c40b3806e02cc040816900524e44059936b069200dc002874f026a02dc0d9816502fe4de41758acb0cc20a24709416581c200143a794270cc250a209ac03726d60b744c640bba6d6038405d8135033a3a7a05dce51032639a2059c34901c202cc05d8037000a013c7398e790466059404180b905aa0a0414183c9079a07049c64165800a038405980bb006e147473b82dd07920f341e78341017a1a440b2868a82b713342fb40e1806e0384778815b0902145e28b8068890319dc01b8ef10902056e070808502b605a4015848501a615ea0adc0e106924c1401b8005009e1b643688e731cfe39e411982b902b602dc003862b097e17f4a5a889b282103860708139006e0b641e683550286387a33bc03716b23882240c2d9079a0d5400281391c9d038601b86dd0da21204070936b105617ee1b1947481c3038c0708037000a36e47374481806e1b743688481056a0f342fd936b06c517ee01b80051ce60ae49d88e78890300dc240808102d200a49c885fb069200dc002874f009e017c33f80b7000e06cc25f84bb0d0219ec33b941304662a5413593f88cff17ec2568481006e4dac1a482dd0d1e547c34545fb890200dc2bd82d50bf601ec03e8ee08bf700143a78349006e12042bd82d505ba06cc05b9441159619849da8ec48af74dac4c6803689030d240028e791d0639cc24084af1d09120611980051d0601f401b804f018250443ac851d1cee211416e8785280e0f321a4c037000a1b7436882cf16b20f341b1936b2885)) (q (ReplayFast.packedGroup 6 0x7c36e86d10a2d026e0028ddf1bde37746e882c50076122c06f8063a8ce0262006c6d90da200340448165032e065424c8f051d7e3b5c7878e5b195e19843158f0300c617f40ac8cac8113026c73d819b017e0224727409b832e065424c8e5b011332bc0ad400d81764eb400286dd0da200341b3809b02ca045409580891bca3c1475f8f0f1cb603d4330834701fa014c0028de5084201746088c4502ae53a44fe84c90b6635cc288811f0eca20bc3c3871702ab08a403640898dba1b441b3839501123b14730834b1825022636e86d106ce02ec210839502aa03d4044831b86860d2217ec57f29ee0d2c7664089872a23cc47a8c0b182211bc2bf81c90cc211c407e8ed11e86290c0e385b30a22054c08f87650ec620bc422873d0f261db4008827102ba00c4044828302d602a470e412b822a026c36e86d1001a0d9c36c862b02563c1475f8f031e1e396c2fe866127fd04ae368809b0db218ac08a81650dba00341b3839502563b147308f2f0bea0d2c607412b822a026c0b283950dba1b4400683670256055417e80f500ae1b4436d85af0b6614f42e2806b008235cca178a1085fb0e540aa831b05fa302a18dc6d10db218ac18d8349868a395218dc34b1cbe39b40e4839285fb032406886d10db218ac39587291822303c330846d1da23c9460385f3094e3d1402082f784ba01b20aac0051bbe375ca6f8df682570e5436e86d106ce1b6c2a082f70afe11ac7a141158136059436e86d1001a0d9c05d8ed71dc23aec72b8eeb069612ec08a8421025613242d9851102a613242d985290b5e00146f080f500ae1cac36c86d10e523b8c06f8e0b00fe0104703815509424d04177c06d04ba188a0aac04100fe03d405680ab05e236ba095d4e71891045636c86d11db618ac18d8c5881371b74368800d06ce0014395872905a2026c4728e7b1d0637647398e4f1d0a015c07a834b0256132c06a807f022a3cfa095ce731c9e0d2c36886db02b639fc2a082fd1d11026e16886dd0da200341b3872b0e52026c0aa805d0842132c347860b0256381c2d9807f0a52129c1778f071e1a116478442ef872a23d4490892d123a11b4460412b85a21b7436883670e561ca409580f501aa01fc25382ef1e0a53a478389431c1d0bbe1ca88f5124224b448e94f708da0d2c76241558dba1b441b380bb275a1b6c0ad8541025605547828ebf1e063c2c72d851b0afe0d1c61d41558db61b440ad85410bee0e540aa82f729ee0bbc7628f1b1e560d2c28d8c0885ef302c647811d06863952177c72b0e5253dc2bf8ecd069630442368c070902129a0aac4ad27ba1cac2e58c9d29ee055407e8ec51e363cac0d58d5482ab12b42bf94f71d9a3a7c79180fd069603a460680c10eae214c3b581a702b904ae36e86d106ce00146ef8dd71bca4e4c0aa409b85a21b743688367000a1cac3948de11dae3b8475d8e5700ae03d41a5809b0996035403f890d11fa0456253846d11ed026e72b86d10db6056c76d85411dce146c2bf8c3a801b003404d81650256045407a8349001a026c0b28115090a32bc210812b01ea016428e8f051d2e53a478782f70cc203549e882ef146a05bc707457d9e163a5c39585cb1e0e15ee2dc8d688a3b32bc2108165072a1474a7c89bb278d14761ca8caf084203d402c8ea329ea248406a93d105de28240b78e1c890b04ac07a848506930d2407a80590dba1b441af81230046005c06a82f5268d121636886d90c5604ac07a84850a3a3c12242c6d10db218ac1ca84851d8a3c6c7898f2e890b1cac24285af0b6614ac2e64485872a53140fe8f4282cb533c47241158192026c006872b025604542428165099214b42e4941482cb04ac24280c900b202ec36e86d90da218ac0b285a925ba06fc0b58d73079e4d1c1af825d0612048c07c857b1e0a3b1479788c1072a4b14607457b8da21b64315857b1d7e3c1c7878f0d258a19843498daa8af70e54a3494c509bf0d0c7684115801a026c25680bb275a137c65793dd022a3c147628f1b03563cbc0608759108a1e1446093de822b1b4404d86d9275a003409584df195e18ac2ca80c90176045428ecebf1e063c3c2fe866100c632b40ab93d1147d045608a83950a3a0ef49a1451d872a4f74a7c84ad00b21b743688ea301d203043ab88530ed64d840ae80f90a2f0d7c09144df89be3c1479583951375137e39585cb09be3c2ca7c8f4289bf15fc76094fd1d2e3c3c2dc86611ad105960b28f05072a15f20b2c1651e163d0c1ca846b8cc211aa0b2c57f29fa018c3308f0e8257001436c86d11bbe37946f68df7072a198464b9393195e18ac1c98de88137003402c800505a2026c07b812b0bee0354657801509be05946ec44df81ee4f4a0b2c00527262a4c6f2412b813603dc1688059000a1b7436c86d1099604ac6ec834906be048c00b934704ba137a095c4cb099a026c07b800d00b202ec00286c90dba1b440b2812b1e163b346f9839506920f3c1af8123068603e4a348e490676042c5c34165a7ba03dc02c80050dba1b446f68f051d8a0d240b2835f11821ee40918845002e1e149a382290e2d0d269e892e682cb0f3c46094928257132c9ee84ad013603dc00680bb275a15fc0b288530eae2004060812b090a14441a485a089bf0c243138686890b01643e5412b8afe12b402c80050dba1b446f784df0256) (q (ReplayFast.packedGroup 6 0x3bbc0cb807908ea035426684cb27ba17d46bc857f1e462d6c2d3c0eb07aa4d9a242c12b05ae020c14081cf04fa0a0c0068eef032e01e42428ec51de63ac474d805304560f64073847526cd1216006812b0e52020c16b827d0502073c15981c1003e0a0c777819700f2001423a8485099a0354076873b1bc512161f28eef032e01e439587650e7603b406a84cb0b964f742d38ec91d22121476645a780f2065c77785a70eb221143c2875510a21e74a5185ed0d0e1a442fb8e9f1d6a039c11594868e7700146ef8ddb27121cec02983d926cd1d963958e951df615fc2e58ac91de91d8e74894bb1c111d3e326806c8e7b00341f285168257003436e86d102563bcc770839506be0f8446083d518091bfe00292d91bd91b6e7708ef30e525462340c1af142a284c3bd846f19c519fe3ad80c08beb17dc77d43938e561ca4157818707260e542fa867f0afe3a7ca5d8e188cff31a459183d9051238122face951c1a3bec0b7857f14110e4e7698e0b1d263b9c0b783d90afe284a0acc0051bc2378c6ed9393072a372a095c00d072604ac75d839502b2120475e8ebb1d921cac39482af094e38242458289163d04ae006839302b204ac24085f48cf712bca0545f5899a16cc28885af0b8a1654777872b0e520abc25385f5072a19ec77a8e1505122cac591846d163d19ee257867b1c1a385c07581531c021104a06467b872a03cc02b848b163e0a2414687d71d5117d67778ed31c163b8c77280dd095e3a942208eda8257014c7778197025617d41ca81c70bee3ccc25780f300f23bec07580c10eae214c3b5878f04e20a0c9f5816b1c9219de07d815c8beb17dc773412b8e561ca415784a702560e5433b85f51dea3ccc144857f164519de70c85f78afe35e22fac48b163e31ec144857f1df504ae7058ee71dc615fc0954159801a0e4c02b896702b105860768053032e01e428b8395038e169c3ab88530ed61e3c138828327d614740b5816102ba03f4a7b45a78b463bd474e8f3301ce51e22d1c4af018203ac0748e948a3b03b4a0045178e56172c7698e931dce3b8c242c3d90afe16e46674159801a0f9439586dd0da21ca4253818702b21334044c5af0b66173429583670111056639482af0e56172c242839502b215fc5048c7b192631a4591809303523812242c72b0b963b4c7058e931dce3b8c24583d90b7232fa1c9ceef032e01e40028ddf1bde37846f1805301d612bc1ca81c701821d5c3ad8853105e1dac3c787bb04e20a0c14482851ba2377403f8047072603bc6ea80a901f605ac0ae4393872a065c002872b1bb602fc1ec84cd0b5e16cca4985cd069614ac6eb42fd9e0e3c1439587291c1e129c0c3848b02de287a177c01900d90b8e39486a91e6e38747a2848b25fd0456330947281131cac39484a7030e0b8c1ca808905de0d2c7648e91022a3822177ce511cca045470042e39dc63a4c75d8e0b1cae122c0b7834b13e5056670c8e9f1e6604560b7848b140902fe39585cb000a4e4c6f98def1bb6026e2dc8c9281133044605846d180d0036002872b0e520034041829d05960a0400c801f0112026c7418dd91ce63a34701834905de3a142538e8b091617c468e409b8112003404182cb0502007c00287290136379478780bf0842381c1a494e91e0e1aa478686931afd02fe00682690136506414d8eab00763afc029808928b63c1403c94af01060b2c14081c11e060fb405f8e5b01fa0654008873510a61d5c06080df1e0d026e03c8089001a020c1658281003e006413e8283053a0a6c13486dd0da21ca40cb81150842381c04d80bf06ce0bbc1a486a902b23cb47628f2f1e4e1a4c2f88db282b31ca4354872b094e0564171839305fa0d2c6bf8ec90d263b3a1c9c39318be19d463142e39da20d2c171434981ea007c00c82f685df03d436c86d105dd0b8e79b94ab29ea122c611409b800a37b40028df70976377c029809a822b0224a57800d053a1cac36e86d90da21ca49f4862b017e0d9c08a8595094e0b8c6e68ec51cc23cbc2fa8f271c260d2c6218c55181e309c06f838f02a613a496342e38e521cac14e84a701060b2c13e828305021b4436c862b27ba070413482e3090a0d24394872b094e0d2c7328e011cbe122c2fe8d1c890b0a7413483930a2e50cc2428ec887270e4c62145178bfa3c747088485891630ba1c9cc5508da309a171c0791cda3cdca55948f1e4a03f41c94115801a020c1658281003e0a6c14e827d0506022403c8197022a03d426780d4822b4fa49ee8114817f003404182cb017e0a02044c00d01060b2c140829d0e561b7436887290db6129c17184cd099602247448e7f1cf63a0c7398e851c0602fc24583671c9e15041a5851b1841022600682e309961334394872b053a129c04182cb050209a436886db01123c1478394191e163c0c05f848b0afe396c2a0846b8a3633fa171c08305960a0400f94a10d15022603c8089001a020c165827d05060a0414e829b27ba056c9e78115017e11ac7628e611e363c9c7098f2b058a0d2c07e851b01be0b8a235c15b0da21b741b385f701924f7403c829d01060b2c14081c1003e006413e82830536056407e846b0afe4e3c64c446b9e663c8475a8e1907270fb401d848b01be026400894ef0ea10566394872b094e53dc7328e010257122c6824115800a026c6f640bf8052) (ReplayFast.packedGroup 6 0xd2607a825128c2016c74980db15e2382a17bc00d28c24eb404480e1067a03d40cb94e500b61ca41a48395069a1aa424c865d09920bdc308801b086119769f480c100aa24ac3308f2489330e5407a8251059a016c3ab875b10a620bc3c787bb08ea0c3c141827528be07040e282210e9e010c3308eb888eb0e5407a8251032e0b3402d83cf0606524ca6b83410e9e0064676434984a25184166805b0e523b8c23a8edb069a1aa41a48611044111d607a825128c2016c21c865c869b03d412882cd07c60c5a19ed461000a37dca7c8de081c3022400682cd099a02fc34586a501c200341668089099a1a2c35280bf067a3c9c78d84431e590cf600682cd0112133434586a5017e19cca3093ad067a094407a83e3061e11d41ca8677069a12643408e9c893303d4128805b15e212621a6c39505820a0c1e8819701821d5c429876b0f1e09d4a2f800b000607140b1846d00c619ec1a686819d32110c750467b9d660a8c70a4677899a219ca6d434d872a0b041e881970d220d3406087550eae214442987e30ed61e3c13a945f0016058c0ae846d03524b7a23ad46108ea3b8a32ed34d1db1168e24c8e9d01be381224cc0e901b638521e8c4b71e2d0d3616080f504a2065c02d80c10eb620bc3dd949306820bbc676433d800a37bc6f482df888637d2044c0891e0a3c2c2bf8f0b1d2e0d347834089801a51840448e9b1dc20e541f183d718ed0226006946101120f8c19e8e9f1dce0e541eb82de867b15fca7e8e9307ae335214ad42504ed022624c800d059a51849d686c90da2022407a80bf04e20a5419e825107c60c3c18b82830d4a1c5424283d101d23a4c74f83950afe326c63483851519121674e8f331dc615fc1ca83d718d10f46060875710a61e3c3b583d11e82110c79043d18afe0f4423acedb08863ba21e8c39528be002c0b1433d85820cf47738ee30afe0d3214ac2cd095a12dca7542718e56172c02a8edb1e423c7474c83950b72248a05fc4cb1e61026e7538eb51d1e0e542bf809a811300146f08395017d00360448e73001a39ec73c86dd0da20f8436d412b81064b0a044c00d011204ac1f0800504e23792095c0891d7e003477682b900a63c1403c8e97031a039c0958f0f28b603043aa88510f3a0f6c1188b1705d904ae7768e9701ce06341f28ebf0572014c03c83db04620a547858f071dda3a5c07385a30eaa1d6442888450f3a1f1409582ec852b01e425c857f26ce24d46348cd3050609ac9618ed6825712bc26686910d321a1478685ed0c1616cc781851127a902260068005011204ac6f683e104e303cc02b934f037104ae095800d0e52022435686dd0da20f841388475052a0d7c1ea8cef0d2e19ec764429584d20f84394872b0dba1b4438e8ebd1b8e0d7c6bc8343183a2fec1e8846d0e4e217441e8799185e129c04382951826121458d4475801a04ac04483e104e21b74368847506be04543408eba822b0e5408a44df9dc638541ca828907aa2c72138ceef032e01e477f8ed11e6e014c25780eb01821d5c3ac8853108a1dac3c7878504e2020c26f83d504624d8c32e820c84e300146fb80f3032e01e4775946b038e09c414182891c3a4fac0b586771c991bfe0028de11bde0e543308c4c8db70d7c340c3d50cf70d0c60e45f78cea35da2fac3d51839121664c81571402029c61743118366518ca3942df98d231c42bf81618cc23d0a044c00d07ca00140448ded1de63a6c1ec94471d361cac70981870909054e36d804101da1bfa044c00d07ca04ac04482df062205840a983d51d221b7436885f5195e0d9c728834b183917d67518e910db21b443158e990bfa339a0a9ceef000a054ca238dde82a717d4a23819700f2039c02984bb01821d6442287c507b200142fb85b30a22054c6eb8caf27ae37a22fbc083000a034c13e8283273517d600294471bed05862ca8eef032e01e4395818702c2034c2d785b30b6a14442fa8e911d465204702805301ba03040a987591ca2211465787c527ae3a622fac19700f20f6407385f51c1205bc43986808beb065c03c80530d0205bc70e84bb02a603047008759281a21141f685fd0f8a109a188c00d07ca0c44a2380051bb64e4ca56431187ca1cac0c383110bee3a7a188c3d90bee121470c42df9dde00146f18ebd1d2a0c4477f85f71df6511c16f43bd80a6528a16fc053032e01e470680db01821d6442287c502c2034c2d9851102a6396465793d882c3020c394937304f9022600683e502563bbc0cb80790e520b7c23a816103fa015c044807f01da035426486ad27ba16041ca83bd0cf61d5c429878f0bea071ca7c8ed08beb03b4020827104ee0a143308eb91d460f649668c730b4f1a647a245819dd63a4c77183d90d2e33ba044c00d02560f9423a872b0e520abc0c385810ec6003409583e508ea1cac0c3858102c21b743688089038e014c1ca8eef032e01e426485a710a61d5c2d183bd877a3c722d3c39500f21e3ca7c8271051238722c0ce931c160f64242c16f143107f60028df71bc2376c33083950b01058600683e50e7a0e4c0ac8eef02c207f476644758366518c65a412b801a3bbc0cb80790e5204ac04182d704fa0a04141801f039e0acc24280ef08ea03542fa84cb1d8a3bcc7588f2727ba08ac2d345f58e520034095808305ae09f414081cf05661214077801f0506)))) (q (q (ReplayFast.packedGroup 6 0x22e40b4802903160cec0538204816b003405a815883571cac39484a6816b00340a980570e5622e49a4818a80df0f949b586dd0da20d9c03e8229029e02d464c846f08e24dac0378eef032202040b480f903563a447478e230696070c01e820d00221cfc3c441ab83363bbc9b5806f0356039c1ec93670506515c0968e25050a38b20d5c12d1c6106469b58e511cb2394c0c880e707b24d9c141828528ae395a0b0d46100aa24e472f80bf039105669b58115800a375c6ed812d1ba903861448b4080c700340a78063022a2e4412880e0822b018c02d800d26d6020436e86d102d200a499e40e180c651840028ded1bc203843308df680d705847734063801a01ac03140bb8056005c20e406ba6d602040b480bb002e007407b806a81b3045464c40bb800a375c0988dd480c700349b5806f029e001403187971bca3c1475f8e97031e01f40ac822904ae09747558f0d068e070c05d826928ae0b2ca0c82ff01b602cca578f0f28b617c409940bb80fa3afc05d8ed70e2e1e24402875d1e0e0364a4f4159800a05646f2408981123262031c00d26d61b74368836700c603d40a992d882b3054c07a937e82a702043958cea811311b40448345185d04562368c2e8137010c96740899caa39441eb8343182901be02880531ca9018e0a7884926d602040028ddf1bda376c6eb8053058a01f40c8834b00da37dc25d86611bc2515c14d829d050637746e880db0076018c2368c4880db01f4029800505a237bc01b84af01821d64422878500da084c0e081c705023782036c2d1000a17b4343868f0d4a132c6fa85f31bd100360028729001a51840368e7b1d06376473b8165017e39fc25b806f1cf2022404d824d07c239c415683d5050a2d0204dc00502a63762044ce79017e39fc02a8e7b28c239dc16080051bb24eb4737819101ce0f640448229049a51249b34089a8c239ec73781911cee0b0473c80e707b20f940028dd9273239e405f8e7f00aa0b6ca308e77275a1ca473882ad050a294ca16823f0c1a3a2a037c06d001a51840b280bf1cfe026c74284431d1501b60069461000a1b2436e86d10e5201b40448de51e0a3b5c08a8eed02b20954126871507c23aac1568339050a06ac2bf8f0b05c63c3c330806e83572bec5b0837b16690566044800d00da04540028de502a7016c1f08270822b00140d58de481130034a3086c90dba1b44394808902a60e540fe815904aa093438a83e1055a0ce416f81150d620b8c0d986c90da21c541ea8c7507022e5a0d9cefd03663bfc77a869319650b8e16d943685bf3bcc1718eb0822b1b743648339072a0b7c08a8eb505c70f541428b1c85bf3bec08ac57f022907f6036800d00b605640fe8271a5ce35cc9a341fd81120f820acc153072a02240069461000a378c0ac83e103fa0f5463441fd800a0c149c94159800a378c6f687291bee1ab437f4153801a51840448519032e01b49d680050e5237847698ee102a608a412683e1055a0f542408e0b0e6603745bf8b35115e11bc9b3415381120034a30806d07c200146f081531ae64b9a0a9c00528c2378407993ae8113003403681590112054c0d5c25101ee016c0384153800a37b4a7c8df6811301b407b800d28c2016c0028de104a22bc400694611c1600146f08ee100da1cac36486dd0e52054c7538339011235cc0228e2d1db212a40b98335091a276a0acc00d00da03840ac804101110566128809b01ee0b34a30805b0e52054c15883130112006400a8221289a03520a9c25100b64e5208acc6919360dec5ce40e1817e00146f48def05be026e166860d28e1022612880f7275d01be78794611dae3bb40028de50e52095412686ab1e1a3aac1568695050a2dea036c06d1e0a0034a308ed7275a02240378f0f0cc23a5c77683e50e521ab4783869707b633a2037c13b1d2e063477680e728c2146405f8f0300aa03043ad882f10063b5c6e4872b0e3a3c1c6df84cd0b963c2c2bf85b90afa324c2d0866307220e5c28a406d81120f940069461000a01b46f681531d3501b6036800d01120f94070946100b606ac1ca809b0bf24fb4006946101120f9403681ab072a1cac39484a700de247c495846d123501be394800d28c202241f280e100de093415686c90da2095438a822900da06ac1ca81970a324eb40fe815904360c4408a85a709bd07f6394872b094e5314171406f801a02241f280e128c201b40d583950136016c03741ab8e521ab42c08ed282b305640d58e9501ba38120d5c0e701b638320acc0c10eaa21443a681591d2a3aa4706816f00760a3404a41598e664d9204dc72b0e5201046b98045285e12a45048a0d08da2812036c00d05b602241f280e128c214649d6805b0e5236fc06484cd0726145c3b2804101361a1c358825500d9026e39585cb28c202fc13883d1032e016c03682290436093464c8485013615fc075828527664d9a070d461000a378c0ac830503f902260448f05001a518476b80e11e1e19840028de501ea094474b805b15e20bf2044c08905ee11d40028ded01ea003412880e11e5e5184770819729ca0b349d68729069a3c9c0d586a9096a030419e834888eb014402a94a6869303d412882cd0eae1d6c429882f0f1e1eeca2f847528f50cf6a308ee1000a37b402d81c1038a088475880430e9d0bde070800d067a0bdc1a494f91191) (q (ReplayFast.packedGroup 6 0x9c6077807f072a02fc0b580ab015206ec337858b0e621bcc3788e3b14522e8a0fec00100c63f2c02c812921be06460a2921d0a5a4854222921a82c303bc03f80ab01524afc0dd408981f2005c1ca807b057601fc13b80bf0f1e05ac42980a90f3e2252000c0630002464c04491fe813301640914089a4560b1403c81c7072a09dc3c788530f6e065c04c83430112524a04cc0590322048c0b580f9017d0006031800102c202640d9d1ad0282439a0b0c2bb00f6071c04c93fd02c241bc8c1828904e61e3c429879f046206ca0e4c1c902de05b482341c9a0fa05cc86541b3857606ca0b0c1c700f6014c15d839504ee1e444228785068605820d9c0e707b20b920d5c289050a420205fc07b032e0e5405f815c83230f849734001857647e48c5807b032e0e5404c91ab01ce4ff4843828902de09d43ca88050ea61dc4000417fa7861e3a04cc0590246005c02c92f080c7018c04c914b026243da04cc099232647fc915914500f2065c1ca82c5038e0d2c13b81658f1e214c3db83c081330aeca23817f02ca464489e908900f2065c1a5809923aa05a409b91ac82d3010c96d409981ba014c0e1822b052200ec10687890f022014428875d0ea61e74060809905d213449214165857601ec0e3816902ca4482000c095000205720b4c1c700f6014c15d834b03220d2c0e3807b00a60aec1ca816904ed0646837828904e605a60b4879082ff0aec8fc918b2262421c03d8197072a03f414482750f2a20143b8815d02e6437a0b4c8450f0a05820b2c39504ee1e44422878500a60aec035816184621c5a0adc02d0409056600e802b0861055603d807f04ee09d40e2828316f247320a9c12f21bd04ee2e281ba81c3017421b40bf84ee02d6a1c876e80c7018c05f806b016a3f2c09c913081b320143de40b5816602d47f38139228902d61ea80b5227a04e47ee40b5858a014c0cb9493016a1c5a059c231016502fe7fa8139229502d63c288450f7102ce11b8fe681130f541eb91ae80d70d0c1a2913080c73e8c09c91208063003436e86d100624dac2fd4031801a0b3c1e6800d059e22dc1e4806301ea00c404180b928760bec177403180c600345ac872b00d6061c01888e51afa32d40ab8a4680d7003436886dd06c622dc28e800d059e03d4020938f079100c600686d10dba0d8c5ac872b0db21ca40c38031195e056c31580b702ca198475d8e931c163b6c0b785fd146611b42538a1c80631cac0068b59030e1ca40188e6f1d12380c2538e850b9616e4245942f143500c6395800d16b2061c16783c9006201ac0448e9e80d71cac0c3806b011315fca17887c80d70334773806b01123862018c00d16b21df403180f5116e0b3c03e80d5095a00c47488e9f1d26381402982bf0afe19849b684cb0b463a7474c80c109160fb43af847300db1efc3ec4031801a018c16786d1079222dc1a086d9006201b4184825d0166188c05b85f71afd01b6006806301ea1cac5ac81870e5201b4a178a0904d6273404d82b080db3aec705816f137208e41168ee927763a9a018c2cf01ea03542568b590efa0f2403e857f08da3b347738e1900a60afc0b780db27ea26dc018815480c7003416783c916b200143958dd91bb6377c031829b053a02e46ee81871ba20bec116816f1385018e0028ddf00a637640068b591bb6063416783c9116e0d0403e8de1057e018c05a807f01e201b406a80b7095a02fc70380371bd203049ce93de817f00340028b59272600146f98ddb0e5637bc2e5857a816b00345ac80051bb637643958729030e37440b78def094e122c50f4063800a37846ec8ddb031a1cac031866100fe03346fb81871ba20226345816f060621c4434406f8e9a21443b44063800a377c6f082bf0cc201b46fb400d80de018c77983e10dba1b44006936b06c23984a4285f51e0901be006814f0dba1b449b583611092018c040800500fa01bc0bf88b902d205ac014801d01121e5c6f28eed1c1e38cc02880f301ba00e405a94611dae19841448f0f012a0b6c05f813b0ea203541138f03108a13342f687c526b63c2a05ac00d00de05fc0448e0f117238cc01c814f0f2e01440318eed000a37940408169005205ac03e86dd0da24dac1b087291d7e0d1c11880b501b23b5ca2b8281287a0b5c12d8f0f0d563c3434a8c6281b30ae406e871705124c4205ac08900c63bb4118800d029e1e5c1a3806f02fe1b74368936b06c221240d58a7f08da29ea044c00d26d6018c1f0806f02fe053c36e86d106c2212405a80d90e561ca41a2808881b31ca4a3082af1cb2380472b83d501c102d6006814f0dba1b449b583611092018c1f0806f02fe1cac394831b0113129c06c406f80fa00340a786dd0da24dac1b0884900c60f840ac80b5045201bc3cb8e971dda01440c780891d7e518412685191dae3aac33082851e1e04ec9df408987b6053c3cb818f00a201f442483470572305c602846f277e0a0c13594571dad01be05a8229001a018c0ac807d029e1b74368936b06c221241f08c9908de01bca30824d0a32022428c814f0dba1b449b5836110920f849d181b3033601441a28152811301f49b58e511cb206441ec816080df003436e86d126d60d8403183e1016a0564044806e836704c4711415381ce0f649b38c0504d604b47164089a6d6053c424808902a6020439586c90dba) (ReplayFast.packedGroup 6 0x17cc924923f09960eea0c8c23107b20ae4029820d0f0e081c9c0850f0f621e740d781910ea91d8e15c822b01ba00ec148875a8ec304fc118800d000204fc1ae81fd21120d0408480f30ebb1d748ea875f80864b623aec0dd057200ec0e18291041a1e0c9c094230f3a0254172816b079e4b9a1aec13f057207f400680010682071c1ae906f05121d74139435d838e0ae41ae875d8f223974118820c89a739740e5435d84ee09cc1ca8289212507f609f944706ba493c0fe919286bb511c1ae810982123f721ddc52d06910d7609f9447001a00041ae8ff506cb050c87b435d868202cc0e382b903961e0c5af8277072a3e8c13ac14321790646269924282ab03ec05f415386ba1b5c1b2413f801a00041a0918b241247e48ff8395058204fc843828904ea1e4ca3f83d509a104fe90491f923fe00340008341288e3f2c09f90df23160e540cb815301de0b040dc8155079e05763c9947f0775054e8c580fb02a644c4071804f032e0b041ca807902d605749bd819128ca0494256802b067a48542d984bd088a488a044c2b70111056e00d815a8eb701dc9e2413380a604ca3acc0531365183e02e860e817b0ae405e40bf858202fa3abc07b28bd1d5615d94868ea701549ef474f89724d6a39fc62d25f91cf62c993068e7701dc5244739857e4fea39bc00527251cd69b593d08e67031c9be472788b64bca38ec005259519a638f86688ccf1c7c33346658e3e19922c1c7210b05179e37485e68bd31ba42f4415d80f20572106c053041909ce03d827282bf01e40af416380f2058a04ac0770129109e02a84268427014c109420f80a6083a108c0530421047e028811e88e701f4239447780fa11da04bc077012d0cde376833689fb1bac27e45018dd6140227fc6eb09fd13ee37584fa84ef01ec13b447980fa11e21ccc7230731161e3908586873f1c8c1cf439d8e460e721cdc723073513e637584f884eb01ec13a45eb8dd217aa2f1c6e90bc5179637485e48e33212c410471790961fd238ac84b0f9d1bfe42588168db721643b94011908a0042364c8450efd1b1642287608d032144a5e467b8f821ed233cc7c10f5919de3e0879a8cc71f043bc465d9022203a2fdc8110fed17e640887ee8bef20443f045f590221f4a2d3c8110eed168e41e88288b4320f43ef4585907a1f422c0c83d103115f643188228af7218c40f451d8f7e20ca28cc7bf0fc9145e41788028a2b20bc3d7450f905e1dea26fc85309bd143643087268a17217c393450990ba1c9a283c8430d89004639c801089bf1cd400844d1872a065c16083ba8397014c0e5449981da01049bf448580b633b2241c7210b0911fe2c8932088eb1c14999427b810609ea21bc083261510d637792e0816301fc05840ad80fe02b210fc05b043d10ce042847e88630214241422780b6089a111c05b0445088602d8220844b016c112428181060a0213cc08304f109f6041827c84ff020c13f442f8de21422211c05d086104a602c812880e3015c03840ab80fe02aa054c07f015102be03f80ae824f0164093412580b204921f2c6f10a1d0f46378850a87731bc428343978de2143219dc6f306750cfe379833e87271bbc38a43918dde1c620b3c08102cd0d3602e84328693017421a433d80ba10ba018c46900610ce62588e1a86370fdc9754311808a4b6a182c05b256d0bf60028df285ef00146f842ef800a37ba171c0051bcd0b7e0028de2853b00146f0429b800a377a138c0051bb9067e0028dda828b00146eb4123800a3752060c0051ba102d60028dd880c700146f24035800a37d2000c06300024824927919724660ae403c81c7006a46d407380b521260a2411883db011102d601a91b527fa05247fa40898e6e09ca01ad233038e465c03c924f057243dc01a909301ba0a2401c817326dd00d687b919701123fd4927923300b204a401a819924ee14ac0a29274806b00d411980e301f6071c03c82b900a6051493a852d0a5649a40609276811303bc9ed400180c600040448271016a067a084c14321cd030625e80c102661d5c42987350846004205ac2bb00b201ec05a90bd23163e8c837803500a6071c0718233051209cc3c8878f0f2a211442988050f0a1e7c3a9871705ca025408483b9024600ac14d40b580f60aec0cb8395016a071c13b8791108a0a7205ac07b210e437c14480fb02e609d405a815c811300040448271a32647fc0fed22b00f20e5416281c703f9022600080630112067e7ee805921ce04a40cf81452489067e296923f088a490a044c00100c6067c04441fd84ee1e444228270811307f40448fa30292460a044c05901120aec03d81c7072a09dc3c788530eae1e4442287850e72065c02980fb017e05b47d480e3046600d406087a3002212b42f683e9084610c48e04089857601ec0e3839504ee1e3c429879f0eae1e444228785032e014c02c8f732196038c11983d901821e8ca4384ad0bda1a4433c910f0d1a031c044812283fb3f2c09fd1ab027e437a0cfc00100c6067c0fe429d857609c63c28053068602cc38b419f838e01ec15d8059024604a40148017005603e408082711d023e8c85e80e3046600d40cf829b04e60cec1418285040a46120cfc19f234614d4295919d0892468214dc1c700a601ec3c8878f108a214c39c87850eae00443d180c1084617b425684312339))) (q (ReplayFast.packedGroup 6 0x48ec3aa908902e6123c04b87510d8a1b2400880330225002e0aa80610016055406d80d727960a52005c165057e00040058fa3217a026c1fd400b80022d640aa800102ca002c06f82bf02ba026c05f9081045a1eba05fc00102ca057404d81ab02d60cfc05f41ab8f1e4b9a0aac1af02aa05240d542758c26186437241af82aa09d40008165035e0552240c5db0dc90d962c79330835f2d6415f87ad06c905560aa81af0529101e2c88730852b1de47d441af800205940d79183028242f20d7c09b01ea0afc9e581c9035e1d8486c8141235106be823814120f9057615f81c71fea1e6c1ca819706860e0c0ae4155800203dc0b281c700a6002c0d78fa31ee604c40a38f8f2036016414a816b02aa0f7428e8768852b03dc09d81b9203a0f740cc84b3052a3fd20d7c00102ca0afc04d81af217a0fee8c28335045a1204188906f2332126412e833f0bc246920d7c0010136059407b840707f606bc1ee876887f70fec00040bf8002126412e82290136059415f81c709a603ec05f91e124f20cd4188925f0bc317845f74407813603dc1fd8785035f0afc3d787a3080e424c0d791e0880f071c116873887f703dc9e5400b81ee0afc80c919f221a026c8f6803d045a002c2408283212e0c44a188041080e0604056927309420b3c1ee866b062906461fd83f90dc905960c88164852b01ec16083950529064686f8191028246aa0c8c0010136473486f918b038a03d43aa9087032248241ee87648f5b08dc3d644d3838e134c87b40db8f6a036c07490968f6b41f406f91c48f5f1eb487b9093090247823d6c1c709a505567fa81551ee51e8e11690d88f1f1e3ca18479b838e3fd4269c3950686134c13b477f8996108a3b5c32526051ce6840819121b119f60c087308a3b0f746f59417059e0afc03f877f01aa3ee4256822d0ed6066480e80890992408480685fd0e722674141878b062a1474348867c8f33005496c476b857e071c03d805327ca39743b5479785a21a94189479584524dfa3c9c34303951e4602c80d48f1f0bec24c415d82ba09da3c4c58f0e611dfe1ee82cf01e24bdc02382a30efd1e161ee81b88f0303d496c4481807212023bfc0ad062a06043aec66b0e611d5607a93ca880f071416080fb007a02fc3aa800a800300048c984071fce050c8764407880e511c3ae4407a456511c8468407235e05048764407a3fe0afc20392da8efb17b4211475da11a037c92b4481851a002a203c04321da476c0d7c1730ec100060d78001021206cc240908901e608c4203913d0eba03cc1a0877b8132005c96c44078262439a1ccc74b07310d66266809483db0d641a886e481130b749724033880e07b2000c1af057201ec0e380010512037413987911cba08c40448371039500060d7803320de08c43bd80010292511c7d1477b81de42f40a193cb1f4500ce019877b0282411a3bdc033288e05243bcc1411ee5145628a87868ec30a343b04777863a0e623b9c48f012d1dc62c7842e835f462c0d791f88edf14d419e476d87de10623b3c02d0835000600091828e9b0744100473b8dde1cc209fc2b90be21a5497d820e812b0b743464033835e08c4000c13f000206bc0e382b70ece0a24019941b04e500ce3a680e3051200cc39d80950eb605cc26b910c8ed708341a083c48ecf050c8234765837e1d9c0dc413f800204fc0d5c143219504fe00081af028604fa0b0c1d1040904fe07780e3000a38ec3b790d9008e05840c08731071e43fc228910c800306bc0e382b700f6000409f907d051203743b5413f8356035c06e8f5b0ebe420409f90468357071c15b807b03561d947ad41ab81e61d7c0d5476585121daa0d5c1c7056e1d940d5876c80030004a238fa88edf071c15b828503fa1db6139837109a7134c3c84001800203ac2409018800303bc000807f035e12047b9813f1f72011c3b68283015a04c47c78059090e014c15b807b20321dc41a081cb0f16081c9c085190f3a1dcc8108697096a0bb43b784e08ee70b7406a84ad099a1ec40cc901c8ee3143c04c476f8b6a0f3c0df476d838e0adc03d876b84e602243c88e5d06e208323b4c1bf0ecf16340c4476580f607f4044828921011d6e15b8be104e5143e0148101067608120d7c1af0eb6143a2fdc5fb0a0d1d6e123823d243e4c248e641af835e46ac3ad81491f951d8e1f7841c8eb706bc8d580e7288e421c0b783db00070a2415b807b0eb6000c04447618076071404a935504e51d56141816b286107f603d8285038a02220d7c2b7035e421c14480dd03fa143c11480f321be05cc01c80950e9a506c13981c5239a1666021937e83fb421c2cc91cd21be05a40fe459981ba0a2415b807b0076071413980890f221b241bc81ea8a1f09147e543bb87ea0fcc372438f808e0aa424f80ac86bb0aa439841fd82863f2a0d7d44702cb3f2c0a190de827f0adc142803d0017071419a827303d61b243c84001801a00041a0813f0016493c8c9922b05820e540cb81c702ca09da0c8c17302a9002e0fe813f001a00041a0876106ba48cc8d68153001605247ee400ba11246b41ec919102de1d8c8ea80dd032e01e476e8edf03220eec0b783d90462037415c8003001651a41c7819700f208443ac87830f0e4e04a11937b0a1e1e7404b815f035e1d542cc84db02964c7a1ddc5ed0296491498492470be2) (q (ReplayFast.packedGroup 6 0x25b446283a510be222418f81570e96267a035c36d11d9000603a89ab1232206403f8027002a066c000812d112a0aec3aa854302f61064190895112c62514273840909f201ac3f387f90b06122c238834724210c8640c8919033604b444a8027002a05ec20c8321074a22cc2d588b086430aec40c89190336000409688950eaa05ec2a1872306420e722d5c4d508120f4e908834722b10e764a084d50b7620243a28e63068e3b1a191c1e50bd50aee15d8001025a225439188b512b225341d2855706431bac03f808111564c92096c0010576066c48c8819064211d4096887a8643000415d8723064221a443f887b074a1d542a188790dd64c7c042807f004e005426e84d5110a21d4335841d09490c860cd89191032032c06181bb079a203a096c0cd0102255c2d5832080d7416c1a3908480030aec48c88190186009c00a839d00d60c8c000896310fa255c23a894f037610744b281a7021a103c863400183360214040808300020e4c06180150afe06ec1e98869025a0cfc1f3825900150f4e040807f116e210c1a3887321350c8e1e9819b01860054040882f10d2055c0dd92d906460d1c421482f84d6030c0dd882f11150f4e06188bb03762182035c8990b26066c48c8819019602141e6806b13420f4c4b948418ba21ba4420439d8e0a258215dc39d057511c6238905f0912416a238c48b091a456215dc2bb123105ee2c9817a857714440cd8819019a032c1e685b10575066e0658025044e066c237c70307250aee0418081057611bc1ca811d228111be8a8834724190e764b9859712f90c8e88c81491ef90c860ab82bba2460d1c8c6419b8196009410f864f044d05ee042807f004e005420e84a2811f15ac3aa4075903222440bd88af06ee01d4437408b8b16211203ac8fd02ae21941d286e70e46021403f80750106020428686770cf60e0446788c9121a09ac833839f232244741ce82930116023c191832108de11c415d819b16e523260f0833e918310442f148b7a0a60d1c83248af90be0ddc480481f8bf213e2283c5f90a0d05ee448817b10320ddc40f489b8b26129a40fc5b5074a1b9c391886f112a207c47c850b0bf2197403f8081113622ae0d081829137021403f85c31132164c47b88fd09ce216427c848f091204c482e489980fe02040c4489580fe0204331c591031105ee44883a50dce1c8c40c83770a1a198c47e815702d616d406180810376069c0bd8131223122461bb88aa908b19ac43344a9883a12a2407c82f101e0e54422488d8b021eaa440c07f01060c0c419485f80fe020442f47e38b121f8a096c86d050600540128081040a22040f490b122ee04b488d4883a17e05bc81c484580fe0204422880e90e705dc88c487190e2078c0f4889890e322440f288e08e9709ac3a54867810a01fc25348638ba61792430c87d12d209ac417c083105e21840b7817321852186417807f010640f40b6907490bf16340da818690bb11b42c148598aae215627384fa90a7214c086810b11b1214e436810f10f12146272854709f5212e135846d246644f41a591f8909301fc0408182908b210c1a5909b223205dc82946038c061b92421c07f010245e4859817720c920f628487470d351d2e391808301020e7c73a874a906719b415748318a1216042f1482f80fe020c040906722f605dc85a482b8b46199a414c919076e24fa1ccc723074a0e62411c1f50561203e03f8081100b203c40290c502e641da407c80f22f9208604d83e6903f23e42aa89009033008c04c47498e9213ea1fdc3fb10b5205e3ae84f890231b9c3888847102a1d1435d85e4901f42dc0bb9068900b05b40b7904090070b340e6824b0441200602480ac8fef2ae42058aaa873309ac1cc41dd83b6077437245b7896e0fb42138eaf08f116962db85a48feb132c1a447ef8fde3fb411b92028b3303cc2cc47ef848e08c41228fd28fcb16343f1c5670c251f86245848920851f7e87690f30cc243923ecc0ef20911f5e2bf84728fab116c228915a8fa7187411347d18cc2429a3e7c08305aa0352082c10526891f2e7cc86611f1d1f262eb870b0dc91f1e180866f01420aba0bfc2b705ca05fca284273856e071414282728f8b034c06487c1844200649bf47bf8d2e0bb2294c52909920d223c2c4c30f091ef615387bb81e202b229fc4cd0a7d1ee61d48ba68f6f2e9c1d78b308f6b0d1489947b38ba217923d7c57b10251eb640a85e48f471b5c19d479b8b121cc23c7c58907711b6e36d88088f0b0fdc21147798daa4c723b4c6ff104d107e3378417882e006c20f47658a121d863a386a08ebb17e428547558e0a4c7239cc217102a178c35f84f88d8b1c342a046ab86121aaa30cc4eb07a1184e275842e8bc31bcc398451d8fd61eca269c1b507c5126640485ba87f71fac27d43c186120f9a14ac6630a1906ce2a88710835f0c0c1f341ab86061ab205fc2fb07c101ae05f806b068e48220b2c07f01de03520aec3950781055662d94d307e24b5a08fc0510a361d3c3e3811e822716340c54109a0fa123c8de40db808202aa05fc06b229501ce07f809880c319bc254403d859e1d741894033820a059a008c0f500e5002e0ff8201064e0cea000c001001647e408481b32486004406f87552111004604d91d50386014c8c89243045a439c04d91d500f203ec01e83350622) (ReplayFast.packedGroup 6 0x1c243104cd38e3e174ca024ccf8e0618aa65fc6490c722b62659c7090c5532be1bb8b94993b163c20a8396904f209c37f886899330b2c1404c97836a044a24cc7fb0931324e1d18c76991f006c1014c7b86f233c263ac2fb056531a61c38bb2972f0e8c1d88a1093d32e5c4f445378e0a14da62ac5f91035313632287108d871b0c27d4c458cba170a621c4c70d1521fe43f94d2987717e427f4c2389ba273260bc1bb07cd3056381862098230e4c38d87050ae11cfe27986e48e4f1cfc3934c0f89e604843624c0b80961072604c5d30cd2209c37f886e980f1704403c7f9100d301626386ac97f719d46a14bef884a17fa283c5d50dfa0c742834be18e221be45ee4ba3881e4c3a5cec33d0c55282e1d183b1141506a60d489cc972f0e8c1d88a0c8ed31da42f24b91908e1c425bccb79172e0e9c4ec4b8789ba1a825c1c4dd0ec92dfe18183e0940f0e8c1d88a0696f70e8c1d883a914052de61d683a113ad0dce1b98b9493d32e8c1d389e8905f102c41747bf81d61efa2d2c4b30b4905760739384823f067408f413f85820572071c235027d000e06e8002817b038c05e4b73874e4cb24a6c44b1299058e0cc81628eaf0b043ab475385861d4a3a7c0550e9d28962578a249287164c4a14b5b8c5e1eca3e9c2db0fa51cce0788732933301e403e8e83260a39fc03d8e7728c239cca898e8d0db21b444cc498d819e016401080d129a6016c4c6800c920315a44804b358e4624ca591c04704092c7e2628c5a933317f43158998962f07a414b4865836a2192428c10f10a12bee35081a105c20f9a578c56d26392b36327846e959718b41c94ac98816178a555c6e10c4d2a4e3718362951b092ca2e4213838e084a53fca31074e324253ec589085d292637e86f91b69290e0a38f5e92c718fc31b86451b35253e22289ba8e7f253c39f4727929e409c393902c929f258c4a74a3f8c8e191456e4a358816345a519c1c3058a083206dc0ed01b528a62ec802e944b0fac2448472943f182c3bf427b83aa09ea50ec2c506861d62038c0f300e1256e4ad8a1d138a079c4e74a1d83c607944f2495b935a26f40f489ae861f03dc0dc81bf061e0c5c2c6895a8d0f073411346858d0a034c3434a1b809202a250acf77027242aa509c5470a9a28262a88d32940b011496c48b181ea22c2455c5fd115526ce02c89b3087e11148ac49fd8b1e0e5a4f9c4e709f125660e18958939b4c8c2e144df89be51924ddc9bb08a2115c95149bba516117494744df80f6071c26f44198b22184a037c0210026162420c403f807e01ba4dcc58f136f13ac1cb4973857225ca4d9c05900ae3e2c4cec4391f212536221894c92e70afc7eb47438e8613824b3c26b250d259637186d70a81258e224844508964ab24b0c1c7026510662c5841892b719b4398495984561dca4abd3a1053900c6018941692a340642468f5c929f253c22d845d254d253e950845f2545253621e900292971bcc96446298d4e196a312c6290da618924a2c945230205cc83d494582ee05b483649438cde029c255494192723d8c7a3816f1ec124e649c8f4d02e63e6a49cc17702da3d2a49ac1e90bd523fe33584328237046c47f492b8ba2178a46fc44508a2246c90748d791be017402c805711ae246c4918143125610e4496c1311f1924ae02c805702623e2a491c05d12462496222845121f9248e02e805712333dc421c8f6e91eb016402b88f491af235c46f80d10ad216c448c805900ae11147ca81311ef1247e22281430272429208dc4dd121d045e08d811716e52476222915492370084009841c9233017402c8057202604e48b248fd8e0a0e4a46bc8d711be017402b88fd2056111495248d791be23f498e805900ba14e438388d708b6144a46bc8fb0882235a486c70711692406382805d00b213ac29e451380ba016402b902b1f2a144c80948fd81a21d542d848e1827a3dfa46fc8e111bd23d647288f5028223e609b8f5e91eb0164472805711e73dfc0988f6291cb05240a181392139238606885ae91bf015c02c916d0272409246bc05d00b601648b28347243122f63838392914f004c00f866f040921e643c88a703c6079c45e48cf8606080245bc8b706da0dd444748b791260df446648b580b6016419283629167016c45982450482472a459c05b00ae3f1411e8fae8bf71bf42fd851e916309740384773857204ca07dc52d024901be06f819902e615fc3b9806f01f522be0e188ab858e083a44bc04526a52246977842281f703ec0b9815e9117076410f41638afe058a442c051033a1ec243fc4f110fb0ffc3724213857e084a43dc6f325a921de43b810b021e289243bc9e5021a2f22435c87b10d6043c43b487b821a042c46b487990f2225c0f188de90f307a40f2888e90eb0164092802301a921ce37b871090df103c434c5d30bc521962c685ca90c3102c32085e2908b154c31f8843881e1ce227bc6bf09ee17a23a5c3b30e9520e63978184905f18cc2e8880f8bc612442fb881a8e97024c24bc5090b42125a2d5c70d0a6d160e33a85d50cc90e760a4814d0b850c8633780a7055d0aee32a839283371bfc41c417b80fe020c17d81f5055501d63309204800324cc48c800100ea232c42f888b0336032c4b98157079a05ec13589a082f7020c04091870686463a096c10d10a101d6000891900ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfea2b5c56b072106ce37c81b29dd707d49814ee986520cea773c1e10bd53b961d387448eeb139c08684fb0eea2dca771c381071229a2758c0c701921a2a6fbc08100fe37da29ec1210a7a14ee758853a9dc304841b14e9d9d063a72671c42d0d06338a746c93b06f223b2076c0ed015937ce0da83c08eef3a3492883db23710dce1358776850f0a1c6f983728c37186c3724edf83620f9a76ec32d26893abe7578cf09c3713c42004d5f8e1a386a524ca491abd3b6e1c48ed986ee29e276bc6dd0e613b2619287c8852709ac14940c185be3b240604ed38b5e150239fc7090e7d37de0618df69d8f02147634ed19da248b4847828d23b93b4676882850522422a768d0830512475a4abc2df001a255c1384ecf974e2fe45fe8b090baa09ac3344ecd8c4a39fc18d4ecb859609f2764c0b905d60a2414e41cf839e09fa5c9c37506fa2e4a50aca15028604c47c94ec787e200ba727c3811c9d3b161d283a316113b0e16e83cc9d830c0c1594ebf87461dda75ec2d50501255e05c89569d77534c0064eb9872e3ade371833a9d6b0b641104eb385ba1a3a758c4c908453a7e74f8b849d5f32ec1db8c649d5b3fa4929843f24a931de1d283ab18ed3aae3858e830dc93aa61f78e969d4f2a2454a83b715513a961b18ea382061b92750c0c707913a7e6dd826b19753a76386873e9d2f0c9c194802e9d070cac74b40cf80b6033c7414e9b8a5e149c3724e99818e03243474e97865a00ba74ac4d50b853a4e685846d1ad525c64bc89710b2e257a748c70d09e60cb43724dbf8b224ae42174a139d221564509489b814e226a34ece931b7e1a72749ccf107022ee26dfc37b1b7d3a466a785531b2d3a3e26b92b09d1b0f541eb91b098370de453b4aa7954e0dc41c18a86954f306c1ba8aa68fdf0e1c60e42478fde092412382391f893a2e3838e869d13163439d4e87865a0d7a030c59300c13a160df81829bd713546f54e8380b20f240a9409d813a061a6afc6f71abd37ae2048553252923be6f588ee85170a2c6634d298ab634a2695c55b1a553a06971815508f6209273fc7090c4534a62a78d289a57153c6954caf870232ba48ed159123a3e2a73ec58d262d39ee04c853c9cf31bec6314e778b1a1cc23bcc77914f90f2e06383ca9ceb2ddc0f48bf69ce7127c0c44e718dae4c72737c3ef069939b62e986649cd709943af82609b6318cc6d84abf89ca2afa734ccef06f63002733c70b0c453996333930298330ddc60c4e6383d22e125f7c67517dd3986338873097032e040f48bfe9cbf06d42c681849b8b103c31f8dc49cb703242d941518c5e19d40a84df58b2210ba58fcb1f1be937b638f8dec9cb31c243728a298bae28a272bcdd5005d395620983969ca70ddc6254e518096106c01682009c9f0e2453b4c7b86da300a34ecc7b1805199e0f881f9005d0dbe53b836f15110a2e1bd8bd2850f300c678836918c9054637481510e8a4ca466988370afa1a74142866682a30a1c41b881502a2218c1458666904f209c3334e4d8e224b044314d7183d235c2724c4e70c7e103c2ad8dc49c83335c1bc8bea937f02144df4e159c2a365271ec36d1869295e0f38a569c7717d440d4d719ae22c226ecc5931bb10a3e1478ce08ed30de45e4428f86f22fd2143c5d30d3a0a1c14787690ccd38ce1bc8be490d31ba443446678ba6199a718c12506c533461bc8cd0852f07a414b8e3110c521a638f81d310d138c633b881c989f0db46274e29881e211403284dd1c5120ae28485d3105538b631987b29c531f342334e258dd2334a711cc550bd538862088dc49c3f14ec29e84c90b5d387616d888a9c3338642dd4e1b89e21b9270cc65d107d385e70880498092062241ac57b1069385633a8d8a9c2710249874e11830a062407780ac9c1f1ae440b4de18e3e3782509c5631a69282650485530ac6284c6954a09941215647074a099412349a707c5451aad383637d86f718b1382e09281529c13189c31082190d15381e5f2859717b9381653383ab14992f5e2b1855117ad380e07883129c03030c0df88489bef06fc0c34df386f237ca6fad3051bb537ce1c0836d183537c60c2818901de06fa6f7c7210e3e35ea6f6d3290ff24aea6f5c36f122d37a61b689129bcf18b423744998b2e126495a4d558ac235526f2c6270c46378e265833c9bc31c846be44358c9e10d26efc1e9075e4bb26dcc7211b7137761f884308a6f13ac29b4d9f8c8a19046cf4ddb813215026ecc66b0e7529660f481e714b114de2b485368d831ea436083369baf0ebc5c24dd58e1617643724dd18e1215da634c38118d1372e36f86d51b950dce1b98bb8939f0ec41d789ce9b9f19042af85e51b9b4b043884a5783d2295a6e5c21d0c55111e22c8453088e4a2a616c36d185906ae33681aa9b9307a45aa4dc7881e3716437881f903e206a6bbc553081e13e2417cd6b1a0a20bc6bb4dc1881e3ab26dfc387177136e627388169b5f104439c4d7981de02a26b9c959207533a6674881a9ae3079c5304d6986120f826aac1ad1399350e3858362902f1bac40b48518dd6214428546c38d860cda428c5f910a1347618486ac9a2f1c1c6764cff808e02c243ec3fd10f933b632883928d930ecc58441eb8d9207aa675c047015533a62fc85008b5715e42d5482f89aa20ba660c37919811d763ae850099c7) (ReplayFast.packedGroup 6 0x195c35448d38d8e1b3c1b148d1808a4dfa0d4c3ad0351090e12191d104923eba121c24104863f4a45fca27021e279a45dc10f021a27ba456cc39191a0edc66348a9992231041db8ccc9107239447c88f290db03d45024823888a10e480447cba2de04dc8e34799889e4a821e2c0cb0186098c1e282648b6f16dc46883a51151136e26d85c289f7139c08684fa8be701fc04188228393237443688d511ce11b4042807f010207242f9918302ee41ba2f9c08500fe02040e490bc8b6f0e8c1d788ac8a370e1c1c088d28123262c3208090852b0a545b94473824a0d82048c9ab0122009c0118015004a379c44843c583ea0c520afc28d0512434a07ec66f2591024607e8f1501223cbc4cb40fd812203f44948633124d03f62db815f02f6024407e805f08e624ec1e2893682f705ec00044738122057c2db80fd00be0f3c3cc8f2f078b032c1e28025044e03340428083010218b4131882903ea17cc1c987050b661a3c7a6847324da15fc28d88ba8f33032c0af83cf078a024401282270b6e03f402f862d12120edc131879903ea22fc135898e8f33020c225923086d31b5c370862082bf1e6407e85b706d2017c31687cb11060bfc4c4815f113b086c13248838f3203f42db805f002a0094316888304360814131488381fa16dc1b4899701fa16dc1b48f2e906701fc04188328f9716dc07e836913011e6607e85b700d60da63168799127e18b4237862d01963c5402f8015004a089c13282631e020da22f9d1950be646221b4cf150f9618dc488836911d11f2e471836912111f0e316844b13751e6606588bd079a3d4a2dbc5b701f91d3e44190b08bdf41c48bb8173217d16de12488a48a372484135896888e711cc2f885ef23ed11ce92085f323f90fb60b99072869725145c64195932606547a782851ea90656144828d1f6503f60ca80fc84df1b5c555426d8f460e4a0cac0c30f31057e319899681fb03f4048815f1e2a265a0afc0fd0c5a18cc45e898881fb024407e889c823f1f2c7c240fd81960f344d088190196009411380cd01061a3c07e81170be6266a08bcfc30cc23f5207ec0cb004a089c0428ff51f1e3f2c7a5834b121102466f389aa811b065407e83ed096e146c2bf811f0e9e16dc3e1937b1b86058c0af847304da09bc0468091022d3d4e05f8000934b086c31386e106bd26064c0898893273d4c7d882911fad227644e8de701023e844d289931fb625b2035c06b12293f6e06589310792055c42f8888934b02047d080831fb63fcc1ca8930930318fc4d2489d913a2604797c6331311264e06685af01023e840428f2f12d926063168393019a032c01287070d1e089c80b85f11f9122764cb898101960094815889d0c7e264c68b822712123f2406583cd06863fca815c0cb004a08a411082391f9140960fa82ac833718fc0cd4ad195a22f42810c20904bd406e96085e696cb086c3294b5b8c56194a57ed2c116b52b462088bc094db29b45f381e515f9296652c8b6503c62b42809d2d30bc540360b980969fdb17444184a2d945a043c4f64f139a9618bc6a043678e160d9a1cfc31d04d60e7a73fc65b1cfd160e33a8f130b05101e37884069fcf18ac445834f0dc9075e16c9357043e075c981488b85b2222a7eec6e903a50a4e1d282928e731ce45c84fb99f7611248f3476780321d9a74ece9d005d2fbe31b8bee80a3013c02880551f193ea639781869f4716340b340ed8e5e0aba020c04101d93aee75d83f100192176274885c9f37133479b4f958b220e5a7c5c17702da41927bfc2d705013dde10d82609ebb194438d4f4d9e96487c94e85fd25513d2e7a592150bde48827a5c5f30be24a7a7a1cf4302e605b483c4f43a0d605dc8bf4b8d971a4112589cb1320752e36864816f21752c4e859816f2181000e0b9800295df2bbc5c681e316252bbe0f381e515dd2ba67a18add0c7e2ba27a1c6470c8636927a0c989118a07a44764f3f81aa009410f4f3785ba1a2a79ac1370292052c7c94f338de21e6a798c027083509e60ee82789e5f404c2bf900c9e5b18341104f2b85120adc1724f29917202d2791c44521490e6e00b8f22863f0c7c1cd4f2782461cc247cc1410342239447c4f2580f601e4833417f838a0a140bf4f238056106a790c07b056e0a149b34f1f83aa0b4c10f4f1d81fe04920d6c4c307ee03820d2c1a519ae069c50c41a5835a069451d45bb898212d42dd4f1ba88e097a78cc66d055916f62cb85bc9e2f012c1024f158c5a22f2764c5d70856189a408c6e910221adc35a94048a2b1bcc764419b89ae102c34d819b0bc50e2e1a18a330a2a0e2a789c4890d353c461e183e09e1f086c0a94f0d860a0982785c0eb09664d9a783d3e307353c160258ec690571ba44154f0383b2088a780c2ff04093bfe10b87cc8f1319ac3c4497186da23ea2a6c97111ad144e4b8851311ae15da289c97111ae3bfc4b880d10b6225e402c85130a9a04e48b84eff91b60e044ae4efd863a0e8c1cd4efb887e4a5a581c55f16064cba77bcde911d53bd60888500916b1c3445a4ef38dc21b4c1b14ef18e464caa3a4c7490e213bbe05582b296f71c2c45a415598b619ac0aa4b7996f62de23dfc2bd0f7d04fe0cb813e8ad71c142b54061814e018208bc051022d129637493248947129439784a294670d0c519430186020bcc06a4eed821a)) (q (ReplayFast.packedGroup 6 0x1e40c9813f04a21ec433f93e5040e145c9f080e70a2209cc82285fd084e003c1de42738a2203fc81a81970a6a14b4826904b0b4a4122073c0d9207600ac07385fd069a4112128c10101fe130425f84bb209a411482385310359039e07f903501b240ec0148281207a0d0c073413f8bda414407f9035032e036481d80530326005c0148281207a071c1ca813f0eae0a0c071893b0452080481c81e5195504fe03c819316be5194071c4bf0976038c82240e784261e1ca3f813e81b303fc81a8079020604040c98dff1bf6039c1a083552082065c128904500aa09cc10d861520a2518425f903d057e1ec406c84d1079e0f541eb903f061e40da15fc0e5209109ce014822104a2411482482731289094607f903501ce0d5482081970202040c6ff8dfb06b61b94090834100f2064c01580290c2e088416381ad01c2414482384ad0992412482680e5058a15fc4b78d7f0f62345c06c8d81070e0efa073c103020200a46ff8dfb044e039c82280e98c2e187c37240e7820604040148227043e03fc81a81931bf637fc30a80e704a23d1a073d051097e0154210822900f204cc0748255206e40fc827818d07b6039c3d8874105d909466fd8dff02521c2437286071375064e15f82b50052064c82882bd207e0b0410f825304a2413c1c68f4685830afc0c99051059241041aa90330f0a04e429441938326132c26684c7209241148269047088a1a620c9c2bf056a0074011802901aa0a0481e82b7058240fc820893f1e8e0c2c0c99039132e2a32185c6890616088230ac6150c351dee2d9904c857f40ec15f903d056a1dce01482808d331dcc7a34693898e534a30ec32b1b963752074c25d04a21892072c0e501d214a22cdc1dd050114a681b81331e8d0bb615e869505d90e3622e904885cf4dfc7a342c789960382106c20d20650b163498697209e094c81f427384aa110c827420d826604dc81b4135a5f2072a099c311208608341399045026604d4820427381e609cc81d82551326006c9bf427381e609cc8288a1f050b006c96c427381e64eec81c8071045209cc8208a331cba1e8412e903f07aa1efc82441358f8240ec09a807082670a1481d8133131e4122142c0f3058a0a149bf42c5858a0a1612a8285209d0b1600c82d904420a1482786110c1a41144b49050850b4124188844f208509ce1638132841b4124227904e838703ac824413581e64eec81c8229146639743d0878316be097481f83d5058a070c4b49051026a40f416b808301e6015c824898f01a904d64b480f3277640e43168df91bfa0a14a2882e705ca0e34075883c826703cc02b8133208a25a482882dd026904ce02b80f30f9e40f49dd903900e2097481f82bf038608a41048529041a1e0c5af82730c3a04cc82842c7858e40ec12a86110f890b1e26184c9095a015c079861d20a20b1c4c4903e858f0b1c07993bb2072070c1048053208e01f48269049046203ac34b831120861f84294820d0f061e2c72e8dc30a324f94512859b25bd187616e8a1f0996009c06a4529868203cc81d83470ef640ca11fd2d91e8d064e03d861d208a0154306904f01ae032406380c313ce3d1c079893f209240dc81f84b10d320adc142823f26ca064c82685290882412a4f3c61d208a18344ddc44b209d26ae0808ea2932f0d5445749938c221f14211493f80ae03d406a478586aa0d6609b903283ab0154257807d01d210e422087732086412c8268011207e075429493e50d0239741ac4529831e063481990350a563c721acc4af00fa4c2481c8529208a25841ac90368a5314a42f686111ae50d669849039095e01f43ce8359112e24fa1acc1d5045209543c2903b20a20f6c519895905da41042f6869106b11dce03e8443209e10e48218011207e07544b0903701d212c402a81930f621a041038773019228120eac2b5056e0ae415e903d207641440ea82551e591dce4b09037032601f421c90430886413c008903f008a03a4258879d26a64c2411482550f0a40e481d905103860f6c51982b90ee60bb482085ed0d2202524c7c0c90872281482147c192d2414407982db0c1a09543e0498984ba01c24c0c8b1207d25a6458903f2092110c827878500e1258622284391e8e0c4482147858f0a25162228f46927f10e4821493b80f62582115c22b038340e48248443209e11149848f4682671984071d305208d002634a85f1046a04cc03d8009207a038c16a828304f904ce15c805302664d940e081c7050610dc81e48af827240ca3c2c2bd0d2e08a4075825504b640ec81c85fd115e10e472e90430f420c4417683db206d1d6e094852b20961104824420f838e083c82282311155083e0e382c7277640e41158285041e17b43c290470cc21d6c8244937805602623adc6970eb518269b485408c0718243014929925240142229294925310e421f90228f7324a41d087b89253324c5dc492799b20de45f6492192420e041bc8cc292432ea41c38bc0922319b417f90249213339c65883b718b123e66298ce1076e32aa474cb4116360edc598475b81d61d6a112c8e9044923864708fab027244a2470c14d11c123ce479828d050a4162479d055051244ba474c68704cd239e47389cb021e2712473c10b021a2bda472c61d0fe9238e2c984a091bb1f84880448d91ba4434246904891bb123c244904691ab) (q (ReplayFast.packedGroup 6 0x32d20d4c48302ae32d20bcc5431d2905d60ba858f02f20ddc1c081a9185d05e6236817882eb05d4128417987022f941bb8857189105d66f081750b1e150c68a864102f24cac1d38c8282f31bec6178179076206a642b8bc282f31b9c66981e107020cfc5e141759bc205e426a817504e635ba0bcc5890e5e05e426b8d951b0a174c320840b1592204c40d857d0bee199424a867301261ab45b682ff06062b5c1c28cd682f316240bc8491081636120bcc6e70b4214241d38ca882eb1b9c6f0872f0a8613540d481750c5a1914324864119c2369c99a8ade82eb1b9c13a849302ea1ae4388932b109e05e4622417582ea27340b78dec82eb05e40ba85c3100e4aea13ac6e70fba1f6c2d087e90ff2203428487110b8605c435c92ba84a3291c2c78a230b1228ec26a8a3708da150c13a8251149509d62c78a230b1228ec26a8a3708da28f4139c6410816174c40742518ad2126451842438472090a11fc9630466190431c8d988467258c1198da48477090c11b822d1f8108d636386d125a908ce4b18db081d303a43208dcc845700b413f42238052005c10042138cd64af2107c66d06061ac2106c6b90d6a0fea103c5d7085618820ecc0430409075633782b2838f16242e641c38386043408789ea838728ac0858bce8383043408789e0832f065c85481431f21065e09881391ee9064e2cb8d6282ff4bd42d841738daa1b8c1b0416392521144808415984a60f8209fc077056e0a249b241339e6a2382081c31d076207a41cf826b162e05cc19b40ff88063b9a07cc2fb07cd03a632085ea81cf00bc95c84131f290396337889a81c71b84369835e81c3285409e814d1485036616e80d480f315fc23540558a4e14bc0ec4009a092002403c9044801301547a3845b209622bc00480fa80f3412402a894480db07641104055a09204cc81b835902660154827806d0886411202ac20d209204cc81b800900aa06349a2903480ab26040998055208a01b681b8009024a14b40a5904a80ab04cc81b81d5208e002421c904300ae011476384b100aa03946ff8dfb07b611048259309112e049481c82290a5e149c79081dd2079014e3058652801f0b3c1ee93188013003c7a38133206e00241ac400f915e00260c980f9005603fc81a8079001e0364004905105a20b7416b82db207e410481e903b03860e54029806d01c24114128904d0d26411c0b184b925d10386007800920a20b4481f82db207608c416e904105ae40f43c9800f0012414416d903b00a603fc81a82d1207e070c06c80d300f2064c0158e5d058e4f92036c00f0012414416d903b05ae40f4168903f03860b7482080d301fe40d408181011bfe37ec2f682750c0641148278235032d00260078009207e0b3c16582cd208240f481d806d0f0603842f68343042503860368783001e002481f82cd20760b3c82082cb207a038482283430ea5038600780d302b101b607f9035001e002481f82cf20820b2c81e8395059a40ec0e380d3032600ac5af82770cc20b12004c00f01a6040c080802b005237fc6fd8009207601b482280e301d20384090822281c701b482280092076003c069802b0432108a036c0ff206a003c004903b05b24104169903d072a03640e18079032601b47a3804f097e197a036c0ff206a003c004903b05b24104169903d072a031c00b8795208204cc81b83d903860b840bf9039049a0f7c5454009801e031c00b8009045208cc173400981b2003c06980ff206a01e40c9802b00124134260806d208a1df40e1893b207a0b5450e904080db070c2fe89590381002607180530386036400780ff206a01e40818101032600ac3d882070012410406c80ff206a01e400780d300561dbc82285fd143900260e180d3018e0b54004903d209e071c10788ab1e8e01b482240d9801e034c07f9035020604040158199031a413481b81331e8e01b48228449209614ac2d9406d9bfe37ec1c68535209e1814070400f801e411c036802b29a5003e007904101b204841e640d98456411411d90510976039c011801d00da035406b800f2082036481d80ff206a064c01580e10bda04fc3bd422b8476414406c903b0bfa08aa11dc06d001e41040818101005637fc6fd8eb30bda09d482282c50457039c011801d00da035406b800f2082036481d80ff206a064c25b813f209a08ac0c6903712c21f62115c0790eb20d043ad413f80f206643ac83410799039e011806d01b240ec0818101005637fc6fd823b209e039c307904481cf008c03680d9207608ac81f893f046e3d1a036c0d920760afc3b9903d095a014c07f903500f2064c09f90450992130c265904d208e41440cc857f0cc253ec03680e6827f412400b80c9088a08fa073c4ad0056005c23c847707d6121c20d9042801f03fc81a80f90052003c09f939701ce133426382732099039e00782bf01fe40d406c903b0206040401180291bfe37ec16085ed04ea180c822904f0476039c0cbc197032600ac49d82c7896e0b16a699046847708d411d903f127e3d1a160c68f001d09ce8238163072a039a128c535058d04fe00782bf01fe40d40cb80d92076014c03c81030202064c0158dff1bf619fc09f904d209212c42579045208e14d413a81ac827f37fc6fd84bd208a09d43bf400f857e003a073c2812079003e82880ff206a065c06c903b00a6) (ReplayFast.packedGroup 6 0x2bfc1d989e48207204c40e93e30cee19e408147ff93a60ec458247fd8df21bec47d46438ffa18ec3218d9a8ffb2b743198ae08b3f167c8138efb25451fee025800a8ff30e3494447f7a3f608dc7f047f18dc21b5c36e86e30c4e38741b447e1849e2d6a2e6c2d50b991f7606983cc8b3f253c2cf90148fb7135426e8c7e8fb34a2493c8661246d1d3e52c8a6c82db05b43a747c58c7e32da2f7cd9f1b4218fc6db416d8bde05dc0b690628f83381c5f547bf81e60f9a149c677052519265748641147e192456d4799887a1e622ccc09b0b320f9a3d8d299254e10e4956424d849a4e623cac6e90dd634ea03bc07b00ee01f48444793a5720e5a238cd5f1d39090e37c8242852b11c414a905d091e45a225ac4b1096a12bc94f478b97d20cdc6534789874e0e8c4f6478797e20de466e4785827204c47b64783a146050c7c4477f83ea0cfa3bece151b191dee67a840f1a19183e3078a108ee74a6c91e866125251dbe1d189c68ec7145c3b0ca770ebb07940f38b088eb70024874828921dd1d5e42b83c682bf057c004475387022c223a8cb1906da2c1a0c1d36b03051ce69a281828e331b8c27684ef1cc91c5e2088ce91181188e36b86e10c45129e2538a1b09411c562a2930f1dfe1182380c6330ba22b220c8c1910c5517ee2a484e90b2e17ea36dc1a70aae1dd2369c1d1040512e632084b88d8f0054798469980fe0aaa349c8bb145e042c5e9467f80961d8a334c1ef03ee00ba307c60f14311996275878e8cbf28b4086810b17a1183e1db8a008c0b183c302461f8c3e2a941be8bb68c3f0e0c1bc8a728c37181c1b1461784a61856a3082aa8c1f0e0c1bc8a6e8c0b2ecc1be8a9e8bef31a466f837917e5173636b86cf0dba1b8c2cd45bd87620e9c5cd41018202049a2d9c6e10dae1b7437181dd28c23dfc31145a59416278c50583a7173d168e1d187448b431bc43c441098b2204222cfc4431045167606e8f2a88ef162423b42358b1608d2103c709040d161e2c78e5481834de4060457f86063c6229ac7091d9114c63878a488a5f19b4760452980ee3c92290c6d10db21a1431384cb260a3cdc006451f865a3a9228dc7031739054638f81508a2f0cbc6b8450f802e143a28ac51b1d19137e2b28d2a89b30cac6ea44d18c8232fa261c66b180913061f783f9072d12fe2c585cc88931b54549416382c624a422484410876400a0b1c163097e1154226900e897f4a2c22d8ffe82c7058c94644bb8822155439c44b98dce216c99586ff0d6e218225bc8150dce218435d8744893338ec95944938926170a24ac66d080d082e3218701084a1744105860089271d844064491860e3b7a241c6f70c624caa0efc21d03bd11e645883e687f71bac1fd44778ada10ba236c3d7174511ae337840688cb133434544278dd63bb20f5c1eb0ea110361d6885a880b105c88143eb8fe2148a1ecc6e90c6617440e98ac887af31542f143d58e064c721dfc3b310b50ef62c585ca873f1c2c4d2416382c64a821cac5e5111a0cda1c6cdb51b7a19d46dd43858ac2156c2a78d2686c3163c1dc42b7856e23cc82b4337863a0e8c19b435b86c20d8c16c806c86b3097c185c2d9044d0bb65b986db0b790b9e738930285af15b438d42438a96393211dc24304750b4e207840b19f10b2e2a48597263d0b2616489c90742271a164c3ab074a280a163c3b3074e2cba162c05d1d510b06375875c857f400c2459000852b11c48ab427584ea0a5455842b7810e23cc8968291226d06460c8833c852b10243fb427785220a248e94275881e1fda128c64f117906a645f810d02162f2a0d2c0ef015d05e642d86bb0bc505d619285151cad04661d382948213163c0ba8179021204640d2846d1b0215a46a941a58b1e05d4084811904a214142c481a51b2e13540d492f518b64a442058da88353365c0d382750352316a13acd97034e47120d4c0c9260a10c4015801b219a46fc8e1816701564b6421f8938834b163c0ba8109023209446f085890a8615a46ac81a709aa069442b81a917b906966ac84d518820694139c36d17b9069619d833f0dae0ca41c981272612065a08ccd250ad23402084c17504a2163c2c485430a2216b40848d051a4a342c2748597034e046461785210e2e202c2de41199a16215c5e1810b22220df426e8ab71a2e348a084c1790a2209446f085050b1e16242a181090aee04640d28273189204741b68be518920dd419d833f159e0ca40fc81f5024e02c423842739ad6069c26a885717ca06a637683b1139906962c48179021209442a1858f0a2215dc08c882f1add046623684e9034a165c2cf859d1b1604642c381571951046637e84250baa25ec4bb87fd0ffe1c5438b87190b46148c5f786650cd2046408e8d950586312c68b8ad700ca18ec23184650c02101420684d909bd0696274885d0ffa1fec38b88090a3e362c26a81a70b8104260bc82510a0a163c2c4872f0a22150c2bb81a91d26361420582730922125426b8087012636545b6864b041e1aa40de868318b6069408442738ba61c0c3ee86ff15962b220d4c4d5034e06a46b785d308162b3456780650c86119c71d85e2835311b42cb8c07256905e60ba82510b1e16242a18d911a3e35f46dd85691ac213540d385970b8220243fd81a882eb09446f0858f0b1205d46c88d1f0dce069c0bc88091dca)))) (q (q (ReplayFast.packedGroup 6 0x16e02d886280df19bc05382b080b70a4c40e405988260d8202bc21d1ccd00864d58124803b0afc7ac401380b20cfc0098449003a1c1c02c805b00ae1c4c13188b68027007498e88f50026031400e856d019e00840da886b083a01ba062c0c500b20cfa062c01d0042004c2898901083a0b1a02cc01d00b20314047895e818b031400e88d70b2a046c48b833a82e313740cb40c580b203140b8801d12020d120b8c97111b5031600e9327121a218406281710475031600e890d11ae18a4289405980b2015c0708345003a15b4288898d018a15342c8888d067617841c781050311153606281bb11e914461a28511003a144c4308778868b246c163c06f026219620b8c01d019e26340098e890b1a06d4416818b114e1ef2099c43f2421046e2a6801c80bb17545f7401d819e0174099801c803f1ef40c5401d803e033c00e83091352016c02c805706ee23d41ee81530236065a099c1b511e90176099805d018a016402b833b01c223d409d8916826704cc1c0801f019e016c02c837711ea191c466405d82e2016402d80cf003e017447a83dd02a623ba0b8c05d026723ac00f80cf00b6016447a83dd02a637a202ec01f019e0074184805d00b6016442b833f06760964137813313462574489898711ea047431783dd068a454a099c01f003a033c19f825900b6017419d826f03c2215c184863111ea0f740998345121e240c4838afd058d04ce02b8ffb028643ea00ec01d113e04cc0b8464787ba054a099c133003e033c02d805900ae191c45a81530aee233a099c01d113e007c067805b00b2015c323837711261dac45a815307ba04cc49d85890ae918d635a86bd0e9118c606783090c621d2c31a86318c6218f44c8474b819e0c244c14647803a213c44f444980b2015c07042c786ee06cc47d417186ee224a00fc01d019e016c02b8171003e1624323889f105a099412f88870c5a078422488ab0676261c49782c70dc61c8c1cb840325d911262c486f100b6016477b87fd08920e5a323c7e300ae1624378805b00b21d2c323837704be1ff41cb8449070223323fec98d0042004c20d88a70e61191e2b2805b00ae215c132825f0c5a0784323474b909e0ddc42b88928cb3017402c80571366247445f91608c8f0ddc3fe89031c9a242a00fc171003a016c02b86470cb213ac3a5884f04be23d44c680c50042004c00f81bb1f2a3c5c235841a909f0e04447474b909e0084009874b0835213e06780c5111a305a3a5c857131a016402b858f032e0ddc479811a8cb3016402b857701c1191e0b88979131a016402b819709ba13544d185a1128d18a62ca889a82e305c402c805706d715e4070417180ba015c0b8891b02c505c6067882d02e208ee435891b00dd05c6067805d00b20cec1f386e30dae18242ba40d18af2058a037c05d00ae248c8839101087e3dd200ec0cf018a0e2400e897900de03441f3817109aa1cf44a340d180de00744bc838900ba016c1b584d5128e163c068823711bd034600e8979071201bc1b584d5128e163c4a9855300b6015c06885791f9d034600e8979071201bc1b584d5128e163c4a9855300b2015c116823b1f7a3e042b7834701a2244a11dc0cf04760c0c1148013003e08021b5c0cf04760c0c114805b00ae004c00f836b1f9a08b41008fba86d708a402d8013003e090411b8201239d08ee00e8979071208a402d89a309ba191c11d82370cb6489211dc3891346191c00e897909ba08a402b865b204d05c642e805b00ae480411b8fe880df08a402d805700de091c427893f0cb501be114898d00b6015c009801f00de17843148929047501be1c48229131a016c02b88eb11c20dac11d89130c52234a00ec0cf071208a402d805900ae1d2c00e894f11660df40a988eb07ba1964123401d87121d2c4d1864712b2221c02e8057003a3e8c2c4806f0b1625ac4a9894702c61c8437584d70812171c42e8765237e05c48cd474b8712256444380cf018a017402b801310f21624037858b12d6254c4a380ab0e96230c0d785c702c51d2e20486eb0e42015c1d980930e9636e422d8f5890f3033c1c48229131a00840098987127e2304427862906063ccc2f0873112a6107443c8dc092b3033c1c48229131a0084009801f0b1a06d41f3894f035e230c4c38201118207943148f330e62254c20e8dc0929f08a402d80570026007c32d823b1276080a068c0d10b5e226a459c375116522be4579302928b4c0c371842e927f2634009801f11c2203c100493b819e2634009801f1276178249ed47507c524ee1f38929854a080248bc05d00b22592479c66b0bc1234e469873090f308a443c48e18026007c10148d380b6016446948cf87ba04ca459c3891225213e42782371165217602d8057048a2172460c0cf00b6015c009801f048e233c11d482784d6209a455c0cf00b6015c17d88aa917f11447c6446d881e174423648bb8dc629f2457c6e3072d18d631a897e8c5f18f4317899483ab029c0ea48ab83ea097a44dc05d00b6016422486c4911b3adc7ca40cf819e223244bc5d109ca1bf42079012911b245c1b8893c90c315b4480851290bb08c47e64659921a2dec32c484f80ae22cc116882f84623eca411c3d50ca9203e33685e0868b016c02c8345068644d2406c5890b91202e33a869a900f174431785e2813b06c404e4679939e) (q (ReplayFast.packedGroup 6 0x289e31b863f1b39289680f8fe10cc240c2188c31107cd288e2a78ac4943f2b145438a1f023a459a50fcac5084a2b82321c75f067d104e20986428ac315842a78d56943b4e6419f4a1b951a0cfa0c9c1931b29286642b88ab13892856370840094231b8419d4a0da7722dd23e4c0650f91282e2bd87e6940704344f549f1990e09ac5a649eb881e33a443749e784d62d524f1c4d51a41064e0c98d7e8d43386435049d7969634b44138c8493a73e6c7f349d1881e388c5d147c989ae1f224e7c77f0cb527266f08c231b21271e37585090b02103c2f186bf102d1c5626b8714938b24f41f3495f948e32d43ba8d7c8e2f174438b47c9881204342338eff0a011c5620484250e2918be3e486670c5d191637b86f9199505d60ba932a8a971be42a5932a82f3211c3f4881502f10e864af83a10c89257e4af8b368c87190c19d40ff81fe0cfa4ddc42b056715e473d42b18562326415945d59286175407249b3867e1fec44649838762079c4da49459a7e1c0467b480b89ba202a182c1f50cda0bfc1824929859a089a182c2ad05660c1478d488780be4082321c6e313051556335888686a71b5c1a942bf8aaa0afa268c4d10c8516ce36785b290570e9449440578bb2015a3cac59112891ace44a87188b0f1b9c3ca410186a20402165c4ed0b0d05e6374817882331c8c08c420d8e420b2a09fc0dd027d05d6359820c811b1bcc0ba407d80fa023238fc71f10550e2e116838a852f0ebc14b405d8dfa01724d5cee9024d26a64d483b3074a28324d4cb2b074e27421d5c3ab16660e9463343ab87560e8459049a59d6e37d24d1c9a3167a0e9463849a387560e8459549978812384c4f98d50932b102c67b49878e121b844c3851c85e30acc17882b080df01bc0ea82f185e20a024c9c6e10dae1b8c2008c430c55245e6b483090c9a245a4c8c40f183d263e207840b18f12636765826081ff03fc446498981960f224c3c42b0c5521fe0b2887f0945260e64e851c930311ec70443a99c0a0ebc1d48a5292ff1fc419d48ef91de31b41d18bb292f711946ed49679a923234663896716ad24361bb897a8f772434151c2a30f7525ee1c48a8492f3049c2778a7c8d931b244e283a513ad25de0d385c292e35184132496f803207bc77747f18d9e1fc24b5c22504c9238647083ab07422ca21f6cb131f160fb48bc49238e461c7c54848eb924623aa4b4cc87186634dc5a689671989253e37b894e92cb25941d883af135925964d783b31499258e184826704ca1a1c16c83e092c300cc19d495f874a31aa3dbcec50f6d257619f81f91275256637183291cf51fbe1bb87ee9227244c5d083a515fd254e1bb838713e1254648881f505fe3c324a7c6f90df630f247dc8fb055925363378364928f396c2e548618de221823e1c7c3129a3ffc227900e927f0e1c76c493b8a3a0cea49ccb3919b609ac636490b92160e841d58b2c92172cfc1d28c728fff1ffc48583b313d524be35e84f892530ecc1d789d692470e841d58b26923710246884917879a031c10c8e6a92270e8c1d78b26921f1004289490d808e062a29ec3ef1bc90d6e370835a89e713cc29e490b865e0ebc3ff490785f620b2481c38114e524061a5844b088624e47ba453d8e1a14f247dcceb055d23d6316820e9007200c1f048f387022ed2477c3a107522e82475cb39074a31b2470cb3b074a31ba1d6d3131d210dee1bd8bda85930b241d683a707662c7231cc02d00360802192c3250c8218e246fc38117f1236e00b80ac91af0b6c73548d391a644520b9c38114e101b60b9806c8c7318e46ce48cf919e0ebc1d18a5091a70e043e048cf94ca0e9452648cd94ae29aa461c0c90b5d22de28b8a76864b0c9442b8641116d230637883450c5d22de56f837f17e919161d58b2486a71b8c1a98540875b0eb416443258c8a230445b821b0e1618b419248c18c5a0c247bb889d117f05a41e048b78c8231a2192c32506be3a84a2c8e6a916b3c740c246458c8219146d3442789ca109a459c51f1c6119662788658915f06dc18383e691574d640dd48a78cd61ac244fc589113d19962b38664913f159c2e4489b8cd6252a412c2fb1e3631d23e7c7cf014e2092449c58b10f507760ee827e911f1ba44184887861a1ab243cc04b068921b60f4833690d70c1c17a80d490c313ac32c4107820e32740174397872e22bc27784ed03f607cc017485d827204c47bd484f819206e2412c591085e13bc0c44489832a04e415b4295852a04e400ec01d12a212242478f5a83134d140c447cf8b2210bc1f284ef09da4d143e7481da05a04e48b947fd862e0aaa3e7c04908351e06131878104c11ef6131886d04c11e4e0398df083231b7c37181908ef30c44a2381128e972d94133474981e202ba009c0130f2511c600984708e33004c38c4669802619a2333c013145119660098e5882eb004c0ba463180263c1206cc01301b1039e00980e68c5f004c755462980263cfa180c013060117560098ec68a9b004c6df451d80263a5a289c0131d05144600986668977004c3e7416580260592044c01301111126009931481ab004c06a402f802600ba1a2c01325710c7e2b89326858f0c6c315429383d20e5211dc63d08220a4c11d42bf882212ec149c6b70d72207c2f1423b9b5e2e4208dc3b51df9033e00d8824818b055c27d851d063d) (ReplayFast.packedGroup 6 0x3140f981fb010a24ec1f8853d07ce1cbc1cb407985e607cc0fd8085068a0c6c3bf8857067627f42428993086100e60fd81f3018a1bcc10f8039110219b40d78b7f068a083c03c88c71e6501e6336847b25ea0594157878d0d5a17343014039843e07ec0f980c50efe1ccc2f787290cde0f84363839b08360d1404683ef14a600e403c83d50cb6189416e8465101901e62b6865b12fd00e610f87330bde1dfc0fd866f08360fbc01c83d50cb61c9a01cc21f0e6617bc33780c50efe1ca40fd839b03e61b1c1a2808d14a6106c1f783e907c2049450882a9054217b41e786f30aee1c0c4e98961032e247c515807d12e601e401c84d509ae2b5203cc23101663f947f58f8700f23e7a03ecfd11f863e0c7ce8fcb00fa3f222f7c0c50de617bc463879a8e670314399872f1d710e5e0dd80c3072d1cce10f81f3018a1bcc3cf85890f360f9c1f0878d0e663af425088fa8f3f087c2f7c1f30a7b0f9c1f0847b25ea059475e82ae843f07cc062877f0de60c0c15282f30bde11bc32480350f361e7c42b833b043e1b5c370853d0fe11e7e23785770c921d06512867f8aca1582318ceb707a117be0628303054a1dfc32d8703263a0bcc0f98857043e00c4084873a8b333f44228921286b32b341ac45299a1234846a58deb1b2512c66678fe7090a0f8224ec991184910ce94c929508ba40121aecfbd23de11148f442cd94b6297c4d68a0314a9031619f80c5059a22fc9cc42cd859a1274062835d0612099435788e50e4d0d761668a6d08661274258872f06760c9c100801b06ba1c9a258c2cd0866127406286a906760c9c100801b1bc61c9a24ec26d0ae910ce166820f01890d7619e933f25e90b36124852914da03142ba85710ca2192c2e2888b07c220ec42b8599261a12c419d866b0d460c9c01981a5082e127410087dd003610cc14a841702660b341ae87df04622aca2cccec3035514a653680c50d4e222c07084b18aea15c42e3833b0dba1cea03cc48b00f112763ee834886bb3f8c7f48fe51fde3d5424785fd0ef5045e118823710f501d608b824500e90d0e1ae83470686453a1aec7b524150b1e44080d9035504061a3834322923e2411b8274818b04040628d2906ba0b1c445849d0aea17bc51f449d8726304436b88af0ebe4c0a1aec0c50f460b1e19f8599018904ce099849c818b040469480c50342257c6a440c5858e0d743b5877f020226a469483e3076a35f465a8d4918be0314523435d858e07d40808d291bc226a46a48a47084e358201cc529146628ac51680df0f3e1d043eb94230c6200e42588f70858f040469482c706ba1c6c2f7882086bb196c16388230e350b1e19f857504da15d41ae871310ae294c2b8833b0caa1b84193820100360b1c1f183e1036e0c4c3cb80d30a350b1e37086dd0dc615d43798ec3058d0d762ba826d03f615d4389865510ae294c532835d083a19fc1fa8ec30c5529962b886f307c60f842e382a5118e1cc21aec10110ae222c2b886f314da171c19d86dd11261f741ae8c5b14c929b6445888294cb295c1ba8a59852a2aca52bc295185112ae2558c5a94a72a349ab83e0947f0cfc12d81691453472409b9172944b40b494c845125592086445881c88f7031c0dd4101867e04040b488208203040423d488b90ae26aa3fbc5d70c4a310c200447b8aea092642b89ab01c1040623d8a1d020209b211cc249144a08e408b4249849208dc3fb92290cc2487a3e8c245048208dc8e5410182020cfa24eca291f990b36528827505990b1e4458a58820311ec5298703263a15c416383e707c206dc24e810105ba215c1e6449d90ae0cec3708a56820311ec5298703058e0f8451f931d0ae20f9c2e285c70de60cec42b89610fba1b7408085cd11260d7424e8c5b0fbe050c09c90af0fa2428252cc7dd0a350b3609c891c858f294c381931d0ae211ec163860d05a229241f180f70b8e310c3cb8031054a1782163d2f70e064c742b88a4907c603dc2e388c70bc20a94189833b0ce20b3437087fb058e128a524c3dd067604044414a3f90ae4d5a514cfc708723f2243dc0b31fde19847eb47df947e045c5148275149208c405987df1f3e00fc7f5449d882e21ec24e80ec94af4d5c005800100361f7406c851a94a711ec32a4a51846e04ce0998451088a483a099c133242d01d68fa807523fd29267a882311ea9045e08b8fca8f87099418583e08f47096c19f447b88f609b22cfc7c30b3d11ee23d87a32639290e20e8162947f3f648058661200128ee09c89bf123928167a78f5107163d5a4dfc451087e45821acc35907c1221606083e088f7281444283cf0efe22bc11486f30676215c19f86dd065226ac0bd825903f2096c0e7851107ce02a42e385c502ce1cc42948671090e128c18d847b137e0ad45198197145628b406f879f0e8212c4a1180391ee1281644283cf146e1074015833f04b20f9c2e288571356105c3bf83f102ce08ac1f488af0152121c5028acd1cde08a43eb4a2d945a28aa3ebca331456065c06f8a2d0f3e370ca1180391ee612bc3eb4039826200e48068f7c8faf3dcc7bc87d71ec128b651681311f0a16747c34a3780960cfa519c14302723c8c0cb4a2d9ed216747b54a2b9e9204c400448858ae230449938a2b05cd12c621c84b1123a22148034a2b84b20f9c45583e0945340a480c86611fbd))) (q (ReplayFast.packedGroup 6 0x17d42fc846108c60e5c26e838b08fa3024242826b16d9121625a8a8e88fb019456943979a9a050c280438b990a2d2c02d8d2e818b1184231806501890d1e16e834707161374249438b923634e21a3cd2d0812341a16ec2d302e201d2163c0030b3e196c32a8ccf0f2e06c439c403386521b5c00f895d04b20e4c01942a380061644446833b146e0ad419482a3031108e6205840f168504ee69b84091a1d045e4c7840b081e079402d8cf681ef128c14a8d0680eb102c2078cf2809f1ba40278b6713920e94651404f9c2a27ac4eb403f9b061df46528b69104e3632019c6d70dc6284c2bc82b3023e10ac32983968007231c42b838b01ee08e41f083e7036e000c3ee82c680070e2c11c83e7036e1bcc07b8213067e33ac1f0803f03ae063400f8691079e3944332833b0dc61b5c019860901720f3423e82dd01c2000c03a8484807f0cec00f838b04720cfc0fc81f507ce06dc37980f7042633ac114818d022e0f8434883cf0dc61b5c019851d0b32182405c83cd0fc60fbc23e82dd01c2000e09d8197009e000c01f8a2b068e04c42478f6e84731bcc1c580f70426007c184830305f21d24000893d143611242d4889f067e06343798213011e394419d86e30dae182413c847d099610b432b84d1047209d43b98a5881ef0e2c00f808f067e03dc44981f514a6196c32484af048e06343f184170a3112be00f838b011e0cfc07b81f50cb607ec44986f3054a1e6c49e85e10b8e0d2a07bc33f0716007c00080f707c20f9c0c6833b0dc61b5c3708329064e182425787dd14a618e421181b7011e1f7406c8e7e895f007c0478511085612ba07bc33b065203dc1ee818f8132220a07bc0010a7a0cec37086d70dc60cfc1c5801f151a023c1f180f70626063416886091cfe063a29ec01f07160cec45782f5067e0ca428894750dae1b8c1f180d5031a10a4304451984ea457c09c900889571cac394800d1d7612aa1c5c8570715138655e8a9515ae2b3c36d89c2896b0dd4606449d804e107403f80850945045e419800080eb045c03a43df88ca04fa1c5c9c511560f7c1f042378e1e127411b806506ea28142478ff11f8e0e2c7da4237896a090411b91ce893b1c3c13a80c524c247941c59210891f123c24e43df9e722712150c13306360a841a383de897b105c2cf44b59f7608b47e6418f887e063a22fc5791426117a257c6530f85116621587f0831f18e4211413f8e12199c315411f946e0b12001cf5f1f0e047c7a48f7d00063e12027c139009e063c0cb8451095e44e482d911f228645740cc813e831f45a42289156807f14f47e68f671f3a3f2c7a8803f1f8d06367748098828b06340c780b526d60512124c4590af2092222fc65b096911662758f9488a72c7c0158430887f034c064831283e707cc4a0438fa4f61144931434b8e4e1db4124c249072e117c22984592005059e1a58167087e1144935434ba4c23fc4222925c833b06747cb416f8696250421f8f4300120e3c0b790b8896b105c1cb44b38e7e1964017448d924a440421f910688ab12f4259900e886724647ba439b891a237487f438fa18e10fc8644249872e092422a844d204d0926804845b252d04160629027222604bc8b740c5818a135426e8ab4818b2b5426b8aae807305a419f401f818a00e4124801f0b260e3c2b881b5067604140c2438f912a104c446401f8072007c416858d036a0cfc3dd8c96803f00e412485710b22223419f833b07361b742f0801f03620e3c0c4401f8b220cec36e85e1111a28dc00f83e687db45ac3ea8f92878308bc20b86c70ece1e5443c842e872f10cc1cb844f08a240b21cbd02308ae4ab215ac895082508be2c88593082d087e2d0841a83e705b411783ec833b45bc228915e82cf3fcc21c8ff6807300e4062c643143a0c1c3df4077863628cc0988919032d00e619f80c5043e00e442b80010b0a1c6453e83970b0a35a418481f90072087c45780a90182031442b80010b32099479986a3135607c449d81f307de0fc401583c104fe08a434885b5079e1714267816701aa0ad40cb84b500a201dc48f8a2d14561e743d280df0a321a04270819d091640722cccd6903e2245c185458580721fec0f9431b923a26fc18d419d833206747be453d8b32488a1cbc039018a087c0f9858910ae0cec00086dd08260e5a0f9c0c503e6087a11cc239090b0dd452b43e99076200a1efc29514f50e5e33885e0863726747c642f3a05e04e48ba42a98186032c189421f843e28641f042a1826608c45288fe51d5a10e47f1421f94923ce41f1403980720cfa03cc47b07bd00e6062877f007201e410f866d1e66083c3688af10cad087e0628079007207843bf86f30caa0b5c26880350f36224c15283e11076091c154821f103a215c4bc421f8caa091c062821f0736049415042a98aca288a150ce6f0806195416b84d10a86215c50f890d129e313442680e90b0a2b0c56c8e8f1561087e06281f38b123ae203cc03900f20c0c059c66d035e02360dd807d9d321ab203cc77f0072195403c871b09a21d04737872680f309b42bb4039818a00e4042831b00f201f4181866d035e2dfc60281b701b21ab203ec1fb03e6021449d802b0de60fc41a2878f0ada28443bf89cf0c9200d43cd808d054a0f845298ecd05ba1fda03cc039018a07ec042893b07e201f4181807880fb) (q (ReplayFast.packedGroup 6 0x262080d275246a198494240f78efe03dc000807302de213c19f833b03c207c40fc86d7065200bc0c68101011e2b341c983490c5a01dc20182c9078e03d46f092ed11f104060c68d790b8e1b8c37986dd0e621b8436b884f034215d430482c5078e04040c781558fde3aba080c54319fe19c43f782b302aa04020c7c4a3260a059a0b7c33b0652063a0a6c5d10bc61c04207898f183e0edc65e40f780e603dc45d833a820b04148a781391ff1041609e814d1f1103de039858900020f1c2b3856d067e0cec75c81f9065214741f781270fde3abc07ac785032e247c7c44073800201cc06189890c8620640de80f5105224ca058c819110501ce3bf8073000206f41e380b1067e0cec36e86d706520414a23825b0722026450980f6820b1b5c000931d0fde284c1e381bd1d5e3fe40a491b8816301cc2bc833f067607ec1948001037a063a04dc6e9044618fc28482d30b0217a2039c105000206f41e380731eba0cfc19d863103f21b8c36e86d7065214741f780591cf602c4093867f01ed01ce00082c9020a0cfc0fc893b059602c4000833b0dae33b42bb80730c86026c12d824d0d5e14d474c4073837a220c2bb802b03c201cca36852d02dd05c68a68137236d04160b88643067e07e449d802b01323ac4126825b03c2000416481bd06760b2c311826d0fde08fc3e58d09020905c619f81f9000206f40b8888285ab1c0c6e842c78ba2088a159c52d08a61002151c38f1ff103d607a8149026e3e2207ad12702723e9a023c6f30c86511c07a80c7008d0a863288c1084f3453c09b91b8849318fc3198c5706e2339211bc9090c6623e2111c6e9280907ee12d8c1083af143c04c4181942615e43ab80f786761b5c37186f31106190c04d824d018e1ddc1a1827901ee2c2a0bdc65104d905c649b893a82df0f1c0de853702de20144a989ff06e2285a0b7c16f0806378447c860f12024bb20b7c3c702de183c0b3411fa2a604dc8dd41178e421c8c64a41059b6e38946d24101852a32045108cfb0eea340a07bc75b026241848a38289227d0366342800704b2095c01a40c58cea367203acd3910aa35b202dcd971b02165c6b2404f89ca3882023c59b0555000619f8001013600e41f34003a2be10e48b3400190ae000c000803f89a6007ea3a882c8003231c0018001003e203c18181af16fe060407682d50799007e0008003008e020c03f801f01da226200fc01f007e000c00086f301fa11fc20b80471032016c0d0817b01860334065862900fe23f431687550a860f3c19782e107ba01d40f08347018a1084027890512ea261426e83d2818b030c06680cb0c52021403f8417026628ec080801d11ed01d620b823680b7011c4248002808f000c00f803f08fe000437980fd082e23f4382805b0efe00b4015801b09e21954333842b0962386c26389c50362036418083e0807f000c00f803f002a009c0bd88950cb61074124403f8002016c3bf803f008d016e19f81fb1275011e001818d0002007c016802b0036175427886490cb61bcc19d86d708b23c0c1238104807f00043bf80030de603f422f833f054a101a019c4dd1855002e0158709137500060008003006600fc1f083e703621f7406c86af006600fc1f0801f0002000c1f383cd05b206c43ee80d9031a016c23f87051bb233b498d84170d5a0cfc0058639008e23fc21182a080b718b40018033007e0f9c0c6801f06d60cec36b86e3067e07840c681a1000222344d984190b42047c48b85430a82165402d8d851b522c0c6ce405b81fe206c32e805b0b82135468f8d250ba638346e7405b9ca6365a01fc33b06521b5c37180010006007c02d803f11fa0acc08f8248807f016c19386e10dae1b8c01980010006007c379862d007e196c32a875507ce0f842a181b1031a075c3ee80d9130e12c451b8421067e07840238075054605c406285eb103617d42fc839708c503162078abb06ea30d203acd85090a01d42518469018a34d420785eb091e204c40d857d0bea118423186971cda11f2062cd311b1a2da41358c08809f0b74027407580ea013e2f58e3b018900fe316805b064e0ca436b86e30066000400f895d01ee078408b8acd07ce06840c6875507c20ed42a183190fba088c210803f009e0a8e0b88da6809f013c421840f0f9a17ac2308463103613742fc8396809f1ba40b88d4519120e645a9403f9b0a0a8c01f85eb009e206c2fa814308c50a8e2078d3484730b742f5881b0bea17e4230846309ba0e5a111c6d70dc63b4a08bc2b30856194a07bc35904be0acc308865280b70ca40018591111a0ad49a28e1680670cec0008033067e0c2431c84490dc21b5c37182230546007c04c805b19c623f42bc853b0565016e19f80330612088c00180010c7214740238099003e1fec37186d70546078417086a71296114c70f85430c5a01dc210805b01ee0a5468a40f781ee17ac40d85f50bf2118423184d5022e0194556411793e633f207bc275022e08e202dc0f70716121403a88430bd61f3440d84630bf211f44f9805b16b900ce19d833f0926000415180330ff60c9c100804709462a3436b86e106520b1c21081e105c2007c22f87550726150c296862d138a06841a380c50f9a17d440a883f0bd603dc5c38da689270cfc54686e10652000415180330ff60c9c1008047260a0b1a247c5eb1036) (ReplayFast.packedGroup 6 0x49ec26e8d8e8017193c0054053911a193c00d802b004e0b140b38255027d011e056805307de026c033888d00020f1c063800d07f200b402080d102763bac0fa804682770f1c13f813b029a058e5138da6829b18fc3198d1905a6361c26a92608277499494487d90276103c1b540d1800208dc3bf814c815b014c1f78067111a00041e3842b0fde2b34504856f0159026e3bf806700a60fbc44680d1005a09fc04d8001078e019c0208653111a18b40a681c71bc20b9c0f0825b02c614340fd867b1b0a25a42a982a282c705c416e409b80ce010402983ef111a0344000802d04fe18b41e38543029a071c19f81e104b60b740b18171013606320b8c90b134619d44704163878e05340b181c70a863784210852d02e223ac6d38d850282308a0b8cde104c608e41d04163a1f23db422890f4829b37844748c77029903461f78001078e10ac3278a090ade1fbc056ceaf0a5249ea029c06700020f1c029800d01a21bcc05640d180a6018c19d40ad845e1dfc73040638dc62852029c04107fe014c031806707e222341fe802d000202b40b88eeb03ea1b74023c6d7008e05d2056c06707e222341fe80ad1dd607d436e86d7008e03442b8816281a30ff422940ad87e202b43d18162815b014c02083ff00c6019c1f8888d07fa000401583c70e260344056816680a7019c1f883ff008200043f78eaf078e014c1c6927124fe10e49334171878e0344074c1b9031e4974227926a81a337844748c7702e102b632185711186376a031c64f1829014e446806300a61882031c88d00a618ac12a80d080a71b5c38493030ade03a2020c001078e019c03180c7001a01042c98df712ba0fbc446889b00021fbc1e3868508562b3475782c48083019c03180c700020f1c020895d004a020c00a802310321f4c6fb872f0be61fbc1368acd133e25b44a488c51262212c48a404180ce018c06383ef111a01040bd802d1efe244400087ef1d5e00b47bf83ef0036132c1e3811f24be48bc162842b1d321a3c05682d124c24244926848b05122d1a020c1bd00a6018c01687d3003601040fa87808083014c033806307de223401687d3003600041e380c7001a15e43c0834b008224dc01c818080a7014c03140c7810a0fdc4ae406380020f1c03380c700c6003444d818686b3142416088170b0213da0c3c187037b2b34342419b9bc20eac286867b071d061e00083c700c6003403380c70b26252c3f786851d623abc0cd849f00ce031c2c980011bee06fc4ae818700564d120cdc067111a00046fb81bf12ba00ac2eb8e1b013215cc504827880c7031c0338063033637643688cec8337019c00080c7010a25743f783f1111a3abc031866b078e15e45098f091295018e0338001010a25743f7802b098e1a2c3428eb105b6066c031864f0e0606f2031c001078e3abc031894a83374d1424d81bf1f51018e36e852100c6096c98140c7818e05ec0cd426d92ba4bbc065868e8337031c0cd826c83af4d14708419b818e193c34240e987820d62063c067018e269420b8359067d031e00080671c0225743bf80c700ce00042bc888d0b223a6440081bf0315031e06385d70002019c3f78eaf0c9a0f1c2bc82d5067e16443138793049a03d2063c0e900ce00042bc85770b221acc329833b0f261b5c2a084cd0a7e1a3406388d681d3000400d802b004e0f1c0eb800d0ce6019c2bc8577111a0cfc2c8886108061e4c074826f049a03d447c8eaf1466190442e8f9681d307842a183c7261203d447c8eaf01d21adc73c86fb033630ba0ebc1d7010a25740168f7f12221a1456681d700ce02144ae8eeb0dae1b741f881f5111a0ff42bc804702c5075e033808512ba0fc4446802d00020f1c13f81d7025215c41c2438f92ce30e20e3c6e9038d075e033808512ba0e3c98183f1111a0e442bc81d686b3058c12d835883af075c99c853887230ff43828452871f019c042895d0dae0e3c4ac8129005a09fc1f8888d00020f1c1c2c3850002058c1ac94470072097412a825b0eee0d0c7688b0a871f4ce4033808512ba0fc4446838f0ae106e693e81b924dd0e3e36b808512ba0ff40158dda86d735345fd8d4886b30dac2238359252e1104947438b8e4231221b5c7b10f324a54221928c86b3113421d92a2868f3fec93e844524dd0b767fe926708a249fa164c653047e1fe2162c56f141216b402d9280823f02c408f8d3a856707840fd42639c4a4bb4111840f0ba234fa0fdc6e903e3216c71292ed0dfe103c4a241c78dd63b544f88d36837b175c9828980831b378442d850d0fd619ec4b489971a29026e6f0809b0d7e174c0c6863f0bba205c6a6418da5da271c4ca414d91f2242437481d3029905d6133892904c505c647c89091fba08dc0a6411f8812103c68940b18816103c67d40738c6a05d2033c00100e602c432180390796019c08f833f03ea096c0b884bf082d05c638d833f03ae05c208fc073016200e40e38067867e07d405886430002019c0c6833f049a096c06483cb288e12ac01c807304da047a0dcc43924c9063e221843d24c1047e2ba833f03ae1bcc08f8213082e05c208fc33f03ae05c420e87ef0a6a3abc11f811e82e305540b8811f089e452409b91b2831b02c432180730072159c2c4894681ef167c20086670ca502c607b8001018606e405840f7867603dc070816f8652))))) (q (q (q (ReplayFast.packedGroup 6 0x1be437b837b0c8903465eb837f01a107e636f86d906b507d67378ddd099d07ae2c881df802e06220eec8db192d076e5fe83a31969074660083a31971071e364882b07621dba0e2c32b03bd0646259802f0dc610ac2a0412b8e1602e413d827f04fa04ac0ee81db01a618741b38533032106f62d884cd0d5906e643988de83371574771418f85f6001a0c6c5bd13bd061e2ae8bca830315740bdc17b07620ebc4e5417b95ee0ecc4ee417193b60ecc1d88af482df1c941df83b1161105ae4f98ef514d5059e497874482c7002c1c38389155103d600080f482ab01fc0618e84829b0eec07f413d810601fc06180cb0ff904ee00586f30e9904be5538105870e3b6a07fc1d1090103de3d98cac81eb0e24005893e81c3139c55f40df89d22102068c5630aa22b02063c56d264d02c60f0822280a7105c509857900a5025e2128096815b34941ec8db48153142c28485f90b0217a435f85d109fe350204dc299165d01f65be886916e101be3888847102a17ac72687b31469019e05480f100f9002e42b800a80c73fec932845124f9018615b812f0329014e294811f252900ee3fa86a8801b173c111400b80161bcc006803b118e084a023c45708ba498201dc00b067e019c19d81f903ea163419481d6807328a409e814b22550036033800b0b1a011c0058039011e00ac6f08001078e0034033858d024e0cec0c486e306321b5ca23839308ee18b401d80418f0a1e0a01dc8ad11f2242445486eb112d00e6006868500021fbc1e38eaf0591003619d800b00ce16340238329001a049c020800b159a019c2c68001067e00ec26084df0aea038412b803900a500ee19f8041159a0034137824d0075014e1e38777078e28a413c8eaf11f218f460c4041801a019c327804112ba005406180cd112a190c19e857514850106327832900020f1c0068067024e01041f78611111a137c2ba83430fde3192020c00d0c9e0cfc12d803b80021fbc7578329024e0f1c07a400d8676019c005870900760c9c047800100a6257402080c30c860f143e987ef0019014e38486e300760ca4103842b0a6a0b6c4bd403b8016019c2c6803b008f22644ae403b8076002c04786e10e1210ac3f0833e80771c2400580670c16010400d8027011e0ca436e86e30e121f9401d816f0c12252c9a28fa9288e127c24d80f680831b8c2c6895d00fe2064304818a8077105c03184c718b50036048808501060f1c4cf8eaf0fb1002e033800b12ba0004700400b801a002c01d8eeb122216cc4a8403b8002019c005817b008200343f78eaf1bc2009c1e3803b08060fbc1fa804700a6161c6d48db50ba218cc030883080a708bc209833b1c2e0c640a78da919761ba4037863316ee0e646d640478056081c31283690c424c0c16a824d024e041201dc02d04fe00043f783c7111a0a847578da90076081c6a7840f1b6a18cc932403b941215bc931809b24690036005800100ce18b4328864d00761fbc6f08053001a100c15a85871b5236d4495806103a5003600580530cd6019c016803b0002010413f87ef001a1944326862d078e22346d480ad1a9e103c47183f724ba059c02385fd04aa481a056d2672472026e207810080a700b4033800b0076000413f87ef001a19443168053082e08bc19d8e170632053c6d4806f997603fc4098f0700c331dc5c240538fde0f1c4468da901623a7c917404791c221a46d6403b8c9a0c12006c0010ca20552005c02d008200040338047001601bc115800d00a6100c030809b018e00ec31f86331b65026e1e39289247202b40b14061921223e4319806080a701040238067001a002c029809a818f031c6d3409b80020f1c016806f111a08ac0e38de1013623ac6d38d851a7a1d1426e8553106e273406392390d3e0f6c49c409b911a00b4037822b00020f1c04d836b081e499491780ad8c6618fc5068daa813700041e382492511014e033888d0082011c016806f001a002c0008052812f17442ff87af0bc9014e47c86e9115a24246f0840f046e4a6c495817103a500360238067005a01bc115800b1bc200041e3862d013602b415a81c701a201040238067005a01bc056800b056a100c04d862d0002003401dcde102e22324976400d880618b4016806f00020f1c1159239001a07842f58815106e160412d8ffd07de49c40e384450d36014a006c3f1001a121c0b5832f0452478c0e2894b093e425493f80df0076025c14681ea8203351c4f38c8a815b019c446809b0c5a011c016806f0456002c6f08001078e071c05680d191d6369c6c285090e8e137434d80c7818a368a056c09b00020f1c056833f04b63fc40a190f4815b019c023888d013600b4037822b0002103c1e381c70335026e3168067005a011c037800b0002026c201806081370004033804711f218b4016806f00162234456840f00c101be0fa806e80c323e437489091bc223a4495858100a61ba428481511345014e6f0890b0a11002e020800b040e019c00087ef078e2b34757805307de2234504856f1b7a36a431f928280a718941b49303049615842bb9251250a4a0c34a8dbc8017011c033800100821fbc1e3864f1d5e002c06383ef085601844468a090ade08ac6d4810124c6103c6a3400b8002019c02080470fde193c75783c70de6014c15a83f107e6003407e822b1b7a002c504856f0202) (ReplayFast.packedGroup 6 0x3bc05542438aca01ba046c21b0a6a1e04289808d0cd1085610a81ef04c1028e05181ea847307840f781f7049217aa117c0d506023c42002c0050002058c002c0051c9d080e1c489028367009400a8202800b0d0400581b3000a08bc348866d05fe0c141e788af1be62dfc3f18319104a07bc12d8ebd11f61a4c05ec123042638bc6e98e27017a38aa117c0050366002c387865304360c1417d88af105a02fc1e1822f0cde162c412825b0fc60b6c06a842d0d26048c3988dd31c7e111471c422f817e0f0c17d882d115e002c38787e30562105c07581f7043603542d4842d181e199c334813f1886386a046c1211a8500160d9830505f60014046822f0afe14bc0ea8238845f19b45bf8d1d035e193417d870f03de07dc12d822f0af209fc2ea92f51d6508be0d785a1110a04d674c80a70375023618280050cda023418c8824811b001432681b3060a1c3c046857904fe2dfc1e188810cda0c9433484f1026a124406a84290b564ce468e413583c21c3c509800b045d023618280050cda02342bf946110490236182800516fe06bc326866d0d220bec1148283068207bc127825b011a3af424a82df05360a749d593c1026a0ba2117c1b91022211c5cb8199902a095a002c3050366002c192870f0ca6086c0028a130af205c433782dd104a07dc12d82f70332048433484f1085616ac99c813e833307bc329821b0e1a350c77986cf045d0016182870f0ca606cc37884eb016a002c00280eb870223c205ac21b05f6209412f872907c2511c26c8ebd055500160d9830509d61c3c329821b0bda0bec3868229068207bc0fb825b048604843338669085609e499c828b000a0bbc16f829b268a02d44cc82fd1efe115407593c103321d62145c6f103da0f82121c1ef0de2194c10d870d1a863bcc36e822f865a194c0fb8669032210ac99c8278840f144c77041bd873a119a0d9c1b3067e06cc12180a70cde1c3c0de82fb18ea0c840f782070ca63af45bf42079d7a0ce20dec5650366090c0de870f0aee0bdc0058325053211ac145840f0686193417f8207045e075438885d103c2406a1a1c00b064a39a442288470e22513c35c8dc4848706cc121833f920e0c12121c00b064a05c40d9870f0aee1f3a0dec25d04b607520d9c00b064a1c3c18282fb067e19bc0d9870b020a086c41281e104b606f426f857505b60bdc19c83c3048622bc2c585c901aa1cc423284c90d9609e2121c70f09be090a19cc21b0e163c3c7438124837b19bc10d882504b61c2c16281050bda0bec11483410de206f43cd80bf1172001c4cc8f2905de0b7c14d8ebd1f3603ac19c93c10eb2066417e41bd8b1e19bc10d88250aee219c38582c503ee0d143b841b38cde0bec005870f0ca62dfc68e87f50112137c2ba86931c86391c10981bd11a502263378d1d11020bec1e782290506253445c937913323a6418c944701124f7479482ef05fa0b7c14d819903650cfe192800b0aca0c9a19ec345085d0c9e07a81e1102227a41938e4c86534b741f343278df229fa18cc24f28c215fa121c8110b4a27a412185bd14610c1600582e78e1e1a7216ec01509390b6e0418015004e01fc04280ed09510b567128bfc85a3002c0b8c38102e10b26041869885330e1c14c42c580520cac10a8e30857f216c3608222852f09ac14b42bd8b721d3a15bc02d191d06ce15c8f0a8347068c0d942b58e46168a0eece5f03ba4d12151cafd10e509be2e8826e84772fac11d84dd12ed0a8668e88d48207040c43142878aca20420bdc7671e2d0416326820e81eb0a1c07a8c69020a1dac07a8b79050e03d4387817b12410a661c08bb082f704142b2832502f50a1e3b5810581ea041407a870f00160a1a0c0c9dd074e2e620b3c761102103d60b380f50ed6393a07ac16701ea0a220b3c16700160a8a0b3c1670302002c2b1838117d508ee2af8bea830306045cb8181001627bc1d38ba683670af49ba41818c820e040c0418783d220420c0c00b178605ee25c86b50e2212dc423417985f6185412f417197d62f4c15f8bc282df145c408416785321dac727816705321c3c158838102e20a64192876b0dce05e415081b30fd205ba0bcc2990ed605c41928bf517862f740bc81b282e30a643b582a305321dac3f18167030e1ffc0bd8181047605c20c3c2990ed61f8c19283810aca1a4c0398bd282cf0a643b581671c9d05c61c0817082cf0a64192876b06120a9c0b3818705470e045fa4187870215942988bc317ba095c5fc840b084a204c40d85d10af617d4300888708c5059e14c83250ed60a8c15387e3038e061c1c08bc902ce2ef20c3c3251bc20e040c3869317a62f0c38b8bf8830f061c2ae83d917750ac617d80bf115e0ac43a5825e85630bec06d92d90556006475e42a7861219347bb42a3861219b42bf80bf115e25bc75e42a195f20ecc4ef416f82de27ba14cc001195d05e62058178851b03d4657428987120dba13fc02b09e507162ec81c480b313b402c42798fc2196a083c2cb020d05862a38426827704ec0b0426f8e4217ea136c63f08d9098e127861684af2f0c3808bf884ab009403f88990e5e0ac2125cc97054e39da124c403002508e60d78b7f25ea03bc25d4237977e10445e541678ab210240b3422f870e23ca0b3c6e702ce211c38886b51c1d059e10b8166845714044f981c0840f)) (q (ReplayFast.packedGroup 6 0x3e5202dc5ad00b603ac33f857725550a661ee88390e610a5e2c8936b024a13bc70b8f9485273a2c7054031811e1c1c45e8acd0dde20b4269849105f6094c458886b192e07740528865098a13240188e770492127c1498ef3121e0d8a149c6ef024a4c4c0f6428b859632749774207970a36ec5258c03020632ea0c4c4ef0a060622073c4750e0e0b2c07385131d160d8c1ee88b48313004c052818881833af410d8f0f01c63dfc2968cb281070a1c309821b09d63274386800b040e1b7424883e106c64b6473583c3000e0304090936b28da0b7c3168c43010e1cdc04182ea840f086c1034287843613ac64e830705ea4b6410386d900624c14143420789d61bc426c8206850f310c659420789d6327438682cb040e039a140c19709ba247c26b8195168909fe11f8653222d09e6323825e84df2f8c6ba8c9b16c21744149409783d2025a02ec86f0f5e0172124c7070dde1b7c37188b282df345c0b7827e830f092468b8187011e002c140847504f20a1c207863f04de201c40d85f50cba39040dec55b09ba06f2140c2510491061e12487071a2e002c140931d04a2150c1378287030e09b45ee418786f2043c666840f09ca061c403416f80160a1c0b78e4085030924383800b05024c742b6827885030924106c00b1c82002c68b86e905021c8414384dd041a3554666428798020de467742819c66335213fc00b04f32f4c1bc8cc684df2fe41bc8ce6812f18cc04b42618806010a12bc40b09321c02126c54d082a0f92124c00b0d39090e3b8841b07a108ee00b842f0dc638c20b7c40f02dd037e37e80de820707a40814187830e206a10ac4e50a8a371a0c0ca070301080e3c48ba50762283a100cdd7160e0e945d2402f805e064421583de8397103c0e586330085072e3748d891cea103c2a981728373193444e419b83d2088a0b3c167101505be374816f0a16216c2fc86ff1aee1afc31f85e2830f17e427e417386b21aec35e881f0bd105c62e886e90bc63fb440d86bd187505be35d86bd1aee18fc1eb41698dd20b0419a835882cf20d402e41639b922f420a6c40b0ef501f610d800b113a01f412f414b8cd6052c74c82a0829719ac06a84c3094d03fe342823f0ca60e3495780eb9a12278c6c940d1863a09ba03ec62d03c2389406e8bfc808721a4021807c80df1ba428485810f6603745fb403980de00e437485090b0201bc3d980d108162d1a037c6e900de3fb45bb40d183d2177c5648bc0813b1c7c6dd408399362f8c14b8d7a80e7326c5f183731af501be3748ddf1fda2fda021cdef029900e62058d1a800b001401c8015004a010c100876b00720014021832502c621c42db8286808700e400580ea8073010c000806f00e600e402185431cfa1ba41c0814b028e15744ee8bc502322e62037ce4f00e600141928083070201ba041c073008600e4387882d1cfa124417a80d510ca16a42ba40738072010c03985431cfa1ba43f183810296051c2a889df17aa04645cd4073870200e40218005064a1ba403987e3038e2f7407f8ba680e70c9473e856717c2378442387b70e8900e602180010aca00e2037c69317a6071c039403980720e04002832500de1c8419280050f6e027201cc565007200141928389010625940684083864a001401c804307021ba44f78be5038e1c844088745090607844048bf9054e08ec60040398aca00143a9832500722f9439080050dd21edc041932b0a1213ac35b85810bc6100c7ca416387020e24526414d9bbe2ff2041c7b70702020a07fc6f91de103d60f480dd8dd20afa068c16f02cd02764e38bd281072fac5ee8ba70e46152a037cb6300722f92021c16305cd00e61d78186806b10948f54005800a00040b180059c9e0b9c01c8005079e0c9411482fb115e085405f882d006a19bc07a8ceb1d7a010c349834121e243ac004859d0f4239740e590e3049a0d5442e90ac808703ac19282e7007200d4002866f05f620b43f183270a8603d40fb872f042a0cf201ac2e705f60f9c0028035113a05a47bb403580720b9c17d882d064a001401a80bf042a22bc1078ebd0d0a23ec003858b0e621a4c725403585f60f9c05f86f10f3600d4a23878c80730b9c0688e4f05ce03fc0378005064a00e4021866f02e1010e01c8f77113a010c1418083011a086c11485ed079e0c943878341141215cc79e8f3b24b6489c15c82111cba1e84172815d01ba472433e909880733ddc44e803901861d7a01cc5911eee2274021821b064a1c3c735808d02d215dc04e8f1d007103fe03782e7000a393c194889c80df0b9c0688e4f05ce01bc002821504ce0f8475e94470555034617d8e4e80df0b9c72782fb01a20b9c0f7806f06423af405f406f85ce03440f0832505a21bc42c880ff0e520f840b9870d09d601bc1dc8e1f06a20532037c543037201bc42386b70f5905ce0f08531048503fe068832505ce001416885910de2083c1928173017d034600282e7041e034417d800505ce083c06880ff07ce02fc0f781bb1d7a1f1a041c08300fe0aba0b9c0d90e6103fe00282e7041e03440fb81ef064a092416887290e5a1cbc1f083e70376030c079834504ca0d5c1a786e501fe0fd400940d183c20c9410181730546150c068870d03361bc4309861909d61cac02586d282e70e240b9424985ce0f9c0fb824903de0abc23d82808493) (q (ReplayFast.packedGroup 6 0x2c01782fb017e03e445781a10d0a3af46f080a1031e07ec0f082ab010e036c055825f00360d3c2ed86e509c61a4c374850b0b4e05f41fd8a2e805f004c993856d00161a4c993856d0a8622f43168acd001637844e3806f01ea2d5a009c187000a004c01780391a2e0c246b48def09220f0c06a804300a6083c47a866d06324ddc41280a70565014e00581cb1a9d00e60c3802f0026001401c809d1bde014c0f0809f0146051c374800b02e6100c4a1810f15a1028e6f786e91a66352c0a081471845027e0f086e910b61ea4005878b013e155c374885b0f52142c2fc800b10aa1b0c5f1409f97a20cdc645405385f60754029409d8072061c009800b159a22f499386850c5a150c0508de1013a271c0fd833517a502764e386e910b61d14994809d0dfe20dc2be814d05a625142c18cfc8073004c00580050072027c6a7810f1805027e6f086e910b61ea428585f90016027c509840f0a0100e69938543117a18b45668de10026002c374803910b61bfc4e3806f066a38943d98d3e80df2ff45e78bcb02a22bda01cc62d1bc2002c056402f830e00e4184802f16fe06bc33683c325ea05949bb402f8072061c184802f065206e2017c0130016001401c8d170cbe061c037802e813f2f44645886d16a901be33583091a2e002c037862d0d6101be32f8def00dd00e600980050072028c0c38005002600e404f8053117a02fc07c862d07864bd46f080d502ca03cc1598178813f027c051cacd00a5027e005809f0cbe37bc051409f80161ba445e93270c5a150c6f080b30386239c0d481f102a207a45fe40398026002c0c38005016a197c04f828305f619bc01c85791426086c2f683cf04520d047218e4721c243bc15c82111cba1e84172815d01ae433c39e8730813f004c0c380050182002c05a85791bde197c509809f1c86391c080812b21d103060028039016b002c56688bd264e18b434280a1016a070c47381a902a22f3205ac5430165028617d80bf031e19bc39d80f926ee028439e40b39bc202b64e386e90e8a20dc0568bfd178e2f3c4058bca815b1ba43a2883701ba07a46a68b51169e202c5a5409d8dd20b044348fed1a7d00be5098579005d01be037809d02c5028e374885b0dfe028c73a8b81100e398c56840a9891a10ca051c6e900de02a478984112601027e20782c08073002c32f8038813b1ba442d87a90542142c2fc885904dd00e6509857904fd00be08f8404802702740c3802f08ea1c1c45e8d17013e004c1f382fb04a619c414b82a306c5004e0c3802f159a345c04e803908ea16b434283c3013e124406a81f50b221c1c16283dd000e101c33880a30025027e0c3802f117a027c23c84750e0e2b343788883024a4c4c056409f830e00e401784751a2e027456686851bc21c1c1628ebd078622f431693270de21ba41ee92f503760594003834901e6023403b80ed0556074c11c40778d0a0f7400386f10ce21cc42828076813b163c0c3802f0e0e11d41628039078622f49938d17159a0274248818901aa327404f83e704a6039a04fc491193a4b6434282c51d7a1bc41ee80070642023409d8279069e1b94989828a813b061c0178acd1a2e00e423a8707058a22f499386f1059622e42ed809d013e0974056c8830042067c0a08122813f2b3468b93270e0e11d416288b907ce0276165868507861bc41ee92f502ca001ca6984a3011a10542818513020d00e60178039030d023609293130041022686e81431f7d020e92c91f103fa492a03eca3b052a06545a4405b8502064a024c049029205047bc4049a1a2050c7d64039917a056423a8292805f061c002802f009200e4335858f061235a41e1805902961ab43588eb30996022201cc0490612002c6b4805900b618b4059803880b70c241f392f51d661aba01ccdef00710166184821b0c9a06e45728e6a80930c240058591092235a41e180d50092168433584c3266e0394250862d04c101262488d6907860354021804880af21f421840499bde02b2021c3090016041432682a703721a0c02b81d8805f061c0028049005e010c017805b047e36ec43484031371010e00580051bde1ba442d86ff018100be02d805909d6086c3858def0de201f414d83c30086350c77986dd06560cb464e802e8087016409083511372086c0058403082a010c430862d0a424d2a02cc70b058a086c2c7857700b208ec1a2824280b703fc6f786f100b613ac041807d80160bec05a81e103ee0234316825b1c4a01f45fe810b1489020e02d84eb04361c2c04e89b70106042470f40838436027400582070c5a020c33986250a5a186204ec00b080605ec021862d0f79020e74f809c809300146f786f1030e002c374885b0dfe0124041838d0d0a03042758c9d047e194c7a283ad268a194c04f92d901d60bec4b88320818336ec6018d651b0236d411f88630662037a041c591055e0a1c041832103aa07bc060824c855f1c2c2c882c50aee0932024c005009203fa075cb851b7636f40a88db4809300146f786e9030e1bc402d84eb01d6012417d80a3016a02340f0825b0c5a389403e8d8f028e05044e6404984361c2c2c886f10ce20abc0248ed706c5012627586f126d604841a880490c5e0bbc2488734855f19c410d870b06be0a8e36e840685432fa45b581e90f150a6e1f083e325ea21aa024c5910092) (ReplayFast.packedGroup 6 0x3c40c5404d8362003c04f401d803a05040a480531ef1008646788bd264e19542c884751bc207fc2a186ef07ce0f840d081b100e20f0c05c80d5038a007413887310ce20624010828b00874c9c45e87070dde0cb430d80428043164478e8e731f2900763a780530949003600988bd0c5a071c00688b11e72007402a84e1009a008202dc7070dde01b40a94055917a22c44418013117a22c40ff805b04e211d498d805480b711d445e931b1162220c3a7895b034e067c02ac7070dde0232026c74f12b6079412081a711ce3d8a00ec01d117a071c316875d00430df416a401d801a3ce445e93270dde00740098923087e22c40e381ff0a8618b432a857100aa09c444181210a5a0f8c1e18f3706aa01cc3c8813f0b9e03c40268403111d007600993270a8611d400e88b907c60f0c18980f100410076009801c801b00341f34055859a256c0f48a6914062ff2029c5170f81008e4e38a68804307fc054401d8e9e256c0d38052801b004c0ff93270dde11ec03892f504fa003498d801d0ae2059402d80870042008c1388019005a015420e842300f20184473405b88f64bd4006931b02ca1a3c00988bd0c5a4c9c2a1800d003a0b3423d827d00e207fc02d806f0cd61ab2037c41704ea476413b907e80b701bc004815f0522439200ed31b08f609f497a801300e207fc38386ef08ea02241a48eb3037605944428555011a316c00e808700461d9c03e401d83fe028a00dd0d3048a3d92006c00d0036004c03881ff010e138200dd327001a15c400981ff08f609f445e8655038a01c4303801d004209c46f092f508f6071c45e862d0e0e1bbc9768403003619c41f0834f10fd00860f2823d0482239c7b5401d8026138200dc01b009a11c41a783e0801b22f4009865525ea11ec99380710342071c0ff85430c5a1bbc23a80210526021c79b892302ca2214029801d0ce20b2c006851a803b1cc41b28505156e316c00e4021802607fc23d827d117a19540e292f5264e01c438386ef0c1a184430380210e5219c41f082cb1fce23040b285030099008623a88bd00261954303861125ea11ec13e932700e206840e381ff0a861bbc00d80210eba09c40218365024a016a010d2f50e0e11d445e80130caa181c00d861108f609f49938071034207fc2a186ef00a602d41388020803735e40d280ef00361cf4a6984a6816b07fc2a1805304e20d940e3854300b5014e3a781c7119a014c2cb8ac6816708b409940b1882e09d48d381491f6902b68ec82451f6902ae11e82411ed502a60b689c281471224530401d8736050c00e40898e0e02241108292811300a41958472810f021c044409f87c20a4c21f94da813b003c0d881530f2e51ba04dc13702923e02044c7d1105e3eba043c23d045a09047e24079a1ae436c21c90d480e7149c0f6406f91ce050c0ca405b8b5a07fc02d808900a7378437493250e9d010e014801700563a444608570805f3d9409c909e8047088475a80788027002c0028013004623b428a893107461c8c048899f0ba600bc17d80b1059100be2e988ed01223d0446283950206043c444889512a9008e00980270046005401287070086004c017800b0b6e345c0298e0116f100be3838013004e008c00a8025005e010e98e8251112215b400a8027083a030c06580cd011e21d496c806f02620c6a017c02f0026032c03983c9008501ce0178013004600540138025112205bc0178013019a08342d78536805f004c06680c3004e00540058acd264e108c96c802f10be15b420e8853015101be061801525b202a2017c013159a024459a802f05f60b244cd81e1058d00be00980cb1a2e03345668689002a00940058205134e25f4478899b1196268426e867503d247ca009c005002600bc68b800b18060e8c65d40598c7e27aa021c21b086a193c0a98e8b01f60e7a017c00b00261ee4009800b000a00bc0218013005e002c45e9327011e18b42b6803113d206045cb82150319010e10082fb105a080a017c0130016001401780531806004c01783a30086014e0058acd117a4c9c34280f90c5a150c05081a100a607445f584dd0b860664404405386660e8c029881b0cba016465287db0b8501660298815106e206c32e80591942136c63e405983b6202c654405390c603da021c005197500e63d982370bd500be009800b0f6d004e0c38013005e37cc002803900b2345c0214039830e004c01783091be61a441e7834100722dfc107866d115e0c649bb8825288e33ac14f80bc807300bc0028059000a061c009802f1ad200e402940598016345c60140539a2e32ea01cc3b51a2e014c19b87ab0f4e16049f18efd00b237cc005803902ae01cc5b040539a2e398a01cce2d148100be0c3801300160014374802f007206d441684d30b1a03e417083b51bde4ca428693e30cee014c64b8185010e053c60183351dfa026a029c00b180606d46f780f90dd24ca49f18053165e1f1407a405389a60ed477e814f1cbd00e6017800b000a00e4525810b180500e60028187002600bc01c80bf1bde0ed400586e910b64ca43d493e31976300c17d83371d7e078413482ad0cde0ac201cc02f0016001460180390087042c5254039805e00146f786e90016216c3d48b85040e300c0f483370f8900be009818700621c1c009808f058a061c993856d0a8622f43168acd0dde)))) (q (q (ReplayFast.packedGroup 6 0x1fc0408025037e0554011816d04822502012c00d002a00a4010801301864dfc06680cb004e009420e804d11022cd498d85b70442108c0598085002a009c20e807f094602440fd404d801a02140148015004e107403f80c30946004c01081b3009a09540dd837d039101360068085002a013c06180cd117a004c32a9327004206cc9bf86ef0552255c04386070c2216bc3ae835300363a6c026404fa64e00a42b8402f86fa2362014c475001a030c009801526fe01fc0408663019a030c06588750376220a010c00d00262292007c38306fa01b45fe804f17510036383800d07264c742b6808f0dde004c0078857004200a403080a30c5a150c6e3802f0cda0c0c0d7882d00e2171c3988bcd0245018604780130e0e4c741c9864b10ae18b42a180a3081e13e43f6858106461d8c2f385d106fa2c02014c707001a4c742b6885700fa00860068013001e00a402d870707264c7437780210cda0c0c0d78089036e01c42e285c70e6208bc7948123180a1c740e04021811e0384325862d0a8607fc6e380610b1a20b445886a70e7600841384061881e08ac3f68581125629c449a8a5c80531c1c98e856d00e5003e42b800f00d200a4006808f001e018403c80a30e0e4c742b683930dde02744168c97049622c40538417081e0b8a051c4e709ca0df45ea409d9bc21c1c1c9862d263a150c4e38707263a150c6e289e880f30034383931d0ada01f2030c8570e0e0e4c316931d0ada150c0478013013a026c01c807903ca018427389d1081e01b440f893480c30df4030409d8e0e4c741c9862d0ada150c6f081c7138e01f61be8bd2801f215c007407380262af2007c00d0e0e4c742b68543002601f403980890c3e01e400784e71b8a2ff41bc8aa281131c1c98e856d07261bbc4168c97049622c40538275082e0b8a039c00d0e0e4c741c980130c5a15b42a1808f0dd202240398079001e1c84207816b0fda1fac2c0840d0bd6299c54c898310a102260068707263a15b42a18013157a2b3c4e18a77152a13ec3ba81570fce06849f1811b07c501f638383930c5a4c742b68543002601f404d8079001e0ea4044409b89a620b464b83c31c0501f6009807c81131c844e3407d8e0e4c741c9862d0ada150c4b28923138e2af203cc07906fa0e0c5d7407995360de45354073804626bc1bc89b4801f003c534406f881e0f5a02ac7070575003642b800d0051003e1bc8a96801b0034007870700aa0e4c325801316fe06bc038806f00e6105c1be830317a6103c0328fe3047a08c405683e91f8d01ce181866d035604d49bb406f94ee4c741c9862d0a862af408789eb15cd01861c18baa80ab003c00993270a8601540308013117a18b4993854300aa0df45e98e291801015653b8abd152a103c39183a302d1003e42b800d001e0152036c3831759003e009805b0e0e0e4c325862d08ea004c0d78071001e01842d6837d17f22f743e0825705fa25345e1400f801e2b5a02ac00d0026015402dc02f18362aa202ac013117a4c9c316854300aa016c034c37d1801016e00988bd0c5a4c9c2a1805500b601861be8bea80b711d402d837d09ba2ff4431881b102a197441b8afb0b85016e0f3823d09ba1f04350405595d61ba402a8a7715ae2a5426e8723074627340a080dc80ab0f3c14186e914ee2b5c45188a1152a13741998723056a20f43b289cd101216ec0d140438f9a20240de400d90ae0034014c02f005100e61c1837d15e500be1c1837d177100a60098aa90026306a011c38306fa276200ec40f02e100666ec8416801f1ba454a8ae3159e2b1c0688a76801b000499388bd002607fc006801d2636003c1f388b10d4e006423a80290eba09c46ec802f004500a60099327117a0f9c45886a7003211d40ff88b704e23764058401983fe15c42d68407033e0bbc13882bd05f9003e45e801d2636003400981ff264e01c400c847500521d741388dd9005e00e400782f900b500e6026801a805f18b43ae801303fe14ac296802f0d4a1124267846906fa00e4409857d1d9d00be1f08355010d00a600c8475117a004c038931b1bc207fc31688cf116e09c46ec81fa80334c9c45e801300e24c6c0ff87070dde15c42c8802f0eba09c46ec8407011a1a9c0fc83e1010e0f0c11080290032075a017c071263607fc37788b704e20234026802e803b003400e83e700260f8c1e1831301e222f41f388b10306220a011c09b1f4a04e4892401d801a004c45e862d264e1c1c02a8655004600743ae837d17fa1edc7124023836210fc00794db00c10076009800d264e015445e862d0a86378400e88cf004601c40ff82710caa06c438386ef07c20f0c06a842d00d2010c026806d099a14947f386071de501b645e8013264e19540d883e10786035421686ef025607140388de10a861c1c36284e30dbe06440368489014a19c433e406d87f62952034c62d00e6173c4678de104450186071809c8047145c0114055a64e00742b8404d828604c47c040298e0e1bbc01482210a3d00865fe81e914bd007600680130b2200741f383e30786014c189401d803a22f400993270caa00342c8847503fe1c1c37781b100e2013404f8087043a1834308860700d23f9c20381890ce1007645e8013264e00342c884751bc207fc2a186ef119e0084458843f0b62007413884070ce201341f1803d00a7) (q (ReplayFast.packedGroup 6 0xdb41bc8c1c8007000c009801f002d004e001858d09a620b40da885f059e014c06a4003807e0e4c381803d09a600142b5812901a60064001822512d6091c75380131cde0052001c3930e0615ac00687790005006601f83930da21bbc2c68731007e0e4c36880d3007a134c377858d006e172c187800b0e0600142b5812905ae0064001834d001a00b40ba82a502b5000e26980030b3d006606480d30032107c18a4037807e1c6c002856b025216342e28037110500fe002803f002f005c34e403d800a1f7201bd4470315007e0028037003e0f1a01bc56b000a04a4269804707261c6c16b80370ad60d240028197008222a44848425123e24b47b84013868e004c935844b1fed000e002800301d204c448488f90c6600f2023d4470b1a044c0ef92da807b444c88584390ef2441201dc21f181500e65668025017e1a140c740378e061c242ba4035800a29dc1b68a8880632f44002836d186d005e0058016800700c401a800322dd00d621e844322b100c68b39161089e4552015c19d00563e0c2f88f988057117422b915880530034737834d0056049c1f640278c7e18dc5f640258ca2083a011c35d1f72116c2208fb6804303cc468401b950e0db453a4017800a04ba00ac063008e3fdc2278ff0802711742218ff2801f29e408e8a98801b0d241a680c90509001e0e7898c800b001c002898a800f215c0108013000e0014006808f0091001e0078031000a36a400382fb001a001499381170a8615a41f381a1002a2fd41d18caa801b0034009cd1700990036009800500361e1c00b85f70e0e031c1c98251005218b449380230e2a0032011c005003617dc38383930c5a0b1412886ef000e19bc01180a701fa0bc413180d90525008e00d8005002617dc4778017018e00a4383931d0a8621dc011401b8026001c0028049000a031c45e8acd0c5a1a140508026802700140248005159a36146ae8d9d1b4600bc6d34007800e003e387804c800f004c0038005001e023c01c400f801e004c01280050072001c00288bd264e031c98d862d0a86244c08b801b013601a401a837d17e22ef43e489e480374c6c003809b000e162c00280c700d2045c489931b117a1bbc0ff8877006a00dc394801b07ce0f8c458803d01e2220c1be8f1d06aa07cc4f2401b836e01c404f8b59003500de2c588bd0dde01b41f388b11e4d00d656181611379003e009802500260154002800f0072001c0ff80050dde1c1c45e8061006a1ca4353882d07ce0f840468071034a02e42444035800e00d4416830d03b900d600380c7117a1c1c377800510ee00d41f388b1024602344414035a64e1bbc03885c71e4d003e009805503fe0014335800f17e62dc46ad8add0cae366c26881e3007600d2007c66b000e162c24386910b6a22f403381b5105a134c0278dd908921a944588ecb001e02dc0cf803705de051414e84ad00a20b0c03d874280cf001c063866b0b16001443b8073077a396c74084a7019e019a039c6ef0cd6162c036c0711e4d01a655c837d1791018652d837d15fd01560028655117a36a2027c1ad1cde238a009c01300630014147402389ca0fec002802280531da46624013800e004c04780288027001c00280130cf200c41004013800a004c5fa40279aba369c69e8d150e2a3672009c027000e004c73e80310ae9004e0028027002621dc02785751ab6137c69d8e4510a1013e0028acd022e357469e8a3d195636746d184e50a0e04b2013c007000a031c0138bf2807300e456e404d800a01260138bf480730df45f9402f8c6e059a014c0051b51001e0028bf5000e0014013c3811b510096002860480471c846688bde800f0014003828e802f2f641bc8cc8801b33045de4007800a001c5668adf000a0032003c007002e345c0ff4017800e07fc45e800704b20f9c0028913000e4c9c2a181a1022e005c00a87070ad20b141028b2303d5005e00281a1264e150c00b81171226005200bc8bd04b20f8497a862d01b2093c99393090e0e15a416282490692081478b8017024a27f403b4007800e345c010c00515be00361be8bf4800f01549938543117a18b40028913022e001c2b4802105c2004c42d87eb1b0a2e0c0064021a64e001c2b48005022e244c2a183e703420056009885b0fd636144e684dd001b2fc403a810f1a71001e45e800704a609741498b59001a0c7c2c888bd04a60a4c5ac87070dde003c1b186dd1dba0a62007d36b0309003600293270a8616b40078048800f0f841e18707079e4c9c2a1831f07ce00342c882c50dde1a1400384070ce2062464e92db04be0d3c37282cb0bb500360d082c5086e08a4002817f25ea06ec04a816501ae03cc12f8355002a045c489800f05e6031404186971df2477c992800c803702ac00d401589122dba009c6eb0dda2f22007c7c1147a042c51e8cab1b0a35bc6ae81a705d900365f38a391ace327c376833502310016007800d00260014576838319e1003e000800f001a00141be8c02801f0034009800515d9003642b800d0026005404880270e0e0084011808f263a150c2b6841d005e009420780290116003a014c1b3018600549bf80cb027a0c5c01c887101590096006802100461c1c98e856d005e00944408060804b008c383931d001a217c010856d005e023c051809d00d1008e0108013001a06cc061801526fe) (ReplayFast.packedGroup 6 0x2fac007856d00060054328862d011e2ff45fa801b17ba01745e94015800600441b68377002e193c5fc4011804600d400a801f0c9e00440028c58803b21142078042802300ac00f80210022008c01a83790066023c00a80050ca2314c08580150c5a00142e8801d187e30d4037812c803b0ec40028031003a30c2018c005006100ce002856d001e3072008c01f0dde17b4015801500460014010808f0022016c4d8882d036a163409488b1022a1cc43538654802300146298379000a307400a86510066023c00280110ada00c46204033800a318a010c01f005a00ac1bc8005183a00543168033000a314c6098b1b0e460082019c6ef000a02fc07c8039115603f46298c2f18261c8c1d183d8805b008c01a402b800a2e52011c375000a0df45ca4021875e00ca007c00100224c9c5ca80110042003c1ea8755264e2f7408e84250a9e00a4884401b80023002008c011263a1b541e8802d00361d54993802b06da008a015c02d003600440079327189e440c2078e3c804730fc2a38c3480370df438d932706da008a008c02d264e0db4631836d065e4c74368871b264e1944008801b16fe0c0c336802b0046021c02582b70075008e3288a8880374c9c3aa871b06da194400883d51cde0cbc0ff801b004500b61b68021264e314c2e8802d08061c6c31685e3102615ec98e86f50eaa3104212860104121a4437792d1103617d401b80210eaa4c9c62084250e3618b402f854f08c500de9938c53006e07840f4825f05f62c6a01bd3270042314c2e8800f0e3618b41ca8c12805b008498e86d50eaa4c9c1b68c4118a600b4625878f006309b461c402d806230bc13683611871008601083d5264e0db462c402180020f545fc400fa63a1b5c1ea833b001e00dc5fc400f8eaa00b4007931d0dae0cec1394011802200841f3402d805a00dc98e86d706761b541ea8755084a2f4c23b83d117d616b43e08e6f0a924a9201bc36d001d00b6087800f263a1b5c19d875517ba00dc5f5802d14ee13945fa820b141635da016c755005a2f7201bd31d0dae0cec27a8e7d0d2500b67ae8c0104da2fd2007d31d0dae0cec36886d507aa1c6c3aa9327188231645ca800f0ca2314c01b8c39022200b45008dd9185d00de23b8771006e00c4617400fa63a1b5c19d9327172a1bb43aa8c410daa00fc5008111076230e423b877107a2312c617800f0716100c01e849702ee16fa01fd31d0dae0cec9938b950daa37d40878c38807b165c624403786fa2a02019c5d1033500c63198256805b2e8c62a870080573c7c9ab82ac80372bbc5318a4f03d22a0a00bc0170056000400d402b8016300a001c01506da000c5f5800b002a000c1b8837500022a7200ac003000a312c00c8015003f00146578c64802b0014629846f18b2006400a8b95003e318c1c98705188200bc62f401f800a00241c9870518821bd42378c59041e2c6c3198257012e30bc339866b0d5500660008008802b00145ca837d0069003e26a80328013001460e837907062e540058a8880070054007856b000a007c035800f0ad6005400f8017003622bc001802b288e4b643f180450cbe00c400492d70e521cb401e4009801e15ac00a801f002e006c45787e30062000ca2380090cbe4b64022875f0032001401b8409012638dc71a91050ea202fc17d820f055608cc2e6839b0e12015a015c00f0ad6005400f8017003622bc0018005005600b405f82fb04ca099c0e6830b043203542d4842d113e12f2015c00f0ad6005400f8017003622bc002802b01f202fc17d82350d9a099413381cd0616086406a85a9085a227c304859f01760262015c02b0ad6001401f804706da3184628886b0b52227c623804118b9011e01f802b0ad62fcc5ff886b0b52227c5f18bfd00833924018403f915e00141f0826504ce0b6434381cd01aa3c5c216859e807b0014109855b007a0db45fe8bff00b22fca01ecc5d18c20164628402d800a1d4400c80af006e024c0164037800a30b45e0402d8fc6002632f8008803700141448b93000a0a2400d4015801e15ac0008016801f003c0008015003e31ec002801f002a3192015c309114d007e002828c803300641b6837706ea27b400589c0803300144ff83810712275400589b0802b003c001800505ae11bc0008015003227ec4fb89f513aa1094087802b221618cc4fc4019802a0014620800508de005462c8005001e11bc00082d7002a007c01b8019084a00ac885863718c500ae0028e6f001a0d241a687f501a600b40948227032e00ac09c885d089e3dba01bc00505ae003c0008015003e11bc01b8b8f1716298c31d842500ca442c0068f7a806f00141be8a888033083c002830912c6229ca23800d00322c345888b0f162a1024212831121f9007e086810b1711006618488a70012024c6108c27084a442c3198c24802b0db4007800117ba0b5c007800106da2f4c1b6800f000211bc00a842517f10056272811d00060b5c00780010e36150c1c986f506da148c3f98217025a278442a8ba310ed003e0018005002e1c6c16b83930e06150c37a8015001600641b88375136a2a645508a97001e04b421284e507d5006600a800b000a2a241c18c1c802b0054002801906f22e5200cc005183900561b6837113b22eac5d68bb509ca04b408e842507d5004e0098005172a0dc45dc4013800a))) (q (ReplayFast.packedGroup 2 0x6c008836d17ea003c001801106da0ddc00b802d159a00745e9847517fa2fe40178bdc801f00441b68377002e00b45668026800700441b6802314ee000c008836d06ee005c5f5808f06e20014328864f002a003c5db8bb3175a153c212811d003e09b45d5401f8ada25e40149162801f00441b68377002e) (q (ReplayFast.packedGroup 1 0xddc00b8003263600b432880050026258c0128ced0e0a00340948bfd17ba04745fc8b09174e1094135913b04f6001a001c01106da0dc45dc801106da) (ReplayFast.packedGroup 0 0x60004002800b15520dc4004400586ea0064001c01106da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38876 : (runProg 6 (evenMask 217) (s38876,get4 s38876 0) p38876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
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
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h74 h76 h79 h93 h94 h100 h104 h109 h114 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38876 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,Z6857,(R u1 Z5 1)⟩,⟨(R Z913 u114 114),(R (R Z4965 u63 63) u127 127),(R Z7583 u104 104),(R Z913 u114 114)⟩,⟨Z1706,(R (R Z5416 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2637,Z6036,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4100 u114 114),Z6953,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5095,Z7791,(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5540 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2851 u63 63),Z6270,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4344,(R (R Z7147 u74 74) u104 104),(R u65 Z427 65)⟩,⟨Z1222,Z5203,Z1222,Z1222⟩,⟨(R Z2162 u46 46),(R (R Z5724 u63 63) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3034 57),Z6572,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z693,(R Z4676 u114 114),Z7300,Z693⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5310,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2313,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2313,Z2313⟩,⟨Z3498,Z6750,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,Z6873,(R u65 Z27 65)⟩,⟨Z966,Z5010,Z7622,Z966⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨Z2660,(R Z6108 u74 74),Z2660,Z2660⟩⟩,⟨⟨Z289,(R (R Z4185 u63 63) u127 127),(R Z7041 u74 74),Z289⟩,⟨Z1109,Z5122,(R Z7823 u104 104),Z1109⟩,⟨(R Z1971 u104 104),(R Z5567 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6344,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4392 u93 93) u109 109),Z7182,Z535⟩,⟨(R u57 Z1253 57),(R Z5225 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6644,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z758,(R (R (R Z4720 u63 63) u117 117) u127 127),Z7384,Z758⟩,⟨(R u62 Z1504 62),(R (R Z5334 u93 93) u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2423,(R (R Z5858 u114 114) u117 117),Z2423,Z2423⟩,⟨Z3547,Z6772,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R Z6892 u74 74),(R u65 Z62 65)⟩,⟨(R u28 Z984 28),Z5049,Z7672,(R u28 Z984 28)⟩,⟨(R u36 Z1823 36),(R (R Z5480 u63 63) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2680 36),(R (R Z6152 u74 74) u104 104),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u117 117),(R Z7069 u74 74),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z5158,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z5602 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6420,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4516,Z7235,(R u28 (R u12 Z558 12) 28)⟩,⟨Z1341,(R (R Z5246 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2241,Z5781,Z2241,Z2241⟩,⟨Z3326,Z6704,Z3326,Z3326⟩⟩,⟨⟨Z811,Z4919,Z7468,Z811⟩,⟨(R Z1579 u63 63),Z5371,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2479 u64 64),Z5890,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3620,Z6804,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3879,Z6913,(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z1018 u92 92),(R (R Z5072 u63 63) u127 127),(R Z7771 u104 104),(R Z1018 u92 92)⟩,⟨(R u36 Z1839 36),Z5506,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2735,Z6212,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R Z4292 u114 114),(R Z7103 u74 74),(R u7 Z339 7)⟩,⟨Z1182,Z5185,Z1182,Z1182⟩,⟨Z2054,(R (R (R Z5642 u63 63) u114 114) u127 127),Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z6472,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z623,(R (R Z4620 u63 63) u127 127),(R Z7273 u104 104),Z623⟩,⟨(R Z1390 u92 92),(R Z5290 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 (R u12 Z2260 12) 36),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3415,(R Z6732 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z864,(R Z4944 u109 109),Z7533,Z864⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5393 u109 109) u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2576,Z5984,Z2576,Z2576⟩,⟨Z3677,Z6827,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,Z6861,(R u1 Z13 1)⟩,⟨Z917,(R (R Z4971 u93 93) u109 109),Z7599,Z917⟩,⟨(R u36 Z1723 36),(R Z5422 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2644,Z6052,Z2644,Z2644⟩⟩,⟨⟨Z259,Z4116,Z6976,Z259⟩,⟨Z1079,(R (R Z5101 u63 63) u127 127),Z7796,Z1079⟩,⟨Z1925,(R Z5548 u93 93),Z1925,Z1925⟩,⟨(R Z2874 u117 117),Z6284,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u12 Z441 12),Z4352,(R Z7154 u74 74),(R u12 Z441 12)⟩,⟨Z1226,(R (R Z5207 u63 63) u127 127),Z1226,Z1226⟩,⟨(R Z2185 u74 74),Z5736,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u121 Z3058 121),Z6588,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4688 u114 114),Z7323,(R (R Z703 u74 74) u94 94)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5317,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u126 Z2386 126),Z5845,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,Z6755,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R Z6877 u104 104),(R u65 Z31 65)⟩,⟨Z970,(R Z5017 u117 117),Z7632,Z970⟩,⟨Z1802,(R Z5460 u117 117),Z1802,Z1802⟩,⟨Z2664,(R Z6120 u74 74),Z2664,Z2664⟩⟩,⟨⟨Z294,Z4192,(R (R Z7048 u74 74) u104 104),Z294⟩,⟨Z1121,(R (R Z5126 u63 63) u127 127),Z7842,Z1121⟩,⟨Z1975,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1975,Z1975⟩,⟨(R (R Z2925 u104 104) u128 128),Z6360,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4404 u93 93),Z7198,(R (R Z544 u76 76) u79 79)⟩,⟨(R u121 Z1271 121),(R Z5230 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,(R Z5757 u117 117),Z2220,Z2220⟩,⟨(R u126 Z3197 126),Z6660,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z774,(R (R Z4730 u63 63) u127 127),Z7405,Z774⟩,⟨(R u62 Z1513 62),Z5341,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2432,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2432,Z2432⟩,⟨Z3566,Z6787,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R (R Z6896 u74 74) u104 104),(R u65 Z68 65)⟩,⟨(R u28 Z990 28),(R (R Z5055 u63 63) u127 127),Z7677,(R u28 Z990 28)⟩,⟨(R u36 Z1827 36),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2686 36),(R Z6160 u74 74),(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4250 u63 63) u127 127),(R Z7075 u74 74),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5165 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z5619 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),(R Z6432 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4548,Z7257,(R u28 (R u12 Z563 12) 28)⟩,⟨Z1352,(R (R Z5267 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u36 Z2247 36),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3337,Z6714,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z825 1),Z4924,Z7484,(R u1 Z825 1)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5376 u114 114),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5918,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3649,Z6811,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4056,Z6923,(R Z188 u76 76)⟩,⟨Z1023,Z5078,Z7776,Z1023⟩,⟨Z1871,(R (R Z5513 u93 93) u109 109),Z1871,Z1871⟩,⟨(R Z2744 u54 54),Z6224,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4304,(R Z7114 u74 74),(R u7 Z343 7)⟩,⟨Z1205,Z5190,Z1205,Z1205⟩,⟨(R u57 Z2095 57),(R Z5647 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6488,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z4636 u109 109) u117 117),(R Z7278 u104 104),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u28 Z1395 28),Z5295,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2271,(R (R Z5819 u109 109) u117 117),Z2271,Z2271⟩,⟨Z3441,(R Z6736 u74 74),Z3441,Z3441⟩⟩,⟨⟨Z882,(R Z4948 u117 117),Z7548,Z882⟩,⟨Z1659,Z5401,Z1659,Z1659⟩,⟨(R Z2585 u54 54),Z6004,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3708,(R Z6834 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z6865,(R u1 Z18 1)⟩,⟨Z942,(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z7607 u104 104),Z942⟩,⟨Z1729,(R (R Z5427 u93 93) u117 117),Z1729,Z1729⟩,⟨Z2649,Z6076,Z2649,Z2649⟩⟩,⟨⟨Z265,Z4128,Z7001,Z265⟩,⟨Z1088,(R (R Z5111 u93 93) u117 117),(R Z7803 u104 104),Z1088⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,Z6300,Z2878,Z2878⟩⟩,⟨⟨Z459,Z4360,(R (R Z7164 u74 74) u104 104),Z459⟩,⟨Z1230,Z5213,Z1230,Z1230⟩,⟨Z2189,(R Z5740 u114 114),Z2189,Z2189⟩,⟨(R Z3092 u64 64),Z6604,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4698,Z7337,(R u7 Z713 7)⟩,⟨Z1455,(R Z5323 u117 117),Z1455,Z1455⟩,⟨(R u126 Z2393 126),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z6759 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3824,Z6883,Z35⟩,⟨(R u28 Z975 28),(R (R Z5028 u63 63) u127 127),Z7653,(R u28 Z975 28)⟩,⟨(R Z1814 u100 100),Z5464,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2668,(R Z6128 u74 74),Z2668,Z2668⟩⟩,⟨⟨Z298,Z4212,(R Z7054 u74 74),Z298⟩,⟨(R Z1127 u94 94),(R Z5142 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1984 7),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6380,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4416 u93 93),Z7221,(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 Z1290 28),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2226,Z5771,Z2226,Z2226⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6676 u104 104),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z798,Z4906,Z7440,Z798⟩,⟨(R u62 Z1519 62),Z5345,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5866,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3589,Z6794,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R Z6900 u74 74),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1002,(R Z5059 u93 93),Z7701,Z1002⟩,⟨(R u36 Z1831 36),(R Z5497 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2710,Z6176,Z2710,Z2710⟩⟩,⟨⟨(R u71 Z329 71),(R Z4260 u93 93),(R Z7079 u74 74),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5172 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2033,(R (R Z5626 u109 109) u114 114),Z2033,Z2033⟩,⟨(R u121 Z2954 121),Z6448,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z602,Z4564,Z7262,Z602⟩,⟨Z1379,(R Z5273 u117 117),Z1379,Z1379⟩,⟨(R u12 Z2252 12),(R (R Z5790 u109 109) u114 114),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3375,Z6718,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R Z4933 u117 117),Z7499,(R u65 Z845 65)⟩,⟨(R u28 Z1607 28),Z5380,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u57 Z2509 57),Z5956,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z6815,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4068 u93 93),Z6932,(R (R Z192 u76 76) u100 100)⟩,⟨Z1044,Z5083,Z7781,Z1044⟩,⟨Z1888,(R (R Z5517 u93 93) u117 117),Z1888,Z1888⟩,⟨(R (R Z2821 u114 114) u117 117),Z6240,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4312 u63 63) u127 127),(R Z7126 u74 74),(R u71 Z363 71)⟩,⟨Z1209,(R Z5194 u93 93),Z1209,Z1209⟩,⟨(R u121 Z2123 121),(R (R Z5652 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6508,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z655,(R (R (R Z4646 u63 63) u109 109) u127 127),Z7287,Z655⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5301 u114 114),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5828 u109 109) u117 117),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3447,(R Z6741 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z892,Z4953,(R Z7558 u104 104),Z892⟩,⟨(R u65 Z1692 65),(R Z5405 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6016,Z2620,Z2620⟩,⟨Z3716,Z6848,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R Z6869 u104 104),(R u65 Z22 65)⟩,⟨Z950,(R (R Z4990 u63 63) u127 127),Z7615,Z950⟩,⟨(R Z1760 u100 100),Z5440,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2656,Z6092,Z2656,Z2656⟩⟩,⟨⟨Z270,(R Z4168 u114 114),Z7032,Z270⟩,⟨(R Z1102 u54 54),Z5118,Z7813,(R Z1102 u54 54)⟩,⟨Z1957,(R (R Z5563 u93 93) u109 109),Z1957,Z1957⟩,⟨Z2897,Z6324,Z2897,Z2897⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4368 u63 63) u127 127),Z7173,(R u12 Z497 12)⟩,⟨Z1235,Z5220,Z1235,Z1235⟩,⟨Z2206,Z5744,Z2206,Z2206⟩,⟨(R Z3121 u92 92),Z6628,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4707 u63 63) u127 127),Z7371,(R u7 Z720 7)⟩,⟨Z1469,(R Z5330 u93 93),Z1469,Z1469⟩,⟨Z2403,(R Z5854 u114 114),Z2403,Z2403⟩,⟨Z3531,Z6763,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R Z6887 u74 74),(R u1 Z40 1)⟩,⟨(R u28 Z979 28),(R Z5036 u114 114),Z7659,(R u28 Z979 28)⟩,⟨(R u36 Z1819 36),(R (R Z5472 u63 63) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2674 36),(R Z6142 u74 74),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4222 u109 109),(R Z7060 u74 74),(R u7 Z311 7)⟩,⟨(R u7 Z1135 7),(R Z5151 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6400,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4453 u117 117),Z7230,(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5241 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2237,(R Z5776 u114 114),Z2237,Z2237⟩,⟨Z3321,Z6692,Z3321,Z3321⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4913 u109 109),Z7457,(R (R Z805 u76 76) u79 79)⟩,⟨Z1559,(R (R Z5351 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2463,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2463,Z2463⟩,⟨Z3609,Z6800,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,Z6906,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1009,Z5066,(R Z7724 u104 104),Z1009⟩,⟨(R u36 Z1835 36),(R (R Z5502 u63 63) u127 127),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2717 u100 100),Z6192,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u7 Z335 7),Z4276,(R Z7089 u74 74),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5178 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2043 36),(R Z5638 u114 114),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u121 Z2958 121),Z6464,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z615,Z4596,(R Z7267 u104 104),Z615⟩,⟨Z1386,(R Z5277 u109 109),Z1386,Z1386⟩,⟨(R u36 Z2256 36),(R (R Z5801 u63 63) u127 127),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3385,Z6723,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z853 65),Z4939,Z7514,(R u65 Z853 65)⟩,⟨Z1614,(R Z5384 u114 114),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z5968,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z6821,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4084,Z6938,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u93 93),Z5089,Z7785,(R Z1070 u93 93)⟩,⟨Z1897,(R Z5532 u93 93),Z1897,Z1897⟩,⟨Z2831,Z6252,Z2831,Z2831⟩⟩,⟨⟨Z387,Z4332,(R (R Z7140 u74 74) u104 104),Z387⟩,⟨Z1217,Z5199,Z1217,Z1217⟩,⟨(R Z2157 u46 46),Z5714,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3021 57),Z6521,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z666,(R (R Z4670 u63 63) u127 127),Z7294,Z666⟩,⟨(R u28 (R u12 Z1406 12) 28),(R (R Z5306 u63 63) u127 127),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5832 u109 109) u117 117),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3458,(R Z6745 u74 74),Z3458,Z3458⟩⟩,⟨⟨Z904,(R Z4960 u114 114),Z7572,Z904⟩,⟨(R u65 Z1700 65),(R (R Z5411 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2630,(R Z6029 u74 74),Z2630,Z2630⟩,⟨Z3733,Z6852,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R Z6858 u104 104),(R u1 Z6 1)⟩,⟨(R Z914 u114 114),(R Z4966 u93 93),Z7586,(R Z914 u114 114)⟩,⟨Z1712,(R (R Z5417 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2640,Z6040,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4108 u117 117),Z6955,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5096 u114 114),Z7792,Z1076⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2857,Z6272,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z428 65),(R Z4346 u114 114),(R Z7148 u74 74),(R u65 Z428 65)⟩,⟨Z1223,(R Z5204 u117 117),Z1223,Z1223⟩,⟨Z2164,(R Z5730 u109 109),Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z6576,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4682 u114 114),Z7301,(R (R Z699 u74 74) u94 94)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5311 u63 63) u127 127),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2316 u46 46),(R Z5840 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3500,Z6751,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R Z6874 u104 104),(R u65 Z28 65)⟩,⟨Z967,(R (R Z5011 u63 63) u127 127),(R Z7624 u104 104),Z967⟩,⟨(R u36 Z1768 36),(R Z5456 u109 109),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2661,(R Z6112 u74 74),Z2661,Z2661⟩⟩,⟨⟨Z290,(R (R Z4187 u63 63) u127 127),(R Z7044 u74 74),Z290⟩,⟨Z1114,(R Z5123 u117 117),(R Z7825 u104 104),Z1114⟩,⟨(R Z1972 u104 104),(R (R Z5568 u93 93) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2905,Z6348,Z2905,Z2905⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4393 u93 93),Z7185,(R (R Z540 u76 76) u79 79)⟩,⟨(R u57 Z1254 57),(R (R Z5227 u93 93) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,(R (R Z5751 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6648,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u12 Z765 12),Z4722,Z7385,(R u12 Z765 12)⟩,⟨(R u62 Z1507 62),(R (R Z5336 u93 93) u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2425 u63 63),(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3550,Z6773,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R Z6893 u74 74),(R u65 Z64 65)⟩,⟨(R u28 Z985 28),(R (R Z5050 u63 63) u127 127),(R Z7673 u104 104),(R u28 Z985 28)⟩,⟨(R u36 Z1824 36),(R Z5483 u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2682 36),(R Z6154 u74 74),(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u71 Z318 71),Z4246,(R Z7070 u74 74),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5159 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z5606,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z6424,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z4524 u109 109),Z7240,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1346 28),Z5258,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2242,(R (R Z5782 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3328,Z6708,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4920 u63 63) u127 127),(R Z7469 u104 104),(R u1 Z814 1)⟩,⟨Z1584,(R (R Z5372 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R Z2480 u46 46) u64 64),Z5902,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3644,Z6806,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3881,Z6918,(R u36 Z160 36)⟩,⟨(R Z1020 u92 92),Z5073,Z7772,(R Z1020 u92 92)⟩,⟨(R u36 Z1842 36),(R (R Z5507 u63 63) u127 127),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2738,(R Z6213 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z340 7),Z4296,(R Z7105 u74 74),(R u7 Z340 7)⟩,⟨Z1198,(R (R Z5186 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2083,(R Z5643 u117 117),Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z6476 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,(R Z4624 u109 109),Z7274,Z625⟩,⟨(R Z1391 u92 92),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u12 Z2261 12),(R (R Z5815 u63 63) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3425,(R Z6733 u74 74),Z3425,Z3425⟩⟩,⟨⟨Z875,Z4945,Z7538,Z875⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5395 u109 109),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2581 u54 54),Z5988,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3689,Z6831,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z6862,(R u1 Z15 1)⟩,⟨Z926,(R Z4972 u93 93),Z7601,Z926⟩,⟨(R u36 Z1724 36),(R (R Z5423 u93 93) u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2645,Z6056,Z2645,Z2645⟩⟩,⟨⟨Z261,(R (R Z4120 u63 63) u127 127),Z6978,Z261⟩,⟨Z1081,(R Z5102 u93 93),(R Z7798 u104 104),Z1081⟩,⟨Z1928,(R Z5549 u93 93),Z1928,Z1928⟩,⟨(R (R Z2875 u117 117) u127 127),Z6288,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4354 u117 117),(R Z7156 u74 74),(R u12 Z452 12)⟩,⟨Z1227,Z5209,Z1227,Z1227⟩,⟨(R Z2186 u74 74),(R (R Z5737 u63 63) u127 127),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 Z3059 121),Z6592,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R (R Z4692 u63 63) u114 114) u127 127),Z7326,(R (R Z704 u74 74) u94 94)⟩,⟨(R u28 Z1416 28),Z5318,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u126 Z2388 126),(R (R Z5846 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3506,Z6756,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,Z6878,(R u65 Z32 65)⟩,⟨Z971,Z5018,Z7637,Z971⟩,⟨Z1805,Z5461,Z1805,Z1805⟩,⟨Z2665,(R Z6122 u74 74),Z2665,Z2665⟩⟩,⟨⟨Z295,Z4196,(R Z7049 u74 74),Z295⟩,⟨(R Z1123 u94 94),Z5138,(R Z7843 u104 104),(R Z1123 u94 94)⟩,⟨(R Z1976 u104 104),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2926 u128 128),Z6368,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4405 u93 93) u117 117),Z7200,(R Z545 u79 79)⟩,⟨(R u121 Z1276 121),(R (R Z5231 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z5759,Z2222,Z2222⟩,⟨(R u126 Z3198 126),Z6664,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4732 u63 63) u127 127),Z7417,(R u12 Z776 12)⟩,⟨(R u62 Z1515 62),Z5342,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5863 u117 117),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3568,Z6789,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z6897 u74 74),(R u65 Z71 65)⟩,⟨Z997,(R (R Z5056 u63 63) u127 127),(R Z7679 u104 104),Z997⟩,⟨(R u36 Z1828 36),(R (R Z5493 u63 63) u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2697,(R Z6162 u74 74),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4252 u63 63) u127 127),(R Z7076 u74 74),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5168 u109 109) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z5620,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6436,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z4552 u63 63) u127 127),Z7259,(R u28 (R u12 Z565 12) 28)⟩,⟨Z1358,Z5270,Z1358,Z1358⟩,⟨Z2248,Z5786,Z2248,Z2248⟩,⟨Z3341,Z6715,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z827 1),Z4927,Z7490,(R u1 Z827 1)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5377,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5926,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3651,Z6812,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4058,Z6924,(R (R Z189 u76 76) u100 100)⟩,⟨Z1032,(R Z5080 u109 109),(R Z7777 u104 104),Z1032⟩,⟨Z1876,(R Z5514 u93 93),Z1876,Z1876⟩,⟨(R u126 Z2812 126),Z6228,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4306,(R Z7116 u74 74),(R u7 Z344 7)⟩,⟨Z1206,(R (R Z5191 u63 63) u127 127),Z1206,Z1206⟩,⟨(R u121 Z2112 121),(R Z5648 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6492,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z652,(R Z4642 u109 109),(R Z7283 u104 104),Z652⟩,⟨(R u28 Z1396 28),Z5296,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2274,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2274,Z2274⟩,⟨Z3443,(R Z6737 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z885,Z4949,Z7550,Z885⟩,⟨(R u1 Z1666 1),(R (R Z5402 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2586 u54 54),Z6006,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3710,Z6836,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,Z6866,(R u65 Z19 65)⟩,⟨Z943,(R Z4983 u109 109),Z7609,Z943⟩,⟨Z1743,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1743,Z1743⟩,⟨Z2651,Z6080,Z2651,Z2651⟩⟩,⟨⟨Z267,Z4130,Z7003,Z267⟩,⟨(R Z1098 u54 54),(R Z5112 u93 93),Z7806,(R Z1098 u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5559 u93 93) u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2884,Z6304,Z2884,Z2884⟩⟩,⟨⟨Z465,Z4362,(R (R Z7165 u74 74) u104 104),Z465⟩,⟨Z1231,(R Z5216 u114 114),Z1231,Z1231⟩,⟨Z2198,(R Z5741 u114 114),Z2198,Z2198⟩,⟨Z3105,(R Z6612 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z714 7),Z4700,Z7347,(R u7 Z714 7)⟩,⟨Z1459,Z5325,Z1459,Z1459⟩,⟨(R u126 Z2394 126),Z5850,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3522,Z6760,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R Z6884 u74 74),(R u1 Z36 1)⟩,⟨Z976,(R Z5031 u109 109),Z7654,Z976⟩,⟨(R Z1815 u100 100),(R Z5467 u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2669 36),(R Z6136 u74 74),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z304 7),Z4216,(R Z7055 u74 74),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),(R Z5144 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1986 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2933 57),(R Z6384 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z4420 u63 63) u93 93) u127 127),Z7223,(R u12 Z550 12)⟩,⟨(R u28 Z1299 28),Z5237,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2230,Z5772,Z2230,Z2230⟩,⟨Z3318,(R Z6680 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z799,(R Z4907 u93 93),Z7453,Z799⟩,⟨(R u62 Z1520 62),(R Z5346 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5867 u63 63) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3593,Z6795,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,Z6901,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1003,Z5060,(R Z7707 u104 104),Z1003⟩,⟨(R u36 Z1832 36),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6180,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z332 71),Z4264,(R Z7084 u74 74),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5174 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,(R (R Z5628 u109 109) u117 117),Z2038,Z2038⟩,⟨(R u121 Z2955 121),Z6452,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z603,Z4582,Z7263,Z603⟩,⟨Z1381,Z5274,Z1381,Z1381⟩,⟨(R u36 Z2253 36),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3378,Z6719,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),Z4934,Z7504,(R u65 Z847 65)⟩,⟨Z1608,(R (R Z5381 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u57 Z2512 57),(R Z5958 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,Z6816,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4069,Z6933,(R (R Z193 u76 76) u100 100)⟩,⟨Z1046,Z5085,(R Z7782 u104 104),Z1046⟩,⟨Z1893,(R Z5518 u93 93),Z1893,Z1893⟩,⟨Z2825,Z6244,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),(R Z4313 u93 93),(R Z7127 u74 74),(R u71 Z365 71)⟩,⟨Z1210,Z5195,Z1210,Z1210⟩,⟨(R u121 Z2125 121),Z5710,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6512,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z657,(R (R (R Z4648 u63 63) u109 109) u127 127),Z7288,Z657⟩,⟨(R u28 Z1401 28),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2291 u76 76),(R Z5829 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3452,(R Z6742 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z895,Z4955,(R Z7560 u104 104),Z895⟩,⟨(R u65 Z1694 65),(R Z5406 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6020,Z2623,Z2623⟩,⟨Z3718,Z6849,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,Z6870,(R u65 Z23 65)⟩,⟨Z952,Z5005,(R Z7618 u104 104),Z952⟩,⟨(R (R Z1761 u100 100) u114 114),Z5441,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2657,Z6096,Z2657,Z2657⟩⟩,⟨⟨Z271,Z4171,(R Z7037 u74 74),Z271⟩,⟨Z1103,(R Z5119 u109 109),Z7817,Z1103⟩,⟨Z1960,(R (R Z5564 u93 93) u109 109),Z1960,Z1960⟩,⟨(R (R Z2899 u54 54) u64 64),Z6328,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4377 u93 93),Z7174,(R u12 Z499 12)⟩,⟨(R u57 Z1239 57),(R (R Z5221 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z5745,Z2207,Z2207⟩,⟨(R (R Z3123 u92 92) u128 128),Z6632,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4708 u63 63) u127 127),(R Z7372 u104 104),(R u7 Z722 7)⟩,⟨Z1470,(R Z5331 u93 93),Z1470,Z1470⟩,⟨Z2405,(R Z5855 u114 114),Z2405,Z2405⟩,⟨Z3534,Z6764,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R Z6888 u74 74),(R u1 Z41 1)⟩,⟨Z980,(R (R Z5041 u63 63) u127 127),Z7661,Z980⟩,⟨(R u36 Z1820 36),(R Z5473 u109 109),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2676 36),(R Z6146 u74 74),(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4224 u109 109),(R Z7061 u74 74),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z5154,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),Z6404,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4464,Z7231,(R u12 Z555 12)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u94 94),Z5242,(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z1337 u74 74) u92 92) u94 94)⟩,⟨Z2238,(R Z5777 u114 114),Z2238,Z2238⟩,⟨Z3322,Z6694,Z3322,Z3322⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4914,Z7459,(R (R Z806 u76 76) u79 79)⟩,⟨Z1574,Z5363,Z1574,Z1574⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3610,(R Z6801 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,Z6909,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1012,(R Z5067 u114 114),Z7728,Z1012⟩,⟨(R u36 Z1836 36),(R Z5503 u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6200,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z336 7),Z4278,(R (R Z7090 u74 74) u104 104),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5180 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,(R (R Z5639 u114 114) u117 117),Z2044,Z2044⟩,⟨(R u121 Z2959 121),Z6468,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z618,Z4603,Z7268,Z618⟩,⟨Z1387,(R (R Z5284 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u36 (R u12 Z2257 12) 36),(R Z5805 u114 114),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3386,Z6725,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),Z4941,Z7516,(R u65 Z854 65)⟩,⟨(R u28 Z1623 28),Z5385,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2556 u114 114) u117 117),Z5972,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3671,Z6822,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4088,Z6939,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),Z5091,(R Z7787 u104 104),(R Z1072 u117 117)⟩,⟨Z1898,(R (R Z5534 u93 93) u109 109),Z1898,Z1898⟩,⟨Z2837,Z6260,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z392 1),Z4334,(R Z7143 u74 74),(R u1 Z392 1)⟩,⟨Z1219,(R Z5200 u109 109),Z1219,Z1219⟩,⟨(R Z2159 u46 46),Z5715,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3022 57),Z6524,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4671 u63 63) u127 127),Z7295,(R Z675 u46 46)⟩,⟨(R u28 Z1407 28),(R Z5307 u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2306,(R (R Z5833 u109 109) u117 117),Z2306,Z2306⟩,⟨Z3472,(R Z6746 u74 74),Z3472,Z3472⟩⟩,⟨⟨Z907,Z4961,Z7576,Z907⟩,⟨(R u65 Z1701 65),(R Z5413 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2631,(R Z6030 u74 74),Z2631,Z2631⟩,⟨Z3735,Z6854,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z6859,(R u1 Z7 1)⟩,⟨(R Z915 u114 114),(R Z4968 u93 93),Z7587,(R Z915 u114 114)⟩,⟨(R u36 Z1713 36),(R Z5418 u93 93),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2642,Z6044,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4112,Z6963,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5099,Z7793,Z1077⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5544 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6276 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4348 u114 114),(R Z7150 u74 74),(R u65 Z430 65)⟩,⟨Z1224,Z5205,Z1224,Z1224⟩,⟨Z2173,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2173,Z2173⟩,⟨(R u121 Z3047 121),Z6580,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4684 u114 114),Z7314,(R (R Z701 u74 74) u94 94)⟩,⟨(R u28 Z1412 28),(R (R Z5312 u63 63) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2318 u46 46),(R (R (R Z5842 u63 63) u114 114) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3501,Z6752,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R Z6875 u104 104),(R u65 Z29 65)⟩,⟨Z968,(R Z5015 u114 114),(R Z7625 u104 104),Z968⟩,⟨(R u36 Z1773 36),(R Z5458 u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2662,(R Z6116 u74 74),Z2662,Z2662⟩⟩,⟨⟨Z291,(R (R Z4188 u63 63) u127 127),(R Z7046 u74 74),Z291⟩,⟨Z1115,Z5124,Z7827,Z1115⟩,⟨(R Z1973 u104 104),(R Z5569 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2911,Z6352,Z2911,Z2911⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4396 u93 93),Z7188,(R (R Z541 u76 76) u79 79)⟩,⟨(R u121 Z1265 121),(R Z5228 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2216,(R (R Z5752 u63 63) u127 127),Z2216,Z2216⟩,⟨(R u62 Z3183 62),Z6652,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u12 Z770 12),Z4724,Z7386,(R u12 Z770 12)⟩,⟨(R u62 Z1509 62),(R Z5338 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2426 u63 63),(R Z5860 u114 114),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3551,Z6779,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z6894 u74 74),(R u65 Z65 65)⟩,⟨(R u28 Z987 28),(R Z5052 u117 117),Z7674,(R u28 Z987 28)⟩,⟨(R u36 Z1825 36),(R (R Z5484 u109 109) u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2683 36),(R Z6155 u74 74),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R Z7073 u74 74),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5163,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z5611 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2948 57),Z6428,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4528,Z7242,(R u12 Z561 12)⟩,⟨(R u28 Z1347 28),Z5261,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2244 36),(R Z5783 u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3331,Z6712,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z817 1),Z4921,(R Z7474 u104 104),(R u1 Z817 1)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5374 u109 109),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2487,Z5906,Z2487,Z2487⟩,⟨Z3645,Z6807,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3914,Z6919,(R u36 (R u12 Z161 12) 36)⟩,⟨(R Z1021 u92 92),(R Z5074 u93 93),Z7774,(R Z1021 u92 92)⟩,⟨(R u36 Z1843 36),(R (R Z5508 u63 63) u127 127),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2740 u54 54),(R Z6216 u104 104),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4298 u117 117),(R Z7107 u74 74),(R u7 Z341 7)⟩,⟨Z1203,(R Z5187 u117 117),Z1203,Z1203⟩,⟨(R u57 Z2086 57),Z5644,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),Z6480,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4628 u109 109) u114 114),Z7275,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R Z1392 u92 92),(R Z5292 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 (R u12 Z2262 12) 36),(R (R Z5816 u63 63) u127 127),(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3427,(R Z6734 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z877,(R Z4946 u114 114),(R Z7541 u104 104),Z877⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5396 u63 63) u109 109) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2582 u54 54),Z5996,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3696,Z6832,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,Z6863,(R u1 Z16 1)⟩,⟨Z938,(R (R Z4975 u93 93) u117 117),Z7602,Z938⟩,⟨(R u36 Z1725 36),(R Z5424 u93 93),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2646,Z6060,Z2646,Z2646⟩⟩,⟨⟨Z262,Z4124,Z6986,Z262⟩,⟨Z1082,(R (R Z5107 u93 93) u109 109),Z7799,Z1082⟩,⟨Z1931,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1931,Z1931⟩,⟨(R Z2876 u127 127),Z6292,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4356 u117 117),(R (R Z7158 u74 74) u104 104),(R u12 Z453 12)⟩,⟨Z1228,Z5211,Z1228,Z1228⟩,⟨(R Z2187 u74 74),(R Z5738 u114 114),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u121 Z3060 121),Z6596,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4693 u117 117),Z7329,(R u7 Z707 7)⟩,⟨Z1449,(R Z5321 u114 114),Z1449,Z1449⟩,⟨(R u126 Z2390 126),(R Z5847 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3517,Z6757,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,Z6879,(R u65 Z33 65)⟩,⟨(R u28 Z972 28),Z5019,Z7639,(R u28 Z972 28)⟩,⟨Z1808,Z5462,Z1808,Z1808⟩,⟨Z2666,(R Z6124 u74 74),Z2666,Z2666⟩⟩,⟨⟨Z296,(R Z4200 u93 93),(R Z7051 u74 74),Z296⟩,⟨(R Z1124 u94 94),(R Z5140 u109 109),(R Z7844 u104 104),(R Z1124 u94 94)⟩,⟨Z1977,(R (R Z5577 u93 93) u117 117),Z1977,Z1977⟩,⟨(R (R Z2928 u104 104) u128 128),Z6370,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4408 u93 93) u117 117),Z7203,(R u12 Z547 12)⟩,⟨(R u121 Z1277 121),(R Z5232 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,(R Z5768 u114 114),Z2224,Z2224⟩,⟨(R u126 Z3204 126),Z6668,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z777 12),Z4904,Z7428,(R u12 Z777 12)⟩,⟨(R u62 Z1516 62),Z5343,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5864 u117 117),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3570,Z6790,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3862,(R Z6898 u74 74),(R Z87 u74 74)⟩,⟨Z999,Z5057,Z7697,Z999⟩,⟨(R u36 Z1829 36),(R (R Z5495 u114 114) u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2699,(R Z6168 u74 74),Z2699,Z2699⟩⟩,⟨⟨(R u71 Z326 71),Z4254,(R (R Z7077 u74 74) u104 104),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5169 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R (R Z5624 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6440,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4556,(R Z7260 u104 104),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1359,(R Z5271 u114 114),Z1359,Z1359⟩,⟨(R u12 Z2249 12),(R (R Z5787 u63 63) u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3372,Z6716,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),(R Z4929 u109 109),Z7495,(R u65 Z840 65)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5378 u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2506 u104 104) u128 128),Z5930,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3653,(R Z6813 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4060,Z6925,(R Z190 u100 100)⟩,⟨Z1038,Z5081,Z7779,Z1038⟩,⟨Z1879,(R (R Z5515 u93 93) u114 114),Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z6232,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4308,(R Z7122 u74 74),(R u71 Z361 71)⟩,⟨Z1207,(R (R Z5192 u63 63) u127 127),Z1207,Z1207⟩,⟨(R u121 Z2117 121),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6500,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z653,(R Z4644 u109 109),(R Z7284 u104 104),Z653⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R Z5297 u63 63) u127 127),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2280,(R (R Z5825 u109 109) u114 114),Z2280,Z2280⟩,⟨Z3445,(R Z6739 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z888,Z4950,(R Z7552 u104 104),Z888⟩,⟨(R u1 Z1672 1),(R Z5403 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6008,Z2613,Z2613⟩,⟨Z3712,Z6837,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z6867,(R u65 Z20 65)⟩,⟨Z945,(R Z4987 u117 117),Z7612,Z945⟩,⟨Z1756,Z5432,Z1756,Z1756⟩,⟨Z2652,(R Z6084 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z268,(R Z4160 u109 109),Z7008,Z268⟩,⟨(R Z1100 u54 54),(R (R (R Z5114 u63 63) u93 93) u127 127),(R Z7808 u104 104),(R Z1100 u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5560 u93 93) u109 109) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2885,Z6308,Z2885,Z2885⟩⟩,⟨⟨Z493,Z4364,(R Z7167 u74 74),Z493⟩,⟨Z1232,Z5217,Z1232,Z1232⟩,⟨Z2200,(R (R (R Z5742 u63 63) u114 114) u127 127),Z2200,Z2200⟩,⟨(R (R Z3119 u92 92) u128 128),Z6616,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4702,Z7363,(R u7 Z716 7)⟩,⟨Z1461,(R (R Z5326 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2401,(R (R Z5851 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3524,Z6761,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R Z6885 u74 74),(R u1 Z37 1)⟩,⟨Z977,(R (R Z5032 u109 109) u117 117),Z7656,Z977⟩,⟨(R Z1816 u100 100),Z5470,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2671,(R Z6138 u74 74),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z306 7),Z4220,(R Z7056 u74 74),(R u7 Z306 7)⟩,⟨Z1129,Z5145,Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z6392,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4440 u109 109),Z7225,(R u12 Z551 12)⟩,⟨(R u28 Z1302 28),(R Z5239 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,(R (R Z5773 u63 63) u127 127),Z2233,Z2233⟩,⟨Z3319,(R Z6684 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z800,Z4908,Z7455,Z800⟩,⟨Z1553,Z5347,Z1553,Z1553⟩,⟨Z2454,(R (R Z5868 u63 63) u127 127),Z2454,Z2454⟩,⟨Z3596,Z6798,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,Z6903,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1006,Z5063,(R Z7713 u104 104),Z1006⟩,⟨(R u36 Z1833 36),(R Z5499 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6184,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4272,(R Z7087 u74 74),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1169 71),Z5175,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2041 36),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2956 121),Z6457,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z606,Z4584,Z7265,Z606⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨Z2254,(R Z5798 u117 117),Z2254,Z2254⟩,⟨Z3382,Z6720,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),Z4937,Z7506,(R u65 Z849 65)⟩,⟨(R u28 Z1611 28),(R Z5382 u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u57 Z2518 57),(R Z5960 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z6817,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,Z4080,Z6934,Z194⟩,⟨Z1047,Z5086,Z7783,Z1047⟩,⟨Z1894,(R Z5519 u93 93),Z1894,Z1894⟩,⟨Z2826,Z6245,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),(R Z4316 u93 93),(R Z7137 u74 74),(R u71 Z366 71)⟩,⟨Z1213,Z5197,Z1213,Z1213⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨Z3018,(R Z6516 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z660,(R Z4652 u114 114),Z7291,Z660⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5304,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5830 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3454,(R (R Z6743 u74 74) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z901,Z4956,Z7567,Z901⟩,⟨(R u65 Z1695 65),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2625,Z6024,Z2625,Z2625⟩,⟨Z3719,Z6850,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,Z6871,(R u65 Z25 65)⟩,⟨Z958,Z5007,Z7619,Z958⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5442 u63 63) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2658,Z6100,Z2658,Z2658⟩⟩,⟨⟨Z287,Z4172,(R Z7038 u74 74),Z287⟩,⟨Z1105,Z5120,Z7821,Z1105⟩,⟨Z1968,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1968,Z1968⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6332 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4380 u93 93),Z7176,(R u12 Z503 12)⟩,⟨(R u57 Z1242 57),(R Z5222 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2208,(R (R Z5746 u63 63) u127 127),Z2208,Z2208⟩,⟨Z3124,(R Z6636 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z723 7),(R Z4709 u117 117),Z7377,(R u7 Z723 7)⟩,⟨Z1471,(R (R Z5332 u93 93) u109 109),Z1471,Z1471⟩,⟨Z2412,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2412,Z2412⟩,⟨Z3545,Z6766,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R Z6889 u74 74),(R u1 Z43 1)⟩,⟨(R u28 Z981 28),(R (R (R Z5046 u63 63) u114 114) u127 127),Z7665,(R u28 Z981 28)⟩,⟨(R u36 Z1821 36),Z5476,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2677,(R Z6148 u74 74),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z315 7),(R Z4230 u114 114),(R Z7062 u74 74),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5156 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z5598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z6408,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z4466 u63 63) u127 127),Z7232,(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5243 u117 117),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2239,(R (R (R Z5778 u63 63) u114 114) u127 127),Z2239,Z2239⟩,⟨Z3323,Z6696,Z3323,Z3323⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4915 u114 114),Z7462,(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1577 u63 63),(R Z5367 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5872 u63 63) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3611,Z6802,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,Z6911,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1015,Z5068,Z7769,Z1015⟩,⟨(R u36 Z1837 36),(R Z5504 u117 117),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2731,Z6204,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z337 7),(R Z4284 u109 109),(R Z7092 u74 74),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5181 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2047 36),(R Z5640 u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2960 121),Z6469,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z620,Z4614,Z7269,Z620⟩,⟨(R Z1388 u92 92),(R Z5285 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u12 Z2258 12),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3388,(R Z6726 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z856 65),Z4942,Z7518,(R u65 Z856 65)⟩,⟨Z1640,(R (R Z5389 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2563,Z5976,Z2563,Z2563⟩,⟨Z3674,Z6823,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4092 u109 109),Z6940,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5093,(R Z7789 u104 104),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1919 u109 109),(R Z5537 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2848,Z6264,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z398 1),(R Z4340 u109 109),(R Z7145 u74 74),(R u1 Z398 1)⟩,⟨Z1220,Z5201,Z1220,Z1220⟩,⟨Z2160,(R (R Z5716 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u57 Z3032 57),Z6528,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4672 u63 63) u127 127),Z7298,(R Z678 u46 46)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5308 u117 117),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2308,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2308,Z2308⟩,⟨Z3488,Z6748,Z3488,Z3488⟩⟩,⟨⟨Z911,(R Z4962 u117 117),Z7577,Z911⟩,⟨(R u65 Z1703 65),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z6031 u74 74),Z2632,Z2632⟩,⟨Z3737,Z6855,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3758,Z6860,(R u1 Z10 1)⟩,⟨(R Z916 u114 114),(R Z4969 u93 93),Z7597,(R Z916 u114 114)⟩,⟨Z1720,(R Z5420 u93 93),Z1720,Z1720⟩,⟨Z2643,Z6048,Z2643,Z2643⟩⟩,⟨⟨Z247,Z4114,Z6965,Z247⟩,⟨Z1078,Z5100,Z7795,Z1078⟩,⟨Z1924,(R (R Z5545 u93 93) u114 114),Z1924,Z1924⟩,⟨(R (R Z2873 u117 117) u127 127),Z6280,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z436 u74 74),Z4350,(R (R Z7153 u74 74) u104 104),(R Z436 u74 74)⟩,⟨Z1225,Z5206,Z1225,Z1225⟩,⟨Z2183,(R Z5732 u114 114),Z2183,Z2183⟩,⟨(R u121 Z3048 121),(R Z6584 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4686 u114 114),Z7320,(R Z702 u94 94)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5313 u93 93),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R Z2320 u46 46),Z5844,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3503,Z6753,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R Z6876 u104 104),(R u65 Z30 65)⟩,⟨Z969,Z5016,Z7628,Z969⟩,⟨Z1791,Z5459,Z1791,Z1791⟩,⟨Z2663,(R Z6118 u74 74),Z2663,Z2663⟩⟩,⟨⟨Z293,Z4190,(R Z7047 u74 74),Z293⟩,⟨Z1118,Z5125,Z7828,Z1118⟩,⟨(R Z1974 u104 104),(R Z5570 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2917,Z6356,Z2917,Z2917⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4400 u93 93) u114 114),Z7193,(R Z543 u76 76)⟩,⟨(R u121 Z1270 121),(R (R Z5229 u93 93) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z5754,Z2219,Z2219⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z6656 u104 104),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4728 u63 63) u127 127),Z7403,(R u12 Z771 12)⟩,⟨(R u62 Z1510 62),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2427 u63 63),(R (R (R Z5861 u63 63) u114 114) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3563,Z6784,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R Z6895 u74 74),(R u65 Z67 65)⟩,⟨(R u28 Z988 28),(R (R (R Z5053 u63 63) u117 117) u127 127),Z7676,(R u28 Z988 28)⟩,⟨(R u36 Z1826 36),(R Z5486 u109 109),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2685 36),(R Z6156 u74 74),(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4249 u63 63) u127 127),(R Z7074 u74 74),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z5164 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R (R Z5616 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),(R Z6429 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4546,Z7244,(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1349 28),Z5266,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u12 Z2246 12),(R Z5784 u117 117),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3335,(R Z6713 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z823 1),(R Z4923 u93 93),(R Z7481 u104 104),(R u1 Z823 1)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5375,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2493,Z5910,Z2493,Z2493⟩,⟨Z3647,Z6810,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z179,(R Z3918 u93 93),Z6920,Z179⟩,⟨(R Z1022 u92 92),Z5075,Z7775,(R Z1022 u92 92)⟩,⟨(R u36 Z1844 36),(R Z5511 u93 93),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2741 u54 54),Z6220,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4300 u117 117),(R Z7112 u74 74),(R u7 Z342 7)⟩,⟨Z1204,(R (R (R Z5189 u63 63) u117 117) u127 127),Z1204,Z1204⟩,⟨(R u57 Z2089 57),(R (R Z5646 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6484,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4633 u109 109) u117 117),Z7276,(R (R Z650 u93 93) u109 109)⟩,⟨Z1393,(R Z5294 u117 117),Z1393,Z1393⟩,⟨Z2269,(R (R Z5817 u109 109) u114 114),Z2269,Z2269⟩,⟨Z3428,(R Z6735 u74 74),Z3428,Z3428⟩⟩,⟨⟨Z879,Z4947,(R Z7547 u104 104),Z879⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5397 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2584,Z6000,Z2584,Z2584⟩,⟨Z3707,Z6833,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z6864 u104 104),(R u1 Z17 1)⟩,⟨Z940,(R Z4977 u93 93),Z7605,Z940⟩,⟨(R u36 Z1726 36),(R Z5426 u93 93),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2647,Z6068,Z2647,Z2647⟩⟩,⟨⟨Z264,Z4126,Z6988,Z264⟩,⟨Z1087,(R Z5108 u93 93),Z7801,Z1087⟩,⟨Z1937,(R (R Z5551 u93 93) u109 109),Z1937,Z1937⟩,⟨(R (R Z2877 u117 117) u127 127),Z6296,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z456 12),Z4358,(R Z7162 u74 74),(R u12 Z456 12)⟩,⟨Z1229,Z5212,Z1229,Z1229⟩,⟨(R Z2188 u74 74),(R (R Z5739 u114 114) u117 117),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3071,Z6600,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z710 7),(R Z4696 u117 117),Z7334,(R u7 Z710 7)⟩,⟨Z1450,Z5322,Z1450,Z1450⟩,⟨(R u126 Z2391 126),(R Z5848 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,Z6758,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z6882,(R u65 Z34 65)⟩,⟨Z973,(R (R Z5020 u63 63) u127 127),Z7652,Z973⟩,⟨(R Z1813 u100 100),(R (R Z5463 u63 63) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2667,(R Z6126 u74 74),Z2667,Z2667⟩⟩,⟨⟨Z297,Z4201,(R Z7052 u74 74),Z297⟩,⟨(R Z1126 u94 94),Z5141,(R Z7848 u104 104),(R Z1126 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5578 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6376,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4414 u93 93),Z7204,(R u12 Z548 12)⟩,⟨Z1288,(R Z5233 u93 93),Z1288,Z1288⟩,⟨Z2225,(R Z5770 u117 117),Z2225,Z2225⟩,⟨(R u126 Z3207 126),Z6672,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z782,Z4905,Z7438,Z782⟩,⟨(R u62 Z1518 62),(R Z5344 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3585,Z6793,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R Z6899 u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z5058,Z7699,Z1000⟩,⟨(R u36 Z1830 36),(R Z5496 u114 114),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2701,Z6172,Z2701,Z2701⟩⟩,⟨⟨(R u71 Z328 71),Z4256,(R Z7078 u74 74),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5171 u63 63) u109 109) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2024 u104 104),(R Z5625 u109 109),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2953 121),Z6444,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z599,(R Z4560 u109 109),Z7261,Z599⟩,⟨Z1378,Z5272,Z1378,Z1378⟩,⟨(R u36 (R u12 Z2251 12) 36),(R (R Z5788 u63 63) u127 127),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3373,Z6717,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R Z4931 u114 114),(R Z7496 u104 104),(R u65 Z843 65)⟩,⟨Z1606,Z5379,Z1606,Z1606⟩,⟨Z2507,Z5942,Z2507,Z2507⟩,⟨Z3654,Z6814,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4064,Z6926,(R (R Z191 u76 76) u100 100)⟩,⟨Z1041,(R Z5082 u114 114),Z7780,Z1041⟩,⟨Z1885,(R Z5516 u93 93),Z1885,Z1885⟩,⟨(R u126 Z2818 126),Z6236,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4310 u63 63) u127 127),(R Z7124 u74 74),(R u71 Z362 71)⟩,⟨Z1208,Z5193,Z1208,Z1208⟩,⟨(R u121 Z2119 121),(R (R Z5651 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6504,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z654,(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z7285 u104 104),Z654⟩,⟨(R u28 Z1398 28),(R Z5300 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2289 u100 100),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3446,(R Z6740 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z891,(R (R Z4951 u63 63) u127 127),(R Z7557 u104 104),Z891⟩,⟨(R u65 Z1689 65),(R (R Z5404 u114 114) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z6012 u104 104),Z2619,Z2619⟩,⟨Z3713,Z6838,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z6868,(R u65 Z21 65)⟩,⟨Z948,Z4989,(R Z7613 u104 104),Z948⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5435 u109 109),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2655,Z6088,Z2655,Z2655⟩⟩,⟨⟨Z269,(R Z4166 u114 114),(R Z7022 u104 104),Z269⟩,⟨(R Z1101 u54 54),Z5117,(R Z7810 u104 104),(R Z1101 u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2888,Z6316,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4366 u63 63) u127 127),(R Z7168 u74 74),(R u12 Z496 12)⟩,⟨Z1233,(R Z5218 u117 117),Z1233,Z1233⟩,⟨Z2202,(R Z5743 u117 117),Z2202,Z2202⟩,⟨(R (R Z3120 u92 92) u128 128),Z6620,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4704,Z7364,(R u7 Z719 7)⟩,⟨Z1464,(R Z5327 u93 93),Z1464,Z1464⟩,⟨Z2402,(R (R Z5852 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3527,Z6762,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R Z6886 u74 74),(R u1 Z38 1)⟩,⟨(R u28 Z978 28),(R (R (R Z5035 u63 63) u109 109) u127 127),Z7658,(R u28 Z978 28)⟩,⟨Z1817,Z5471,Z1817,Z1817⟩,⟨(R u36 Z2672 36),(R Z6140 u74 74),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4221 u109 109),(R Z7059 u74 74),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R (R Z5147 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z5584 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6396,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4452,Z7227,(R u28 (R u12 Z552 12) 28)⟩,⟨Z1313,Z5240,Z1313,Z1313⟩,⟨Z2236,(R (R Z5775 u114 114) u117 117),Z2236,Z2236⟩,⟨Z3320,(R Z6688 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z804,Z4910,(R Z7456 u104 104),Z804⟩,⟨Z1554,Z5349,Z1554,Z1554⟩,⟨Z2459,(R Z5869 u117 117),Z2459,Z2459⟩,⟨Z3608,Z6799,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,Z6905,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1008,(R Z5065 u109 109),(R Z7718 u104 104),Z1008⟩,⟨(R u36 Z1834 36),Z5500,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6188,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨Z334,Z4274,(R Z7088 u74 74),Z334⟩,⟨(R u71 Z1171 71),(R (R Z5177 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2042 36),(R (R Z5637 u63 63) u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2957 121),Z6460,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,(R Z4592 u109 109),Z7266,Z609⟩,⟨Z1385,(R (R Z5276 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u12 Z2255 12),Z5800,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3384,Z6722,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z851 65),(R Z4938 u93 93),Z7508,(R u65 Z851 65)⟩,⟨(R u28 Z1612 28),Z5383,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2547 121),Z5964,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,Z6818,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4082,Z6937,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R Z5087 u63 63) u127 127),Z7784,Z1049⟩,⟨Z1895,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1895,Z1895⟩,⟨Z2828,Z6248,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z368 71),Z4328,(R Z7139 u74 74),(R u71 Z368 71)⟩,⟨Z1215,Z5198,Z1215,Z1215⟩,⟨Z2145,(R Z5713 u117 117),Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z6520,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z663,(R (R Z4669 u63 63) u127 127),Z7293,Z663⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5305,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3456,(R Z6744 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z902,Z4957,Z7571,Z902⟩,⟨(R u65 Z1698 65),Z5410,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,Z6028,Z2626,Z2626⟩,⟨Z3722,(R Z6851 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,Z6872,(R u65 Z26 65)⟩,⟨Z964,(R Z5008 u117 117),Z7621,Z964⟩,⟨(R (R Z1764 u100 100) u114 114),Z5454,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2659,(R Z6104 u74 74),Z2659,Z2659⟩⟩,⟨⟨Z288,Z4182,(R Z7039 u74 74),Z288⟩,⟨Z1108,(R Z5121 u114 114),Z7822,Z1108⟩,⟨Z1969,(R (R Z5566 u93 93) u114 114),Z1969,Z1969⟩,⟨(R (R Z2902 u54 54) u64 64),Z6340,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4389 u93 93) u109 109),Z7180,Z519⟩,⟨(R u57 Z1248 57),(R Z5224 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2210,Z2210⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6640,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4716 u117 117),(R Z7383 u104 104),(R u7 Z725 7)⟩,⟨Z1472,(R Z5333 u93 93),Z1472,Z1472⟩,⟨Z2414,(R (R Z5857 u114 114) u117 117),Z2414,Z2414⟩,⟨Z3546,Z6768,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R Z6890 u74 74),(R u1 Z44 1)⟩,⟨Z983,(R Z5047 u117 117),Z7667,Z983⟩,⟨(R u36 Z1822 36),Z5478,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2678 36),(R (R Z6150 u74 74) u104 104),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u7 Z316 7),Z4236,(R Z7068 u74 74),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5157 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5601,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6416,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4468 u63 63) u127 127),Z7234,(R u12 Z557 12)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u94 94),Z5244,(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z1340 u74 74) u92 92) u94 94)⟩,⟨Z2240,(R Z5779 u117 117),Z2240,Z2240⟩,⟨Z3325,Z6700,Z3325,Z3325⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4918,(R Z7463 u104 104),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1578 u63 63),Z5368,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5886,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3613,Z6803,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R Z6912 u104 104),Z141⟩,⟨(R Z1017 u92 92),(R Z5069 u117 117),Z7770,(R Z1017 u92 92)⟩,⟨(R u36 Z1838 36),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2732,Z6208,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z338 7),(R Z4290 u114 114),(R Z7101 u74 74),(R u7 Z338 7)⟩,⟨Z1177,(R (R (R Z5182 u63 63) u114 114) u127 127),Z1177,Z1177⟩,⟨(R u36 Z2048 36),(R Z5641 u114 114),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2961 121),Z6471,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,(R (R Z4618 u63 63) u127 127),Z7270,Z621⟩,⟨(R Z1389 u92 92),(R (R Z5288 u109 109) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2259 36),(R (R Z5810 u63 63) u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3390,(R Z6731 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z859,Z4943,Z7519,Z859⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5391 u109 109) u114 114),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2570,Z5980,Z2570,Z2570⟩,⟨Z3675,(R Z6824 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4096,Z6951,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5094 u109 109),(R Z7790 u104 104),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1920 u117 117),(R Z5539 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2850 u63 63),Z6268,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4342,(R Z7146 u74 74),(R u65 Z424 65)⟩,⟨Z1221,(R Z5202 u114 114),Z1221,Z1221⟩,⟨(R Z2161 u46 46),(R Z5717 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3033 57),Z6532,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,(R Z4674 u114 114),Z7299,Z680⟩,⟨(R u28 Z1409 28),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2310,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2310,Z2310⟩,⟨Z3491,Z6749,Z3491,Z3491⟩⟩,⟨⟨(R Z912 u114 114),Z4964,Z7582,(R Z912 u114 114)⟩,⟨(R u65 Z1704 65),Z5415,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z6032 u74 74),Z2634,Z2634⟩,⟨Z3738,Z6856,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38876 ok38876)
