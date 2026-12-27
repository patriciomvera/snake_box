import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s28096 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900883591462956) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 954868681233039424) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 828752501322055700) (lf 981896882577490058) (lf 981896882577490058)) (lf 202317522337872)) (node (node (lf 352267) (lf 1035951068658057312) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 792708309060026376) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 828753601236353050) (lf 114912724066449) (lf 114912724066449)) (lf 3195149)) (node (node (lf 7674638256168252833928) (lf 954857684640038952) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564735) (lf 8560027915313891016712) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 8781695104366632828964) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293511)) (node (node (lf 103914386186389) (lf 8486421102795223040044) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758931077) (lf 693631314334793740) (lf 13758931077) (lf 13758931077)) (node (lf 129757943185572) (lf 114361558040656) (lf 129757943185572) (lf 129757943185572)) (lf 3187075))) (node (node (node (lf 1335431) (lf 9060565044) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 8043735289215570313288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 936849887495585812) (lf 121509793849541) (lf 121509793849541)) (lf 991349)) (node (node (lf 95118293049477) (lf 864776894657396764) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 5903588682303826657288) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 8560081971703559094304) (lf 1728659) (lf 1728659)) (lf 3391773)) (node (node (lf 117108525670533) (lf 981890277923356712) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926222913568) (lf 7674638242969750470664) (lf 175926222913568) (lf 175926222913568)) (node (lf 6376087631) (lf 1071957877524906022) (lf 6376087631) (lf 6376087631)) (lf 3244369)) (node (node (lf 2214846491) (lf 1116987273641803820) (lf 2214846491) (lf 2214846491)) (node (lf 8486430125394151096454) (lf 7305658327697637818380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 8781560015069509140550) (lf 131407143526567) (lf 131407143526567)) (lf 9060024331))) (node (node (node (lf 2483200005) (lf 1035933476740448320) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783114616842) (lf 8265096220299510841420) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5436465223) (lf 7674566193072293806102) (lf 5436465223) (lf 5436465223)) (lf 3113076)) (node (node (lf 1695889) (lf 981870486713958428) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 7305577260705321746440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120960574849172) (lf 8191291205416773091360) (lf 120960574849172) (lf 120960574849172)) (lf 3162411)) (node (node (lf 2214764553) (lf 1008926169741606952) (lf 2214764553) (lf 2214764553)) (node (lf 9445602263833815416992) (lf 891787498916200456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457250336) (lf 8781541985277836836906) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342687)) (node (node (lf 14966579355) (lf 954875276826345524) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 7453340366678639755276) (lf 48933166948361) (lf 48933166948361)) (lf 7047028777) (lf 1008892084880637963))) (node (node (node (lf 581639) (lf 112157300195339) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8486511196778003169364) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 7674737329858134196246) (lf 14966972615) (lf 14966972615)) (lf 17249018049)) (node (node (lf 2214731785) (lf 8265096193911231774748) (lf 2214731785) (lf 2214731785)) (node (lf 12752044182) (lf 6125039683181291503624) (lf 12752044182) (lf 12752044182)) (node (lf 66526963769417) (lf 7305676355290286866468) (lf 66526963769417) (lf 66526963769417)) (lf 3277119)) (node (node (lf 8043492070650799079562) (lf 1116987273641361452) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926090784102505085681668) (lf 6493920523659648335884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181459523) (lf 1071953475720118320) (lf 7181459523) (lf 7181459523)) (lf 3285391)) (node (node (lf 123708011454609) (lf 1117015860944044084) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035209) (lf 7453160227091591118868) (lf 128107132035209) (lf 128107132035209)) (lf 7449960551) (lf 109960491499560)))) (node (node (node (node (lf 286731) (lf 1116987273641295883) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 981890278997311552) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 828753600833699860) (lf 44535388921869) (lf 44535388921869)) (lf 202317119488048)) (node (node (lf 1400971) (lf 123152416636939) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1071941381562155034) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 936833390794637338) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211535)) (node (node (lf 14161191059) (lf 94565113888808) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 828753600028393480) (lf 1581247) (lf 1581247)) (node (lf 14832853205) (lf 828759099599880230) (lf 14832853205) (lf 14832853205)) (lf 3162443)) (node (node (lf 103914654638229) (lf 8265096202707324796972) (lf 103914654638229) (lf 103914654638229)) (node (lf 56629748359235) (lf 7231844329804901122060) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 1044957171689521246) (lf 1892455) (lf 1892455)) (lf 3416479))) (node (node (node (lf 1597579) (lf 136348770959412) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 9150539933640156676168) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 7453367392674450538516) (lf 114912724033677) (lf 114912724033677)) (lf 8121147495)) (node (node (lf 6346382602072256233604) (lf 1008892084880736284) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 6493884492663606050824) (lf 3288719405) (lf 3288719405)) (node (lf 48933972254741) (lf 936849888300892192) (lf 48933972254741) (lf 48933972254741)) (lf 3522845)) (node (node (lf 954848892909928580) (lf 954873077803057192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691323553) (lf 882806691161735176) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195679) (lf 891803991590617126) (lf 123710025195679) (lf 123710025195679)) (lf 3424597)) (node (node (lf 2080595991) (lf 981890277923356724) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 765688908372852748) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071984270166999206) (lf 999907975236354118) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 774704900767711243))) (node (node (node (lf 11074084997) (lf 1116998270033264704) (lf 11074084997) (lf 11074084997)) (node (lf 11745452195) (lf 8486484170782192386124) (lf 11745452195) (lf 11745452195)) (node (lf 6375989323) (lf 738672808166719510) (lf 6375989323) (lf 6375989323)) (lf 1941725)) (node (node (lf 1302663) (lf 1116978477548339228) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 8191020976244990836744) (lf 3557187603) (lf 3557187603)) (node (lf 14966907031) (lf 1044923081460219936) (lf 14966907031) (lf 14966907031)) (lf 3391789)) (node (node (lf 1261025489326342152) (lf 1035951066443415592) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 5033746499) (lf 936823495189987336) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 101166881636400) (lf 123710025113761) (lf 123710025113761)) (lf 3473761)) (node (node (lf 1318945) (lf 1117004865827602484) (lf 1318945) (lf 1318945)) (node (lf 57729796874249) (lf 909804096448970764) (lf 57729796874249) (lf 57729796874249)) (lf 136904835915977) (lf 85769020735499))) (node (node (node (lf 1630343) (lf 1035944469373550603) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 9150621005030519259220) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465225) (lf 909809594007109654) (lf 5436465225) (lf 5436465225)) (lf 3195139)) (node (node (lf 5436088337) (lf 8265123215508996046876) (lf 5436088337) (lf 5436088337)) (node (lf 12819194011) (lf 7305631303900850290696) (lf 12819194011) (lf 12819194011)) (node (lf 1794139) (lf 7010555471708161441828) (lf 1794139) (lf 1794139)) (lf 3408193)) (node (node (lf 15944730714125) (lf 8265006130714777223212) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918762827780) (lf 7305577262904345001996) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1859747) (lf 891820490707484740) (lf 1859747) (lf 1859747)) (lf 3457393)) (node (node (lf 8265006124671624773776) (lf 7527172407557188288576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1044945627757707400) (lf 6272586620770541846548) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 909359) (lf 123154362794024)))) (node (node (node (node (lf 548899) (lf 109960491499572) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 9150593972437638709312) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12248998395249496195084) (lf 6494019607249497178132) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 974947)) (node (node (lf 80999653353768227677749252) (lf 126450951569419) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 1044931878425788464) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 738678305724858400) (lf 1728595) (lf 1728595)) (lf 3326223)) (node (node (lf 1220629) (lf 116553870114856) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 8560036922513145774088) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 855785095410728998) (lf 15101305037) (lf 15101305037)) (lf 3342667)) (node (node (lf 103914386137229) (lf 8265123224305089069100) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736542807803314182) (lf 720652912099065868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029808136231) (lf 891820484265033796) (lf 61029808136231) (lf 61029808136231)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 954868679756480519) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 9150566955237920948296) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898132676) (lf 909808494495481876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1693419988264583272)) (node (node (lf 7527046286980775231620) (lf 774704901304713244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477609) (lf 5682263782215928414216) (lf 4362477609) (lf 4362477609)) (node (lf 12544308434414017740820) (lf 882793493800976416) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211559)) (node (node (lf 1237139) (lf 1117002666804314152) (lf 1237139) (lf 1237139)) (node (lf 106115557105825) (lf 1044936277747367944) (lf 106115557105825) (lf 106115557105825)) (node (lf 14967070879) (lf 999890383050309670) (lf 14967070879) (lf 14967070879)) (lf 3359067)) (node (node (lf 6375596055) (lf 1116998268757737524) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 8560081960708442816524) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 999913472794493008) (lf 1908841) (lf 1908841)) (lf 85771235524636))) (node (node (node (lf 13221601413) (lf 1035937872303685643) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1008918473831350348) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 765694405930991638) (lf 7449862223) (lf 7449862223)) (lf 7986864191)) (node (node (lf 1695903) (lf 864776897476165660) (lf 1695903) (lf 1695903)) (node (lf 1387172460461588500) (lf 828744803935240200) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14899789974) (lf 828753601907441700) (lf 14899789974) (lf 14899789974)) (lf 3522861)) (node (node (lf 85232590831888008332066826) (lf 1117019159478976552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 1071931485487562760) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564942032) (lf 7674737344151785357360) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424615)) (node (node (lf 53330676293661) (lf 116555346772020) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595147973) (lf 999876089399148556) (lf 128106595147973) (lf 128106595147973)) (lf 1630363545429098570) (lf 94567328481320))) (node (node (node (lf 79174032212100) (lf 1008926172358901850) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 9150593986731289870426) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448785) (lf 1044917583902081046) (lf 5436448785) (lf 5436448785)) (lf 3482023)) (node (node (lf 11879456909) (lf 8486511165991677591580) (lf 11879456909) (lf 11879456909)) (node (lf 12617859226) (lf 8781370829800298774536) (lf 12617859226) (lf 12617859226)) (node (lf 1558297154224209946) (lf 8560081973902582349860) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522881)) (node (node (lf 1279039888305635340) (lf 8043681230626878980140) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14295802051) (lf 8191020978444014092300) (lf 14295802051) (lf 14295802051)) (node (lf 15638225061) (lf 1044942878038360132) (lf 15638225061) (lf 15638225061)) (lf 3252619)) (node (node (lf 2886000675) (lf 900825485704495168) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 6272613642368306118676) (lf 58829979623499) (lf 58829979623499)) (lf 131407076245678) (lf 9329000488)))) (node (node (node (node (lf 1204357) (lf 123154362794036) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 7822338331533634011208) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 792714904183635988) (lf 114912724082885) (lf 114912724082885)) (lf 811059)) (node (node (lf 112709673787525) (lf 136347495776263) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226795) (lf 1044949470611832912) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8560036935707285307424) (lf 14295916739) (lf 14295916739)) (lf 3424537)) (node (node (lf 5704687637) (lf 7113965608) (lf 5704687637) (lf 5704687637)) (node (lf 175926223028272) (lf 7305676339897124077576) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832738461) (lf 936849888703545382) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 8117414157133615939724) (lf 8486511174787770613804) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13893181639) (lf 7305649320498383061004) (lf 13893181639) (lf 13893181639)) (node (lf 128108608643239) (lf 936856480538820676) (lf 128108608643239) (lf 128108608643239)) (lf 3441023))) (node (node (node (lf 4630585349) (lf 1008911878707740736) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 1035937872572366920) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8707854107422429315212) (lf 1044916484390453268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17181909224)) (node (node (lf 1187979) (lf 774704904928591900) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 6493920521460625080328) (lf 106114751766673) (lf 106114751766673)) (node (lf 120960574963908) (lf 8560181050895361425440) (lf 120960574963908) (lf 120960574963908)) (lf 3326247)) (node (node (lf 5972877333) (lf 981901273039798312) (lf 5972877333) (lf 5972877333)) (node (lf 141300197630113) (lf 7674728314962298044424) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 8560081977201117233194) (lf 53332689952801) (lf 53332689952801)) (lf 3490139)) (node (node (lf 12819112095) (lf 1008916274136809524) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852101) (lf 936849886958714892) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755017) (lf 8781695128555888640080) (lf 66527500755017) (lf 66527500755017)) (lf 954848891969896476))) (node (node (node (lf 1105927) (lf 981896874993221643) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458380) (lf 8265123246295321624660) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040730831) (lf 101165136805910) (lf 16040730831) (lf 16040730831)) (lf 210014640652350)) (node (node (lf 1140957193) (lf 9150485866255372320796) (lf 1140957193) (lf 1140957193)) (node (lf 12819161239) (lf 675614716802023432) (lf 12819161239) (lf 12819161239)) (node (lf 6510288981) (lf 8781397866791225835556) (lf 6510288981) (lf 6510288981)) (lf 3424565)) (node (node (lf 120407060603027) (lf 954857684640104492) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 5903624713299868942348) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564843680) (lf 936845485422542896) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3441003)) (node (node (lf 123705863954589) (lf 119853881704500) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595147913) (lf 6272568606372032331796) (lf 128106595147913) (lf 128106595147913)) (lf 1941709) (lf 105562444922920))) (node (node (node (lf 109960827576454) (lf 119853881704459) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433647) (lf 1035951066711900256) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 7674566195271317061658) (lf 114912858317001) (lf 114912858317001)) (lf 3211529)) (node (node (lf 14026940553) (lf 9150620974244193681436) (lf 14026940553) (lf 14026940553)) (node (lf 1548445) (lf 828752500516749320) (lf 1548445) (lf 1548445)) (node (lf 122610245066907) (lf 1044936279626416164) (lf 122610245066907) (lf 122610245066907)) (lf 3162439)) (node (node (lf 88521223397517) (lf 9150485875051465343020) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295834821) (lf 6272586616372495335436) (lf 14295834821) (lf 14295834821)) (node (lf 15906709669) (lf 1044943977549987910) (lf 15906709669) (lf 15906709669)) (lf 3449251)) (node (node (lf 11476983971) (lf 9150503900445091135552) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 720657310145576980) (lf 120410282221763) (lf 120410282221763)) (lf 7449944145) (lf 900814492534374444))))) (node (node (node (node (node (lf 286725) (lf 1035922479140667403) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 9150539929242110165056) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982089117834) (lf 7674584206371291693076) (lf 981897982089117834) (lf 981897982089117834)) (lf 202317522337840)) (node (node (lf 614411) (lf 1035951066443415563) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 891787500862357512) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 7453250302382673575962) (lf 123709085556881) (lf 123709085556881)) (lf 3244301)) (node (node (lf 1812127763) (lf 981879282806915112) (lf 1812127763) (lf 1812127763)) (node (lf 4362592303) (lf 8781388844198808289288) (lf 4362592303) (lf 4362592303)) (node (lf 999920078253801626) (lf 828755801064947750) (lf 999920078253801626) (lf 999920078253801626)) (lf 3342663)) (node (node (lf 121506572230805) (lf 918828889097732140) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295801989) (lf 8781343810401557757964) (lf 14295801989) (lf 14295801989)) (node (lf 127558517031076) (lf 122058139484248) (lf 127558517031076) (lf 127558517031076)) (lf 3219847))) (node (node (node (lf 1597575) (lf 7113965579) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 8265096218100487585864) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 101165002588180) (lf 112713566560397) (lf 112713566560397)) (lf 958549)) (node (node (lf 112710479093893) (lf 900805692213231644) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 6051162634893771505672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 8781442900588476366880) (lf 14698569923) (lf 14698569923)) (lf 3440925)) (node (node (lf 85771907383428) (lf 1008911876090232872) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691421857) (lf 792708307113869320) (lf 106115691421857) (lf 106115691421857)) (node (lf 12913153249393756454942) (lf 882796792335859750) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342673)) (node (node (lf 2214846487) (lf 900825483422728244) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 7453232280287582666764) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 936857580050448454) (lf 127008828350631) (lf 127008828350631)) (lf 105562176487435))) (node (node (node (lf 4630814725) (lf 105560230330379) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 8486457149184428113996) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6376005711) (lf 720658409657204758) (lf 6376005711) (lf 6376005711)) (lf 2105581)) (node (node (lf 1302667) (lf 1008892084880834588) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 7453151213295266594824) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967005383) (lf 8560226086891635212320) (lf 14967005383) (lf 14967005383)) (lf 3195179)) (node (node (lf 5972959253) (lf 1035947767908483112) (lf 5972959253) (lf 5972959253)) (node (lf 1597507) (lf 8560181037701221892104) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 909820589123387434) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375457)) (node (node (lf 12819095703) (lf 981896874993221684) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 882782498684698636) (lf 57729259970569) (lf 57729259970569)) (lf 13282196222757367775272) (lf 1035913683047514123))) (node (node (node (lf 1122439) (lf 1117004867103031372) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 1008922871877861460) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 891795195497594902) (lf 16040714439) (lf 16040714439)) (lf 17248821441)) (node (node (lf 3288473609) (lf 8486457122796149047324) (lf 3288473609) (lf 3288473609)) (node (lf 16711688377) (lf 6493974564656153624584) (lf 16711688377) (lf 16711688377)) (node (lf 6510288969) (lf 765702102512386084) (lf 6510288969) (lf 6510288969)) (lf 3309887)) (node (node (lf 1286173) (lf 7379562415175108132908) (lf 1286173) (lf 1286173)) (node (lf 11953832472922519257092) (lf 828743704692031500) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7181459491) (lf 8781695110963702595632) (lf 7181459491) (lf 7181459491)) (lf 3375473)) (node (node (lf 864779649745649808) (lf 126450951569460) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1044949476249747652) (lf 7674521155976508391444) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 909419) (lf 112159514787880)))) (node (node (node (node (lf 548875) (lf 1116987274916986924) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 9150566950839874437184) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 7674593213570546450452) (lf 42336231399437) (lf 42336231399437)) (lf 974965)) (node (node (lf 1663115) (lf 1117015861950873696) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 792721503199559712) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 6125057710773940551712) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244303)) (node (node (lf 10403111059) (lf 1116987273641295912) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 7305658325498614562824) (lf 12953575599) (lf 12953575599)) (node (lf 14832853197) (lf 7305703377987562766374) (lf 14832853197) (lf 14832853197)) (lf 3195211)) (node (node (lf 121506840682645) (lf 8486457131592242069548) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630151028807) (lf 7305631306099873546252) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616135) (lf 1071984267011932264) (lf 61029942616135) (lf 61029942616135)) (lf 3441021))) (node (node (node (lf 1335443) (lf 900825487650652224) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 8265123239698251857992) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323533) (lf 7674728321559367811092) (lf 130306155323533) (lf 130306155323533)) (lf 974951)) (node (node (lf 7526974222789667537028) (lf 1035913683047612444) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605737) (lf 7305541231908302716936) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308436063486623812) (lf 101165807894560) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3195173)) (node (node (lf 116558702747780) (lf 981894675969933352) (lf 116558702747780) (lf 116558702747780)) (node (lf 141300197744801) (lf 891813890416492552) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321423) (lf 8781541983078813581350) (lf 15101321423) (lf 15101321423)) (lf 3473749)) (node (node (lf 4228112411) (lf 1008911876090232884) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 8560054939110678544396) (lf 40136939708425) (lf 40136939708425)) (node (lf 1044962122311188646) (lf 1044943972181147718) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 774704907143184412))) (node (node (node (lf 13221568645) (lf 918844284475113544) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 981896876067078220) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 6494001593950499291158) (lf 7449731147) (lf 7449731147)) (lf 1941693)) (node (node (lf 1433735) (lf 7822284264148849655836) (lf 1433735) (lf 1433735)) (node (lf 1387172460461703204) (lf 8559955857719852957704) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14899888326) (lf 1071944679627096096) (lf 14899888326) (lf 14899888326)) (lf 3440941)) (node (node (lf 1261056276323024916) (lf 123152416636968) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 13356277955) (lf 8191291192222633558024) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490593) (lf 1044936280431722544) (lf 141302345490593) (lf 141302345490593)) (lf 3490145)) (node (node (lf 2214830097) (lf 981901273039798324) (lf 2214830097) (lf 2214830097)) (node (lf 57730333745161) (lf 8191264172823892541452) (lf 57730333745161) (lf 57730333745161)) (lf 16712016073) (lf 1116978478823964700))) (node (node (node (lf 1122313) (lf 116555346771979) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1117009263874359380) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 936831191771381782) (lf 53331750395977) (lf 53331750395977)) (lf 3252619)) (node (node (lf 5436219409) (lf 8486484144393913319452) (lf 5436219409) (lf 5436219409)) (node (lf 12752224426) (lf 7674566185375712411656) (lf 12752224426) (lf 12752224426)) (node (lf 52232909840411) (lf 7305703376888051138596) (lf 52232909840411) (lf 52232909840411)) (lf 3440961)) (node (node (lf 18143888187405) (lf 8486367059599694495788) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490495683) (lf 7453151215494289850380) (lf 13490495683) (lf 13490495683)) (node (lf 15504007363) (lf 909834889216999492) (lf 15504007363) (lf 15504007363)) (lf 3482023)) (node (node (lf 1008911880453079184) (lf 7822320312737077985344) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1044949476249747592) (lf 7305604288900155785236) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7449960551) (lf 123154631229480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1035933474525855808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 828755799856988180) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 974931)) (node (node (lf 81000833945388945089052676) (lf 126453166194790) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1071953476190060592) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 6494001599448057430048) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 29139004465171) (lf 119852807651368) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564831) (lf 8781397851398063046664) (lf 1564831) (lf 1564831)) (node (lf 15101304989) (lf 882806693175001126) (lf 15101304989) (lf 15101304989)) (lf 3375437)) (node (node (lf 6936696433977169445004) (lf 8486484153190006341676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106405347334) (lf 8191075021639542636556) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214782563847118798918) (lf 8191246189211708604484) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359103))) (node (node (node (lf 1089541) (lf 954868683447631936) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 8486511190180933402696) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 936830092259754004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1693419988264583256)) (node (node (lf 647199) (lf 7084324429206577840156) (lf 647199) (lf 647199)) (node (lf 4362477585) (lf 5903624711100845686792) (lf 4362477585) (lf 4362477585)) (node (lf 12544308436063486509076) (lf 8781532972581023940640) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3227943)) (node (node (lf 1302679) (lf 954875276826345512) (lf 1302679) (lf 1302679)) (node (lf 106115288670369) (lf 1071957875511640072) (lf 106115288670369) (lf 106115288670369)) (node (lf 1008928926708908190) (lf 8781695105466144456742) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391835)) (node (node (lf 6375858207) (lf 918844280247222324) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745223) (lf 882806691430170636) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032807) (lf 1044949469739286608) (lf 8121032807) (lf 8121032807)) (lf 864776894657298443))) (node (node (node (lf 11074183301) (lf 109960223342664) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 9150593979034708475980) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 7305703369191469744150) (lf 14027448523) (lf 14027448523)) (lf 7986733119)) (node (node (lf 1695919) (lf 9150449837458353291292) (lf 1695919) (lf 1695919)) (node (lf 12819308711) (lf 7231799291609604079624) (lf 12819308711) (lf 12819308711)) (node (lf 122059885166742) (lf 7305658340891777351716) (lf 122059885166742) (lf 122059885166742)) (lf 3244337)) (node (node (lf 10404368998033136959498) (lf 136347495776296) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 8781695088973470040072) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 891809489148756016) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3228009)) (node (node (lf 4362346513) (lf 1117009263874179124) (lf 4362346513) (lf 4362346513)) (node (lf 110514274869385) (lf 1071933684510818316) (lf 110514274869385) (lf 110514274869385)) (lf 1630363545429098538) (lf 3489988619))) (node (node (node (lf 900799099506311300) (lf 1008926169741606923) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 1035947768177016922) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223433) (lf 1071939182068957206) (lf 6510223433) (lf 6510223433)) (lf 3514795)) (node (node (lf 14026940557) (lf 1008892085552283676) (lf 14026940557) (lf 14026940557)) (node (lf 12752076954) (lf 6125057697579801018376) (lf 12752076954) (lf 12752076954)) (node (lf 1558295504352788506) (lf 8781442902787499622436) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 8265042159511796252716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747322053) (lf 8559955859918876213260) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906660549) (lf 1071964475802632260) (lf 15906660549) (lf 15906660549)) (lf 3375481)) (node (node (lf 11208532131) (lf 9150485886046581620800) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 6493974571253223391252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040706222) (lf 136348502523944)))) (node (node (node (node (lf 1335429) (lf 123154631229492) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 8043699260418551283784) (lf 11745419427) (lf 11745419427)) (node (lf 121510062301387) (lf 8560081965106489327636) (lf 121510062301387) (lf 121510062301387)) (lf 679987)) (node (node (lf 95118293082253) (lf 136347495776267) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 130849736343640) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 7231916398394055458848) (lf 14295916691) (lf 14295916691)) (lf 3490073)) (node (node (lf 29139004465157) (lf 136347495333928) (lf 29139004465157) (lf 29139004465157)) (node (lf 175926223028256) (lf 765686709349597192) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826911) (lf 101166210547750) (lf 1826911) (lf 1826911)) (lf 3539277)) (node (node (lf 8117414155484147122316) (lf 1008900881645305900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007486189767) (lf 738667310608580620) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777095) (lf 8560226106682844512324) (lf 131407277777095) (lf 131407277777095)) (lf 3473791))) (node (node (node (lf 1409392645) (lf 1008911876090232843) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 9150620998433449492552) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1071938082557329428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140754200363192)) (node (node (lf 1187975) (lf 9150359765465805717532) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 828743704423596040) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120960574963860) (lf 8781541979780278698016) (lf 120960574963860) (lf 120960574963860)) (lf 3408169)) (node (node (lf 2214780937) (lf 1008922871206674472) (lf 2214780937) (lf 2214780937)) (node (lf 9445602264933595545776) (lf 882780299661443080) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332287299617) (lf 1044936280029069354) (lf 53332287299617) (lf 53332287299617)) (lf 3539291)) (node (node (lf 14966595743) (lf 1035937872303685684) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874309) (lf 101164465717260) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 1044957166320730200) (lf 66527500754985) (lf 66527500754985)) (lf 954848888546885643))) (node (node (node (lf 73735) (lf 1008918475777507404) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 8486484175180238897236) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 1044936278686892054) (lf 13893198023) (lf 13893198023)) (lf 210014640521278)) (node (node (lf 2214731789) (lf 8265060165114212745244) (lf 2214731789) (lf 2214731789)) (node (lf 12752191654) (lf 8781325793804024987656) (lf 12752191654) (lf 12752191654)) (node (lf 66526426865737) (lf 6494019616045590200356) (lf 66526426865737) (lf 66526426865737)) (lf 3473717)) (node (node (lf 14698127515) (lf 981879282806980652) (lf 14698127515) (lf 14698127515)) (node (lf 15235375299) (lf 6051198665889813790732) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214430625952) (lf 8560226095687728234544) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3457387)) (node (node (lf 106113677893777) (lf 1117012562409111604) (lf 106113677893777) (lf 106113677893777)) (node (lf 128107132035269) (lf 6493929535256949604372) (lf 128107132035269) (lf 128107132035269)) (lf 1941677) (lf 109955994943495))) (node (node (node (lf 1138699) (lf 1117012562409111559) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 9150621011627589025888) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 720660608680460314) (lf 123709085573325) (lf 123709085573325)) (lf 3227913)) (node (node (lf 11879587985) (lf 1116978477548781596) (lf 11879587985) (lf 11879587985)) (node (lf 12953559213) (lf 7305649318299359805448) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 1071957877390688292) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 103914654638235) (lf 7822338316140471222316) (lf 103914654638235) (lf 103914654638235)) (node (lf 13490495621) (lf 7305604284502109274124) (lf 13490495621) (lf 13490495621)) (node (lf 15637979301) (lf 1071965575314260038) (lf 15637979301) (lf 15637979301)) (lf 3473785)) (node (node (lf 15235080355) (lf 8043735284817523802176) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 8191075026037589147668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7449944113) (lf 900814492802809900))))) (node (node (node (node (node (lf 548869) (lf 1035922481624170540) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 8265123235300205346880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 738671708655091732) (lf 1679437) (lf 1679437)) (lf 202317522141232)) (node (node (lf 1155211) (lf 1035951068926492768) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 693631316280950796) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322191048) (lf 1044936278955327514) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3326221)) (node (node (lf 10134659219) (lf 1008900880973791272) (lf 10134659219) (lf 10134659219)) (node (lf 4362592287) (lf 6272640657369000624136) (lf 4362592287) (lf 4362592287)) (node (lf 990912328639266970) (lf 7305676356389798494246) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424585)) (node (node (lf 121506572230797) (lf 9150503889449974857772) (lf 121506572230797) (lf 121506572230797)) (node (lf 7822338331541218279556) (lf 6272613637970259607564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 129757540286628) (lf 127555697705048) (lf 129757540286628) (lf 129757540286628)) (lf 3375485))) (node (node (node (lf 1204363) (lf 9329000500) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 8486457146985404858440) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 1044936278552674324) (lf 121510062301381) (lf 121510062301381)) (lf 958517)) (node (node (lf 112711552835717) (lf 954848888546983964) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 6124949611188743929864) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 882806692772347936) (lf 14698569875) (lf 14698569875)) (lf 3473693)) (node (node (lf 116558702747794) (lf 1035933474257109032) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691389105) (lf 8560081958509419560968) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 7453376409769309945894) (lf 15101321435) (lf 15101321435)) (lf 3375445)) (node (node (lf 4228128799) (lf 918839882200645684) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 7305676342096147333132) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 8191291226307494019142) (lf 131407143297191) (lf 131407143297191)) (lf 136348502523915))) (node (node (node (lf 9463472261) (lf 1116998269764829248) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 9150539935839179931724) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 8781370837496880168982) (lf 7449747535) (lf 7449747535)) (lf 2105565)) (node (node (lf 1433739) (lf 1035913683047710748) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 7674512142180183867400) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967005335) (lf 8781587015776552484896) (lf 14967005335) (lf 14967005335)) (lf 3309867)) (node (node (lf 5972860937) (lf 119853881704488) (lf 5972860937) (lf 5972860937)) (node (lf 4765294659) (lf 8781541966586139164680) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 8781695107665167712298) (lf 123710025212113) (lf 123710025212113)) (lf 3408225)) (node (node (lf 14966579351) (lf 1008918473160097844) (lf 14966579351) (lf 14966579351)) (node (lf 57730333810761) (lf 7453376395475658784780) (lf 57730333810761) (lf 57730333810761)) (lf 16712016103) (lf 1035913685531148316))) (node (node (node (lf 1237127) (lf 1008922873824018516) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 9150593983432754987092) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 8191246163922941165590) (lf 16040845519) (lf 16040845519)) (lf 141303889002688)) (node (node (lf 5435957257) (lf 954848890023739420) (lf 5435957257) (lf 5435957257)) (node (lf 16644571321) (lf 828750301493461000) (lf 16644571321) (lf 16644571321)) (node (lf 8120967257) (lf 8560054952304818077732) (lf 8120967257) (lf 8120967257)) (lf 3350935)) (node (node (lf 18143888236565) (lf 7822284272944942678060) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953868501719538221060) (lf 7010429357724455305228) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892579) (lf 104465953390654) (lf 1892579) (lf 1892579)) (lf 3408241)) (node (node (lf 1008894837821505680) (lf 1117019159478976564) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 936859236700815496) (lf 675621313871790100) (lf 936859236700815496) (lf 936859236700815496)) (lf 909415) (lf 116557561364520)))) (node (node (node (node (lf 286739) (lf 105557411659787) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 8486511185782886891584) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 747678907909849108) (lf 44535388872717) (lf 44535388872717)) (lf 958563)) (node (node (lf 1155085) (lf 1117015860944044043) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1071944680097038368) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 6493992592248802672672) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3260687)) (node (node (lf 14161240211) (lf 105557411659816) (lf 14161240211) (lf 14161240211)) (node (lf 12953575583) (lf 7674593206973476683784) (lf 12953575583) (lf 12953575583)) (node (lf 14832853149) (lf 792724799788285990) (lf 14832853149) (lf 14832853149)) (lf 3244363)) (node (node (lf 103914654638221) (lf 954857686116761644) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027628456416746422278) (lf 7453205258689818394636) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029942616103) (lf 936853182003937342) (lf 61029942616103) (lf 61029942616103)) (lf 3473789))) (node (node (node (lf 1597587) (lf 900825487919087680) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 8486484168583169130568) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 891794095985967124) (lf 121509793800333) (lf 121509793800333)) (lf 2039929)) (node (node (lf 7527046280383705464964) (lf 85769020833820) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703017) (lf 630578720528236552) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486623764) (lf 7305793446681575456800) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227941)) (node (node (lf 1237015) (lf 1008916274136809512) (lf 1237015) (lf 1237015)) (node (lf 106115557171377) (lf 936849886690279432) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321375) (lf 8781559997477323096102) (lf 15101321375) (lf 15101321375)) (lf 3490133)) (node (node (lf 6375596059) (lf 1035933474257109044) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 828759097855049740) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071984270166769830) (lf 936859779073704010) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 85770967089180))) (node (node (node (lf 10000375941) (lf 954873081225707592) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 9150566957436944203852) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 828753600967917590) (lf 6375989319) (lf 6375989319)) (lf 1810621)) (node (node (lf 1695879) (lf 8043645193033766928412) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703188) (lf 5903633718300100444168) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14899888278) (lf 8781695102167609573408) (lf 14899888278) (lf 14899888278)) (lf 3457325)) (node (node (lf 1261056276323008520) (lf 1117015860944044072) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 13624713411) (lf 8560226073697495678984) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 1071957878195994672) (lf 123709890896033) (lf 123709890896033)) (lf 3514795)) (node (node (lf 4362346525) (lf 1008922871206674484) (lf 4362346525) (lf 4362346525)) (node (lf 99135754527527676485861384) (lf 8781559983183671934988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136355080093896) (lf 94567060045864))) (node (node (node (lf 4899282953) (lf 1117009263874179083) (lf 4899282953) (lf 4899282953)) (node (lf 6936768500368374268044) (lf 8486511200076538052698) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448841) (lf 8191291199919214952470) (lf 5436448841) (lf 5436448841)) (lf 3318163)) (node (node (lf 9731940489) (lf 981870487788011548) (lf 9731940489) (lf 9731940489)) (node (lf 12752224410) (lf 720650713075810312) (lf 12752224410) (lf 12752224410)) (node (lf 1558297154224275530) (lf 7453277329477995986980) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473729)) (node (node (lf 10477894764999764770828) (lf 9150449846254446313516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 117111747289283) (lf 7674512144379207122956) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 936856486981271620) (lf 15504007331) (lf 15504007331)) (lf 3506545)) (node (node (lf 1008911880453062800) (lf 8043681241621995257920) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1044949476249731208) (lf 7674539170375017906196) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040902862) (lf 126450682626059)))) (node (node (node (node (lf 1106053) (lf 116557561364532) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 9150620994035402981440) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1495237412451287052) (lf 765693306419363860) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974899)) (node (node (lf 81000834017446539126980612) (lf 1117019159478976523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 130854232694894) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 828753601639006240) (lf 1745107) (lf 1745107)) (lf 3277079)) (node (node (lf 3557007381) (lf 123151745187880) (lf 3557007381) (lf 3557007381)) (node (lf 1581121) (lf 6494019600652427411464) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 891813892429758502) (lf 14832804045) (lf 14832804045)) (lf 3440973)) (node (node (lf 8117288054694580748428) (lf 981879283881033772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 8781370831999322030092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798886) (lf 8560181070686570725444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3383707))) (node (node (node (lf 872488965) (lf 981890277923356683) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1008916274808094792) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 8191291198819703324692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1693419988130267224)) (node (node (lf 647215) (lf 7822194192156302082076) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 6051198663690790535176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 7674737335355692335136) (lf 117112149942421) (lf 117112149942421)) (lf 3260711)) (node (node (lf 2214780949) (lf 1008918473160097832) (lf 2214780949) (lf 2214780949)) (node (lf 141300197695665) (lf 855758701897170952) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 828759099868315690) (lf 1843297) (lf 1843297)) (lf 3440987)) (node (node (lf 10805829787) (lf 954873077803057204) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 891813890684928012) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274569) (lf 1071971067906162768) (lf 7047274569) (lf 7047274569)) (lf 900805696709787676))) (node (node (node (lf 13221666949) (lf 109958276907019) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 9150621000632472748108) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 792716003695263766) (lf 14027448519) (lf 14027448519)) (lf 7449862207)) (node (node (lf 7600842271574581133446) (lf 8265042150715703230492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819308695) (lf 7305586267904576503816) (lf 12819308695) (lf 12819308695)) (node (lf 53332287332425) (lf 747687704002871332) (lf 53332287332425) (lf 53332287332425)) (lf 3375413)) (node (node (lf 10671595675) (lf 864785690750517292) (lf 10671595675) (lf 10671595675)) (node (lf 14161600707) (lf 5534689831825006821388) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564941984) (lf 8191246178216592326704) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359083)) (node (node (lf 6510092321) (lf 1008926169741606964) (lf 6510092321) (lf 6510092321)) (node (lf 128107132035271) (lf 8781695091172493295628) (lf 128107132035271) (lf 128107132035271)) (lf 1630363545428901930) (lf 9328558120))) (node (node (node (lf 900799099506311300) (lf 1035947767908483083) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 9150621008329054142554) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416017) (lf 6272613645666841002010) (lf 5436416017) (lf 5436416017)) (lf 3383707)) (node (node (lf 10805715081) (lf 9150593952646429409308) (lf 10805715081) (lf 10805715081)) (node (lf 1581245) (lf 6272631650169745866760) (lf 1581245) (lf 1581245)) (node (lf 12765570287405265141786) (lf 936849888569327652) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195205)) (node (node (lf 1279039888305586188) (lf 8486403088396713525292) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13758963909) (lf 8781316788803793485836) (lf 13758963909) (lf 13758963909)) (node (lf 15235326117) (lf 936857586492899398) (lf 15235326117) (lf 15235326117)) (lf 3408249)) (node (node (lf 11476967587) (lf 8043699256020504772672) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 7305631310497920057364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407076245678) (lf 136348770959400)))) (node (node (node (node (lf 1597573) (lf 126450682724363) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 8265060189303468556360) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323595) (lf 8781442893991406600212) (lf 130306155323595) (lf 130306155323595)) (lf 1859795)) (node (node (lf 112710479126669) (lf 136348770959466) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 5460866824533992112136) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 7674638256163890004000) (lf 1794259) (lf 1794259)) (lf 3244315)) (node (node (lf 46732801187861) (lf 900825483422728232) (lf 46732801187861) (lf 46732801187861)) (node (lf 1441187619047604256) (lf 828759097586614280) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338139) (lf 999900283486847014) (lf 6510338139) (lf 6510338139)) (lf 3178833)) (node (node (lf 8117414157133615890572) (lf 9150593961442522431532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503794375) (lf 8560027917512914272268) (lf 15503794375) (lf 15503794375)) (node (lf 131407277777063) (lf 999906875724726340) (lf 131407277777063) (lf 131407277777063)) (lf 3506559))) (node (node (node (lf 2483134469) (lf 1035933476472012864) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 1117002666804592712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 8781695095570539806740) (lf 1695823) (lf 1695823)) (lf 17181909176)) (node (node (lf 1302673) (lf 864776894657495068) (lf 1302673) (lf 1302673)) (node (lf 105564995961004) (lf 7010429355525432049672) (lf 105564995961004) (lf 105564995961004)) (node (lf 117112082825364) (lf 7674755349754201849888) (lf 117112082825364) (lf 117112082825364)) (lf 3424553)) (node (node (lf 5972959255) (lf 1035944469373550632) (lf 5972959255) (lf 5972959255)) (node (lf 9445602264933595545760) (lf 8560172030501967134728) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457315920) (lf 1071957877793341482) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277151)) (node (node (lf 10671579287) (lf 109958276907060) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 1044936278015803404) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 1071978764487606360) (lf 8121032777) (lf 8121032777)) (lf 954848892238331932))) (node (node (node (lf 188423) (lf 1035940071326973963) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 981901274113589332) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 7305793441184017317910) (lf 14966972619) (lf 14966972619)) (lf 210014103650366)) (node (node (lf 3288473613) (lf 9150503880653881835548) (lf 3288473613) (lf 3288473613)) (node (lf 12752191638) (lf 5903651732698609958920) (lf 12752191638) (lf 12752191638)) (node (lf 5973385289) (lf 828755800930730020) (lf 5973385289) (lf 5973385289)) (lf 3506485)) (node (node (lf 14698143899) (lf 1008900880973856812) (lf 14698143899) (lf 14698143899)) (node (lf 1613893) (lf 6124985642184786214924) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 999895880608448560) (lf 1859683) (lf 1859683)) (lf 3506539)) (node (node (lf 123705863938193) (lf 1035951066443415604) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912455598217) (lf 828744804740546580) (lf 114912455598217) (lf 114912455598217)) (lf 15906480301) (lf 109960223064104))) (node (node (node (lf 106507) (lf 1117012562409111563) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1117015860944126048) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 8191075029336124031002) (lf 123709085573321) (lf 123709085573321)) (lf 3326217)) (node (node (lf 14027071633) (lf 94561490010152) (lf 14027071633) (lf 14027071633)) (node (lf 12953559197) (lf 7674584199774221926408) (lf 12953559197) (lf 12953559197)) (node (lf 120410684874907) (lf 936838888352776228) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 121506840682651) (lf 8043699245025388494892) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295867589) (lf 7453178237092054122508) (lf 14295867589) (lf 14295867589)) (node (lf 15906414757) (lf 936859785516154954) (lf 15906414757) (lf 15906414757)) (lf 3506553)) (node (node (lf 15235113123) (lf 8265096213702441074752) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 6272631656766815633428) (lf 927853687049044106) (lf 927853687049044106)) (lf 7449747505) (lf 954857688331354156))))) (node (node (node (node (node (lf 155659) (lf 94565113888779) (lf 155659) (lf 155659)) (node (lf 10773096719422698307588) (lf 8486484164185122619456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921925) (lf 6494001592850987663380) (lf 44535388921925) (lf 44535388921925)) (lf 1657385142991847472)) (node (node (lf 1269899) (lf 123154362876000) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 936825696159399948) (lf 7449468971) (lf 7449468971)) (node (lf 8265082710607389065360) (lf 8781559990880253329434) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162383)) (node (node (lf 10403094675) (lf 1035922479140667432) (lf 10403094675) (lf 10403094675)) (node (lf 1432179870104141854) (lf 6494001586253917896712) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15101305051) (lf 8781415882289246978086) (lf 15101305051) (lf 15101305051)) (lf 3490121)) (node (node (lf 88521223348365) (lf 8043735273822407524396) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 828750301761896460) (lf 1630279) (lf 1630279)) (node (lf 129757942939812) (lf 130854232637528) (lf 129757942939812) (lf 129757942939812)) (lf 3391869))) (node (node (node (lf 1335435) (lf 136347495333899) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 954873079279550536) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 855765298966937620) (lf 130306155323589) (lf 130306155323589)) (lf 991351)) (node (node (lf 112711552966797) (lf 981870486713860124) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365801) (lf 6272523563778688778248) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 909828290536620064) (lf 1744981) (lf 1744981)) (lf 3490077)) (node (node (lf 116558232961156) (lf 1116998268757737512) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389089) (lf 8781442887394336833544) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195727) (lf 7674737338654227218470) (lf 123710025195727) (lf 123710025195727)) (lf 3391829)) (node (node (lf 6375612447) (lf 954868679756480564) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 7453250294686092181516) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071984270166999238) (lf 8560226107782356140102) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 85771235426332))) (node (node (node (lf 10000343173) (lf 1116998268757737483) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 8265123241897275113548) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 6493992586751244533782) (lf 5302214727) (lf 5302214727)) (lf 2105533)) (node (node (lf 1695883) (lf 85769020932124) (lf 1695883) (lf 1695883)) (node (lf 3557187619) (lf 666607517547266056) (lf 3557187619) (lf 3557187619)) (node (lf 14161600663) (lf 999887084515426336) (lf 14161600663) (lf 14161600663)) (lf 3375405)) (node (node (lf 5972959241) (lf 1117012562409111592) (lf 5972959241) (lf 5972959241)) (node (lf 5033730115) (lf 909801897425715208) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 936849889374634032) (lf 141302345490641) (lf 141302345490641)) (lf 3440993)) (node (node (lf 14966841503) (lf 112157300195380) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 7674737324360576057356) (lf 48933703852041) (lf 48933703852041)) (lf 15638257865) (lf 85770967531548))) (node (node (node (lf 1368199) (lf 1008922874092453972) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 1035944469642133588) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 8560181045397803286550) (lf 1712209) (lf 1712209)) (lf 3187075)) (node (node (lf 3288604689) (lf 9150539909450900865052) (lf 3288604689) (lf 3288604689)) (node (lf 12684976283) (lf 7231844327605877866504) (lf 12684976283) (lf 12684976283)) (node (lf 8120901705) (lf 828759099465662500) (lf 8120901705) (lf 8120901705)) (lf 3375425)) (node (node (lf 18143888236557) (lf 8043645201829859950636) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953868503918561476612) (lf 7231790286609372577804) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859779) (lf 1044939579503476798) (lf 1859779) (lf 1859779)) (lf 3441009)) (node (node (lf 1008911880453079196) (lf 136347495776308) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8560226109437932765320) (lf 8781325800401094754324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 909391) (lf 119856096297000)))) (node (node (node (node (lf 548883) (lf 109960223064116) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1008911876761583680) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 8560036929110215540756) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 958547)) (node (node (lf 42334217805837) (lf 1117015862219309152) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 936845487368699952) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229187940496) (lf 828752502127362080) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293455)) (node (node (lf 945840594210685075) (lf 109955995041832) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953575599) (lf 747672310840082440) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 8560081975002093977638) (lf 15101305045) (lf 15101305045)) (lf 3293515)) (node (node (lf 121506840682637) (lf 9150539918246993887276) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 7674566187574735667212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 7674737355146901635140) (lf 57731273252903) (lf 57731273252903)) (lf 3506557))) (node (node (node (lf 1597603) (lf 918839882200645643) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 981894677043822664) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 7674755343157132083220) (lf 130305886822541) (lf 130305886822541)) (lf 13872496543863466164312)) (node (node (lf 7527046286980976582794) (lf 1116978477548240924) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477613) (lf 5534689829625983565832) (lf 4362477613) (lf 4362477613)) (node (lf 102762974708232082422267924) (lf 7674728328156437577760) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3162407)) (node (node (lf 1252017190627065862) (lf 1035937872303685672) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115557171361) (lf 101164197281800) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070927) (lf 936839987864404006) (lf 14967070927) (lf 14967070927)) (lf 3539285)) (node (node (lf 4228112407) (lf 105560230330420) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874311) (lf 7305703363693911605260) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071983720075411622) (lf 8781587038866296668234) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85765396856843))) (node (node (node (lf 11074117765) (lf 1008916277022687304) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 8486511192379956658252) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 747680007421476886) (lf 7449731143) (lf 7449731143)) (lf 140753327849660)) (node (node (lf 1433759) (lf 8486367050803601473564) (lf 1433759) (lf 1433759)) (node (lf 11363716796102272647188) (lf 6493929528659879837704) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14094483606) (lf 6494001601647080685604) (lf 14094483606) (lf 14094483606)) (lf 3506477)) (node (node (lf 1269787) (lf 126450951569448) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1044909887320686600) (lf 14161584323) (lf 14161584323)) (node (lf 141302345375905) (lf 882802289893998640) (lf 141302345375905) (lf 141302345375905)) (lf 3539297)) (node (node (lf 6509830173) (lf 1035944469373550644) (lf 6509830173) (lf 6509830173)) (node (lf 114912455614661) (lf 936825694213242892) (lf 114912455614661) (lf 114912455614661)) (lf 61030076604459) (lf 94560953106443))) (node (node (node (lf 79791760605864921497911300) (lf 1117009265149542484) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 1008926170412744794) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223437) (lf 999881586957287446) (lf 6510223437) (lf 6510223437)) (lf 3350935)) (node (node (lf 10805715085) (lf 9150566931048665137180) (lf 10805715085) (lf 10805715085)) (node (lf 104466222497946) (lf 8560009900915381501960) (lf 104466222497946) (lf 104466222497946)) (node (lf 1558297154224275482) (lf 792723700276658212) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506497)) (node (node (lf 1279039888305635348) (lf 7527172396562072010796) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13758931139) (lf 666609716570521612) (lf 13758931139) (lf 13758931139)) (node (lf 15638225093) (lf 107764488273988) (lf 15638225093) (lf 15638225093)) (lf 3539313)) (node (node (lf 2617548835) (lf 8486403099391829803072) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 693635712381304852) (lf 1663051) (lf 1663051)) (lf 16040902830) (lf 126453166161960)))) (node (node (node (node (lf 1138821) (lf 119852807651339) (lf 1138821) (lf 1138821)) (node (lf 10847144907794660253702) (lf 1116998268758081600) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1495239061920055308) (lf 828759098391920660) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 811091)) (node (node (lf 81000834017453136398098442) (lf 1117019160754192486) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 114357061746768) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 747685504979615776) (lf 14698586323) (lf 14698586323)) (lf 3408153)) (node (node (lf 5704491029) (lf 126450682724392) (lf 5704491029) (lf 5704491029)) (node (lf 35738356162593) (lf 828755799051681800) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 909828290939273254) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 8117414157133615939732) (lf 9150566939844758159404) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490512067) (lf 6493992581253686394892) (lf 13490512067) (lf 13490512067)) (node (lf 128108608643271) (lf 909834882774548548) (lf 128108608643271) (lf 128108608643271)) (lf 3408255))) (node (node (node (lf 2483101701) (lf 981890281211904064) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331929608) (lf 9150593976835685220424) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8707854109071898132620) (lf 999880487445659668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141303956185273)) (node (node (lf 81605370723245044590002182) (lf 8264916049926136627228) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 6124985639985762959368) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330671253) (lf 891800693055733792) (lf 121510330671253) (lf 121510330671253)) (lf 3309863)) (node (node (lf 1543675913) (lf 1117004865827602472) (lf 1543675913) (lf 1543675913)) (node (lf 141300197695649) (lf 7305793433487435923464) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690018385) (lf 7305703380186586021930) (lf 53332690018385) (lf 53332690018385)) (lf 3473755)) (node (node (lf 10805829783) (lf 981894675969933364) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 909828289194442764) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274537) (lf 8781650092559614853200) (lf 7047274537) (lf 7047274537)) (lf 918820090991050763))) (node (node (node (lf 13221798021) (lf 1117002668079775816) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 1117004865827848268) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966989007) (lf 936849887629803542) (lf 14966989007) (lf 14966989007)) (lf 210014640652382)) (node (node (lf 1187857) (lf 8486403079600620503068) (lf 1187857) (lf 1187857)) (node (lf 12416508055) (lf 7674521149379438624776) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769429) (lf 8560036937906308562980) (lf 66526963769429) (lf 66526963769429)) (lf 3391797)) (node (node (lf 10537361555) (lf 900814488306352172) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 5682263784414951669772) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005126304) (lf 909823887658270768) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391851)) (node (node (lf 106113677910173) (lf 1035947767908483124) (lf 106113677910173) (lf 106113677910173)) (node (lf 114912455614601) (lf 5903633724897170210836) (lf 114912455614601) (lf 114912455614601)) (lf 1630361895557480490) (lf 105562176487464))) (node (node (node (lf 109960357789828) (lf 1035947770391609434) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 1117012562409242714) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 7305631313796454940698) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178761)) (node (node (lf 11879456905) (lf 1035913683316555804) (lf 11879456905) (lf 11879456905)) (node (lf 1548461) (lf 6493992579054663139336) (lf 1548461) (lf 1548461)) (node (lf 122610245066955) (lf 101166076330020) (lf 122610245066955) (lf 122610245066955)) (lf 3227973)) (node (node (lf 88521223397525) (lf 900814490588217388) (lf 88521223397525) (lf 88521223397525)) (node (lf 112713432342661) (lf 675616915825278988) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709701) (lf 108863999901766) (lf 15906709701) (lf 15906709701)) (lf 3424633)) (node (node (lf 15235063971) (lf 8265060184905422045248) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 7674566191972782178324) (lf 120410416455883) (lf 120410416455883)) (lf 131407076245678) (lf 94561490010123)))) (node (node (node (node (lf 1204359) (lf 7113965575) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 9150503904843137646664) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082829) (lf 891813891221798932) (lf 114912724082829) (lf 114912724082829)) (lf 1851602)) (node (node (lf 112711552868493) (lf 85765396955164) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 5682227753418909384712) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 792721501253402656) (lf 1728707) (lf 1728707)) (lf 3375389)) (node (node (lf 117108525670547) (lf 954868679756480552) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047604256) (lf 7305703361494888349704) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338127) (lf 1044936279760633894) (lf 6510338127) (lf 6510338127)) (lf 3211601)) (node (node (lf 1302559) (lf 9150620983040286703660) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 828753600296828940) (lf 15503843527) (lf 15503843527)) (node (lf 128108608413863) (lf 1044942872669519940) (lf 128108608413863) (lf 128108608413863)) (lf 3539327))) (node (node (node (lf 4630618117) (lf 1035933474257109003) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 8043735291414593568844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 6493974572352735019030) (lf 5436465227) (lf 5436465227)) (lf 16712007864)) (node (node (lf 1433745) (lf 954848888547082268) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 7231790284410349322248) (lf 97318457409680) (lf 97318457409680)) (node (lf 990909030104334484) (lf 936836689329520672) (lf 990909030104334484) (lf 990909030104334484)) (lf 3457321)) (node (node (lf 5972877321) (lf 1117009263874179112) (lf 5972877321) (lf 5972877321)) (node (lf 9445602264933595480224) (lf 7674737322161552801800) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401457315872) (lf 882798991359115306) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163)) (node (node (lf 12819095707) (lf 1117002666804314164) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745221) (lf 1071957875780075532) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032745) (lf 1071984262045827160) (lf 8121032745) (lf 8121032745)) (lf 981870486713761803))) (node (node (node (lf 319495) (lf 1035940073810214988) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 9150566961834990714964) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 882787996242837526) (lf 16040714443) (lf 16040714443)) (lf 17249018081)) (node (node (lf 5435957261) (lf 8043735265026314502172) (lf 5435957261) (lf 5435957261)) (node (lf 12349390998) (lf 6051252706886319079432) (lf 12349390998) (lf 12349390998)) (node (lf 8120901717) (lf 7231889378995314442276) (lf 8120901717) (lf 8120901717)) (lf 3522869)) (node (node (lf 14698111123) (lf 94565113954348) (lf 14698111123) (lf 14698111123)) (node (lf 46734412161093) (lf 6272559594774731063308) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 1044931877553242160) (lf 7181492323) (lf 7181492323)) (lf 3539307)) (node (node (lf 123708011454621) (lf 123152416636980) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595131529) (lf 7305586274501646270484) (lf 128106595131529) (lf 128106595131529)) (lf 1957999) (lf 109955994943499))) (node (node (node (lf 221195) (lf 1117012563684425818) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 1117019159479009382) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 6493992588950267789338) (lf 123709085556937) (lf 123709085556937)) (lf 3178765)) (node (node (lf 14027202705) (lf 900814488306286632) (lf 14027202705) (lf 14027202705)) (node (lf 12684992669) (lf 738665111585325064) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867210) (lf 999889283538681892) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260743)) (node (node (lf 86322065875085) (lf 8265060173910305767468) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 7674539165976971395084) (lf 117111747289221) (lf 117111747289221)) (node (lf 129757943185604) (lf 1044946176573243466) (lf 129757943185604) (lf 129757943185604)) (lf 3539321)) (node (node (lf 1017906985415508131) (lf 8486457142587358347328) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 981897982156300426) (lf 6493992585651732906004) (lf 981897982156300426) (lf 981897982156300426)) (lf 7047094321) (lf 981879286095626284))))))
set_option maxRecDepth 524288 in
private def p28096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e2055c085015502a604280a8815f0214057407580c601d26e3c0871b8d058604381609bf701246fd4e0181f23802366c76b0d9906562ec864e832706543268192856b09fc07383170569375633182fb1ba93c5605f85f49e2717742184c69828a31a2788c5331e1f1274282473f81fa1222371c73f0dc51c463728710812301f406e8255007a0242356c7710d5a081a786c27501e20b0a346c1b701a902de05b868d0ec21cf42914e238092388a785c29b0bed3c26031804900e93c1e34680b69ce301140318e709e0b01247024f0387b201d2780c0ff08aa035277fc0ff1dfb115c06a466f8cde0252771c29505851bf622f8ee28d1702dc34587710dfa3b5a77dc6f90ced3be602d80830cda3b623b7c76f0de61bc41904ef7880a122273cce79016d39961418e649deb03fc779470b8f061c2a779c089051e03521ffc08b07fd1a1e02d80b70d0e1e0433b806f00063b1a778c33303c5100e04584029ddf019c14880d49ddb19e43c186f506c53bae1de84769dc306ac03f8ee09dd30304773c0d3057d3b962328ee28eaf1d5c3c487970cad3b8e14f85f29dc3040c73d4e81816e1a2c3b886fd1d013b5676a84029dbf00d404a4edd81820b0a766c0e3088e3b3276cc43f00b60d2476c4edb80b63b661d8838e9da33b4405b4ed780b60ec41c94ed580460352769c29b0be53b46345867b00dd1a4634880b69d9f02f406782be9d9b08d41db866b80b619aa765c36f0b093b2634380b69d8f399c1094ec580a6048a761c59d0bed39e673c82168dc31d843704ec1817a033c1614ebf849a0aea344c013016e1a2433446c58e7e1b1237bc7710ded1c0e37287029d7b0c941614ebb830e387a337c66f016d3ae602782651d6f07d41064e9180a63a4275ac67b0d0508f6040823c9d4318847504eb3852609ba758c2ab0641396e03180471cb53a6e0318e9a9d5f03ec16146858e461b943424ead85220b0a755c6270a3a123a754cea713a2045c4634ea7822a04644724ea58c821dd43c487868d7f1b6c3b586be8ce719cc3964ea38b6208042c04ea18c4e18c2399c7890e653a7e2e285809d3b0ac418c47778ef21dda347c68f016d1c9e3c487269d3703dc0384e9988b217ca74bc4650be53a5622c80d49d270a842f94e9183e60832361c23f016e1a2436146c18f021b02747c5e3129d3a360f8859104311ace3b886b28cf71dc433d4e7b80ba39ea340c7830d013a0e33a865a9cfb1e0c3614e799cfa1aca35bc05f1d051abe0d08167016e024c337c6870f0219fa336c703016e19bc34846678d5e1adc333866d0cee1c0473c4e8b8d1602da335c0b70d0e1a2c333866b0cee1bf473cce7900dd3a261a280b7071e1a2c743c7710df93a1635b873f0e013a0e0f882129d0316441a483949c0301247004071808e01c273fc08b08a60352349c7710d2539f63b8868a9cf702dc345866b0d2604ba73cc005071d39be73786ae9cef0a7416f4e758f021aba37cc7810df139ce05b868b0cd61bf41c646898f061a22738c0ed00e139be3c086769cdb19b435b4e6b8f2e39a63c487569ccf1adc05b866d0d1d39960f8821080ef018c03b4e6380ce0a740f982208ed3180c338c6710ed1398631386590ee71dcc3174e5f803a00bc1064073809601ca72ec62b0f27196433ac7930cea1e163c286409cb703d40384e5986f212e26e6c6271b99123e27084730b7a123a1b9c3731caf145425c4e5583f6187a71bc2fd0a3238da339c6730ef9394e04e843a8b7318a42dc862e9ca311cc29e46d78f121b5a720c6410a8239043c34e4f8cc20b8c31e4e4d8e9619cc725c6ef063539260fb80309c8f075418d4e458a7a390e3938e418f121d12707c2cd0db3190470786d88c67188431947298ef21ca234dc6730d351cc63ca87309c7f077c2ad4e3d8ef21b6271dc519013a07740cc4e3983fa0a6c1254e3783b602740cc4e3585fa193a0e9c2b303a60c82719c297049538c628a85d906fa10c2717c6570c021e4c3ca8762891f18bc29e87770ef21d1a242c4850182123a716c649097138ae00c802d070938a60fa82f09c4f0bb41788e25811207d414c824a9c47018c07b80709be70d4c6f94e218116116c1a984029c3f04140914e179c2e2d241d78b409c2f385c5a683b3167d387617b82f09c3702f406085329c330bec3274e17878a0eb45a146958ec21a5270ac3a11c27165c30f4e11818e03340184e0f8ef21e2a0fbc1f70c3d383623280d49c17144421b4e098c3a1332703c51d0a81381607a8e0380c601c20f6c5110875079e0f680bd03cd380603183e100e937fe2ee864e9bfb115c2464dfb80c603dc03a4df980c60f7c03a4df781f60ccc1614df5852a17d26f9c08b08b60fea6f8c54f0a9a193a6f7c5470a8a193a6f6c457091a02f42994de581160d346f24deb88aa01a41e7834b074137a60dd854908ae14ca6f3c06308aa0f5c1d0407380c603e41ee80729bcb106422983fa9bc7190418c87870f121ba26f0c51905fe193a6efc5190c9d377632087310f2a1e126edc3f10ba9376612b8dd78c821b343b5878c9bab17746e9c5110c9d13d629084f50896195a6e8c3f109e5373e31086270b5616bc2d885df1b9b18c46e5c6590ee71dcc6e4c7950f25371e08681608937126424d80309b8b0abc3044dc3855e095a317c6210c5d3706236847314a5) (q (ReplayFast.packedGroup 6 0x365c5e184731b32107c2424ffb8f1619c43044ff990a23fdc434871b10052f26041807d179210a42398dac9f3f03cc056473f80a2108c1a683848e37188c03e80811f3e1e2a38acfcf112a197c4288ff710d21044041807f0e2a3e3c43a873f0c9e1c6c728885c9f471cb43c64e51893a14947b684cb07f20fdc1d0471b88223f3c44a865f00fe020c03e835f082a1c6c35482f90f8614940b881c90aa91cfe4288ff710d21044041807f0e2a3e3c43a8fcf112a197c2ec85251eda15442aa84530e7d1c5639b87551fd5104620888831f42144428385130e6a217443a87c30e520d7c2498f930961104603f808300fa13547288f8f1f4621d43e1850b10ba11ac1af84110e2a1ca47c984b29ca3020c03e87370e2e394443a850b10ba11ac1af84109ca31ccc3a284d50a3a39427fbc07f010601f47f988751fa61454287885d110611ac27887370e2e104a7fac51d0a7d3fce284849709753fc67348fc89fdf125c25f4fed80fa02047d44feb810602047e44fe980fe01f47c981729fcf056c0cd4fe586fa12fa7f1c0830102176442e88911f363f8638985d49fbf0de47eec49509793f6e1bc84c09fb3198c2a84fd78f161d542eb4fd58c3a16042bf8057069e0e127e9c49509753f461be85849f9f18847e6c08301021e147e5c7411f9322442eac5e30ba90cf60ef833c9f8314347e04fc78d4e1e32389c7410e253f167de849d10e93f0e3a2853c9f83056c2804fbf8ad200c2278c51d09e13ef603f80831f1e124c39a8fbb8e5212b27dcc1d50a853dbe2b48f6e9f6f119c29e4fb589ae12b4255811106ba067421d81c908ce150a7d9c15b1f6312742804faf84b20ab43f64fad85ee193a7d5c2f7100507660ee81d901a93ea615782589f4f04740b94fa58eaa1e2a7d0c07f0106141c2878fa09f4701fc04185170a1a3e8643a8f8f10d13e7e40e86cd04b6080c3f64f9d83ea092a7cdc08300fa3e5a7cccea50c653e5e23784129f2b01fc03e81d102e13e467c887349f27047440e4f918eee18ca7c7c49309e53e3638b86a49f17017c3808e871cda3a2c00482129f13021407780d49f0f00641064f858a3238dc17e80d5010a06627c1c3ff08060d340f64f818d021bea77dc38f1df601ba77ec1bb01fa3bf27bfc27f062e0c1a7bec03901c608d41e1806e9ef7144c0ce4d4f87560ed46a74bc5979a16445e24f798a5e127427f4f778bba10e227cc4f91b8d3dd60608559817e17ca2a9c5590c8a154a7b9c0f71bf3012c6fc4f718c3e07dc7b7c56700613db624e85070a4a13fa7b5c1b903d53da632a86049ecf03fc15f4f658a2e193a7b1ce7103250d561ab83550c3d3d86381838c9cdf39bc1094f5f85260c947ab433986a20e12198c3390662193a7aec45507413d6e093851703313d6624a84b89de303ec7784f5781fe0b0a7aac3d107413d4e22187089ea301940e180d49e9f15240f54f4d8056048a7a5c32d0c9d3bc60db8ef09e930be4178468d80ca1a327a3c0cf03c53d161948f4385263aba103c6ab040d3d06192829305853cfe18680d49c1b071c7064373892a0dca79ec53b08ed3cee1a2838c9e7311947914e0d8542383279bc40d01253cd60a18bc89e670f7c03b4f3181de078a797c59b0be93cb638486910cee1c0c0378f2b800a0e32794c2131e4f1ae438183909e4b38a41064f23854217d2790c1a902063b1a78fc021041931a67378e6497c32f8409b8c68986319ec0374be197c204fc6184f1d86960e8278dcdf103d53c66378864084e3118c06a426d84e2192c1364f1781e610a40564f038c820c6e378831a86a30d441a7861e9e0306b43844ef98cea195a775c0471c053b863c68edf8e9614f276dc7190f193b3635a8695025d3b260828ec49d8f1a4c0974e859d0a0e3a746c103025d19be03e866e9cf3017c7634e1780be39e2357c0db0d5d38560348e148f2b020c7664791888e3be2333c0610ccd1e3e0728eea8f130a24770478780c23a323c1c5b11c2d1e060348f028ef301a4780477188823b6a3b5c07d1dbd1d86029820c80df016c037421180be084204ac07d012908fe040823e82a301fc0a8415380fe054a1c8c06107210e3e030838e87eb020c1fa438d80c20e321cac06107290e4e0308392842b017c10a421980be0862109c05f0425085e02f8216825f017409743f381060fca049c07d0125025e03e80968eb711bc20742cf8c4a0b3a166c62505990b4631282d0895f188c25744b38c4612ca258c623096112b631184ac8597189416542438102090a318c6210c6118d631086348957188c255424181020902038c06500e11d463bc87508e0b1de438246bd8ef21af234cc7790d311d4e3c487868d931e2436446a18f121a823a6c7710ea51c263c08ec88de71e0438446f18de61bc236fc6f30dbd1b4637986d08d531bcc354474b8e9a1d2a39cc74d0e711cb63a6872c8e331d3438c47078e9a1c1a353c74d0d4d1d563b5875a8e2f1dac38b47418f2a1d52372c6e50e811c8e37287228e7b1d8439e40138f06004a37ac7830de91aae3c186aa8c831e44320478d8f1e19023c3c7870c811e2e3c686408cd31e2c32040138cd2004a732c05f1cc938e60448e389c67022471943fb81160fea058c085016102b604280ac87fb022c1fe440181161002110c0670441092e044824a874301a41d0407980c6) (ReplayFast.packedGroup 6 0x3b7e76f879ca1270c64378879ea123088c5924a8585fe2a12847c50d02b6065a5f1c13b02822f8a846c51903c9422e570822b15c5422606580bb0585421e11682351925421617a833ea10714343274c1b98362ae41168c06a10308a41128ce6a0ff176c2c3507d80d2019c83dc5650b5541e606680bb09193dfe0d28f7e8ccf199c109507785ee0bb283ac345074e0e32839c1ef20e30a2c109506f824e048c28b84b8986311dc6188720a0b7011482d44bd803a008c014802f093612f2836c6f70e1941ae70883a0a0d3118c1d050678b3e3ff264ccca104523262832c0d1018207aa78ac0c11e29377e17c8dde9d1b06a4746506380ba06c4347417981de05e40545061893e0d6c30f505f8506086282ec1af025d3de628583f71ef1416e0768074a0b30e0c029858483c3078424185569513117c1ad83fc90271d5439b47b985ea2a223d6c8130f5a04643dc4813822e0454409505780ce088401380d4a0ab0bd4327462f8c5218ba829c4950c3d38663318e18a0a3011c03b50278c261854813504f83723e4a162c51d058a185c30987570ba10b1628e82c5209540ee2b2903aa09b023c3c58717082d412e28e84ec9db73b6c3ad50498bc2157c2e8504785fe17740538272a08b0dac1bd8030a087225c2db87f4a083198431c503f8aca0e742d5503d8bb609d2737ce6f00dd40ee2e3857ea07311b430050378116021c2868502a06b11cc63a50339f4214fa818c111096140be093819aa05b146421b502b810a02242ed8272a0530bf4042808720512fc62878fd2903b20743204be98c4240aa318c7770c612e160448be9170a059c0b48bf0970b2fa4042808916be05945c2502b9d4a18c62df8630a053144c0ef8198a04b136440ac49309591ef604580870a1240923d8c7b1022e045440a47b18f6204643de5027895a0b3436f872e9eb702140128017010e3d6c0c95025892e1412811c017004e083263ac78b0ce218023b4c7690f152fa60428089010e2de463a816b17d1408613980c501720b0a80fc5650c3d40767d285d2a0371e2c3388604a033123421b50178a3a13ba80ac08b010e3c3a5bfc16b02ca2dfa809c2a50c09404606280b9057d403e338878a9f773eec334500d9f4612aa805c1691721402614b81f90441401e1488ffca00b01440564e5d8bd63972801c1fd0c3d400639987450a7d3ffe040827b0d1d3ff60f982209eab0d2c7aa4ff98b220e4a7fbc3fd0806142c7d84ff3851206cc7454ff18c5619627f5c0fb037203527f4c0fb1fc706ec06a4fcf851e0afa7e6c45509113f2e24984ee9f8b01947e24c518812101c5b34c15855e378a5f3c60317c319c43bd4bd997c22f6409b814518e6173c6284bd9982a04fc5ec85cf17cd305660a85cf18753f265b7813f16a93f1603484d09f7b03f40778b6c9f5f13ac1f94fab80a6049a7d0c74b0f193e4e044829901a910be028842f0bb602b2728c0570061355e227858b071d350e06980c10442006c03a471b88b61c6a643c5d319070c045e4c23b05d50b1639c879d0e6e1d542f185d10c22195a15ec2c5017e0af2544c30905d52a1628c80a7033922562328df4910717942db860290eb372432b48698a7e20fe3a5879c9007050459a47c38cc2193a095c50f097104960958019024910462f1865884b73fac3ae875f0d5201fc03e825b0f8605cc08887390eaa10444418fa1100620fa208c6a700fe01f412d87c302e6044439c8083082213c44348ff310e9104612d8fe90f85096e20888831f9e225432f825a8823104443a807f010602042788d430e6d096e12d88918b9618e2428c4b90c3a15fa401cfdb04b510467e788950a1a0be4401864f0cbe220c428841100fe01f40ad8a851f99200e03e80810bb63fac401875f0da23eba42ec497097121460418081112217543aa8ff3107f21a420fc6230f15104603f8083010205fc44885d50bc61d743aa87191f36217420883f70bda2a243c544119906321c14d85ee84b7020c040825b1fe21d1212dcfcf112a096c32f8883082221a420f811110a213547de887508e63f14330883f0c8a01f42a1853d03a2146c3e1850109fe05fc5e784cb08a61c6e1a983a08823096c3228bc91eb1096e20f811110a201fc041807d04b6220c38d841110d2145c28487c310ea13c439d881d8d5205ca38dc71b10061fb617b8dac8e372f2438d8d5684b7096c3f6880284b7214440e825b1b5b176c32747ed810601f404087ed055a09647e586c6903b143c208886884b7107c088807d01021fb440e8dad0db61b3417b88030406096a6d6c2d104063eaa6abcf5910d1350e3aa8fc89793214420f811106ba2f241be88691a86220c3118fa30962124c72888749a87188c26a8fa309652f261ae807d0106217420a8717103a1c56312878a8e271c4c20a441f883e21447fb88690e2a220c26a807d17921cfc2398bcf083212125e4c41f10a23fdc4348715110613540418bc910ba11ac2428dac883f21447fb88690e2a220c7fc82f709aa10447e78895010602047fe835f10ba3f8c20f8d431eee193c13086611aae20fc15887ec883f21447fb886908221c5444184d51ff20bdc7fe8fe308e60d7c42e8fcf112a01f420f843b0c9e114c330883f091a03f40ce8b9103a21f0a20fc0a7083e1f0c7c98c329ffb21447fb88690e2a220c26a808300fa))) (q (q (ReplayFast.packedGroup 6 0x3d5c5568488832312dc6ce85451b3101663c185470d5e42741c5805903222d1c2ad41918d5e42743c1854700b20ed41d58065168e0644658813b18bd10ae0f88e7883231abc84e87830a8e0ed402c8b47076e01940c88cc9027631c20c8c6af213a1e0c2a383b500b2019c032842b18aa313c2bd822918921e8c0c88b7704aa1f323d1c01f002a369a215c6af0f06151c1da8b47085604ec64f442b8d5e1e0c2a383b5168e325c3c185470f4a1e8c214824d08551e8e3c182290d5e1e8c69487d68f4b0e8c56247a384521f32215c3b5080a10ac09d8b90885709f411480e3076a00d404a86830d6604ec2bd8c9103de084202cc38b0f460ed41d583a3019a032c05d806700ca0164010864f1506367462f8d231a9e152455f80e304fa32c42448d97034610142ee842b088e092c5e187a51a7d1e8e1da83b707560ec46d990bd1b31151e357909d0f060e2c03480650a8e1e8c1e3813f18c11e8e03487e90746368c1de8c0b1b21151e357909d0f06151c03480650a921e8c631813b196d1ade14186b6958b033405d84888f471e0c1e5909d0d5e151c2a4806900ca1e8c6334a83819a02ec56447a38f060f0484e86af0a8e152403487a3150632b2556c32d1bfe0afa541c06900ca04ec62e47a5806a2b123d1c0bb07460334244909d0d5e1e0c2a38545071615ec213864f0f4634a43d28a8305fe1f343ebc2af0fad2a0e357801f002a048a3d2c2a5045242a23d1c64f003e0054863806900ca422409f8c528a8f0e2c1d180cd017601a46d483c1078e364c6d28bdf0aaa2d1c56e438b819601a4331838b0f461e942a38f571aa91e9603490891aa20f1c6a947a38cc6032c1d883b50f46151c8448d588f4735746d8438b8746033405d806700ca016407187a307620eac1db83b50f4a08a45418d9d1b6231bc6dd857b0a9e122467f8cc7080a10a401b81a307162f42541c0650a96151c65f888b827631aa3d2cd310a8e34ba3d1c7a500d204fc09d87a28f4b01a40328c6318ca0f1c2a38c608f4736a42a58cb68f07427435783a300d201940318fc5155a1e0c3d28b4111162cfc56a8b4307722cdc2bd8afb03de302c331865f0a9642245748b1f01d2088c54184690f452a0e031806921122c7c54187f30bfa37323d2c06900c61e0c7e283a3185a2d245a783a508822cec25b857b15fe300c0338063161e07bc0328ad900b2198c32f854b21122bb459181a301d209f411187a304221acc74587a50bfa39823d1c27d0346016418b82110f46399a616c06900c61e0c7e283a300ca0eb41d38ad7169a2ce4605854b027a2baa605c4b71807156c85e8b47803e00540c48122896f008c00a84b715cf14441c24aada13a3f142a4909b0746033405d8aad09112b4e5a183a716792ab684e86af1f8a302c556438b84fa07bc12a838a832302ec00a8190871719bc04a838b0d061acc1094aad987210142a485470a8a0e8c06580bb00d20194031805900422b4c5a08ad915da2bfc59d81a300862b9c3278abf0bba10ac5a382bf04962ab42238b23185a036c601866e95cf018c57f8067161e032c00f801515ce2c8c1118d290fae0abc3e68da785fe048a694c01f002a431a569c54900d201940318ad315aa04f45744ae7865a3d5a569c06500c60e9c569813d15cd30e600f8015004217643b08def05fe04a461bc495025530b6033806304fa09ec5824c0b8d5e109c84e8fc5003e00546f782f906fa04a2601c25104aa2bd25efc023002a109425b838495bb193c564c42709112b16128866e9587056c1764abf819a02ec20e8488956b008c00a85d907092ac628a8f58911701a40338d29214e349a3f4c7e9078e0f246d547e99b460f2c6d346af8d5e018c0348ac100ca2f7c09f8c2c8d5f1abc1db83b518721abc86483a3111641e41d583b118561fa42bd8c028fd3019c60582250fd1222e35783b5076230dc61980650a922f9409d8bf88d5f018c55d8ac91116427432f8ac70c720eb41d38ebd158a1abc55f488b80c62b248648063157643341d683b3074e2b145658abf1d7a1abc273888a8d5f018c1d18059004600542928bf12196151c6f2857b0aee0e145598ac3156a10142148add0106111c54e86af156143360318ac69d7b018c0338ab7019602ec144827d157a3af455c50cb8a922b1c1d68ac4a19314d484e50c785fa048a862c7470d320532861c5650b011abe01e86aea12318742674b11a1222c42860c5cd0aca161285fc4fb0a6531de36b82d097170eac6b64191832202a25bdcb7b18ee05a45c54b7b82d605945bd50bd8aee193a7f2c4950a2a3f9285dc6270cad42e62ee80a7087542de336839487e70d241f94add8192007c6ef8160953f2a7c550816915b92a7e0b58165153d42d68598b2a9df700440018efa98cf319c09d8cb8a11f0be484750b387620ef46b450b18cee1be41c64f819f02024a857c119096542b636b86e921570ac419050a980d2019c0318b0b19a7334c1178d0aa14f01a40338063075a0f1c58550a5856220aa851c223044a2c8a850cacf02722ae264bc06700ca018c5878c4f0276325a84fc06900ca12542674d5d9eae357284ecfc5019a032403480650a661274267509ba13601940318b2f027a2b4284dc06315c93b367668218a1332b5c09a8ac4a12f007c00a812690eb21d43a14edf9dbe196a84ac5e50cad) (ReplayFast.packedGroup 6 0x17ac4ee51138c4a1d4c3ba8ea10b620f8a664c2f91991151e2a38640a2230bd43e1510f85ea0c24176510d811e1e3438c8414a217013c055510983a23c0a880d101059d432681390c8a20f08042c35105854a09ca881c11d0db31e3436c82cd0e5a440630d84b0a1ff1aa46f7814f1f6143f6252815f0a013e663128f98a1f70d4c22d83fc8f3f0f8c02583ea86370c6c3cf50f982c20bc287bc31305d543d617581bf02c143ce1ac810d1c22100a878c5150832114c25c8499092e100a877c453091943b62018453087520ae02c882a90a7016442950eba182161a874c7ad0641439e016801d024d439626b86348c63175449d86310eb1438e50189fb21be0b144fe50e188e6170430044818902035286cc02321b1437e32f864ea1bb127c01850db9f1e04440a7819aa1b303342014fb58926146480587350e661ca43a28fb499a7334c306860f0bae204c2794cd38f0a3f5c3988cd2a1af37747c741fd83fa07d42c05079939641e44e84f918c4e135c7c8900aa1ab16cc8438fa19f421e62869c4d709b628d2868c5b30c5d433e30e84caa19b0dd481d50cb837a042c0b050c98c661dd46e6c6d70e4e3732863c61b095942fe07e848ca17b046425650b9a13629da854c5c518c11e8e2e287a2a14f3e8c258509b9bba402a84ac14f060241da843c62b212941e616289cc9427179450950718bca299a82fce3d05a136de28e84731b6d402e249904a9ff300c478cc4a10c3d134e250813109a50c7678c831c9fef033c0f54ff383ea16127f5c48106ee10ea7e6c5d50bc61d543cd86589f670e047d2c20b0b093e863bb8ea09e9738f41664f378c42188c4e94f1f8bca3fc277dc38108753af610082d09d4b1d4c3ba8ea09ccf189c5f44e6189aa135c51e4e3385623fea6ffc28f0585213602c884c9bdf07440b74de5820e04a26e6c4ad1b77186c166481d8c46047440e4dab8c4e3e626d4cea50c69369e26a84d7137d30c60728c309b4b117c7fb4ac9889a2b22357c62b0d5d367607a80789933421c64c47a580be3fca3c8c0e50f210b0601e87a48323064416042c58bc60b126cbc44f1ff1365606f8f369b2703fc7e64d5d85263faa6aac28504791e1e143878698a718846e64c038a12314a56ac1c1180500ee01d8ad49aa7146485c4d51852a37da5efc50d1f651e0607b87808ed703643b545998b322f7a6a7c65f0c7913e60e084f89a7f201c0568d318036007412580d307f933fe2c8866699a7185c2794cc982b60bc2403c0bf0182092c01783fc8fa71f4c67f8cd300fe020c4038cc90c4a1924321807d1f36104c44484670ab607240ef87c90c821aa40b84d2385d20cfa403c5db1a46334c31288071a53375c7f64d2399a6210a67fc7170e29314e0ad8c5299a7020c04085d50c4a3e92664c625010602042ec886110473e942ea47d39046176c3fb82ad0fa5331e38c876c9047208c2ed87f7010601f404082590d8e1d042ea4cb180560bcc1758e5505f212740b04cad80160e3210acefb0429325e1a28390992303cc05742b5849e0ad263dc45f1e15199e77d866698e3071c2994c6f83e2417a633c727095931966bf8d8b0b9e34ea0b5c16b201631ea631c5e50bc628e2630c5650b4d317662e8c5f8b6616fc4974c5d926216dc51d4c53892e1402624c61f06a2310e2b680308ee7189c3b986569873166c8344c2d83f238ca573ccd304522b9a605c04307760d8a601c45d217d17be00e834d20dd17b62f680d30bdd2f7e30e8bd19caa2f0e148822095af014405443618772103401f80df08820d1483a86fb1d0e1bd4390836109b211da564c07f00c206b43369074896f3a1c1c6432f8b2241c202cc06507460164564832f15ae0ed41d88c6b20f201941978ac900b22b5c1da83b118d612dc6378549172305046214ad780ca018c56c83ad15ae42747e2806500c62b642a48acd82862b325c0c51903391ab6356868296ef124c25541958a3206525a1c11117e12b167d0854289f713ec0b04abf841a16120b5c16b02ca2e02197c32f026e0162197c05902720cba55ac3210a861eb63a586ee865f018c56480590746032405d813515da0cbc59d83a516921eb45a181ea8f5b044483c854d09821eb2197c06300b204d45768b77019202ec19781eb064e019c03282e0865f0e8c02c811116ee018c09a8aed157e2b1419b832f156a193a562c3a3157e018c02c8111026a2bb406480bb03c60be45628ab59fa62ad2562cac50c9d2dde02c806316ee04dc09c8b2e96ef2b24032806315a20ed462c4ac980b22b2409b806900ca05146314b47855e0c825a1c5491f891eb60ef87ac831b06343274ae7844a33aa56ec0151e3d2b26564805895ab05ac06d8092959301a40318b4100c601a4032813915a92b162a58fc4957f008c00a850f15cd2ab62bf8a838c3a12fa3f4c515092a12fa3ebc06900ce16aa3e6cbe10c011e9612a80948f4715942bf478382762d6219ac3351e951abe2f285928ce701a4032861d09a5151e36f82d08a8b19cc255405980b212de28d8fc487170ecc1df8b3685830b046c883cb1b290b061e083c31b5506461d583b7076a367a02cc3a301961abc84e87830716151c1d883ab076a064402c82c11b0237dc2ad42c187460ec41d583b503220e2c06580bb003e005425b8a830c9e1e8c86382c0896f033406580bb1ade)) (q (ReplayFast.packedGroup 6 0x103a753c5c514d9370e849865897cf2f9c3e64db784060b2a5f3c38306f20dc428b84951c5a3f4c08f861f170315a42b2906a94bb178c1f88a5c957f389c2c34a3987e2208c3c5878504761d546e482eb06020c724fdcbe71d411f3628b8f588c63044475e44b38bca16cc3004413838e0bb2167c2cf07de12cc5ef8413130e0b144c44413859e12cc31887cd05f218941f788e51c42448c4fd841314b62e048308a388f9b0b3c259863105f218941f788e514be178c55f85650f9a28842e38da9147200bc00e834d041a160a6d4c5d921991f3623985bd0f9a3a8255fca5b0b663a923e1c5d91bbd18c617c862507de2afc31885d907de0be428c862d0f86438c7108b8114c2104e2b285c508252e0615785d90bc6436471082f901160fbc8248e6b0ebe39a418086d10eca0bac30184d320c208ec2d891211b852afe2f18a5907de29043c587850eaa37243988a5d8ba20c7430b8301227e3742318ca6505f2176428c864f0cca189c3dc823b0c61284e2d8860291cb1e14398878b0eaa1474278904b029e185c30985d71d061f1e11d8f988dfb07dc10644b3980638847164421829e13ca209d0a90dfa16aa18ec5e30ba2184432c42cf859e0d3418e841308010c763e382cf06ba2afc2ec842106ea284c18e84d90c4a19a4394835d1d4e12ca18ec625131a239451384730f1a1d4c3a5876514ba29ac76d862503a20abc18e8f690a81297627085bd1b51284e3128a63220623ca3e3c2cf069a2afc51c85d9205e1f1c1a6840308be38842ec8ddf08460dd417c862507de297450986611cc242e47da8da90b7a28ba509c34d0806117c71085d91bbe10641ba83ef0cca42a45098b812135284e50489f1142636da5c0c42306ba18941f782af1702044433487850e521cc4259900b09aa28ba5c0c2f9170207243128eab8ea61ba41904a5d944e458c7558a5c8f8f2afc167834d147218943e34a3997be10023e3ca6305f20d741f785d90842108c8178a6f092619a43c287290e62436c2584471a28e05d2167c471059e104e87d849d09950b3e55f8f9108e20b3c28585d91472104c312878d0d4e1f1c17a87c311f6047487f47c7859e2afc7c884710116142c87e8a39082618943a987650f1a1a9c7b88ea70f8e43fe7d8814f229123de2f288b9855e18123e3c5d90f46142c3e388b911a223dc15785e5093a181430184670b6210ec88d85869ee323ec50b811d21fd104e2ec850b0c4a29ac3c686a708263b6e8888a0088273ec40a788e51d4e37ba167c4711f222afc312808b07de298c4cd88f30f1a1c6416790fb14a2023c209846708da28d48898a7d0b960f8a167c6250ea61d9428585d921fa0b3c53e87a314f217948a885d91336221c15786050c06119c2d8843b0afe161c027861d1ee10b3e08e84df059d11c67c88abf07de388489383ff08020304229845f005a0074054812908e2456c76d44718c4a298c537899b11e62944249811d011e19a45b3881d16da2dc45ba8b690e5211c42f48ac90959449e2ec91271c4218941f78a39225a452c72790b8a29729ac8b187a30bd944b6312912d22c242e2896d16114d5449e710862507de298c537899b0f0a1d4c39887651f1e053c8938a7d0f46393c53c84cb141e179430e82af2296180a893d10f224d3e465ef8abf07de38848ac915d1f220ffc22f8edba2be18948b1912d0f0a42e476d87310cc20d7c8058891145d458e312867522c5457e71083ef0c4a1e146e49163217242a48af516394d642a48a64f91a2b20be42ec85190c9e0fbc8b1866114d63e4453b51639c420fbc33291618f46457e31287850ea637243988765229a426c8058a731412179415786050c06119c23985b107c628ba8a6ca5d229a299a8aecabf22b228e48adce2107fe114c3128dab1d4a135c27085b107c6289a51cc6250bb23a946d585b31472135c8668a66a2b3388417c862507de298c53787850e623e3c0a791590995449e31287530eca19a43bb8493141e0abc893911d1d42181486985b108ce0f8a8acc61d06b2389c20085d90b09455e8a38172a2ab04541685151a222283a55fcabf092e45441be90fb0995454e12a82d0a2a32afc42ec50910b928e62d885bd0b6615fc2b28a38a29f0df425c514d8a3a421a716c49509952afe5588401005e00741ac835b069a38b455f4ab186fa2ac28a5c5b10afd45260e7816ea28f18947e351458ada187a8a1c06d0299450661682eaa27f053c176513d86fe10ea89dc2f105da0a641254f4b8c423d2a7ccc30105dd3d2e7cc86690c2a3d2a89cc24704e9392e3538e4aa26f0c441755135a09229ea899c05700a612fa735c5eb209239ac7f84ff39fe6092a898c6250ea544be8248e6b2255394e28c8e52a137188c4ca909b133544b63118a512136292a7f9c5691fe53e463118f91217144ae2f5862b0cad44a6249900ca24f1e146f187310caa13b2892c6551bc5448e3dc830905c630b416d512184023efa88fc6190ba13efe2c3858107023efa3a6c74d1d1544763138f98a09f0754562502f85f2142c87e83f702b63324280861d1c4e0bb42c2829908460e041258199205e008482751078de23ac2167c6230c821e346d486df0e5a16c425684b30c360d7488382cea237013c7b8500d8c46403288cc2f90c9d40be04e902ea1ff188c53e90ff0c81445e1ce84caa22b) (ReplayFast.packedGroup 6 0x272c4ea89db1ed2135c23784b313ae15942e3839d0b5630b43dc44b389662f848684f6993aa125c4e584d712b626a43c586690ce21ddc23782af1b8a434430285b11ed2275a4b9c2a912e6279c0fe89c907e2278424b8f37202d3da62ef8e618aca426a4b9c1fd0552125c79b89731cc214742f18f689cc3274426b8daa92e70be43a6c9df147227122e1c11920490aa60fe84db12e639845268a71092e297c26c83a314ee265c17c86250f1619c43c287410f1a1d2c43e887b1cba11bc2f18ac50a7a181430081a70a3e039c15682a90e9a170a7c2c39d07d539867c28fc30c4a0be4730878d0e7221340a7900d0f0a1d0472e907914a9398624b87850e821e3439c82f914a639841f8814f20f244d27e1c6250cd238f43c28dc90f1a1ce453e82f9109a14740a789a105da0c0432d86150596080c4a94f85892e3e124b9cfc312e5434e3218586a15f39745034a499cba29227c8c1f5217125ce7c8849712e629627e1c1fd12e63f0a853c5650b05286617c8a18a1370e742d35079a2ca171c1ce85ab185a0bc272ece5d0bd6157c64350358602300a7e1cf911f85405e17c88e49f9707541904fc3892e1894520878d0f0a1ce46e48741092e298c17c8a5c9b4f124c1af846b1b4e2ddc1f8872722963f0a6d3c35f08d612ac20787170e5516e66ee8fca89b7125c26d8da703fa405c81a8f370b7140361f8900a8b731e343a9872d0e721dd425685b913b512b617c8493109a44a4256814f06ba044450cd1651c4e44ec2c2801b0c92426a2dcc9c3136e0d7c2dc900d1432275a81ac9c5137227541af9128a02f125c76dc9c11396314e4e883f120f1136e0fe84db18a53986529912714e2374453e4c53892e3e143128c53221e053c8ba8edb0f1a1cb439c884d149a28c41af90ae98a7125c7c2862505f21e343c2872d0e7237243a08edb18a6405c8b28e272276006c0178249070a3fcc2c186490b6240d4249909b022212b473084d514ba287a84dc197033603bc05650178f1a1ce40a7884d149a282c89f8a3098a718943c6873905e20bac0a78301109a29345188c5306be135480f849120193b6e5298a3714fa0d7c76d4f858c4a0be452f8a6514d6426c5224e378f7230b46e7c30905b5289e2498dd0943b178c30049f59fe6092c270c01b005e0e1226dc1fd092e0be426d84e093db27b41af89f49433124480f44db8c4a36ac26b84db21a6287451c8a2a89c3189475286251432138488e83bf144528868b28e270b0128663128dcf09c336ac2708a191442426c5134dcf8c4a29045118a5914c644741f8878d078a444a4b9c62509be36aa426c493202d15162b4856722050c3617c91650bb215fc2c0836f1c52440a0fec2f903fa459428c85d9061a0dd42c28f250146014c0cd430da2ce07f471b82f922ca14642ec87c3092e0c3424e8f790a0a12341cf8f2522c21614195873f03310e7e28c85d901463bea186c5d90a32459c0fe82f922ca1f0c24b915d1e4a16142c0835d0b62458419581970222187c248830d073e188c853439fa2e6274a186c5d905f207f48b2915d1e4a16142c0861f0922458418085b106ba15142ec82f903fa45948ae8f2522ce16042e687c322c20cac186830b06020be48b28497109a3e141cf82f1185a373a0fed1670bb2056c8ae8973010e19cc2bf836f03fa1ee28b6c5b3129145a62d585a9073e17ca8aec5190bb20074051838121b540d63128a771462178c81a4973a2d2021c339916d06de0dd41ae85b102ae056c24b85cd22ba12444b98da722ee12ac395872d0ce21df431a89bf123627844f391798bc643828bbc9cb13a2274c4e685e30a3a1dca4b9c673010e0dbc0ab915d09220dd41ae849712e645cc806917589b2137451b51738c4a24fc5328a29131e458e2398ea1855a3fea4b9c2f905d608ec1ba8497223a3a8426b84db21a624b44b985e322e13a8675087750d9213948b15171855a27ea8b1c93b1312458c8b7c2ad04ad45b62ec82f90b0a45ae75b82ea98a7189453b8e5d14e915162a28c5321a515162a2863498a7178c62942cf95aa0b3a339c15702aa056c04385690ace38443399102a2d30c248b3c6650f8545962b4913aa2c724ec1018988a2c30be4176515f824e4482893ca71092629926d3cda7137e278426a89d29b4f449c6d384e11369449e4dc84db13990fde1fb8430a033021404580b9018e40620fec1fd224d45768258c491c22019c03480cb0be616ba893d1272205456e04380272275436605d80cd21b21234218515990362064881515188de11cc4d9514b8a3a276289fc46f1f6944b62af85e10ba519ce2998672a24f032c125512185f2438c17681b9032d446e2de85bf121d444e38c840ea22302e406181eb1eb5440e17c803102ae44ea76dcedb14e143fe0438085033543f62b481fea1db07ac0cc4e0f8c4a383a871c197033603bc0f550dba1da10e2866c43901e6123285cc28f0495300e4cd8c15141d2f9e3c287311ba1125e28b8be7092e300c0ad850508ba12e41be90a9869a0ff284dc3f111c92f9e5f387cd07060dc424a8517213a12ec08f904b006238440618532a09715a430f4edb8c4a294c76d8a36a05f0fc41624fb589c6413a6ddcdbb09dd3e662af85eb190e3fc27c8c6270c4a19a43bb84e50c653dc62e2863e9ed319d485d4edb8f160fc438b8ebd88da)))) (q (q (q (ReplayFast.packedGroup 6 0x1b447c783ef1101151682082f904b2125c2a2895913a226d44e589a708e6178c157851d190e18122a2d041095a176428c90190a8a0d7412c86230e4a27644ad89b7135211cc4bf480f855e406a392c493101e135425587250e62213484e814f0619203e3118259101e0c3428e814f0b7112b64728259138a125c47282591382239412c89c30c4623944c684d50f0a1e34398872d0959263612c89b291cb410412c849705f223944ef89cd13aa188c51c48e591ca27644ad89cb136e26a4311846b12ff1d4c3b2897e91cb314c4c688e51379263626a8da691cb0fc431188e49173006c01581268e6b1cd43948b7684b33f0c891825890cb1d2c3b6467388de2872167c2b112050a66028819a84b309640ad82f90a1a125c8b282cf0c3d096614c88f710ca0a6412c8fc30ce6189445c4971a08a15fa45cc4970f0a1d043c687390ea61e5c3b282f910e2053c4b88a49215e3e644c985e308de22e24bfc5e3117125c6472851d109a0fc48958a428ce7219414c867304b115168ae85190bb243642a2857e8ce70be42ec8a21029e4574312849712e21e143a0897f0ce6189433487290c821b7c2c0857f04020d7408c910092ff397452d497185f2456c28e878d213a1ce42a284ef0922187a432c29904b23f0c43288f79f8641f42b2849705f2187c8ad88f710e2055c520496f985a252616982ea91ef0be48ad907d0aca17648ae85810afe0dbc881916b03e60c448b44865892e189417c886510e21d4c3c6814f0eca1e5c39c914d109a292c5398a09132a11bc47b486585f217648ae8a2110ca0dd4443c6730afd219617c85d91442053c24b87530f1a1d943cb8739229a21345398a09145e26542da894485333f0c43282990b8a172c2d882590c4a1d4c3b285e30c0211bc23989e9128a25ba432c2f915863f0c2e582990b8a16c412c849705f2221c0a78864910f457424b85191291219631288870ea61e343b2873910ca21344b89179120521963128864928b0abc6e2860308e6318a432c7850e821e3439c87530eca39744268943215e178c43248878c4a1d4c3b2888712ca24042f182b10c05221e3c287410ea61d9472e85e313fe20e61578602853320e414c8886859f44ec25282ce85330be40ad9165092e3f0c2e5861f053244ec25285770036049c50c48879f86172c41c85c504b2189424b87530f2e4534443814f05f2125c14c913b0c92006c4a4483985f22b0c12c84971f8617143e18637107214642e5915d128a053c4a4c2f9227600ac8af49458c4a221e3a9878d0eca1ce44268a73128a28bc2f290e0907317b415e8a01131a299c15785e51a9920061bd8582859f006c8af42599f86448c40082cf0c4a3f0c12c883905f221c652c8a2090733f0c17c85b10b8a178c3a9878d0f0a1d943cb87390e8220e45ef851b22562524506899910cb0aac30148398bc6180c41c897f14ba264212cc80105f20b3c8b286251f86266c5288a0f0ea6190433487970da21ca4157886504b22f7c28d82ed22760c04806865c84b3266c50782af092e298c17c91650c4a29bc24988710476376412c8201011a16042c1864906ba40c40cd48718c4a40d417748658b62172c7fd846d1469200616782f913ea0be42ec82cf144245747e182cf0c4a21c417c85190bb21d4c3b288650cd21ca432086d10f2e1f0c8b285c51e4a178c2c2901706ba124c258916102220c040cd8ff108462834400899890cb125c432898913fa0c342f182af142521c64cd8887141e0abc18685b10b8a1d4c53c87650bca180a186c5190bb20be455f837507024064186485b92d20ac44824839855e4342167cfc322460b3a257c5c50c710b3e0ad8157029e021c3128fc3092e0be416787530f1a1e143cb87390e8212bc41c885b10e239746018a6c90b718942498dd110b639745278c038b8a407c520ca4114b3190c31c4a418b8a15943d185811faa41141ce81f30b5520e652c8a5d148112be312878d0e72298c53784931f1e13bc507899b0c4a19a43948a6f14a20abc24987530eca12bc3028407213512be32a8c02859f3f0c25782ce90030abc81244af8bb2056c8ae851920f218943c287410f1a1ce433487290c821b443a98765029e021c2f184af09263e3c1f791131002220441c8545204a434615689229003124c400854521a215fa440c5e30a320be472e82af204a15944408544a22714642ec85b10c02119c21890d186ba426e08c84b0a0f314640ad915d029e021c3128a6f1336221c50784930a8a0abc3a986410f1a1d94368873909e613bc1f79125204b1764302860308ce16c421b8581011a080412e500d8bbe179453c85c5145708742d442cf8c4a125c4c48a6313fa0b3c15785e3201e4032257c15b010e457443885450bb21f0c80b857f06ea28ac26e84aea02f264450282af0b8a18dc15e872b8bda3532257c08702b6457443885451322176450282af202e15fc25783750e5628ac33886030b822502257c5d90c3e12442bf835d023212ba80bc5c5057a17b46b0500d892e14642ec900c990f1d943b18e691b92195c32e8611190d4036302860308ce10c41ba8a230b8224ea7e1cbe103f93da618084b297c30be4561c15b13eb44ec24e904a92e7127430f44db88ba0ff214cc2f105da0a644fa44b385f22b0a154c23b0ba507f60fe849709b60aa479b89731386) (ReplayFast.packedGroup 6 0x143c2ad517f9de61ee2895d17f22562ae25e3c445089e2f1a8d0c0730ab5467e024820d0bb615fa467c8f103aa233a8cec0f5036e07aa8cdc0f907c2123482d848508a610e28ccc65f0ab53a7e2b28e9ea32f03dc7565195808e387a8c9c047024d464607a81eaa31f3e2c1c7800b8016004473c50939e3e0ac4849518d852a3b746fa45998b32401c2c24f3d875a3cf2892cefd0a0a14042c185e7869a136a28fc5e70a3e195a77ec61d0a0214141ad84da9d4b104418091248d831884752467f8cbe18e2255c5910b1a35e2120ce430955063e77e8455099506360c7818c847f173c140844b08120904128800500060fd411f86c50e1d090620482510b9e0a0407580950cfe1b041204ed180b63b428c5c59f1ea9302e2038c0aa313113483a5187888241d28c2c0f50ab5460e044829701a94606223834907190c8e19583230c9d04be0d8812ea2ff050409d8bdaa2fb038c037517b8dee0d8a8bcc44f03de0cba8bbc37910b945c6033806505bd3b562b2806900ce3b52892c2a50675444e2ed8a830b093f462df91708b4b169484d4ded814e37b27d9c5dd1f650b062ec8fd081bb03741604d9387aa364a6d3c507222517be2868da6886b176c892443386b217ba1b2c4350c9210ca020c04107660d142548364865f1644742832ea2eb012472451538ea619a43748e3d22a60c8215bc2b9056e0352715ce2b1f4145ce1588de2870b01541c2516b852a3fa262ccc23165e04dc62c51698f720c2412f833ea2bf012c03b4ba9810e02145d4515b810a022c21c5159810e022c2824dcb83222cec6e58b4ea29b04c426790810999452e09882de9b8b021c04280b901863712790cf210d393d2604380891e91450607680aca26b159c1b8857ea257050409a8ace909f1394273884ea22b143488a512985fa077c7bd5127892612c283cc51720f200c2892c56904121602891c10903353fde05f8ff6a24306740cc81071f55445680a8d830061402e018815705d91cd639a900aa22714947d8510786fa10ea881c371093212fa876c08701120bc2671c64703392ea605c80c321d92e460458b9097372e6c127825517512e6e5cd825119c5440617282da9b4f05646d350e39e22140a5ddccf7177609546a44f8780ae15fa6cac03f1b292f960158f8697230d340184ad995b22fe4563813b17c92b6686c8b9115b1436609a813715d943462e7823ea18f0d641fd4f378c4a3cda85dc29d0441420623083a09b970ea45a04d838a1a372a6b2cd651b0619546c34dcb894a05646e584db0a09372e2868dcb0a020ff40ac8e10a0f3047c0ab912088d724c44a6846b126d3f0e7e18af92102334278bc1c709a101460288f169f8741e47e150af80b21f7284dc29f0441288e26f84e51445251631389449cbb397487148f7a2ea23dc532507d82b2141283cc22f04462c2281ac46b079940c677e84d0a04b2cc46a582291a3d406e78c9044a02f145c24d8031023e12ea806c0a720593f5615889149f8734248408b1c9f4301540934f3f8a26437a792c1090c3d3b562e285aa990f321c684822d163939760dd81969bdb14647bb4dcb8a1a13fa6e2c1eb032536f62368ffa951f2a3c7fd4dab813606626d3c4a50a0131de63b8764990f08ac11a8b08943711cc2378a1a98a70ac43b44c4393620ac448d4c039f4242ea561c30b1e7d2afe20e864e8f3f0fac3cf8e028ff301643fc4a7994aa0fc453a4a738036049c7bd4a6f873a0fa2536c017024e43fa533c52517bd297617c81550825296e241847b01a9204e4098dd094b3187c528c56b1885292e2f185d294930ab411c46f38de619fa520d14105b528e60458ed490d321a432d4a3589b214fa517c61309dd28862378ac49433136408c86691c1e1ca486349fb8ea61ba45a349f5826e315243ac8750a7d27a6271853c93ab075455a476f8ede18224dbc2af1b8a26ce4438318890303d40ce447988f212024cdcf8f132b204c2e8427180d209c2207c3f1081d264e26684cf08c214ca4c6c1970332013409341fd97c207f24a2cdcb0c6523de2718a28910f19c4376480f89ba26e23a6c0fd03d603442454497855e0ab448f430d8562258a12cc6211b5507f612c874d13be0c34443874d03fa0c342e58259138e11bc8208259092e2744311895f135e203c2f288f713c51d3612c874d13aa0c34443874d03fa125c18682590b96272c4e186230bc611bc820895b101e26a2438c2af055a24823a6c30d04b221c43a6915d128a07f24bfc603095b1d942568762928b17641ba85cb0afe15a42b391588e9b21c424b825905f22734311874c90e30c34438888786ea45742ec81fd05f2172c4438abe91cb0754883864090e307f41868259092e3b6c2e582f90c461e14398884d029e21c2186c30d03f9220615686029033127c30f47258bc627ea256ce691b923e62186d123061a17142d88259092e12b44ef89ab139a257488a86230a8b0abc3b444ad857a17b425689a712b227444da85e308e60abc5498ffa895b0af42f684ad136e26a44ec895b09aa178c1578d60895b0af42f6851d095a257c4de89af13c6135415785e51ac112b62f685e3095a13546de8ded08e636d2256c62312ae268c8078944861b096424b9041095a14648ae85d9203215144ef89ab139a257440c89d50c460c343c287530c82053c39887410eca)) (q (ReplayFast.packedGroup 6 0x19ba454c28b045a1a1a447d009200e09d2437c2e505b9003e007838c90bf238c08c88c4909f321c81248499932422c577483f844e08b458147fd8ffa07540e788a08ffb248c0e688a88feb14cc55280d48f4f306c3d38acb0452303a3d3c7a704562ada3f5cb010fea2a7c3f58b010fea2a7c57b47f5960208c41198227160d1fae1158af28fcf0754874853e8fc703dc03c47d9907e381a3eac46f0a851f2e24583ec86cb0474707423f847e0d943ea47c58bb21f623dac1cd0f631e34353816e82d705ac5f7436586ca08fc3f187b5002e00940938085010e064c3d88f4a8f6b08fc2de85b30fc61f2c7a581150f6a1f141bc903b0c923d623f2c1151e951f8e11f85bf0fc6137c3f247e3847e009400b87cb02463f4c2878fdf109d1f6628a837d22b51f2e1b282f91eb50d963e5823f0b7e16f43f085d9018602e41b2837508fe42348ad47cb847e1f543f581c9047e030c05c885f03c6144c3e5811121fe0bfc2de87e30fb220b408c884910651f8e08887fb023221243fe47d9855e1fd23e5c23f0f961f643f387e3047e0fc443747e7847e16fc3f347e38b7e1f8a3ecc85f047e1f64437c5bf0fe11f6611f81c90b7e21bc3fa87d890df08fc31085fb0f16383c3aa911e9093143c7ed47d58b7e1f523f5c23f109216fc3f5484989ca09623fac6211d551f2e06180b90f96021c6d381e48f97143480a423f818602e4012823f0fea223c4ca887f0f7a21243e581e50a1a0bf453647cb8f7a21bc26c8085010e2b040c98aa7039e1f2a560c7bd004a005c0934849911e1ef443784d9018602e40128017109207ac0ea8127154f0214043819317f2045c3e549958fea26547a487ca932b13a43fa823f111e031c06180b9010a009400b808702c6073c0f285330a3a2e4c63e816902462fea276c3f1132a13b21b2c08b010a0dd41b24aa5818e030c045808721c5221624a8e588feb030c2d880250c7247540448647047e43e433087d18c8a191c5d447a7845a08d4603466d84a609445ff423f8b6219fc11f463b8bba378211fd043047e0e7442b85c10fe908fe11f80c50172221455287a70c760b0c815463b8c762a9405c80c5057608cc11a805b0116021403d80170112009c043820d154e339c6768c7f19d62e5c66d822105ae0b4c2238349076e03642c48c4719d20e3c0d482850cd91e9e32385b10c7118ee55280c5018602e40458085004a005c04385b10fb22b0431d82d30faa189487682f915561e9c09181e305761f440e68115170a454c7ff463b8c76191c8764ac1810e02241794aa7818a02e400b80270576083454f4aa58b62410254fc22d046a08cc6674885847e1fd41198235045a031405c80170112009c043885f05e62aac15d820d199e0b4c673485f810e443a402c1d11d551eae7439180847f2a7c55285b1208619fc2d891d32082031c06285f1004e088406180b9010a009400b8089047e21048a085190a2a07a41068129154e1eac40248418bb22c1211fc027018a088406380b9091608fc3f78841110a217c158846f164108fe11f8ac116252c1680c837522b508fe0448b0501163494042858d0b1608fa582cb050b1a162c6824b059a82163c6834ac18b1e2d12552ca9f15492aae04480871c392a9606280b90b620b0c8209042953f16c463080c7018a17ca3d5c0850112021c5528a9f0b1e2c6457d87ab15812a7e0428089010e2c145798ab70f57094c54f87aa95532dec5f54aa59556163c5524aa7810a0224551caa723ae2a8c1278aa8a3af09441298af6a3ab031c061808b010e19fc31c864521c5474e05c80171c0521de442889310ee40bc42f4b159d0e0e3a57ac089010e0bdc1774aa7954e2bd412a8b149f7f17647df4fd18bc63f428e8c71b1eba10da8e7c5d90afd2a0e28a837d15060b028e6c2f7239a091c17551cd8062057c1764d2385ee348c1394fa58bb60e0c7d240ab84ea03c405551cb8ad2082416050f186fa354c8788deca3930b2408982cca38f3bbc2d451b982b6443a8b5c1df0aa93e0606f918108123e028a7c4e514c134ae47381191191349e08c89e49a1f091c70e4d0ba3723f4a66bc5db0b012e8607a81e48c1311b43044b118a2a453a217c46522d5104e0e08412831b10bc0c64b0197422c445804ba1974208a41128cf09743335c1178d0e847f349c6958d0b047e2e82163c2c7059947161588900a3870be417551c18a0e144c0b051418c921934139506d868e0fd48368362808b01148a051bf892a3f4c25c91bd80aa387a8ddcbf10a1e46e602a84b8840f09540088005040e1ac28dbc5d90b0d46d628b84be99ff113c67f4eed80720d1c2058eed236703640374675834a03a4348431da3661d542e8831d0c1a19d28d9c79b0f16182c32c4cf9a36633e46a582231a3d46ce8d98231044e34228d9cce704563342517c51d1b921cc451786569b43154407e85549a5b188c3a94d259b4234942c58d2c9b43163c2c68da097d72fac5b44fff96c22d745ab8b5916d22dac02f8e650342039c2238e6d1ffd2fd600e807497df2dbc5f7816717f12fae5fa816717d546c65b38b5d16d2113c0f78345074e0cba356c03d04aa1ab406e51af8452313a8d6c5db1c312b3e567814702763152567cacf027a2c8a8d5ce55044105460818150a35307e42ce8220a34f13a40b051a58692111c1c751a38cc6) (ReplayFast.packedGroup 6 0x39e2c480e716d202d45b68c9916ba406454e800916b22c641ec83d316e62d9c5b7858d0a762dd41c980e716d202d45b68c9916ba017c0cf8bf5037e3c1c384873d0e3a11dc2028df309d214c42918b70837f039c5b4835319322d741448b65037e071c6d24bf5816a2db464c8b5d00be067c0678b6b153e0d1c23b87210e3a1bdc3848c0b050609f45ad8b5f16c207d412f824a9633039c5b480d1017a2fd41d043938102020c5af8c7b16d5039e64c8b5d01ce2d540e18b650512067c0de8b5700fe02d45b681b716b203a402f8b19153a0ec42208e8b1d0e0344067839296332c648464c97874a3cea58cc0b516da11040738b55037a2d5c03f819f19322d7402f81b716b203a40e18b6505123a2c74380d1019e0e8c1c9c3931b2e16242fa8b748397072c8128b748f133b4c5af40e796de02d45b6844119322d7409e8b59001a06d40dc8a9d16ae2d940728788816b32645ae9019153a438c5b980b516c22c6480c8a9d00122d645b780e7027a2d52073c0b516c2406454e80e721c62dcc64c8b5d017a070c7118b6516b6380c14481ef003a379c10940e78d721c0c87490e316e6406454e8c9916ba0e8c1eb83dd16d22d9c2c78c96816b438c5b99019153a00245ac8c9916ba067c115827d01ce43a41d183d707ba2da45b3858f068a463c79380b49bcf16242c78de716d143a680c908d1539438e80c8a9d07c2423605e8078a117097c7b35075845a0a2c45450438832122205ac0b519322d742c7821681c7039c071903196b2002454e502b8b3e088278bc13b16a9326664c8ced1bf3406454e4ce9857e2d82455c1c31e2d072e5b79019153a00245ac813d16aa2d8c6748b6f20322a740048b59027a2d540de8b5700fe064c05e8e0300922d6c025819f051207bc6fc8b73044e40ac73c81cb214e22aa815d019153a02f45b7800916b204f45aa81bd16ae0a246fc8b7300f203442c4858f16d20f5c5b685ff1bea2d82812c1c516e2070c32a8b649bf3051c54e8df916ce01e41ec83e116d22db40748ac8a0332dbc7e48147036e2d6280ac57b16cd3ffe12f82be9fb701a411f80d505263b3210ac3b7045a163c10a4ed78b123b5a794c45d16e133b60048b5918fb04f45b745a5a00e33b45ad43e3887e0d1c1fa421f88821c847439074801316945b4800d00122dcc11f806307c62db45b18e0500360b5c10f822121360a447668b74843f087c81845a598fa1692482c3d717ea379a2d2c5a516ea00245b98fdb001a16947948b748b4b003448285a49fb711547adc5f916d93ca60048b73047e03d47778ecd8bf62d8263ec00d01ea033c4828221073a01e202ec6b90e06325a006cb5d00122dcc07a800d16ea01745b08e2300f2380c5ad804b044e2dbc2fc91b118730f5c5b6405d80122f5a006cb5d00122dcc07a800d16c201745b4807907ae0ece2ff8b6c80bb00245b9822b16de0f8c5b6807316ce0d141d9858f04fa3c145ad81ef1e51003614a80f5181e0b0a004c00d16d230e45ba8c7d001100361ec8d9c80132d8c6a88b60800f06bc02e80071d1639ec359800d0431001e00380091d993d2e03a8a9c9deb3f2454e4e8583460694737cb5505b22d9272ccc0716d9394654e814716dd38360248b5b04461f8c5b04e0187b201e26f0c3d90b3e350c1d04d41802e022c05c823f16d62dcc03a83e116da0f640d08b689a4b018c07b80d49a0f0ed45b7428581020a147454d0584fa0a0c5b08ef516bd33b61128b6319d30b5c5ae4cdb86a2394264ccb6305ae2d523d5c5ff16e5068664c80e900c210fc041806319d22d8466d87ab1d1606940d381a116ca2dc45ab80870bfa2dd47ba8e0c99d33dcc62880e9087e2dbc79e87ab0e41336e13c827b04fa0a045af8b5d23522dd264cc3a516ce012c1d18076990f17f45b0426d83f207cc1368c8705f63264667c32516c532660fc82ea990f07e40f9919704d924160f98b5b120a006c03a83d903f6321a482c1fb03f2080406080f501f203dc5b0826d120a0f64643c3d30b0524160fc8b5f049e2dbc5b68b590a7600bc1d08af30b3e154c5b98231120931f663e8b5d04fa03d46fc8b6f16ce3c1403c8b5b07c207bc1118b6d230e1c04736821098ff0ba45af4c7d98722dd414f859d0442006c7024c3998fa30e45b04c7d9ee62d9c2278b6f20ea1c047368e2316b631f41488c1a98fb2d74145859103de086261cc0f500f20f84617c5fd16d930ae1f0807898373abc607c33316c52c1e0318eef1de62d748d88b0716bd301e2ff8b6097f7039403743e38b6203d41c3846717f60f8c03c4bfb809638125f7c3ad16dd2fae16b8b62885702042154bd78bf62dca5e3c22b044608a45b98b5b153a17f47008b6c975303ac1458229170b0ec467f48a98b1a2e144544b9796aa13245b84b9385aa2d8a5c2c001001239ba5bdce8707252d162fe8b74960f2c1c5b98b19844e388c5ad4b078fc60e8c7b98b6707b20f845b48bc70b220d147428786960b08fc2fc85fb16da2d84149877896030f4461c4a2394462cec1d88d9894470e941d58b4891ef23dc2738a2295e7130c72a4ac1827e05140a38bd6956f280c469811d13612a9e09984cc91632a9c45a811911612a9e08a811712b12a966288c2a953f2a7c617840b16d92a7e206840716d529b600e83a0932b013409448c58e3e1c2c1fa466f8816))) (q (q (ReplayFast.packedGroup 6 0xa6c1508b5d16be2d9411581f1037e162410986b30da60ad45ad85ff18723c220dfc0b516ea1a2c5b081a116e606fc1d940b583422dcc05a85890b162da40df8f5a847b01d46a18a6c837f03e448240b5837e2db405a8b69089e06845b9807316ce0ea41a2838f0e0239b411e8b5d051603e40d08b73042e31bc115822716be16b65b08b5b0ad70a3c7ff423d847a096c05a8b69089e06845b981bf16da01cc5b383a9068a0e3c38180f900c200245ac900916be0a1c742869101c62d841488221086a0afa11ec0b503422dcc2ef823f00c6039c2d6823d009207cc018856b0b4d08f60d081bf16da01cc8534219857e09341c941c39e522daa05ac0b508aa2db40dfc1a11d1102d60d08b73047e018c07381bf016a2d84115823116ba2d6c02481f300620d2c1ab919e816b06fc0d08b73047e070c0048b5900c6003407b8ef31a4a3bbc5af829316ba02040f88b6500be02d40d283d716da086407286b3051906fe0d08b73047e00340df8b5d047a2d8407b8eee847b06845eb41bf83422dcc0048b59001a06fc0d28b0516c906fe0d08b731d9a06845b9823f0386018c00680f71de634945af829316ca1adc35a86e1060e0c5435b86b11cfa07c411e824d057906860048b59037e06845b6853b87c207120d0c00916b200347398b611ee603dc6a081a11dae14ec5ba8b7108ba13245b78b15160e37ec5ad41a180122d645b581a11c022da229dc51b1ce62d847b98b6700122d646a0853b08ce003476b8b750bd20f643c0835316de154c6f083b9125a38345ae45e99ce62d847b985e916cd3b5e22f82951a4938067398b6101ee3802739ce7316d20f6403c80770182131c00e8e149ce739cc5b38ec380963cca29dc00916b214ec5b74e73868a0e942208b6300122d6416a8b65071a1bfc3708f7e80072da45ae827d00c2039421e85fd16ea117c2328b6b16e2020c1a48bef1ce6069c5ac8009153a460438087031cda19f40014e9596ea117c5b5846516e22fbc1a4808300c2039421e81f916be09ec7398e6f836206cc7374e559caa118c5ba88c51d1317e45b948c5918a40aa72ace55001a415a72ac0fb16b237e65b182d71e2d37ce01b80d7028e01bc5ac822f01f62d82615c27d0cf61acc63f4b01869617fc5b985fd16022dd2291c67d0e36148c5b88bc789923f22134cb6f0502038c1da826916ba2f1c67f468d876a0f045b48b6708aa3d522d2cb5f034a0a120cfcb6f16e61a3407c8a9d0b4a067c5b0468d96de2dcc2d28b6118562a740cfcb1908b2003400480fd153a067c1148b5d053e167482b419f96de038c22c868d033e2d7c33b8df316ba0a7c761419f80122a7422c8df900de00e401b819e9bf30f041da8b6716d2166c7aa4df39cea3992346c009153a03f422c808905361a347e44d5186962c022d2cb730b4a2a745b78b631aa22c626f3c4890a2212326cbcc0f16b1355e54e80e316c20a54148828f16ea2d745af858d045a1adc35c87031aae2da41db8d969aaf2a740718b61052a2dd41498b6517eb2fd47e4426b801a035c0728b6d047e038c5b0826b16ea1de406a8b6908a6355c1a48b6a9aaf0edc6ab4da581fe09aa682c0e7004e005c014808b047e2dac5b9844716d2166c1ea906a872b16445e3800b9f16002c1ca4ced9db22daa64cc45516d931f65aa8ced1de9039e0988b5516de31f400480e68007000c0374c7f84521cf4001c003042131f654e81311f911a1e3438ed120ea162401c8b731eaa2d9a60dc4e90805302e7af8b6297eb132432a8b70972741dc61682f296af0a2c5ba800d08b23412579cb931f911b960d982d516c9148e1d185370886039439186e508ee10146f984e90a46223e0d881b316aa2e4c5b2478f80b614dc22180e50e121c743c7888f080a37cc27480b6918b2bcc5b88b6f0a6e2dd40fc8b5f005e006c5ab83a123160e8c5b388c51c42127472a48c5888a119c5b58a9f111e173c1a388c496af2dd406083991e960f1c631428d888a0a34745417b96ca06bc5aa81ab16ae06945ac8ef102f60baa58cc14716b12b26147908a8e7b08a48be45e98bca2da422080e50bf22dcc5b785e90caa1cf45648b65010231fc5ab4b1596ce2da41a2844100c2022c1d180e5001a117458c8b7517ea2d64605806301ee34947778ef305262d745af8b650b22069458a82849817119c1f24bf588ce00241f24b1988ba119c00682951a4a0f9244acc1b16b1223e072846716d62a7c21f84768d17118c00682951a4a005c11f878116e516961f080ff00f109ae14a8e9484d30b5c7e4412f84d609a478d400f801e06cc0d38b6516b2333c7a1400f876203942278061050e020478387090d221a5433b8703111e1a2c2c88b5d200e2d6c01b806f0b4a2d54007812e8d170204143844f00c20394345488f80c2039434887031dad1cf6072806100123dcc5ac8b67034e0e947444393850e43420e5c58903962d7414882c3057e0bec2ed888e839716242c8889516e9071607c80788387003413c82811a4a2d8205ac22704562d6c6fd8b60801b406454e800d07464232006cb6f016a2db4006844316e207145aa81bb01cf04f45ac400d801a2d640738b65038606fe63e8b5481cf02d45b680e501ce06fc5aa81c503962dc20dfcc9916ba02d45b680e50512001a0cfd01516b5003664c800d1bf1039607280e92061) (ReplayFast.packedGroup 6 0x2db4033800d016a2dc422b918301aa2d7c11f819f025d02d60048a9d1a0e111c041805d16da019c00780e300122a7405a819f16ea0a04737866b1da2162401b8ffd16b502d60078009153a003411f80d508b22dd42c58281111e1e5202ec00f054a01746038b7280bb003c02e859d1689017602e8b69001e0a940068c8704423a5482b405d8b3e23142cf800d08c6415a007c009153a2d8405a8b73001e01745b680e116ba0a442cf8e5481c301745b68b61001e01a400681a501c2111421f8b7516d60a5404580d481c32d840df80e116be0a0c02e8b6d01ca002454e805b02f602041358e8a82f703845b18b611e8205ea0d2c0e116be07c41418009153a2d8c02e8b6d01ca2d84007805b01a610f4230845b08c62dc45b58b75034a1b940d88b54834b020434786c5043103860048a9d01c208942d640e180ba2db40728b61001e01a40df800d16c6069477980e1087a118422d846316b62dc45b58b7503de020c839828b1cda085473c41a596c601745b680e516c2003c03481bf016a2dcc0048a9d00b600345af808105061adc3598e6d0386069406a843d08c21a3c5b882158dca418c5aa41a596be022c3f781a516d5070e5af808101ca002454e805b052a0a4c5ba8b6502f60a320d2c59b025f2dd42e787f081c315ac5b0405d96c2003405a8b73001e11540708b5d00ba01a47798b5f03e206fc16182bd052609345b28c6f0d6239f46aa40e18522167c82b405d816a2dcc007845507aa067c5ba800d00d23bcc5af82871bce364c20281f1045610742138b6b16ce112c2e7834707ea1c3c3628242801f085415a80b516e601740078b6900122a740e18b6b04da2d9c1d58b69016a2dcc007805d03862dac1368b67068a067c5ba844f037e002454e805b071e06947438c0b025e0b0c5b28b59051e03842d2426d87b6410a097c05d00122a740068225057a04bc5ad41c396d202d402e819f16ea113c0df834903460e3c37d8e7d05860af4147824d16be07c41c941a5889e0cbc8bc81f116b62b245af41a38012341c54e405d801e2da40df800d16da06945b5827116be02247798eef16ba09b40328b5500122a7402e87910512070a02ec1a3035e0172138c27104761ee2138c1a516d62da45b68271056b3ab45ae4271847606fc0048a9d1db21bec73e81f105061e447718b6316ea05ec1c982931d7d06965b48b6d0882002454e83b101ca003c0df805b034a09b45af82c316c60a4c5b2817b16f60a12136c00d21123bca0d2c00f001a022c7778b5d16d206fc0d28b750f1211040048a9d01ca016c11d8b63064a2d940bd828504d71acc63741a58882002454e80e500b60a2c138822516b62d8c199832516b22d940d2856b16be0a143598786801f2da406982c31dce10f40df80b500122a741358b5d181e2d6407082b516da003c5ba846508be09b45b88b6b1d0e020c3d281c3999e2d92007c009153a0a2c138822516b62d8c12f832516be05ec007879103850ad60048a9d181e2d64070843d01a60334063805b001a067c77f845316ae2dd45b88b6b034e020c740427180122a740728b8484db002454e819f08be33b45b6426b81a622540048df9153908ae19a8b6283970ec45fd405d80ba2d920dfc1bf16ba162405a8b73042a3b8c5ba859116d2072c38d822b16da364c6f58455057a379c7bb422b842a37fc05a8b73042a3b8c5ba81bf16ba16445b4858903961c6c5b58009153a2d7c1158b671eaa034c161422b8b9e119c2258039077a2a7c83641cb837e2d7405a8b73042a3b8c5ba828b001a01a41ea8b6d04563bcc1358b5f16e202040e5426b80122f1c54e422b88c2116c5b88b6b0106072a10ac009153a2dbc0a38d9683970f445b38b6f0746002454e888f0f1d06fe2c48291200e40240df8b6d1eae0afc17d903c837f16248048b5f001a17b45ba829120ae08545b48009153a003c0e58b70816b02d40df42158522002454e8e55193102d605a823f001a16342c78b7516d20a5413840b5816a002454e80651f9102d60048a9d016a08b45ae8b63052237e46fb8b58816b02d40dfcb5d00122a745f58fc8816b02d45ba823f00122a74006828b037e03546ab829316ca08ac5b4844f042908ae0048bf5153906fe145823f00122a7400680d3087a06fc10a8b690ef23d6a10ac3b70ccd06fe0048a9d04d61c047368216816b08fc006829501aa003411f8da516da002454e845f16d6118c5b48ed90e0239b421e80e5052a02d45ae8beb16aa2d8c6fb8782834307cc66d40b58012085454e405d86522d62004c05d0b120ecc05a800916c102d61d9805d0b1206fc5b480b516ea06845b9823f00c600341368b6d08b201cc06a8b67053e0a6c1d4834516ba2d7c1158f270d6d09b60d087aa80bb06845b982b5037e2da40d08b7304da2d742c780b516ea08fc031800d00122d842ff822b16da116403980d516ce0a6c1d48b5f00ba1ada004c1bf16d202d45ba81a116e608fc0048b5900c600346d282951dae2db406a8b6b01ca11041d7846506922dc41c785391d0e1c8423b8c510bd3012c701426d816a2dd40d08b73047e018c006829f21360ecc06a845916da09b42ff8ce8876706845b982b581ee03e472c41bf83422dcc05a8b750d162d840df80f9076506fe05a8b750d162d8423181a116e608fc0048b5900c6003406a8279053e)) (q (ReplayFast.packedGroup 6 0xfc440985d0889b188c7dd443d8c4a2862215c5e30ead107608a811911950fee1ba91b68427117410943f5817e3d1a1edc02b005e3efc27043b384aa094466f43a990be045c08a89ce815f03bc05743958cc641521c9c45307f50e462248fae871f0664026819686b7042486e435388aa13421a2cf0b1e460baa19ec10702c10cee08381b502c10cce28e8874865f147480084ee8653147451787430a7d0ad6236876e851b0a3415a8ae3044a324a15ac22f04462b82146cc8d15be08a4645428b809201da143c35b080109c63128de284db09b46998d01044a2d4a136c83f162608cc66c426b87061f32134d10f0f720c24085900905c1090e2b285c7100108ae322843a8433073478142159366180a109c34d0805070e61682e0837f045c7dd41b1805a007409141af835e237c08a89ca835f045c08c88c0834b267423789848347137c8a741a1811611747f1400b80162ec45ce824f1755067e321864b067505ee0da8ba0825f31640978bdd028a2b42097c13f02722aea073c66305fa0cf2072ca23077a2d02071c5b313c5038603381a0816b17842da860080df176c2c2405d85f23d9201cc6230b7100a62ee900c801f110c0d98708801b0bf419f400b801634e41298cf0801709541288ce480131914671400781d23d4a002c0f104c23f3a001c423200900060048a9d1f92000c00080fb16b20024728400196de002454e8001078e00145b6400180022da42648b7116de002454e8b6117d62d74114800301ae30ac390800516da110c29b8477160217fc62885fd16ce2dcc5b58b750166166c291400596de002454e800301fa2c62000cb6117d62d7413e8009153a08a400086770df239d40d18005016a084c0088390800b000433b86f903462d845f58b5d04fa002454e82291cea2db4220838d00220842000c009153a2d845f58b5d0452000c06b80bb0172039c0008b71098a2dbc1da8df300de2d6c01c81f719b62d9a000c27d00122a741148003089a00040d38b591f7a2fbc0e58c7f000a3d8435c40018006035c0048a9d00b6002c05a8b6d07623cb400081ca8007000c5b2800915e62a72001c007000603845b4400780522d7c044800716da000c5b48069001e003402e80d505362d1202ec00f00062da40038b6d08c62d12014c00716da01740018b69001e00a45ae827d00122a7411480e300b602042158e8b0b1219ec0598b67069603948348b4481cb002454e800f00522d741d18c2a816700e41de8bfa800f01740018b6900d2003c0148b5d04fa002454e822901c6016c0068455000e067c11f80d505362d7c04080b31d1610ac33d85891efa37ac5b340b3800e000c5b4806908aa00340cf823f01aa0a84072400780062da422a806900122a74007802916ba08a4006812f01ca3e4c5af80070e1a1acc73240078166000c5b4845502f616241d08343000e2dac5ba800d00d204bc0728f9316be173c02e8ef707e905ee0038b6b16ea000c5b48455001a01a409780e51f262d7c2e7802916ba07c4007827d00122a7411486b70d6239f4121412f800e2dac041817b001e00a45ae827d01c6001c5b5808300122a7402e8b7500062da422a82290d0e04bc5b985890d1a2dba0bdc05d001e00a45ae827d00122a7411480e31c2d04be5ba85fb001d03965b280e1835e06cc5cb40b396ea000c5b4800f07aa2f5a003cb7500ba000c5b4800f00522d7413e8009153a08a407180b316ca001c38d83a307aa2dcc7e488a9099206cc5b8400780062da42c4839d0052000c5b4800f16ea02cc5b2805d16ba09f40048a9d0452038c0038b5509922dbc5b881b301c22dcc1e588a881c302cc5b2800316d2017400780e300522d7413e800716aa131c1a984551c2902ce0018b6908aa01a40048a9d001e00a45ae8229001a3e4c7ed8b5f16e60f5438d858904da1adc5b38e75007219dc39e83c116dd01760048a9d1f92000c5b4806900122a74007802916ba08a4073800d098e13245b78b71088611442248b6d16ea2dac0cf8d051cfe0f2c14d8b5f1cca39d433b873d1efa00cc5b38c491bd5000e00180b300b9000e0048a9d001e00a45ae822904fa000c5b680b501c6341c33340b58b2202d202ecc7d00ca0384223805d16d503860018b6d001e00a45ae827d00122a7411480e300160e5405ac58f033e2dd202ec00316da002454e800d1cfe341c0018b6d001e00a45ae827d00122a7411480e319fe2dd40cf829b0b1e2d7c35b86b91cea1c0c33b8391000a1cf2001c387001e00a45ae827d00122a7411480e3001a2ea400183b108822dd4333858900ba2d7c044829b01aa01945aa80e10f4202d2070c1af16ca06c479c8b70816b016c796405d80522d740f8844100122a741d8800f00522d7413e822904221ae473a86770e7a00147b04029801e00a414f8b75185e00a414f8b75001e002454e805d016a08d45b98b6307aa09a45b440b587460a7c5ba80e300122a742fd8b7307aa0f6c5b48b67089e0d1401c90b100dd0176014829f16ea003c5eb805d16d2167c1aa8f5c80bb002454e8029053e2dd4007826916c500a6033800f01c6002454e805b001a01745b68e7f16d6020c0148b69016a111c1a48235045e067c5ad8b6316ea3ff416982d7050216245b28b55035e42da014c05d16da019c006845501aa00a411f8b730b3e0f547ae40b580ba) (ReplayFast.packedGroup 6 0x217e2e38c6088bf117c1fe483f894a043a11ec3d91bc2167c017823d017e0882412c07f1e011dce3b98e0890431274266466d8cda00022fdcdb50bf6356240fc08104f63a2a409c0ff09191afe35f8238901f3f1c6f7431b86363c7a218c43715ae10c2160cb110c3a0b02400d0ad128d196e315851d0cb51fc60e690aa8fd31fa440789cc8fd3138c26c89b48fab390c7fa47ab89c6450a3d2c4e303aa0ac42398ab48f4301cc8cd47918aba1e423cec5c721851e562b2806e8f230d74037478f8a5615523c4c1cd02dd1e1e09e8aae8f070ac44574781804a048a3bfc5c50cfd1dee4889093139d1de609286b702451dde2f18c748ee7420484847578aaa06dc3874449886a25c205bc07f09d6112405b47499cee0b72225c44b1cf51cf60b786a30d3e38f43988dba8e1f36840f185548b2f165c7aa470d829a01b44a34205a28e0812384cd2b022e04544e941bf822a06fc30d8e0e8e071c0c64e85fb19891c0e2ff85f919451c063118625134d1b9e311862512211b962c283d10b0107c60f88a0f039a23ca370c47308da291a2b5c62b0ad51b4e0dd8f4e8cd700ac33543f3888e0fca1f1c40707c5199e33186668d8b110464b46c3806a46ca35cc45f1da5078628881e0867705dc19d46b7892a46ea35ac06322e91ace17c900a8d2307e4658466b8032360a328c2fb22d118d609c90d88c5f159c5c046218a1a44620f0c66303c116e627e90f2813302647f545958c4218944ed459180a6392214dc29b1f3903960728a23076a0eb41d38b3881cb03942c883c107722cfa2c8cd8f078e2cda072c0e51b21162e85a8d7489af197c2a842798242047c52841f1839e075446840e38b2a164407189e703e2277c2c589d109ae09e44d785b90ef61df43bf86710e961bc429e89190562181c32a83188b73164407189e703e2277c2c590e513a116560f889df0b2a278c2378473138e36a44de459583e2277c07189e70b16274426b85910b2a18ba2cdc1d115691646071866a8b1707c407182790cca279c4ef89af03aa13942c886350efa1dfc3a586f10faa2d1c4e3895f0a2a16b2071c0e30b3626f42e5858b13c617b42f289190b6e36fa2cdc0e303e2277c239859b13c617b42da85e5153631d22cdc59b03e2277c239864304f226bc3d185b913a2188c7da45b981c60df4328459b8b72038c2cd865183e2277c4e3846f04f226bc1d18485152e44fa31dc63b03f916e63e180e303e2277c13c89af118e074444889bd08e6150c3a786f10b7217640718821104a19441be8b1123961fa430e9059093519460f8827903ce26bc4ef88c703a22744092811717f1038e0f889df09c626f426c89d106e6271c237849504f226bc0ea869113b2147470387490e861d3c48c86711b921bc41589087063e18144f1865101c6445a348c1f113be1a4426c917713a11a460f889df09c626f2345c2b11d55177e2f28c748b2b1ddc2ca45a78442401c2b485808b1717241ce863f0a4641ec296c2d709a1123e2fe832084d7177c60140e383e2277c13589e701c616c429689e30b8e123a296c1f10b16277a071c26b13ce07c44ef852d13c6038c2c5c5e509ca1dca296c26b13ce14b4291c5650a4514b60f889df073a123e24789bc84d707c44ef852d13c6421c3ce874b04d6172c4de847313d109ae0f889df13c6421c3ce874b0b1618e41358661135e169c82989d084d7159c2b481f113be208441286392122191433089af0b4e27448df826b20f1169e0ea8a348b17278c843879d0e9607c44ef84c30c72191433089af03aa187c2b39081110a28d44e8452d8aca14b4261861e8a5b15942e28523a0f63b942d3428f843a07fa0f8c69113ce07c44de82138b9619fa0f8c21304f226bc0f889190562231c34889e7039a0ad44e3851100da0c84374865f0b161dbc233852d0ab6078c1fa8eaf01ea2a043a942798d221a2a109c69113ce16c433f41f18d22279c32f81f1095e278a0f8c1f10a261a444f3821308ce4662109c58b0a3618ac2f289190b6e38ba0f8c69113ce197c44888251042162c29581d904f2077c4d78919056207742a4881f137a01e4036821313a213745918b49057a0a4c147829108d211d41268b3516362c3c18281f10a45084e4de858b0a4a077c4d7891905621a444f3865f0c7216c42a481c90a26125425c86b3042600a415a89c68d67077c34889e70cbe162c0e489af12be2d1c3738dc90c72146c84385c513c51ac62898e3e8d57159416046918c4e2fa448c458b8b16246432f8e6713cd1a368908276837f188c0df459b912226f22c5c58b135e166c345ce4f13cd166e2cd86c08d0f0e74716466b8b22279a333c51322d5162e2c5859b8b62164431c89e68b17199c2cd858a8ccf07240e685550a26231a2c5c58b0edd166e233859b13a2173e28785508b732d1c4af45ad8bba3eb22cdc4670c46154428985110a0e231c4e389d9022e11b44de8fa30b3516962f685e51875166e40a84df1122279a2cac6230cd116462df89188b170ac448c40e581ca368a244c5c52081081e6d084890aa1081608e816e8123178c2f28a7e807b11642464013844607bc02f8255007a01f435882070d021aac0098091040a0b240898e0e8ad7157c2f585948a73023c6eb825c8a470204361446581f607aa22dc2f902b644ea228c2dd05be0a7614e91aa889f))))) (q (q (q (ReplayFast.packedGroup 6 0x16c42c185ed129e3c647d5857d8bc630ea269cfab1f42160a224c5b31279090e2d88565048616f4224857d09a629ba224c5bd0486159411f85b10fca11241ce88c7894204c426747e5a076015c57942a18a0e36b2121c2a10486159411f85b1073a0e6e468821d843a41ea189c1091f410a8631682a105ca16c486185d9214e096488d8e2b0fca0e6c18947e58aca335c853912903be01443f242a18b62159411f85bd04860a8446847e5a186192446345bda23644741cdc4df09ce24a2189c5bd0fca228a150c21d14560e6c15082da84b316fc189825909ca45b258ac5b3122d2c060178b009627176c2244945928a2c462f1894f8b66253a580c02d003a397c2ed8b00961f0884148826e961b0a447b34523817e034c24544598b7a317a189c45906262c32269c0491c06257c7ba85a88627159411f85b1073a41ec10e8313108a148c26943138626160a586c56520a618b447b8258960f15941c183de88b311642d8856519ae082c21a823f11a111662d88459160e36a42458f751cc1116622a845918c12c1e2d884850bb2430c2b291cf00ae0834515803d9eea00f256bcad7152f16c489a823f0afe187454b4b05a29a048a57ecf590a122bf42664b01847e16c442289e30afd2bf60e3899295e708344d7903e95c307344674adda21609ca56bc23f0b62161c2c08ad18706278a567cb2f184605046554ac98516457c2c34ac38ace1dca0f4c0c101a207a255ac95f07d12abe08e844c955b141c3274aa3892a3d646f584ca83870c2488787b92196070a1efc36d0c3d0c4e1ef83e686230c4418980d4953b0bdc13a42798a2e187413c84ba9537187426385aa952f164425f483f826210fa0acc159107d283e180823b0d090e6e2d485ab073617ca24fc49f141d29b6237904c94b714442ad4a59814e14640cc400d8cc6077c006426b8a3209aa528d0cb05c128d606080d103c5101e51a8a510812101c5d94a519ad610345db4a35977235f42058d6c83db0bfc0f64a2f9e1a09ba511c25511fd23ce1808270802b0054479443f802a10fa2d1c0150b45168600a85a091a300544684591802a1642224c015089109e600a8278834300540d043db802a0f6a1adc01506b5286600a8a50941f005452c49f5802a39fa4f4c01519b5279e00a91cc93c700547b747f5802a1fd24efc01522fd0ade00a82b6831f00540c7442f802a10ba4ecc01522291ace00a86b293a300545c849c7802a2b0a443c015202d214e00a8a5a88f3005423c4849802a3efa422c015208920ae00a8ef28ff300547f447f3802a3e4a24dc0151ab9108600a8f8883b300540ec40d5802a0352018c01500610db600a849a85770734190426b85fe029c6f6819b07de10820f6c5dd014e09d20c3c2f91fcd03365a388871071032e72685428193091c28c80a701920d3c1ac8f768193005417c86b300620ba489140bb802a33247e082470b4102b62ec81ec80d306d40bb81e280cf0db472b406581f637fa031c0ff1ddd005600a806700ca0c241704059961a2bf41118b20804714247f7402193ea306200fc145027e2f6a00ac015105645c42e582e4802b42748448015019202ec00f81e30a260bfc7e2854b1b59007e0348063003e09ac03282b1159e2b8a00fc01500d245c400f8021015a04dc02c802318323b143d682e480b301a402c90a4815b019c03291af18a9008600a806904d60ac409f814722e2019461f87f305c90056034826b019602ec032806305761fe41558acf002a2b8c61f813f193d0056034826b0ff20aac05d80cb05760324031802103c600543b081870046092c551402380d2019c011813f19de0894686402380ce019462382251895005606480bb03c60be456e91710ff202ec06582bb019a01940318023002a00841728ed51e7e176405683fd049617c44298bd9154520ae0108015105601a403380630176032c15d820d0fd520ae033806300d2032c05d82c322e209ac03282b105ca1fcc424882b22551fce06480bb03d61eb40f147dda12216aa034c84500b201a43ee85cb0fe501a642287f3215e01a403183e906ea0fac05d80cd0cfe122a422d1710c5a0b9241ec2ff014e177413b47ad85fe176c79f431f8f5a0c7a415d09f212d1f5e2f0860084d709ac84e45af845e2c3a135c82b00d201947e290910a3609ac109884484d709ac86a883c84d701a403387d70b5e16c413549bd83b636aa14cc055053126d62ec837d0a2a2ab2428c5cb06f218e4321864510a126ce2e590d3112126be2b481f30b0105960b2816902ce2fda0b2c00102ca2e3a2fcc5f90bfe35824b8c2f704ed257e1ef828a923301f40418b7c920b13dc22e90c6863b178c18e468585ee0baa21fd09111a1025621f840908ee1a1404a48f3893612fa468c8191ff1231e321855a8b47187c2d0c4a5094600c22cecd870bfa35221efc0491c0602fc7fe83df03e6168c2ce85a1233d168e463823d0b45231e0248e03017e217c7fe45a38092380c05f8ffd07be07cc2d1919e87bf0f7c46348cb92160abc49348c7918e012405c8e02918f231c0f98063208a426c2d08f18918f07cc03188c7044203142ba901a918f0f4c63048139eae034c40947578a0e197c24e85250eae1332462c55b03761542276c55f0bc213b2454c13f19952256312811d0a8d223e30e90cf21f613fa43ac5cb0c7d) (q (ReplayFast.packedGroup 6 0x311e2f283a88483184c1204bed847e022c0448c6511391c0e3818cc3199a17f4650428f848e0a3a5bfc74910891a3617f868c956b059463c816516fe2fb22ccc5db201208842cc80bf156930fe27084bc987318742b38b0a91b710d4018820b1091235646d88d496172c2c01847498262452c3a48220985f176c105838321d512f62ed8569041216121b6c61d1f4a0db20d8c1b109792a3628e8e4510290aa615487b8934f079c4d38a8c98571794315851b1c5d2f5e1be8bd698530de40954c2386e230da608c765011a1b2412e4c0f86fa2d02129c2531a6d302e2db85e5180f403c4404ad195a22c6a546c5ed0c462da45464c038afe160402b88d0934f188c31288c3134d2ff631186251db52fee47d811d14d52fd6534811d11f12fbe08e893e97ab263c08e88ba865f124c19747d58faa170a39acd5300520d741f7873496db027c0804afd96da1212336c0010cda0954608437f8bc628f21a0c6430c960d02033c067110e0dfc09084c0954702445ea8d4504a2358a2b9c0f9087515b605382ff0a322a142b6819888f311e403a456d820e3e8224cd0e71f42436a23cc0f91ca50fde06a847907ed00b60168572851f15b414740678932019a2d9c49515f90a7e2e3829e835b171c2d940b7835a02da343c68715452b8618a8ae08193022406441af82c606ba5eecbd105c12e5e156853880bb198c02e8309172e1ee257ac35f15e9212e2f2903887bf15940378fa507be2f723e2c2ff0f890e961d2884a97d704c42508992961704c42284aad955a16f204ac0df01292bee287888516092a9651a8aa495cf2b9c5858afa9637187458d91b497c718742284371892a0dc48a680a9870602a25eec28f160d0f7e12383de960b2fc435b849503622c125edc37b06d61aca5ecc2af23892f5e28b806f1636444a5e3c5c7214d2ede07b8276976711b48a889b8976333dc597822f1a912eae2ed8276955b402410d8a2e94a3294483b4949a0122522465c66315590c9685c832505d5008e01188ca9753253426c893e936b026406a41fb83f6278c06282208b47278c2d14523936a148c1394b9d9ce2388c13945238a463d5a025c04b1c0a46825cbc26300192c7e4578937011e242a585cae71616088c58f40238562008a5c8c5b714f5008e156896c802b008c00a4b8f88fe0e4a432c8650c0d2e2e4298e0a970b178480e4b81817201d25bec3f119a5236e239846d11b50d6e5f19098839700c41ad8105099900de01b81ca96f719b45fe48b783aa073445b4b7583aa032a59dcb3b16ea075447a4b77a2762dcc19e4b759676234a5b9c0cf049643da5b8ca3d143e0fc45184b6f918a078c2ad41e983d242fa5b6d0ef08712dae0dc919096d3178c8384b67803a00bc04585a307fd02ae055826e967b37045b34b3b839e07345084b39898e0b7a425c08b010a101c4254aa58a56154a2c5c25303490f2e2f6826c877f023c12e43bb844a34ba1c5cb3b07760f2c1df83c5167106466e581910716162a24fcf19093e00c254fca9f154a30a259dc3bb16760f041dc8b4c96772cf41e38d9a926b11cc236893487772cec5b483bb077a2d3a5b4cb49078636ca5b3ca1f08de28da360c6c112612d9668d813f18992cee6cf8d9907922cea2d7c5af21462bfc1148cee8b5f34342d78cd480432d94114802096cb303409b8c4e96c702fc06781e495a7097c7c8458b83222b4a1d2c58b074a2e2c5964b6186fa12122fcc5f91b7e357c2fe8db296bf24dc1f88946874b42cc1d28b2896bb35ec690858f1b152d6e85d82de950743142a147c58a1a36b2054c9e320a5005654187c506fa14542ec910321b6013c00a91cb0152030407984031c612d664628f3084f309e48294b57811202148104b558a1a056c77e426b902a2ddc088826a968b0224042827480470df40114b418bb243048db4b3f84861b024b4c1cf12d12cde2bd8d5280cb20f403281ec8c4319943104b3580f2416c82884809637048408f89e295eb01b481a48c3839a230a0c7c0d3031d2b0e2b28ac2817740dc05d49bd85f626f21edc02707b503a60748af4909316fc42446b18b8e40fa25ac6630d610c4e25a8312945715b451541878a1a061a369c0fd0da519ae016866a8b7f159c2df491980fe24622d3c62522a510ce0168432831f031c0c742918522169a003c1a7000d0636077818c95eb110479e45bb8b761b024f3caf513cd230e0ea88c2870b187c1a884b5070917ee2f187650f2e3a9430145f98bf217ea135c35d04d52c66321864704dd2c5628b88848f3f39841ce829f1eea1e7a588c901055e247a14fce61207e0a7c74c4b0f839e150a586c15700612bce0af913a8fbb0e743ee4add8f0a1e5c3a08f9888930df42244ab595ba09ba54bc50f1c3129be2f180e288b3159422c49b581e6442a4a7c125000125160ef81fc8fcb305447e462d85fe36b22dfc36f239d16f68048b0e8b672ad483d457d8062278c40c45738942453222cc37d239d112628b85b10bb226d48db811f152d096628986631c69090e12c82430a1e221424a901f08b1090e2df82590c5a16c41218459162a112426f81190afa17b44a283011622361c61d82e5024a198c00682fd0cce1ac42898dad1d362c3432782e10ae613241f4457d84862c54224811909be16cc78c85ed129e3e842be45b384862c54224811909be) (ReplayFast.packedGroup 6 0xd240778c95034e03c468480610662346422183c501ae02cc68184b7103d02ce68b80f101da0cc468c80bf016600dc1328f9c806f2c247e1803719a102ce1a483311a32110c1e290b0813f03c468483311a32110c1e280d7013e19dc33e86f90e4602cc23b85fd0686101422f8d20813f03c468483311a32110c1e280d70182027c23b85fd080a3484140ca8916ce117a133d0a91a2502ce1e283311a32110c1c6409f81de325403083311a32110c1e287210e3a3a1c04f8cad000d027e0788d0901da2c241988d1901820a0413d8d211a06027c1fe88070686099c3b885890689027e0788d0904f6340c1408d2101da2c241988d19013e108c14d8d131f8602ca207c40f093113be0b38c808933342407d80f7192a12361958b08881f0cc468c85fd0bfe34842078d1e801f2c2401a805b1a1201f41988d1908860f1406b8409012a11dc128871d1a0620940078c8105d234421e2c3311a32346c1e383b9075a0f145848d131a2a347c07b8d511a1217f4690439f98120e7c68b4465866217f468c440f818202fc7974403899234521cfc16302ce320408384fa87030a6c681433181f22c2407e8c950657051c68d43238b4241f401841ed8412082c2d140a381460e0421c41db8aca25ca0ebc8a5022a2442032c55f170900a60148a8505fe2964083806503da43c47d5406580522a1417f8a59020e021c03281ef06de41846f6406580522a1417f8a59020e021c032915d13c601bc1b780c9848e00c2032c2ff0052056c52c402980520bfc2ed8df1014e176c8168029073e076c6a981d700ca15d463090470192187a032c1d700c9076e17f85db1f06420c2a580ba8053075c8b381d720ca00a419585bf03b500a601480fd081d076e28c88410646075c83281db08050cae0eb85cb217e2cdc032432383ae07bc03241db83ae12942f786d30376354c232861f0aea20f20ebc48d06460cac2bd8ded1aa6114c19881db03ae0adc06a8245208d0cc619583230af637b4104820b05fe2a1452c81070b7241ba195c48d0a3220f45eb832b150a0bfc52c8107014e14642ed815b09310cae2ed83308647123428c82ff0bb610d42df88db064600645eb85870c9e1acc195856c891b022c05c80c72052103a191c5bf05fe236c1918a85020e2962191c5bf041610d428c85db0645103e0148ded06ea1232191c3230d650e3e4f284ef071e2fd447c8a690c46103c3a9836514fe02443cb86150daa283c32c4621829e41da277cab1144e29542778a7b08de1b2c50a838f11f20744720851b0a3a414c53a8509111d13be1c78afa881f25443658a15071e23e44cf82ab0576267c4f28203071e23e437486d722a90e3e1c78a7b09de295423788f303fa225c11d8a270bb629fc365840f0c4229d2207c78d0e320fc420787911fad23ce3658a15071e07f44a882b113ca080444b823b144e29fc13887530c821e1418086e90dbe1d0419082d105960724088861909662a1453c85d6912f1b2c4f28897142a23cc8e148978d9632ac50a44ef871e1b2c8b3438f93ca0e3c18082f905d608ec176814f1ed229d431286410f0a1b7c3988c8709de195444b86d514fd321e30d8493059a2d0c534438f8d962854312851305f2321c53a815b182a267c78181c9211e0e3c08880bb1947383c30a86250a363a0a643cc8719462952655c2b112a1328e53f8c9f87e20c72643c6250d96285460a899f0c63189478182710c82072415286df150a18c441e46d98c461b62513c62513c9225e0888d2717e229a236dc20322dd1b56312901d0c32383a365c9e50f721b2c123824506121b5411082da8dab189453f82690f7208ec887830905ea252417081bd0daa080436d816112e602442ae901c8db71b2c2ed87b9048e09a453f8309112e46e412c8a75190e29ec8178a548dab1b541348c9f05a11b563dc86cb048e09a411d910f029e29fc44b86db0daa1d543988a4b0aba15f482989731f6629a453a8a2714a9327e44b8115023223e45348ad195a2414a365ca7f0f7208ec4cf895113ca0ab410182570d961b1c71e87411b6e327630c8a4a9933144c331862c992f3c5403c46f39a5e35641148b4887230d1c20583910de6024a087c61d021d2dee4d681d513b919b63368b7a9927006c7a64c8d93c6473a645d08714a92efe67d8d4d04aa2efa643d15d190d1cf60e7851d0e79321e2ec89e31d961aca51dc5e5147531fe5838338989730546418dd89703090c3924ae181c23a7a467c017170107be10582090061004e0f78223002609f4108422b8c8608aa113c227163d12064679051090219245644ad9833a06640839192957b133c268849d1c35233e3258ac89057233c57081cf1419200e4158803184d20ae0a1814715790e2e3238643057a3b04415827483230e2c7ae81908a8f189410185468c1317043044acd8cc6312a560cdd91d46151255fc6250a8d137e27284df12752ace26181f68f0f3c947d5441b88362afa31acad915821e1c31a8acc8f0f2b043c38ab298fb0ac4156896498df0ac44594c6181a63b7262fc0790a7603d48cc492f88ca033c757431b923a0c6c4974bb79ce22edc03c4c5980f203e48c24c55a0ca42fa628cb7302c244ea627c6430c6e161a625c5d91ba51206738848100f131265fb8aeb026e31020dac05b00c22caa0cdc6470c8a00240cd81b52321))) (q (q (ReplayFast.packedGroup 6 0xfac1ba8041219e16043a68fab00760fac33f83e906ea18e43218041099612741bd86610c8e433c01f8f9f0b02134400490cb1c4d01061f4837b06ea0fac22b848b01722af442289e3098a07dc2c0403b807618e43228041093a13fc1f788211f6206f4085814f23aa0e741cb83990cfe214432186610c7e0b5c16a89730aba15a44f188450bda0ff462788db0132164435a804f057a03540f583ed00120a8c23389a7047601c43208fd70d52252c4568ea92291010631c803b072e191c31f867f21da0104263813102660b5482582ed108a058402d8c4e808318e432390ed0c863824020801b1805016e0f781fc808318e432386430cc219fc2668e090942160401f8e271d6e07f487a403f96ae2c4a01dc03b0986132431c8661007e0104029804907da1b4c31a40418c72130c01d803f07321914428867f00d201040308fab005219ac70d8eeb0f95010631c8661007601a43218647072e130c01f857f156613241ce867f10a2191402d899322b207b4087815915aa079c0208f1307ae18d2038c7a7075216dc2ef406980762acc106405b8186070408780308083049410680410112402401882e105d2043a020cb9d0a460fb201fc5750c3d00ee26184c9073218e432386450c862144330867f0b0e0fec1e9837b007600fc2098532807f079c8928de50c6900ee1e886390c86198426184c9079e0f4c7c2834b08c21f4401f837506f2016c01d804100622fac63882e1019e46aa02dc5750f0d010601d89d8807f0f4431c86610fa2191c3228643098613241a58e5d03822b544c9832303ee00ee2b486e4806f02fc14a91c6801f11541ea8e14800f001c0388c95001e346401d8b091a362d940db803f006e07ac72788f7092a063c85f403780e232540078d1900762c245b28d1b028a302401f8007020a1de40c48df100b6058c0208da70a9234742a78c81006e2e7c01a80d921ce3e8468983911a2e106c1c9405b8a9a153c2a48c37092a109c0c782068083373c034403f801e3464003804108fa0b6c01f8087062100fe01f8d0900e2325401d8b0916ca06dc0078d19008211f400382db0fe6340c13d85491a3a14d468d8145181200dc5cf80d900b632046d380b71a2e10cc5c7404185b601c464a803b1612346c0a28c09000e2d940db81e502ee32040c5816303d6041401b8b9f006a03640078d19061e27d47878d171bd2347434383911f42344a01dc00f1a3201c464a803b0a92347468d80731a26024c1f083d71a3e34548c486fb0dea396c7828c090082334201dc071192a00ec72d8c0880c304940918109097100ee0388c951a3604e46268dcf233900de0388c951ce200da007c00f1ce2003c0388c95006f2c240308c0916ca013475d400f807e00ec6898b9f000e34242f48b09006a02540b18d1b078e05146048097006e003a04bc4330696345c7c08d14806f01c464a8095000e00ec68985e91612346c0a28c0916ca062408283c702c62e7c01a809707a234547c08d170626022c68a84cb0b2200dc20285e6812f34245cf857b0aee33447e182771445025601d8d13000e17a45848d1b16ca05148de8c088077001c01d83a3077a01e4584403b807600fe0388c951e8a0b6a01dc03f161234245cf803b081a1a0c3b580dd0bfa09341288cd10702348201dcb0906ba3a1c33d86c31f8600ec6048053012a1b1468a8b65098e41ba04acc09020a2d9201fcb9f081a00fc04a80170092011c6688c090166025c6848cf901ba1ab4341801122f5025e206803f00e2325404b80d70dee0da42548d1a81af103406f8071192a1a0c3908d9508ee058c0b4853502f63202059c00700f20f6468d83611a29027e34b814c812f11142218d21085e3472038c00706562c240388c4d026a3bac6044095800e380a038c0711812050c68d4093800e01e2038c32b1612001c0384061961200ee0a28d1a800f346c01d8b09000e2e7c07781471929001e01d8b091a36001c1988d1900c2344c5b283610805018604980b90182001c05f8061192a1fe401d8b091a360cc468c8b65028a302408284c9098a0d442c880371a29024e2028095000d0186246803b8076345468d80f5192a001c09e84c9189900ee0768b9f1a36001c1988d19012e344c01d84050812179c68b403b8662346422080f5192a346c00383c501d21c8438f8e870e161a0479580ed173e03d464a803b1812035c05e809300c2058c0b384e9067a320204bc0f5192a03b45cf83311a32103410f80e8806f342466880371d6a037204ac3311a32102468b840d0bce344a030c0d7017a00ec04983f3073d001e1988d191a3a001c29b8d1a801f17fc68f40078662346468e8443078a103c68a809f173e001c64a80f501f62c24684803500c2345c204800f012a0a9c618406181ea2c2401a80fb1a1202cc1988d1908860f1406b806108ee30c438f8fc30d021dac1268251070101861988d19018210142068266800f01f403083311a32110c1e280d70182025c003871d08ee1014204840d04ce345a04bc0b30662346422183c506562c2407b8d0904fe09ec6888d03034e1c8438f8e870d02025c8c08d16812f0cc468c80d7017e099406e8cd11f3a093417484ef012d0996202840d08be0d3468941a7878a0cc468c80d7018211dc20284090502345a059cd2108ca126204fc40f1a2a347404f8d1d1a2e) (ReplayFast.packedGroup 6 0x3f7c0008119127d018e0088045000e00ec3588243071e163c2c6803f109e08b45958b33073237d202fc0452296002c02d8011160207bc71282da80a301148a5800b00b600fc3588011160207bc121803b1216001c1c7858f0b1a01445958b1716660e641288df5163901460088045000e00ec3588243071e16341d1805f0bda34f2027cb3903ed004601a8045000e00fc1d18b3100c600445de805f1a7500d601f80450016016c8a5804f13c62c4c10681f705be131c1f5805107d10046031803f16620114358800b00b6001c1d181f51d722dfc5de8d71006a1b0c5698eed0cee19e46a58d7f1cea1bd413e8217042200441b1840521f631ec04b406380c6011401f884f00b6002c034843503ee0b6c77484c705263d4407f83ea80d3016c022914b0d62002c034820b18722c4a034c0450d62016c5bf8d71007e213c005820d1dd2014c6fa8fdf184a362c5b484a91b09018e02282de80b70114003803f010e022403d8085011608fc5de8b311a7635fc64280d90506016c0318c5b1b1606a4081844a80bf31a4361405b807e0114358805b000e022411f8d3b05062cc40428bbd01b2021c642808b1afe017c01d8063012e2fb42648d851b12139405b4063818e031402286b10be9016e045823f018e02243f78893109e37d46324045807e0e8c0228589073a06d402d808701120214045823f177a2cc469d8d7f1af2321406c91a5088e1bfc74386951d1a316c16c8d6703560a1202dc0450aca002c0f9803f1e320e74422829f07cd011600581f3007e00ec80390091ffa03140318069026215f4027805304163f7c02282431236242c02d893e80d3002c01f8ffd018a07cc5bf8be30afe176c748812e80c7002c01f8ffd018a07cc5bf80630afe176c748812f0c3e131c1f44063801600fc7fe80c503e600ec61c8053008a090c2db838e80b704640008c1304a2305a022cb31184a05146c2400b87f62cfc01d800b12a61e7c1c7805b0b0e1924442893f008a2d7c8248755083d01161fd8b3f0076002c02d85870c92221449f85830ad218740229125029e116c59f8b1f115e207448d405b80760fec59f800b0f3e0e3c022890b126e0d741bc893f0c46016c03188af221a0fbc7b68a6d1299018e24e850d02b6449202dc93706ba254c2f0855f1216251c0388b5f092613b4227808d163e412428d814f0eb21d7c3ae87290de21c64258875b022225340c9866703922d1c493404b9802305c1178aba80171e7c59f803f0076002c24e80910bda09b45e8804a80172cfc01d8091007e002c2f6804a80170fec59f803b071e0114005803f1d9e3ba46fa826d1dde0a4403180fb0c861924442855b17fa16dc034404b8096016c5a9822f1a01016e11a82311605012e6b18b27046633ca022c03b07f62cfc005803f086a0bdc83f8cd70bb60d741bd8379108a15742b2838f0b7a012c046805b015619ac022807192a624dc5af85e10e26174202dc08d047609843f58953126e44b43ae8719082a105c1f78b5f08de3db44a6404b8bb610d417b8cd70aca16f459f855d04ea08ec022893f0c46254c5c2838e808b02441e5403f807600fc59f804500170224042800b0bb62a72005c23f010a0224808800b10150116038804506f638141e9803f007617a407b82e501ae016c32186490c96012c19f82d515790116038803b05ca00fc2c38649110a0fec83f804500762cfc5e3864b0c86160c2b4807101be380c77580ed064e0bac00c8d3100e503b61c7819d0e12000458f80ed057e0a5404885b7187903b6184833e81bf15a42b38b3f017e030407c80f701ea092c1fe804515b204943848a9f0cda2612039cb73128a31447b68ba080e300fc59f803b00e6037c2c18587178e41fc2b4909b178642ec0cf807081bf01cc738803f07f62cfc01d83dd06f617a407b80f5012a30b406f86430c920d042ad80231a8e339c69a858b1759037e2c090c3135e30e204ac2f7175501ce738803f07f62cfc01d86b1000e0e3c0398e030bd2160c2c3907f0c92192c4428047012a2b6406f8cf912a624fc485891b0bc204645df8e390cd9037e4a282bc812b1c240008c01044e3092039c38f017e030407c80f70be233e4059893707a643ec20340698f161d5463a81a5180e254c5af9048807f01a40248e030172278c076857f0c9222143258643162602fc7ce8c8d12be1ac406085f101f23c147118e710076037c2ad8ad9007e18a42fc8be909bd00fe0488073007e36e2039c1a5154601cc237809481bf01a40248e030172278c076857f0c92221432180bf12be1ac406085f101f23c14711803b071e156c06f40ed80d2012470180b9108a07d43dc803b0092380c17283d312be1ac478a80b301d32cfc1c740df834617e206bc025005620fa059c007012f12ac5ae409597222532049c5e51d1d01ce2db893680d3257c034914a80e302440118d4c80d3257c01d813105c2010618482e4807f17b4121838f012216dc58f8ba917a500ee01d88c7007618e4321863f0cfe00fc034895f008214b2034c5871d3e16041bd81fa807f00ec33f86390c8600fc0349091157a17a42bf40698cfe214431c8643007e464c3588661233a39c4004805b0092388c7018f1501f21c0c0f887fd105616dc2f185f9028630f202dc5870b020dec2f480b913c500fe01d86390c862144330867f07d2)) (q (ReplayFast.packedGroup 6 0x2cc2878515017230bc58540b98bb6005c05c80c7119e2d1431784870aea0e92059c2f7092a407c82985690ace176c1488c2f01662c2c8d68b568167125480f84510262414c2b48567052217346178b0b03f618bc3de884110ee031405942918bb60a4417b849520a6407c2ba8b45042d09f613e8122852312547ac87cd1fba217432486450c7a18e48298c930ae206c417b901f136616f43b982d514a10a16018911102450a0e01b88c3039e22f2112cb3f03ce0b9459d8007194a323c5728ca7170e089420589368503407c0b4c131005605a4437427d84fa0de4092427d826204941be8ac3070908762b2856904160b9461c41ad86f60e742e38565073500fe1ce81ad0b8e36a4463836b06f6087401f8e11108a3e1405c848a84f7080c5244279873210fa0c5c511042617640c5426d824a39c472d8ad884d7138c2398b0e84cf12746e34265839e1eaa113c227146613645124261966a1924034425f98ee2202121c20d1c6d0086015811f16ed007e00f90a11645007e00f8020846b0114156830c84672bc44548c44846322dc4b488b2845f3b0c8288fdc80c3046436c401586fa0054160805300c21302116c5c501f1089e27184dd009d075e0eb81170232227a10fc5130c59028e28c80a280cf145c03341fb8aca07ea0a8c1a902a1085e1bc83708423138c57a420d865a0c92103cc370b6507c655583de835b06b45e3405d83be0c243dc805d001a42e41248f67234507b608a914881f315942ed843501f2127a0e9c5c5214d011648781ed123a081c180862503e21f843ed87df008a0c0c18282f9096624ac8b082eb029e1d4c3c2878d0cd21ba4398872d1c7a0834494811900723e3c89382cd058e0b4429083470592010c0e98688841b144c7ac84950d6e0832022c1ed123a081c18081f10fc224b40ea82f9096624ac17580450a2e3d6424a84bb024208361a89003110d0116496890f125201143ea4207840e24b40de81f10fc208344948e4f123a075413c831a841b243c103892d037a046426c82111256083428d8e4f123a075481388688423243c0de85c30e5e393c3788e47123908365ef81f0840f06f46a7820705c62472103c1f105f206f40f8867f0a26317c103890f0c4a299c176820d10063c0a106c1f1037a243c289865f02220cec6518554840f06f46a781f10a260b541038111041a243c0f88513037a197c3f0831119463682106c52b06a6135a103c1bd0cfe07c42898c5f121e189431a81c91e0507c648781ed123a228c103892d022a1894407814f03da24744518115039a18947819147060207c40ba4207840e24a428781bd0cfe125458291bf1c26133a103c1ed1146045c311891d039a243c7819147040a0c040ba814f03e3169c83b88fe83db393c0de41e59fa6191431c41bd9262090c36041b585f243b4586913a835727cc1578978834f047444a86d904020d748db41a58406417a0d1c1d50d15017e24a8bf10d6e199c70f84cc806f038c01b805f0912069202fc1a3006e0bec4ee85e1122a16dc02f89e10cc20b8c2f6862b152a1d4c2fd405f93ba16ec48a40379356038c48a82b11702278401d805f13ba038c4d5891505622e044f085c50aca178c0d389c5103626e45d984850b82356c6dc8ec118c200dc2f941a7834e2452028c7270e6601420d3c1a700be27742e08da91371069e07185e3034617744d5805f13ba206c0d387250c0608544f08765060239a417b82eb0476091c525855d0b8a300a0d3cfd51355017e02f85b71229017e02f81a5967e278202fc1a3034a013c31181a71e3e0c04071805f0d09069e3cb81a51a5a013a0d2c851137206943cd867110962ac44e241a58346421c28d82f701c6157c7cc87590ea21abc1c38e2c83472cfc4f081a31c9e26aa0d1ca6f12ba24540d189dd0b6e03340fe88c28347245459f89e10346170401d89b8834725745378915167e27842e28315057a0ab45488c06833f18943c6419389f2187a0c7c5bf11b5062e82d807922be15ca0c4c2ad04061afc6db417f856218220bdc5e1134105a61728b5a82cf107445e4161822a23d201dc5cb0075056628e8ee0825f19047fd86f108ce0c84087c1c92331042e28885ac82130bdc7cc4107823a1b6207dca5f09ba28c207ccf870b0103b658b8d35045e337206fc5670b0903666a68cfb045e2cca062c0c5018e17da06bc9830bd62602064c249226d02de0158af281570bdc13b8b19014a032204bc08f077e05cc35386ce81131c244a74087a0b62b62042c4fd1b8d01c617a824506160bba031c4831ca5016e026810702fe048a028c49304d5013e4e6805114c201c44fe893b009e0c04849404f80a22984027898905ee189403182ea80a3013c4c485db00a2219c80f87a31d3e0d3c02d81ef04be043470e406985162eda02dc06900a2013c4c488670bb6171402d406980d2298402885e5127619844fe82b10b6e013c4c4909306021a1480485ed05b618dc6b1406980d2013c4c48867005a0824039c20b0af901c6727805080d32244028406394c6017e11d806480b715941048c02809f013c028cb3f14c9013e0278e4f13f9013e12681fd11c207345a386e90ea618944e64045925a13644944035855e0ab44864011808a1ac4005803b2296001c02d80350022090c580838f0b1e017c031891b00a22ed4027803100a6) (ReplayFast.packedGroup 6 0x9bc501891f1fa22802137c0eb13fe1714419891f057a259424b81b301d627fc6a580110b8227aa0d9c5650c3e17140d985ab0b52118c7498a9b05c106ce2b2861f05a62e4c4b7810d0c962b843d140eb8bca03ac4b2891f0e02302a075c2f701d63fc43cb87990f3639a43a88671140206cc15285db167e280c31585890abe44b42f6823b04e609bc48f85b70ad6164c3eb822904fe27ac82d83ad16a109fe2ed85cb173a2d4a075c2f7140206cc13f80ea836701fc48f40eb860228042af86850476174c3aa879b210e06cc18386e31cd21d9441880eb0c0216dc48f40eb81d6110c14942a39c1e186c22642a186da0a3e104828e853f0a2c8af8584835b06b481d429b8bb2441a000c0010ce90a560008688852700043474287800239ea142c045040626fa008c5c70021096e2f189a0844b1adc13e42078c4a17048b141fb839e073450241e998be1934034418794e22014505417190e20b3c4b3416d88e6275209fc1191b9904ae0e889fa8177094412a8ce0814f17844a940a597de246a04cc1d5009d020e2f188fa810316c407c407f8b6e25fa028c0510e6a1d147db407d93922324047896080f708cc09e814715b500f619381e680032cfc0fd8001007a01ec08a880c80f7000403f807d02e607ec01e9147101900f601e807b0fee01ec000803d00fe01f40e6811502da1a9c37790ab0f9d01ee000807d01020abc7d486cd0dda0aea000c0010f5e00040fd87b30c4a00f469487a8807b01ec01e8099014a0a4c439807f010601f47c7873b0d523e9c01b40a5807a0264053875f0d5207ec05d80a5106902ee053875d0e721d0403f808309e6183c3c240a7807a020c04080a70baa01fc04188791f1e010443540a78e6204ac32f85db050a3eb4287822510d5026603d8001010602043e080990e6e1d542ea87c8813304ac32f803d00021efc03f80831f1e1eec28787ec80f7000404c87c9000200f403d87be813300f403f808301323e5434f86a90e6213c440b86250c81026601e81fb00fe020c406883509e21cec35481ec80f7020c162403d8256000417b803d00f6026405388890a0e1f4c86f40a785ee04ac0008083010217543af86a9014a1f0432f82a0814b01fc03e81cd02e10266052813f01321eda052c7c910c23e547c68f9a8133020c0408f950d4a1aa43aa80a680f700f40fd8843105e07ec000812b027e1d5c41d403d83f6020c040803d108617543aa8715101900f624e8099007a146c095850b05ee177486f800101060204052842b0ba900f6095850b00020bdc2ee90df09fe14040ae807b013200f4052c7c9111207447ca869f0d521a9c6e4874f0dde195c2478540813318ac0ed825a80f7142c00082f70256177486f808300f6194c18e87c9111207447258f9480f7142c280815d09fe04ac00082f70bba437c01e87c911123e54354874f007609ac42a403d87f2142c17b85dd00f6020c04085d51f9a178c73483010eca279c052803d06ee026421d83f708ce09148828604807b04ac00082f70bba437c05281fb00fa3bec23381e9007a181418b8b94800302ec363874100020a1a05dc001017620240fd8fed108d02ee000807f00fa0204103815b113602ec5bc89190d72178c5c140bb840e061c17b807b0142026c05d85270a5203541229136840f000443e82070e6e1d54143c89b050b020c04085d4844b188c3c24207800201fc0418f8f008221b20c3c001104e22340c3887d0c4a377403f808309e1061e00080830102226c0c386e91cd217520c3c00109660c040fd88471c8e2232000c1fb040e00040fe40a78bae183432040018052061c14280a700fa08940008083052a41941438b8c852b029c03e8083123202045d382e9178205540c38294850f020c03e8f34844b061c053808300fa02041128ba712320ba40aa8bc1050e0a5603e808301022e9c7698533179a19545e54287814e24640c1808300fa061c19d8081174e0ba40ab8245048e01ec14386b302421f4c630868c850f01f4041807b003a206450c835704b617b45e28221174508961428187814e0bfc286815b03324194020802900f6061c0ad89190fa6439c26d850d05fe056c0cc81870bde3eac13b849b20ed029e11280a700fe020c040829501060a1c42c82c510c1089628682250142029c14d80bb1dfa241430f429b80f6141425284a3016508960ad807f010602041128295911221cc2ea875d0e723e3c149c041009d08960538225050f0a1c09f8878850f01fc04184f10e6e1c5c7cd4285a0c21002112c08310c20b140ad8858843b0be479f420785f21f4c79f41fb9c9e04aa09fc08300fa02047f08f968257209c31280830102208c44d40c783aa3fd2062c30b16c6421200bc0170f01030e1ad8c488173315c596813f1b0100960138025050902ce68780308083010405985db05ee2d140618131015202e2061d05300822b0a05cc29121d502ce82980b30ace125480f829105ca09a455581ee8083414c24a901f05220bdc7ef8379025622148bb87cd0c8a01047648993040e133406181bb17ba0cfc10e404186f21f348bb80b320a615a424a901f0bb60a4417b85bd00822942059d0530ad2125480f829105ee02cc1b98fdf06f204ac8bb87cd08a200441438131232a048c2b88599009a373c11240b3a0a6159c2b48495203e0a4417b84510262)))) (q (q (q (ReplayFast.packedGroup 6 0x44dc87b8a38821717044a340e188da007a047cb3f011e007c086821301c103ee0e68f03212a1ed2070c9db0346282c4778115039a165432086f104321ed45a383010c42265a047c11b0216068c59f8a0b039a038408a808f04022004168408f8346042c59f811b14160734070811501f616540978a4d228e05d4046808f132e176c17b8a7704ea1e14707823b0e823272097c3a3181d04ae763869c81c303ec070811117e20432070c10b13b6189c27381a3135218cc3be869b02360734070814c81f7046c08581a3035e03ec4d489db039a189c27386330eea1df4350869b0f12052c0d481031e42054a07dc11b035e042c1d181a3167e282c07d8a5f039a04fc34b870c8237042c46088ef09ce046c0d590c911bd046e0868bf1044a30da085c10d021604ac47581a3119a046c1d188a7160a0ac409281ab11be13742f28c19231a30ea095c77f0219042e086810b0a1e04ac0868bf10217046c085893909ba06fa085c12502360454086865f0746068c036801909ba09bc0e690ab0562170437482b50dae28fc168810b0406261a00ccac720b601dc03c8d9d18b205ac00c80bd2381046e086891300da19fc2d881a3135223040e690ab05621bac15a86991386144408d8bf1025708947ac411b939606bc26e814c8227138c0b6410d967e043447488ed11de068c46688c10bc6229c1588fcb087a1bb446f867121c2214400f410d83462cfc095812f0226282c4b3810d0602282431281a30bc61e4c30a8365008209ba089cb3f0256044c4c88a71025e1894086830122e62502089c12f0c4a2cfc0d181d1034e44241808305060641dc342814f0476043443d8a770bc61d4c80e87b1030e1e5c30885610ac6046c08982b30a3e0a52086c685048e41dc86585db15560bdc52882dd12923a7c80f87a3021a27a20d3c1d11d56068c0b8412f834626a401b81d1167e276c095895b025e1d4c37490ab122504be3118291139504ae0d181a713b600dc4d481d102562d1c31186ef13961d2c09741a7834618940de87530eca069c0e18a050b96007c1038920838716c409581f11d4d06f6505812b14e1069e31287530e8a1ba40d181bd034e07ec5a341a7834603ac0d38895020e08041ae89b313d906f60fd8b47140a04be428812e836714442ec83948347393c59f81a28357045408c88de8347070c53b82a713b504be135801e81c301b448940c79636159c2b48383036902060278119006d01461dc801e808b1364028401f8102393c07080c70102007c0d581b313de0114512812f0602046410e88d7039a068c4ba9077029e08120d1c1ab010206cc00f821d11ae031c2d38470825f06ac4f7801f03660204097821d11ad04be063862504310116040801f0cfe16c428780c70c4a0114158812e81c3007c3bf8080818f02040d589bb0efe007e063801f035626ec24a9145102203843228b071eb1038606381ab137612bc04040c78356020407080c71c9e27ba0c7d1310dd23f2a070c0e10c4a068c02240e1835628cc063c01f0aca414a028c51d00a1007e0de81ab0102007c51989bb144a28b411385c30e4e1d1472780c713dd007e04084af0c8a01140d98e9f05161e8c02b85650b8a122478c8fab203e0ce442080e1031e2a6c11a82bd003d06f60ed81ab146628940d5843d137506ae0408e4f037a06ac14989f0835706ac0de86250ea61e5c3c28741021106f60d581bd00890a4e02285b70b12318c142c62518a506ae0d58285055e0c542c485ed18c60a4c02242bb843a07f2149c5b7180e0af4549428583560c542f28045046a16dc4ab86250ed107c62f28838835706ac4d189630c4a302c02241bd9346179415882f700fe038a0d9c1bd0356268c0d982b1008906ce2ed81bd1022192c321808101c6178c022807f036626ea0dec1ab037a27c4416864b0c8619246d680810bc6011411a807f036627ba0dec6250f1619043a987550de21e5c0228e9d060206f40f841b3836618f20f8c0810c96190c3248dad0ff625dc5208f99036625d20dec6250c961e2c3668bc90db506ae7278080833b454401b4081967e26fc312829313e61e2c33887550356067442b8a3d037a2dc4824838f008a0ac42f180810c0506f60f888d903560a4c3e2866503e2299c46c41ab852606ac4bc81bd03e2236414989f30c4a30546ec8301050906760f888d9052627cc31286410de21b440148979182a2d1c18081c9033a044455f81bd840606f20cec2f90a3206740468fa9050b08ec8e141f185760a4c4f9804505620a144bc85db05ee43ac51e835d0bc601fc1c781f1020e28a215dc28512f20a4c42b820104122254514836d203e0b942e68c5d0bda28ec6c542858c4a0a4c4f9824d055e04ac51b8285112a14e45148a1f0a1e0df42ec8b4117ca2b5c14989f30c4a0dfc2a24293937e1c54366829312f226fc3dc823b0db60112149ca3d052626fc153c5e30f72010411d87090da90a4e51e82a703fa00a415d829317bd0aee1538a37143e40bc51842a783be198c28982fd0f720c24887800d02ae0174002819d024e006c10f8242852726fc312851b093a1d4c3cb9087203e0e3a13fc935008905860b0803684e71f6432d422d845a0bdc1378b690ea6189437389cf01c60ac403f422d95562cfc898822d13a509be0758b3f140503ae07589ff04de20cc116426f92ca) (ReplayFast.packedGroup 6 0x19c00d837304b6001414889b708ce0df42ec8e3110ba11e471080e482bf1124000401582c6005400040db81221caa000c0db04b6001413a862300020a4414f80e305fe03ea06dc00102be038a021c20304490006021800117c20172021c00100ba12cc18080050522038c31881bc8003038c13a86230086096c32086df000218546db82248003001414882750c46010c12d87530f2e036c3c287310eca1ba41328b470002057e17f8547044900061818301092645840a780391f1e13d432a800081b7001414882750c46305412d4043800a09d4311829101c61d4c37482f7049a010c06d8e9d0449036e00286230522038c3a987650dd2068c398826506020c0c8b0814f00723e3c2908655000242ac1124001862e1814000871107c60182021c275000a0a440d187311b92124c132829f02be0d94083861500860864180830506060bb40a78f8f103a081427a80db0cdd0866311821882c32cfc0b0407d967e01f20bdcb3f02f5020e59f8082814b2cfc05240a7967e029a188cb3f1675022659f8088861f2cfc645430d967e11aa185cb3f163d0c1e59f8bd485ff2cfc5fd42fb967e2cf2011cb3f00450ba659f878285c72cfc3844091967e024216fcb3f156d0b6e59f8c4285b32cfc43142cf967e20a2166cb3f14210b2659f8a44858f2cfc4c242c5967e2722160cb3f14ad0afe59f89f8856b2cfc52942b3967e22ba153cb3f11b90a8659f88ba853f2cfc47d4295967e26c2149cb3f13a50a4659f8a1684eb2cfc535426b967e2272132cb3f1131098659f898e84bf2cfc4ce425d967e25b212dcb3f1341095e59f88d2848f2cfc49b4235967e2582113cb3f121507b659f88c883b72cfc48d41a5967e249a0aecb3f127d011659f88e6800b2cfc071862502ba01740d287b9221e0c240a7804511f604540ed8a7d0cc6375452b81ed0392421413180050f0a383c54b80890e62186c53584f30816041a0f6cb3f01c6443c0a7804511f604548a3816e83b7045439e4045967e038c0ae805d034a326453e804114d6046c022846f14ad057e59f8a6b112a23ea0aec1db167e069417d85db119629f40ae895314ae11bc1c780910b6e1804338871501c5057659f81a501c600a447d85db167e069417d88cb14fa1ee48878245048e053c0af815d12a6045459f850b113a07b4351869904ca007c7bc89b50af9069659f81a514fa0bd44d080e30c4a08941018acd14ae2e5c00688fa844b2cfc4a941a5967e443c0a7853503fa23ec4d080e3022a07b44a981a50d45084659f825a841b17641b780de840f17bc02e41fb855a0ac44b541f180561d220c8c191003d074650e80e2838725cc02e41bd96aa25ca0dac515227906be09091b483572f7c02e41a786be007a0d1c6250f09061e2ed82f70412091c87e87b9155905c655582a1203d054e3ab805c81cb03941f2801e829b2d642ad411b89b2046454640eb8c3a2342073c35f1d7902d62fe8b32802b145400a408f8a16017602e8e4f01ce0534503811b1352007c02e8171140a138c04780eb08e604fc3b280b51411023e073814d106e054c047417182e2039c0a6811b106e308a0b8c05d0cbe023c28980e71242046c00f806d029a281c07584dd0bca31640b6c5ed16a1054e10b87cc829b0174073814d01d6046c00f89210b8215942e289a9011e01b408c808715963c947d58fa103a5021e14f8d9d0c92021a0a6c0e700ba046c00f89210b8217144d4808f08b219fc24286e1140a01b41038b4d12ce044e17f826081cf017408980e7029a00dc3d28912829b039c0a6891300ba054c3bf89d682a70ac42f0808f05f201fa0a6c0e701c504be2da801e821b138c00f40878c96021a073c625062a0174073810d0426007c0978171057a240c03685c1029a261c26e8dbd1646062c4be414d80ba1ffc32f84af042e30da097c10d00ba1eb4047410d81ce043408d801f011e00a40978a470c4a250415885c11b7904be020808f0052046c50d801f0c4a07542718fb914421d1409f8a3e821b017408681138076007a086c991062a05c408940e781ce043208dc03b00b9043612681fd011d039e02e86250426007c07385b10b8a04344a185e50a8904361578625040601b411c87530d75039e33f805c815b050c12f406384060aac3128c4a80bb2cfc02e808f14ee018c52685db015a0964538846f10fe251c0738a1d0ece1c140208a5f021a0e3c0858211003d043602e808f00c629342ed80ad04b229c42378a7701ce28743b18dc90eca39a4084410b8b8e03e2073c94700ba21fc2d885b701f20e3a056c0ad00ba29dc2f18a0b0b2a176c3a987850f2e1d04084838f2186251c2d88c52815b01740478a770bc6282c17f887f0412082c4a382b100fe0e3c2b2849e80bb265c0478a770bc601740068a0b055e370c3058c14801b0c24006405d811e0c04056800d83fa039c006894505f21ee4887820d000a055c02e8a72815b0c0404782f905d60236616910080c7018c1ba801f0216023c01480630bb20df40fe82591416297c3118a770bc615144cb4063811e457401480630ace15a40da406380c617642bf85b10b0a080453b85e3011e00a44cb81fd04b211ec50580ad055e304441c40638bb215fc2d88585040229dc2f1808f0052265c28c82f903fa09640318a0b055e20e43b286c904ba095c046823b0872)) (q (ReplayFast.packedGroup 6 0x234037910f05e208ec03280231bc501963c586cd0235000e00188190191000e0ab814f01aa01c47a480030aba15944f18001012201944cd83ef014503260ab8155029e03540388623000601bc7a482f90216065400686650072435c28d83ef014600c40648853171605e42a9411b852a1b6c0d2410b829e019603781fd04b2000400180d500e2124c311808d05f22f9c03282be81ab01bc063cf49018e414a059cb470599025e01b84d90525023603780b3058e089c04d80971b5209f412e8023011a0c0418c86ed0ce20844301408d85f20bac037809b0119025e03782f90136097411380e9012e424a059c06f0136097411382b1046a0004050c2f904e20c0417682eb029e056c11d8b7c813701bc00640658c46305418082ed05d6053c11d8039013603a4032800081370abc2b286551581025e18082eb20124402039c27d01c23cdc719407180e60964137806f04c2057417c80630525000e0ad8f4900de0be48b28187000602dc12d400380e601c417c81870c9e01bc001805d14ba152c0cc82f105f234fc71d87f305d9000e0398071030e01bc17c81a305e2389c89d83fd049238ec0ec819900061612038c187044a01c2039c06f03f901c605b805c80df01c40378f49000200a417c85e301ce176c03983f10c4a19a43c687851c7a1ce43a085d11bb6185c30c823b1ba20b2c0a7820105de3acc5174073857e091c0af828480e301bc7a482f902b6061c0598dad0cca0864112854b0332026c06a824505e101be64c806f02b6061c0598071137a06f410287f480df3264000802905f201bc28d807305f6025c1f8912f01d243b4085409785b2042c2f180e9061e157c3cb8e69055101ce64c804100520004073807307e20ad408d82c880e73264037802903820be43dc910f21da05c4122815502ae3a5c13a857d08c2115c1058daf0122217c04b406f808200a40a08c3f028201bc07482f90f72443c876815700e6025e17c90ed005200042ed879518fe028404b8276828301bc07485db0f3a40ec10482f9061243b45ed406f85f201bc6d685db0b121ee4876817104d240246e78335066e15f4050868c80df326401481410b1202442f6806f090a0bec2c485cd025e36e2037c6450bb60be4887830921da05c40aa818502fa348c5ed82b70ca20e64867806e828303a43228c990052176c8878185030605f4691865105721e543ce85e9090a0bec47b8b49197e050461940b3830e056c17c8173040e0174045861d06b2176c05981ef0532161204bc263054a178c04b86030eca44c4073417382b6061c13240978b62430a03ec07d02ea443c0ad82b30542151c0f6407d800205d488787b9029e08ec0d98173012e076c13e807c82e71ee411d910f029e05d404b81df03b601f60b181e1046a01f45378173110219c435241e18406084436a41db82c6076c185915683bf08042d8800a812f2afc16281db046a0ab404b40a5814a0aca0bacb4302ea393c17141758cce04440ba41c188ba09aa0cbc29304c2080c0ae417583be0bf43318175067e44a425a81df0a260bf40cb81c10cc61e3c07989de82eb44a425a80f30cc6144c0ef878f2052271a05dc2c5022a0a9a057c0af196a330c1818aea815f02bc18d832715dd02be5748313197102261bc8b6080f701ec1198c7302762d4202fc32d052a0b3c057808903c211fc23d89c700be0a4c17181250582309a044c0e7015e324403e80bb03da1904354817502222fc404440af865a0a5407380af0a223f62057c6630b9e01f42a980af011102ee07380bb00fa0b140e4823503da0cc4826835d0aa6324461b80888663119c2a940bb81ce0cb414a81c90cc608d4288855708ce1e2c33880bb14de1812196c0e7046a07b432086f1039a2d1a00fc3cd003d0cae1c4801e864f0ebc00f432588d2007a191c3ad003d0c8623a801e863b0eac00f431b8762007a18bc3b5003d0c561de801e86270f2400f4303876e007a17fc3c1003d01b6036801e85b70f0c00f42c189ba007a14fc473003d0a6e1d3801e85230f1c00f428f89aa007a13ec5c1003d09d6274853284d713a41ff405d8a020172132c50300b9096e282805c84a713f402e425189ee0172112c52700b90866294805c840b14bc02e41bd8a6201720d5c52500b9056e0ad805c8347128c02e41878a1a01720bfc50900b902de24e805c80ab015413e4021816e00820b8c28f030d03ae28a829a8147176405140e781d60b140bf8565000229bc0b882930386076c16783f10216057c00f9039198e039a0bfc0e905ee03ac16285db0bca00040ed81a3035600dc4658a9700ba05fc14941ab81d216dc25686728347076c2f282db00fd05fe2af83f11336425473540eb85ee000407580e902fe2ac479b417f8ea62b72075c2cf0aca0a3c80f8fb301d5057e2d885b701f203a205dc2ad03b5019e23782c48087146c28e81aa802b189403e8a868027292c6418410800b00140098ba5049e2eba009c0bb04a5001e0098006800b33845cc825119d50006002804100010016033829f002a0b0412d800505220abc0718625008614e2033c0150582096c0028291055e019c18c86ed0ce2057c00f817f0449057e58a800080cf0c0417c82ed02ae00041358ad0802b00041358015053e019c0af830105f21f0c8e180c90c860df47f9415f802a0a7c0af826b0002) (ReplayFast.packedGroup 6 0x2054c0010a26197c62c40a782c6045c0928c32814b084c000401f8002084c039800104de2434160806d003e069c4d2818b1691007e039890d04fa01b413782c1003e1c1c3b681d0814701f445f40a180e62ab204fc5c50001026660d902c800f000400380051a9e360404bc2c1021a013a003c099165a001c04b8ca8800f01cc0008099165a027c0db80051a9e18fc09890651fee24bc6c085c90842351c0a28bb9184222e47d58221000e33d204fc0b9013302646548d81027a050c62b8c21020a00148c9409980e201cc8c8919d03720b7204bc1471b01024614f8a8e811b00ec0004089856209f43b7401184fa0042041c06d158d01f6039800100fa00ec13782b104fa02342e280890122353c04b80e106420c9404c90ab0dd21bac37686d70d321af4338808300da08dc11c820f0512080404f89c1060a472408a82870291027e039800108ce197c2e285d914b6144410683f51bee05348e88b2301370c8c573409980e60734137409780e609bc0e6800100e600ec13782b104fa02342e290ab0dda19c45b48606812301cc13782b1009e0a7c086859a811b0004039867f009e01340f3829f1942204c6614089800200ec13e807304de0ac45b48214810701cc000803b04fa09bc158812522be01e482d87e30516074c7ba809516d2307444088b080fb01cc000826f0dce075c03e865f0cfe12bc2d8893d0bca151407d890080fb01cc000803b024a09bc0e6804f03ce04345fc407b8002054c039ce4f000101c66a7800080df2aec18d8c1e80cf04bc13e891680c74334242406185ee0be4118405f823204fc04f40559e4a3e82029c7450c26319a026c09904dd011e0bb81e6808b000410e8ddf090900e600085c90fb9004e11882ad0ff900460708e328017189414f8ea080072cbc6b7831d1aed0006002800301ce00e4312878b0eaa1d4c3cb800b05ea00040098010808309f40c4403f8a7a090476f400b8016000a01cc08d049a000a019c1c704e900b618b8cb4804b2bb4575832315d1008e12d84db00b9008605b901e80230b8c707400b81ce0014037862500021d4c3c287650f2e1d04005808304ae0424074800d05d2284a005c001001618943a987970f0a1d0417b801306c9003617b90ed01f1002e0378625008a09bc3a986e90fe20572001c00b001a002c0fe80030c92008c01080110006188c00085d905f21e143a082c50926188c5f3814f07e2327c3e385d48023002c00185d9000a09bc164801100e60572010c00b00061764000808d000a008413782c9055e0282010c0210015008e05b81ab02b60172010c1190c4a000417c878500c22afc1518dc90e820d7410082c11f322f1c074400b8042189400087530eca00b401280050046178c30286030b6208fc00582df014a16dc031827d01d2192c0d6400b833e1cb40028e0f157e151c30d8201032e0acc55784b100160142016c021000a1ee400082e30476178c36a402584220092009c6190c2a004a012c227000200940748005004209841508625112a041c38a875306ca08041ae87550f2e186430a85650b0a192c0094025800a008418380010b6e0a1412e87b904761b52010c02503da00840e780368043001479b878b0ce200940e480210cc601f4016851b00be154c180865508ce404c842402d852600b401c4025804207b40028f370f1a1a9c012817502de00b60a7910e804b001479b81ed0f1a1d2c3538037004a02dc016851b05c6025c8a48b0f029e019c047805c805b00141498f3709b240ca012c037000a3cdc3c6874b052613647fa4021800a3cdc1968294802f33dc1488af8802b00ac71481f521ee469a002c00510a200542e2802d00822ac424a822f002e30dc3e68f5903623f7424286490c8a05fc09180e50c7a416484083a115862a9c06982d5234e3fcc1794017802a12542b7861e802b001472784950cfe18e40f286430c8a191c89a8f591a16009480f8216800b125400a837922be005c00a800517e2015408f90290151005e1be83790112407c17d80e90b9a04bc5a68a9900da029c63a40158f9a00540208495002e192432584bf0042048a00bc4950082005437e858501be161c2b4856500663f740bf87cd186e005409180170262231c01681cb04f20f6413a80910bda06ec03d4033892a010400a86fd110a43aa00ac495070606bc35b801b000a010400a88850c8a026a00ac6b70706006c0028041092a026c3218645226643aa002c04101461adc058804700a6013409081e706220054002846701d60b94186806d15c9005605186b7008200fc04885ed05ca008c15e8d4c800b0c440f38383006600742538015080a14542ec81b50d56474421c8afd01d2114c05f80ff1fe617c4002832b00e20d9c18e86f715c62a8456f868301b901c664d8cb317120ecc0bd4005997600140bd4015890a00546578aeb0c820bfc37880708163028c1c18fdc814712540598bf1014646d46e282810151028e0598fe517e2028c02081e7062202c4063848505f62fdc00a8aeb017605840a28a20818f028c03b40b3892a407c0b480b2818b330465e84eb18f102ce0918041018d028e24a8c29007e3f7c1bc816920dd026e3dc8243018a092a038cac50166097a033c067006d004604d806f057a008c172801101b50196311828f02b1000e06a80710c460be400182ed0602))) (q (q (ReplayFast.packedGroup 6 0x304016802f0742039404e857900960114242801500c2018a00ac64d002a023a030c0c1005e306c015801b0132027401683a101ca012c2bc8045025207d402c904b00ba094c179804d85aa18d2025c4bd0036009c01589e3018202f432186450c8e040c2c280631c52412c0fe8084805b006c013802b013a03bc04c8059018202fc01784e10af615dc0168483009a041c05585f503fa04a403080d9188e012a030c03905822b3a026c4e1005a120c1ae8061009a00dc02780810db1018605e805d05a61a42026c02b017a0164077809d0af613840168425090618ec2bb864f0832119c00d802713c603040ff82e71e220994030828d0b5e0a3c026406180ca00e2016c09d0aee15ec27080ef018200bc04c83a100b200ac0808b6d01362654216810f00de041c32785b100c200ec016808103ae22c4005814c80c300940a68061023e080c156829f01022ffa037c00700de0a7c04040ef813a03040178099074203fc07880e50af615dc05482f7227102be14883231655027604c802f0322027400284e0813b00f4015801b0bb210d401389e302ba212432380150385026e014809d0152040204cc09f013100960128291063632da04cc0c1017e17cc51540598182156401780c100b20e8404f802f0182016451583a080b303d407e80ef00b200f400286450c8603941ed84e1135e002421b408b812616741488b3280b3016406080fd01ea039400285770036009c01589e309c203bc017861f018e026405b4059818203f407a80e5000a15dc00d80270056278c27080ef017a00bc08181dd1c1614440908c1b04a2187a02ac055013616ba02bc07d11c50026072834d00ae022c2bd8575000a02c478c873f007a27440f781f7015202dc60d8fa1021602bc004811f029a013408c87a680ab1bcc573831700b100ee01d810502a100ee02a8105011a00ec01e9051000a16c40b786e7012631d2016caeb005a32fa02ac103011a00ec0a8800520a201540728103024a439c28990810aa10156081803d0ade01520b7c06d012e2d22082c007020e00ec0469051000a00cc1608b491b660b6c6cc8fa1020a2b0c79241698c8a191c136407383aa1364075406180e60182026c0730099004e039801282cf01cc0b3416580e6216a0b1c07303f505860398c6e82bf01cc5524001843a00020aec2bb00010566039882a82af01cc116415583d200020a9c073162105462578000829b01cc141403580e600d20a4c0730715051e039874c828b01cc62a414380e62dea0a0c07318c104fe31f8000827b01cc63e413b9ee2000209cc073033504de62f8000826b01cc409413180e62dba097c073146904ae3d68000824721d4000412180e61c3a08fc0730ff9046e039918c822b3a7c000410fa3320002085c07320c904263d18000820f18dc00041038cbe000207cc073141903ae039826e81d301cc4fb40e780e6269206fc0731179037603988a081b701cc45940d580e60b0a065c07303d5032603981e2818f01cc0f340c380e626b205dc073121902a603982bc814f01cc491408980e6249202ec63d0001016e039895480a701cc4b540478b96000201ec639000100ee000803b000a30cc1608033800200cc027803d008e144c32f84af0c72154449e85b11855011e039826f0002144c109810f011100f603980010066013c00f826f0c4a00e4109827d1c6500e603e88a4806701cc05c801f04de1894827401f803e02e4039801f006600e413781d5014614d465f906505f20bb40aa815b0a3a09d46d840398002007c26c8033008e30cc08b803b00e6136429a803d03aa3ee465f874503ce1ccc01c403d80e6243445e806d169239c414587e302262f3c67e8d5904aa255201cd161029e21340ad4033800e0b54029803d02b601cc00f8535008e014c01e805b0602001c13781d505a600cc13980c120ca273c061803900f1016e039853500b64194019815a80b7136405480a718d500f60398047003e14d400380a3007a017445e88c30151014e0298301008e007c29a8007007a016a02ec1cf022e2fda02dc0730186028c26c8535050639c45fb8c7902ca032c0b3405380e6011c00f853500b600cc0c380b700ba0be472e40338a6a1474019805280b701cc8328f630185014e0398c3518da04d409b8cc116d62d2a023c073000e007c02380c7022202ec029826f122207540368a8280a7001c00f80470602031c0928111151a061c02d80b700ba146c29e80531dbd02ee003804705a6007c18080c7024a058c16a8111007231ac0648a8d00b602ec64440c980e61dec13740c780e60b54180810d09b209bc48882d3212600e44e74047803e011c05cc08d0219011e0398111003e14d405c851d151a14f413789110e9e07543788eb112b241dc0238cbe817706a4081812b02a102e602d8125030e058c088801f1b1a322405c81c90a861d1c34c814b0206054434e869320b902e609282f9197e04944c6826d020a222c5a4405b80e604940c38007003e14d40c0805b008e09b48908b4919fa32fc09d81d518d6243416b83ba808f01cc02340a9988202a465f40b380e63daa054c139027a2fda053c1351865007e01b80a9014a007c039800112220b04053889f0f5a0af447e82af1ab102a6052801f00da0ac405480a305822d243f18d588153000403980a916421eb415e40b18cfe) (ReplayFast.packedGroup 6 0x152011c025008602340114043800a1b9c3f280ba807f023414f402580c200940588043006d0096002800d016200dc088805d0392075454280eb004a039c01f808d034d017601b853f0e863724537865c80a3001400788b0804701bc054806d04fa1204031801916490036058800500ba00dc006806514de014437389110176245c07d84d903aa18ac44f833300450146002805d001a014406189cf02860ac43118eaa80a3001402e80e3001a17b4537806505ee01442db807f1a6630f41148125011a044c5a9400d801a0192038c005007a00745a7406f800a02c404b4065811a02c400280a900ba00dc04b829f007605140e2806303aa00645458eaa80c7016c05d82ad00c90176058805c8047061c01480b702b6096c830802280bb018c00280eb00ba0a8a035d05100c9017e0e6805e80cb01b45914063800a02c402e80050162018c151804e80c7001431281d500c228840318fcb215610f40a98039005224ca031c1d50dd61bbc34c874b02963fd429f812d016e146c2664061800a02c402ec08d012d016614f80e101d101560ea831f1f71004e04682c08007004c00140519292000a026c1070005012e03e88b4805b027c0164049856203aa022c0eb005e3aaa020c11900b500b6016803d0206031c0148041007a040c0638005003a051c7c24041800a00f408180c7005a190c01481150212082c19c4031829e0cbc0ad402f97b203aa016c03d0206031c01e864302b900ae0368ac715720b0409e402588de039a00cc2af056223f2007c125049a003c00c802501520abc015824d014a01b455c905b00ee01e4145866d003602fc125402b814a093405482af0072009e1608c18804b00640078125055e093405480c717e6047c2a3814c803303ac00781250032009c012820305a21b74396808d00da025c85e861b0081009601380c7024a003c075811f004a029a013c125001e03ac00c802701ba029416081be804f049400780eb0032080c05282d10dba1cb407582c1102a01ea00cc0bb01be009c08180a500da0b0400c4027818e00dc0a6802589b22fe2007c00f004e075c030802502060542013c1d707520184605402591ca020200ece7102d204e200ac00501d5003e0b3811701d500260b18907055e0222003cf092046397c5f28049002a00c2001c1230276003c00388c7003a000c02e86470c8601c400285ed044200540048dfd004a025c6b2400f80ba191c0018297226d001e001813f0b3e08f401384c706aa003c8d5861f000e034c2cb81230055009e09f80030b3e07c400e805d0c8e190c16e8025a0120a7473180b701420bc40ae91a6803b000c02e8643027e033c0688133003a167c8338f5517c6161200ec13311560b72001c12300ba19143218071004e00740158007027600bc0128002803b007402e864320b6009c016828b12e100b6038805d0c8604fc32287a1000e038409d807100ba190c09f86450f42001c82d822b033a18943a986bb00d616c42f6802d01ae09ec0494027a2be04fc2d88071000a00742bd8fc30dce009c02e8643009a001c21489710eee01145dd8908808b00140388096804f04fc2338027008a0a44057804b1aa202d2022cd771aa2167200ec071024604d4003805d008a050409d801c808b0504022402f9bd600ba026c27f090a001a022c0f71bf6416c0a4402f88aa1c6c031402d9b0e01446b9402b805601441488b28805735bc18a8b2e804f0c8c18d8b2e804b009459582ff1ad1009614d83171651007600e8b2f062a0c6c6b78f1d1aed0076028829106462ca478e8b2a8027009401e915f0b620a2c0128151002e414482d8d9d00ee007403c87e3017a030404a83a1219e132c2c28087016e17641338c1b005a011401d80c50102004c04840258c86041c56440178aa63674081805d0162040c2a885130aa6005c072856f0af6187c24884d105ae3bc402a803903ae0b04226401782061544289855302a20d5409783a08013005400d80750ad200ac004803d09a6190c08189af0c3e009c54d82e1016618d2004c01b005e002400a80750ad200ac04f83a12102034400b861f098e0092013c009003600bc1d09081002e034400a802b2096131c03a8025824e032c31a401782061544289815e8013005400d807501ca13842ec80090206296c28888c500020322004c171002e005400d807501ca13842ec802507b600f4322800903fa10c2012c01702e202a400d801500ea039404f857b00aa1b9c2d8809303fa31d4063811f0049005e00a801b00ea039427085d9004e26bc0f981f9013e086c06a8017020e01342ec8a5b0a2223142a88131034206345c5404d8036005403a80e509c217644d7809f003600ac00a807503e607e410d80d5002e049c16b84d10c6a06ec06540178bda01c4003805d0116005c58c80d9176203b45b4804b049e0a3c0b2404b800e0a4458e4015802a006c03b4045853e2352016c16b15520c8c55a4015800a030401780990742016401580270036278c01680e501e600542c2864b0bb2121402288b91ef50116016801b004e00ac4f180150b0a192404c80c1005e0e84072804b0bb212146d0864b00b204a4026819305d9005604c809d005a030401783a101ca012c00d802b00b215e40228129002a01340fa802b017a0bcc8d3807a809b013403840618c46189405140158132)) (q (ReplayFast.packedGroup 5 0x290a00dc00500ad005e0028124801f00144c54007800a005c00380210052023400d811302560164007402180420014001801b01d604740468589024a169400282c101d500860028017011a006c075858902ce049403682c10bca2b1c64b8c3a803700840028017011a0b04003801b1106055c3b24021802e023403685890bca0ac4010400f890a05ba003c003003a0014003800f000a001c001804b0046036c08e85e50049008e046800700460584002804b01520494028802680470014003804b00060234009c01300da017a00cc06b1831001e001801d003217942c4808d000e0b040114007811a1624003801300da05b2012c005015202342c4802504020b040368021000e00ac5a885af1172426a012c005015202342c482c100da0084003802b15fe22e43b04019802e006401285b10079009601280190f8500962f2858900060094046800501d618940084025800a03ac4bd808d0556080c0368021015a033200cc04d0019000e00b808d0006003404f82b1003201b45378020804701b4010c02102361f8c5a840219ac2325c591401f85620a7c4328fb88033001400f80a900060064006809f008e1fa4160806d12b2028c4e78513181604dc540401f801a001402387e9058204ac0514003811a001400f805b01760ab4006809f018602a407588830ec63724843851b0582018c29d8002803f02ec006809f01860bdc00285db001a011c2c480eb0bca17b4034806d05822d4200dc0050091001e003800d008e4142003c00d008e00140178017001a416c003807700f2006c16080bf0562007c6028119006a010200fc223003e092c5cd401f8082303404f8220802f005c00ec005001a013400f801d0f8600e200ec00d008e007200fc00d008e001400f86e7003a001400685b1005e24cc0708ffa803f0014006804d011a007c00e803912660384019821f0909007e002808d005200e400ec11905820a8a00bc0050dce003404f89170c56179400280470b623be463a851b08ce0a7c00b8036801b02c4002801f001a007408c80eb0102075431280210562075c014893301722882010c005001a007408c80eb031e020200fc005001a007408c80eb010207543128044803b00140588037001a0444010801d03920754039808d053e007c24281c5150a009200ec08d000a008c48880210162025c036801c804700840118301016200dc26c803122c1008600280b1006e008c180800d014605340eb8051022e136417b907702ce053c07182b10bc601fc1948021075100960548062803b001401e8071003a019c0168aec8047001400680b1006e008c05181d7022e13640b382b1007e) (ReplayFast.packedGroup 3 0x46800d013e001c0008015001600240094001800600740368005001a027c00382b10026006c2898137002202a4007820315ee15e40004011801a027c003801b00060074312802900220082009c003003a0464160800b01520062005c2c100060464002800d003a176c0aa80830256005a002c00d013e000c00e8625000e002c07c80050232004c2a3801111e226640148a4e80170434006809f0b62000c00e8007053e007c00a811900da00ec541800b090a05640148052803f000c00e82b1053e043400685b10fce2dd432a801e800b00140274021800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28096 : (runProg 6 (evenMask 217) (s28096,get4 s28096 0) p28096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h63 h64 h76 h84 h90 h91 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28096 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4226,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5613 u117 117),Z864,Z864⟩,⟨(R Z1922 u117 117),(R Z7085 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4654,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5985,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,(R Z7322 u28 28),Z2069,Z2069⟩,Z3373⟩,⟨⟨Z386,(R Z5063 u84 84),Z386,Z386⟩,⟨Z1553,Z6804,Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z7566,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3649⟩,⟨⟨Z684,Z5263,Z684,Z684⟩,⟨(R u114 Z1757 114),(R Z6928 u108 108),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z7759 u28 28) u108 108),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4298 u90 90) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z5664,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1955,(R Z7132 u28 28),Z1955,Z1955⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z290,(R Z4908 u84 84),Z290,Z290⟩,⟨(R u71 Z1175 71),Z6716,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7442,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3452⟩,⟨⟨Z484,(R Z5119 u84 84),Z484,Z484⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6834,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2415 63),(R Z7596 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3691⟩,⟨⟨(R u7 Z707 7),(R Z5308 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1814,Z6964,Z1814,Z1814⟩,⟨Z2652,Z7822,Z2652,Z2652⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4452,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1047 u29 29),Z5710,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1984 7),Z7197,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4944 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1232 u120 120),Z6741,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2188 u108 108) u122 122),Z7480,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3517⟩,⟨⟨(R u12 Z557 12),(R Z5165 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1658,(R Z6865 u108 108),Z1658,Z1658⟩,⟨(R (R Z2478 u46 46) u64 64),Z7672,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3757⟩,⟨⟨(R u71 Z746 71),(R Z5363 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,Z7003,Z1833,Z1833⟩,(R u56 Z2685 56),Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5769,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z7273,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z339 7),Z5014,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6780,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2259,Z7505,Z2259,Z2259⟩,Z3610⟩,⟨⟨Z647,(R Z5206 u90 90),Z647,Z647⟩,⟨Z1734,Z6890,Z1734,Z1734⟩,⟨(R u57 Z2524 57),(R Z7729 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3823⟩,⟨⟨Z804,(R Z5401 u90 90),Z804,Z804⟩,⟨Z1863,Z7047,Z1863,Z1863⟩,(R u56 Z2826 56),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4247,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z897 114),(R Z5628 u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1928,(R Z7097 u28 28),Z1928,Z1928⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z6289,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),(R Z7388 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3384⟩,⟨⟨(R u65 Z422 65),(R (R Z5069 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6808 u28 28),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u126 Z2380 126),(R Z7578 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3661⟩,⟨⟨Z690,Z5270,Z690,Z690⟩,⟨Z1768,Z6938,Z1768,Z1768⟩,⟨Z2613,(R Z7766 u28 28),Z2613,Z2613⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4308 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,Z5670,Z976,Z976⟩,⟨Z1963,Z7146,Z1963,Z1963⟩,(R u57 Z3020 57)⟩,⟨⟨Z294,(R Z4914 u84 84),Z294,Z294⟩,⟨(R u56 Z1186 56),Z6720,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2151,(R Z7448 u28 28),Z2151,Z2151⟩,Z3458⟩,⟨⟨(R Z491 u90 90),(R Z5128 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1640,(R Z6840 u28 28),Z1640,Z1640⟩,⟨Z2431,(R Z7614 u108 108),Z2431,Z2431⟩,Z3710⟩,⟨⟨(R u7 Z716 7),(R Z5344 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,(R Z6978 u108 108),Z1821,Z1821⟩,⟨(R Z2661 u123 123),(R Z7827 u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1060 93),Z5727,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1992 7),(R Z7211 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z327 71),(R Z4950 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),Z6745,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2233 107),(R Z7484 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3528⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z5173 u84 84),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R u1 Z1672 1),(R Z6874 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R (R Z7693 u28 28) u108 108),Z2489,Z2489⟩,Z3761⟩,⟨⟨Z758,(R Z5371 u90 90),Z758,Z758⟩,⟨Z1837,(R Z7023 u108 108),Z1837,Z1837⟩,Z2700,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4571,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,Z5781,Z1113,Z1113⟩,⟨(R u56 Z2036 56),(R Z7279 u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3319⟩,⟨⟨(R u7 Z343 7),Z5029,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1487 93),Z6786,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2295,Z7513,Z2295,Z2295⟩,Z3615⟩,⟨⟨Z657,Z5240,Z657,Z657⟩,⟨(R Z1738 u50 50),Z6894,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7741 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3829⟩,⟨⟨Z808,Z5587,Z808,Z808⟩,⟨(R Z1868 u108 108),Z7056,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u63 (R u56 Z2834 56) 63),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4268 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),Z5636,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1946 u46 46),Z7107,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z2939 57)⟩,⟨⟨Z268,(R Z4695 u117 117),Z268,Z268⟩,⟨(R u71 Z1161 71),Z6525,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z7407 u108 108),Z2083,Z2083⟩,Z3390⟩,⟨⟨Z440,(R (R Z5078 u84 84) u90 90),Z440,Z440⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6816,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u126 Z2388 126),(R Z7588 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3670⟩,⟨⟨Z695,Z5285,Z695,Z695⟩,⟨(R Z1789 u43 43),(R Z6942 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2632,(R Z7799 u108 108),Z2632,Z2632⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4429,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,Z5685,Z983,Z983⟩,⟨Z1971,(R Z7159 u108 108),Z1971,Z1971⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z298,(R Z4921 u90 90),Z298,Z298⟩,⟨(R u56 Z1200 56),Z6732,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2161 u46 46),(R Z7464 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3500⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5136 u84 84),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1646,(R Z6846 u28 28),Z1646,Z1646⟩,⟨(R u107 Z2440 107),(R Z7627 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R Z5350 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,Z6990,Z1825,Z1825⟩,⟨Z2666,(R Z7843 u108 108),Z2666,Z2666⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5734 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z7234 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u71 Z331 71),(R Z4987 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6754 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7491 u28 28),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3534⟩,⟨⟨Z621,(R Z5185 u84 84),Z621,Z621⟩,⟨(R u65 Z1695 65),(R Z6880 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u108 108),Z7713,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3787⟩,⟨⟨Z774,(R (R Z5378 u90 90) u117 117),Z774,Z774⟩,⟨Z1847,(R Z7031 u108 108),Z1847,Z1847⟩,(R (R Z2740 u54 54) u61 61),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4622,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1125,Z5821,Z1125,Z1125⟩,⟨(R u56 Z2046 56),(R Z7288 u108 108),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3335⟩,⟨⟨(R u71 Z363 71),Z5037,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z6792,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7520,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3619⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5250,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u114 Z1746 114),Z6898,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2590 114),(R Z7746 u28 28),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3854⟩,⟨⟨(R u1 Z823 1),(R Z5594 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z7070,Z1879,Z1879⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4286 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u27 27),Z5653,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1951,(R Z7124 u108 108),Z1951,Z1951⟩,(R u57 Z2946 57)⟩,⟨⟨Z286,(R Z4713 u117 117),Z286,Z286⟩,⟨(R u71 Z1169 71),Z6681,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z7421,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3434⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6822,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),(R Z7592 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨Z702,Z5293,Z702,Z702⟩,⟨(R u107 Z1796 107),Z6952,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2643,(R Z7808 u108 108),Z2643,Z2643⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4442,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z996 u28 28),(R Z5698 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1975,(R Z7168 u108 108),Z1975,Z1975⟩,(R (R (R Z3118 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z318 71),(R Z4933 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z6737,Z1222,Z1222⟩,⟨(R (R Z2183 u108 108) u122 122),Z7472,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3506⟩,⟨⟨(R u12 Z550 12),(R Z5149 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1652,Z6858,Z1652,Z1652⟩,⟨Z2463,Z7641,Z2463,Z2463⟩,Z3739⟩,⟨⟨(R u71 Z739 71),(R Z5356 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1829,(R Z6996 u28 28),Z1829,Z1829⟩,⟨Z2674,Z7848,Z2674,Z2674⟩,Z4082⟩⟩,⟨⟨⟨Z88,Z4523,Z88,Z88⟩,⟨(R (R Z1100 u30 30) u54 54),Z5761,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R (R Z7253 u28 28) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z335 7),Z5000,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1384 91),(R Z6760 u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u12 Z2255 12),Z7500,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3566⟩,⟨⟨Z632,(R Z5198 u90 90),Z632,Z632⟩,⟨(R u65 Z1703 65),Z6886,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u108 108),(R Z7723 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3805⟩,⟨⟨Z788,(R (R Z5393 u90 90) u117 117),Z788,Z788⟩,⟨Z1854,Z7041,Z1854,Z1854⟩,(R u126 (R u114 Z2815 114) 126),(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4635 u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R Z5843 u117 117),Z1129,Z1129⟩,⟨Z2057,Z7302,Z2057,Z2057⟩,Z3352⟩,⟨⟨(R u71 Z367 71),Z5049,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6796 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2334,(R Z7529 u28 28),Z2334,Z2334⟩,Z3642⟩,⟨⟨Z680,Z5256,Z680,Z680⟩,⟨(R u114 Z1752 114),Z6920,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u114 Z2599 114),(R Z7752 u28 28),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3861⟩,⟨⟨(R u65 Z849 65),Z5606,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z7078 u108 108),Z1902,Z1902⟩,(R u56 Z2884 56),Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4235,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z5615,Z875,Z875⟩,⟨(R Z1923 u117 117),Z7090,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4655,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z6001,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z7337,Z2071,Z2071⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R Z5065 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1562 63),Z6805,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2345 u125 125),(R Z7568 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3651⟩,⟨⟨Z685,(R Z5264 u117 117),Z685,Z685⟩,⟨(R u114 Z1758 114),Z6931,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z7763 u28 28) u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4299 u90 90) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,Z5665,Z971,Z971⟩,⟨Z1957,(R (R Z7133 u28 28) u108 108),Z1957,Z1957⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z291,(R Z4909 u84 84),Z291,Z291⟩,⟨Z1177,Z6717,Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z7443,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3454⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5120 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1635,(R Z6835 u108 108),Z1635,Z1635⟩,⟨(R Z2423 u43 43),(R Z7608 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3696⟩,⟨⟨(R u7 Z710 7),(R Z5340 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z6965,Z1818,Z1818⟩,⟨Z2655,(R Z7823 u108 108),Z2655,Z2655⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4455 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u29 29),Z5712,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1986 7),(R Z7198 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z324 71),(R Z4945 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6742,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),Z7481,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3519⟩,⟨⟨(R u12 Z559 12),(R Z5167 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1659,Z6867,Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7674 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R u71 Z748 71),(R Z5365 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,(R Z7012 u108 108),Z1834,Z1834⟩,(R Z2690 u50 50),Z4103⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4548,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R Z5770 u117 117),Z1106,Z1106⟩,⟨(R u71 Z2022 71),(R Z7274 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z340 7),Z5016,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1427 91),Z6782,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u12 Z2260 12),(R Z7508 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3611⟩,⟨⟨Z652,Z5235,Z652,Z652⟩,⟨(R Z1735 u50 50),(R Z6891 u28 28),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 Z2525 57),Z7732,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3826⟩,⟨⟨(R Z805 u76 76),(R (R Z5408 u90 90) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1865 u108 108),Z7048,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u63 (R u56 Z2827 56) 63),(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4248,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z909 114),Z5630,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1931,Z7102,Z1931,Z1931⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4666,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z6305,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),Z7398,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R Z5071 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1581 93),Z6811,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2382 126),Z7581,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663⟩,⟨⟨Z691,Z5272,Z691,Z691⟩,⟨Z1771,Z6939,Z1771,Z1771⟩,⟨Z2619,(R Z7768 u28 28),Z2619,Z2619⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z5680,Z977,Z977⟩,⟨Z1966,Z7147,Z1966,Z1966⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z295,(R Z4916 u84 84),Z295,Z295⟩,⟨Z1193,Z6724,Z1193,Z1193⟩,⟨(R Z2157 u46 46),(R (R Z7449 u28 28) u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3489⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5130 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1642,(R Z6841 u28 28),Z1642,Z1642⟩,⟨(R u107 Z2432 107),Z7617,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3712⟩,⟨⟨(R u7 Z719 7),(R Z5345 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z6980,Z1822,Z1822⟩,⟨(R Z2663 u123 123),(R Z7828 u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4472,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R Z5728 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z7216,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z328 71),Z4981,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6746,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7485 u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3530⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5174 u84 84) u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1689 65),Z6875,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2490,(R Z7695 u28 28),Z2490,Z2490⟩,Z3762⟩,⟨⟨(R u12 Z769 12),(R Z5374 u90 90),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1838,Z7024,Z1838,Z1838⟩,(R u114 Z2706 114),Z4116⟩⟩,⟨⟨⟨Z141,(R Z4575 u117 117),Z141,Z141⟩,⟨Z1115,(R Z5784 u117 117),Z1115,Z1115⟩,⟨Z2041,(R Z7283 u108 108),Z2041,Z2041⟩,Z3322⟩,⟨⟨(R u7 Z344 7),Z5031,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z6788,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2310,Z7515,Z2310,Z2310⟩,Z3616⟩,⟨⟨Z663,Z5242,Z663,Z663⟩,⟨(R u114 Z1741 114),Z6895,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u121 Z2547 121),(R Z7742 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3830⟩,⟨⟨(R Z809 u76 76),Z5588,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1869 u108 108),Z7061,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u63 Z2836 63),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4274 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5643 u117 117),Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7108 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2940 57)⟩,⟨⟨Z269,(R Z4696 u117 117),Z269,Z269⟩,⟨(R u71 Z1163 71),Z6529,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z7412,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨Z446,(R (R Z5080 u84 84) u90 90),Z446,Z446⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6817,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u126 Z2390 126),(R Z7589 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3671⟩,⟨⟨Z699,Z5287,Z699,Z699⟩,⟨(R Z1790 u43 43),Z6943,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2634,Z7800,Z2634,Z2634⟩,Z3880⟩⟩,⟨⟨⟨Z35,Z4432,Z35,Z35⟩,⟨Z986,Z5688,Z986,Z986⟩,⟨Z1972,(R Z7163 u108 108),Z1972,Z1972⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4924,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1202 56),Z6733,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2162 u46 46),Z7467,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3501⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5138 u84 84),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1649,(R Z6847 u28 28),Z1649,Z1649⟩,⟨(R Z2451 u127 127),Z7632,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3735⟩,⟨⟨(R u7 Z725 7),(R Z5352 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1826,(R Z6993 u28 28),Z1826,Z1826⟩,⟨(R u56 Z2671 56),(R Z7844 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4498 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5736,Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z7241,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u71 Z332 71),Z4989,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1372 91),Z6756,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7494,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3547⟩,⟨⟨(R Z625 u29 29),(R (R Z5188 u84 84) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1698 65),Z6883,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u108 108),(R Z7714 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3795⟩,⟨⟨(R u12 Z775 12),(R Z5380 u90 90),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1848,(R Z7033 u108 108),Z1848,Z1848⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4623,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1126,(R Z5828 u117 117),Z1126,Z1126⟩,⟨(R u56 Z2047 56),(R Z7289 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3337⟩,⟨⟨(R u71 Z364 71),(R Z5038 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6793,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7521,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5251,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1749,Z6899,Z1749,Z1749⟩,⟨(R u114 Z2592 114),(R Z7747 u28 28),(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3858⟩,⟨⟨(R u65 Z840 65),Z5596,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z7071,Z1893,Z1893⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4288 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),Z5655,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1952,Z7126,Z1952,Z1952⟩,(R u57 Z2947 57)⟩,⟨⟨Z287,(R Z4715 u117 117),Z287,Z287⟩,⟨(R u71 Z1171 71),(R Z6697 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z7436,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3437⟩,⟨⟨Z457,(R (R Z5086 u84 84) u90 90),Z457,Z457⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6825 u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R (R Z7593 u28 28) u108 108),Z2401,Z2401⟩,Z3679⟩,⟨⟨Z703,(R Z5294 u117 117),Z703,Z703⟩,⟨Z1797,(R Z6955 u108 108),Z1797,Z1797⟩,⟨Z2645,Z7810,Z2645,Z2645⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4443,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5700,Z1023,Z1023⟩,⟨Z1976,(R Z7169 u108 108),Z1976,Z1976⟩,(R (R Z3119 u122 122) u123 123)⟩,⟨⟨(R u71 Z319 71),Z4935,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R Z6738 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2185 u108 108) u122 122),Z7473,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3509⟩,⟨⟨(R u12 Z551 12),(R Z5150 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1654,(R Z6859 u108 108),Z1654,Z1654⟩,⟨Z2472,(R Z7650 u28 28),Z2472,Z2472⟩,Z3741⟩,⟨⟨(R u71 Z740 71),(R Z5358 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1830,(R (R Z6997 u28 28) u108 108),Z1830,Z1830⟩,⟨Z2675,(R Z7849 u108 108),Z2675,Z2675⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4526,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5763,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z7255 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z336 7),Z5005,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z6763,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨Z2256,Z7501,Z2256,Z2256⟩,Z3568⟩,⟨⟨(R u93 Z635 93),(R Z5200 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1704 65),Z6887,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u108 108),Z7725,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3806⟩,⟨⟨Z798,(R Z5395 u90 90),Z798,Z798⟩,⟨Z1856,Z7042,Z1856,Z1856⟩,(R u126 (R u114 Z2816 114) 126),(R Z4141 u84 84)⟩⟩,⟨⟨⟨Z194,Z4641,Z194,Z194⟩,⟨(R u7 Z1132 7),Z5845,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R Z7303 u108 108),Z2058,Z2058⟩,Z3353⟩,⟨⟨(R u71 Z368 71),(R Z5052 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1541 126),Z6799,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,(R Z7530 u28 28),Z2336,Z2336⟩,Z3644⟩,⟨⟨Z681,Z5258,Z681,Z681⟩,⟨(R u114 Z1754 114),Z6925,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 Z2602 114),(R Z7753 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3862⟩,⟨⟨(R u65 Z853 65),Z5609,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z7079,Z1919,Z1919⟩,(R u56 Z2885 56),Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4236,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z885,Z5625,Z885,Z885⟩,⟨Z1924,(R Z7091 u108 108),Z1924,Z1924⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4656,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z6037,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u120 120),(R Z7360 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3380⟩,⟨⟨(R u65 Z415 65),(R Z5066 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1563 63),Z6806,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2346 u125 125),Z7571,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3654⟩,⟨⟨Z687,Z5266,Z687,Z687⟩,⟨Z1760,Z6934,Z1760,Z1760⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z7764 u28 28) u108 108),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4300 u90 90) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,Z5667,Z973,Z973⟩,⟨Z1961,(R Z7135 u28 28),Z1961,Z1961⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z292,(R Z4911 u84 84),Z292,Z292⟩,⟨Z1182,Z6718,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z7445 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3455⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5122 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1637,Z6837,Z1637,Z1637⟩,⟨(R u107 Z2428 107),Z7612,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3707⟩,⟨⟨(R u7 Z713 7),(R Z5341 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,Z6975,Z1819,Z1819⟩,⟨Z2658,Z7824,Z2658,Z2658⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1051 93),Z5715,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1987 7),Z7201,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z325 71),(R Z4947 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6743,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2228 107),Z7482,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3524⟩,⟨⟨(R u12 Z561 12),(R (R Z5168 u84 84) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1663 1),Z6868,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z7687,Z2482,Z2482⟩,Z3759⟩,⟨⟨(R u71 Z749 71),(R Z5366 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1835,Z7016,Z1835,Z1835⟩,(R u114 Z2694 114),Z4104⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4562,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z5772,Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z7275,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z341 7),(R Z5017 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6783 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2261 12),Z7510,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3613⟩,⟨⟨Z653,Z5237,Z653,Z653⟩,⟨(R Z1736 u50 50),Z6892,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z7737 u28 28) u108 108),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3827⟩,⟨⟨(R Z806 u76 76),(R Z5410 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1866 u108 108),(R Z7049 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u63 (R u56 Z2830 56) 63),(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4263 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5633,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,(R Z7103 u108 108),Z1937,Z1937⟩,(R u57 Z2935 57)⟩,⟨⟨Z247,Z4667,Z247,Z247⟩,⟨(R u7 Z1149 7),Z6345,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u120 120),Z7400,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3386⟩,⟨⟨(R u65 Z431 65),(R (R Z5075 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1582 93),Z6813,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2384 126),(R Z7584 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3665⟩,⟨⟨Z692,(R Z5273 u117 117),Z692,Z692⟩,⟨(R Z1787 u43 43),Z6940,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2620,(R Z7787 u108 108),Z2620,Z2620⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z5682,Z980,Z980⟩,⟨Z1968,(R Z7154 u108 108),Z1968,Z1968⟩,Z3071⟩,⟨⟨Z296,(R (R Z4917 u84 84) u117 117),Z296,Z296⟩,⟨(R u56 Z1195 56),(R Z6727 u108 108),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2159 u46 46),Z7461,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3491⟩,⟨⟨Z493,(R Z5131 u84 84),Z493,Z493⟩,⟨Z1643,(R Z6843 u28 28),Z1643,Z1643⟩,⟨(R u107 Z2434 107),Z7622,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3713⟩,⟨⟨(R u7 Z720 7),(R Z5347 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,(R Z6982 u28 28),Z1823,Z1823⟩,⟨(R Z2664 u123 123),(R Z7833 u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4474,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5730,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z7217 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z329 71),Z4983,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6749,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7488,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3531⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5176 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1692 65),Z6876,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,(R Z7696 u28 28),Z2495,Z2495⟩,Z3763⟩,⟨⟨(R u12 Z770 12),(R Z5375 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1844,Z7026,Z1844,Z1844⟩,(R (R Z2717 u84 84) u120 120),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4583,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1123,Z5818,Z1123,Z1123⟩,⟨(R u56 Z2042 56),Z7284,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3326⟩,⟨⟨(R u71 Z361 71),(R Z5032 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z6789 u108 108),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7516,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3617⟩,⟨⟨(R Z673 u30 30),Z5245,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1743,Z6896,Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z7743 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3831⟩,⟨⟨(R Z810 u76 76),Z5590,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1870 u108 108),Z7063,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4276 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u27 27),Z5645,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7114 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2941 57)⟩,⟨⟨Z270,Z4703,Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z6565 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7413 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3427⟩,⟨⟨(R u12 Z452 12),(R (R Z5081 u84 84) u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1606,Z6818,Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R Z7590 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3674⟩,⟨⟨Z700,(R Z5288 u117 117),Z700,Z700⟩,⟨(R Z1791 u43 43),Z6945,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2635,Z7801,Z2635,Z2635⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4439,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R Z5689 u117 117),Z989,Z989⟩,⟨Z1973,Z7164,Z1973,Z1973⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4927,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,Z6734,Z1203,Z1203⟩,⟨Z2171,Z7469,Z2171,Z2171⟩,Z3503⟩,⟨⟨(R u12 Z547 12),(R Z5141 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1650,(R Z6852 u108 108),Z1650,Z1650⟩,⟨Z2454,(R Z7633 u28 28),Z2454,Z2454⟩,Z3737⟩,⟨⟨(R u71 Z733 71),(R Z5353 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,(R Z6994 u28 28),Z1827,Z1827⟩,⟨(R u56 Z2672 56),(R Z7845 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4499 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z5745,Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z7244 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z333 71),Z4995,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1373 91),Z6757,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2253,(R Z7497 u108 108),Z2253,Z2253⟩,Z3563⟩,⟨⟨(R u93 Z628 93),(R Z5195 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1700 65),Z6884,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u108 108),Z7715,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3801⟩,⟨⟨(R u12 Z777 12),(R Z5390 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1850,Z7036,Z1850,Z1850⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4631,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,Z5830,Z1127,Z1127⟩,⟨(R u56 Z2049 56),Z7295,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3341⟩,⟨⟨(R u71 Z365 71),Z5040,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6794,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2321 u61 61),(R Z7526 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3633⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5253,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u114 Z1750 114),Z6900,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2596 114),(R Z7749 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3859⟩,⟨⟨(R u65 Z843 65),Z5600,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z7075,Z1894,Z1894⟩,(R (R Z2876 u120 120) u127 127),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4295 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),Z5656,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1953,Z7127,Z1953,Z1953⟩,(R u121 Z2961 121)⟩,⟨⟨Z288,(R Z4716 u117 117),Z288,Z288⟩,⟨(R u71 Z1172 71),Z6713,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7439,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3445⟩,⟨⟨Z459,(R Z5115 u84 84),Z459,Z459⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6829 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u63 Z2404 63),(R Z7594 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3689⟩,⟨⟨Z704,Z5296,Z704,Z704⟩,⟨(R u107 Z1799 107),Z6957,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2646,(R Z7812 u108 108),Z2646,Z2646⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4450,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R Z5703 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1977,Z7172,Z1977,Z1977⟩,(R (R (R Z3120 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z320 71),(R Z4939 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6739,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7474,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3510⟩,⟨⟨(R u12 Z553 12),(R Z5152 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1655,Z6861,Z1655,Z1655⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7651 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3754⟩,⟨⟨(R u71 Z742 71),(R (R Z5359 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R Z6999 u28 28),Z1831,Z1831⟩,⟨(R u56 Z2683 56),(R Z7850 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4535,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5764 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z7265,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z337 7),Z5010,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z6764,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u12 Z2257 12),(R Z7502 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3569⟩,⟨⟨(R u93 Z641 93),(R Z5201 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1712,Z6888,Z1712,Z1712⟩,⟨Z2507,(R Z7727 u108 108),Z2507,Z2507⟩,Z3808⟩,⟨⟨Z799,(R Z5398 u90 90),Z799,Z799⟩,⟨Z1857,(R Z7043 u28 28),Z1857,Z1857⟩,(R u126 Z2818 126),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4643,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5848 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,Z7304,Z2061,Z2061⟩,Z3359⟩,⟨⟨(R u71 Z369 71),(R (R Z5057 u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1542 126),Z6801,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2339,(R Z7557 u108 108),Z2339,Z2339⟩,Z3645⟩,⟨⟨Z682,Z5260,Z682,Z682⟩,⟨(R u114 Z1755 114),Z6926,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2605 114),(R Z7754 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3863⟩,⟨⟨(R u65 Z856 65),Z5610,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z7083,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u56 Z2888 56),Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4239 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u50 50),Z5627,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1925,Z7096,Z1925,Z1925⟩,(R (R u56 Z2903 56) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z6081,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2078,Z7387,Z2078,Z2078⟩,Z3382⟩,⟨⟨(R u65 Z418 65),(R Z5068 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1574 u27 27) u29 29),Z6807,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u126 Z2377 126),Z7577,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3658⟩,⟨⟨Z689,Z5269,Z689,Z689⟩,⟨Z1765,(R Z6936 u28 28),Z1765,Z1765⟩,⟨(R (R u114 Z2612 114) u122 122),(R (R Z7765 u28 28) u108 108),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4307 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,(R Z5668 u117 117),Z974,Z974⟩,⟨Z1962,(R Z7141 u108 108),Z1962,Z1962⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z293,(R Z4913 u84 84),Z293,Z293⟩,⟨Z1183,Z6719,Z1183,Z1183⟩,⟨Z2136,(R Z7447 u28 28),Z2136,Z2136⟩,Z3456⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5125 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1638,Z6838,Z1638,Z1638⟩,⟨Z2429,Z7613,Z2429,Z2429⟩,Z3708⟩,⟨⟨(R u7 Z714 7),(R Z5342 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,Z6976,Z1820,Z1820⟩,⟨(R Z2660 u123 123),Z7825,(R Z2660 u123 123),(R Z2660 u123 123)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1054 93),Z5725,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1990 7),Z7204,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z4948 u90 90) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),(R Z6744 u108 108),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2230 107),(R Z7483 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3527⟩,⟨⟨(R u12 Z564 12),(R Z5170 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1666 1),(R Z6870 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,(R Z7692 u28 28),Z2488,Z2488⟩,Z3760⟩,⟨⟨(R u71 Z751 71),(R (R Z5369 u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,Z7017,Z1836,Z1836⟩,(R u114 Z2695 114),(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R Z5779 u117 117),Z1110,Z1110⟩,⟨Z2030,Z7276,Z2030,Z2030⟩,Z3318⟩,⟨⟨(R u7 Z342 7),Z5019,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1481 93),Z6785,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u12 Z2262 12),(R Z7512 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3614⟩,⟨⟨Z654,Z5239,Z654,Z654⟩,⟨(R Z1737 u50 50),Z6893,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7739 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3828⟩,⟨⟨(R Z807 u76 76),(R (R Z5413 u90 90) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1867,Z7052,Z1867,Z1867⟩,(R u63 (R u56 Z2833 56) 63),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4266 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5634 u117 117),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),Z7105,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2936 57)⟩,⟨⟨Z267,Z4668,Z267,Z267⟩,⟨(R u71 Z1158 71),Z6513,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u120 120),(R Z7401 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3388⟩,⟨⟨(R Z436 u89 89),(R (R Z5076 u84 84) u90 90),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1584 91),(R Z6814 u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2386 126),Z7586,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3668⟩,⟨⟨Z693,Z5275,Z693,Z693⟩,⟨Z1788,Z6941,Z1788,Z1788⟩,⟨Z2623,Z7798,Z2623,Z2623⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4427,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R Z5683 u117 117),Z982,Z982⟩,⟨Z1969,Z7158,Z1969,Z1969⟩,(R Z3092 u64 64)⟩,⟨⟨Z297,(R Z4919 u84 84),Z297,Z297⟩,⟨(R u56 Z1197 56),Z6731,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2160,Z7463,Z2160,Z2160⟩,Z3498⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5133 u84 84),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1644,(R (R Z6844 u28 28) u108 108),Z1644,Z1644⟩,⟨(R u107 Z2438 107),(R Z7623 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3715⟩,⟨⟨(R u7 Z722 7),(R (R Z5348 u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1824,Z6985,Z1824,Z1824⟩,⟨(R Z2665 u123 123),Z7836,(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4488,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5733,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z7223 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z330 71),Z4986,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),Z6753,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z7490,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3533⟩,⟨⟨Z599,(R (R Z5183 u84 84) u117 117),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z6879 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2500,(R Z7708 u108 108),Z2500,Z2500⟩,Z3764⟩,⟨⟨(R u12 Z771 12),(R Z5377 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1845,(R Z7027 u108 108),Z1845,Z1845⟩,Z2735,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z164,Z4584,Z164,Z164⟩,⟨Z1124,(R Z5819 u117 117),Z1124,Z1124⟩,⟨(R u56 Z2044 56),(R Z7287 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3328⟩,⟨⟨(R u71 Z362 71),Z5034,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6791,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7518 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3618⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5247,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u114 Z1744 114),(R Z6897 u108 108),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2589 114),(R (R Z7744 u28 28) u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3832⟩,⟨⟨(R u1 Z814 1),Z5593,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z7064 u108 108),Z1871,Z1871⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4283 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u27 27),(R Z5648 u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7118 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2945 57)⟩,⟨⟨Z271,Z4704,Z271,Z271⟩,⟨(R u71 Z1167 71),(R Z6673 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R Z7419 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3433⟩,⟨⟨(R u12 Z453 12),(R (R Z5083 u84 84) u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1614,(R Z6819 u28 28),Z1614,Z1614⟩,⟨(R u126 Z2393 126),(R Z7591 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3675⟩,⟨⟨Z701,Z5290,Z701,Z701⟩,⟨(R u107 Z1793 107),Z6948,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2642,(R Z7804 u108 108),Z2642,Z2642⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4440,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z995 u28 28),Z5691,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1974,(R Z7167 u108 108),Z1974,Z1974⟩,Z3115⟩,⟨⟨(R u7 Z317 7),Z4930,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z6735,Z1210,Z1210⟩,⟨Z2180,(R Z7470 u108 108),Z2180,Z2180⟩,Z3505⟩,⟨⟨(R u12 Z548 12),(R Z5146 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1651,Z6856,Z1651,Z1651⟩,⟨Z2459,Z7636,Z2459,Z2459⟩,Z3738⟩,⟨⟨(R u71 Z736 71),(R Z5355 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,(R Z6995 u28 28),Z1828,Z1828⟩,⟨(R u56 Z2673 56),Z7847,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5748 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z7252 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z334,Z4997,Z334,Z334⟩,⟨(R u91 Z1375 91),Z6759,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2254,Z7499,Z2254,Z2254⟩,Z3564⟩,⟨⟨(R u93 Z631 93),(R Z5196 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1701 65),Z6885,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2504,(R Z7719 u108 108),Z2504,Z2504⟩,Z3803⟩,⟨⟨Z787,(R Z5392 u90 90),Z787,Z787⟩,⟨Z1851,Z7038,Z1851,Z1851⟩,(R (R Z2744 u54 54) u61 61),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4632,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1128,(R Z5833 u117 117),Z1128,Z1128⟩,⟨Z2052,Z7300,Z2052,Z2052⟩,Z3351⟩,⟨⟨(R u71 Z366 71),(R Z5047 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6795,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2332,(R (R Z7527 u28 28) u108 108),Z2332,Z2332⟩,Z3635⟩,⟨⟨Z679,(R Z5254 u117 117),Z679,Z679⟩,⟨Z1751,(R Z6913 u108 108),Z1751,Z1751⟩,⟨(R u114 Z2598 114),(R (R Z7750 u28 28) u108 108),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3860⟩,⟨⟨(R u65 Z847 65),Z5601,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z7077,Z1899,Z1899⟩,(R (R Z2877 u117 117) u127 127),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4297 u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z961 91),Z5661,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1954,(R Z7130 u28 28),Z1954,Z1954⟩,(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z289,(R (R Z4905 u84 84) u90 90),Z289,Z289⟩,⟨(R u71 Z1174 71),Z6715,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7440 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3451⟩,⟨⟨Z473,(R Z5117 u84 84),Z473,Z473⟩,⟨(R (R Z1631 u28 28) u64 64),Z6832,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2409 63),(R Z7595 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3690⟩,⟨⟨Z705,Z5305,Z705,Z705⟩,⟨(R u107 Z1808 107),(R Z6961 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2649,(R Z7813 u108 108),Z2649,Z2649⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4451,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z5709,Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z7191,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3121 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z321 71),(R Z4942 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6740,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2187 u122 122),(R Z7479 u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3512⟩,⟨⟨(R u12 Z555 12),(R Z5155 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1656,Z6864,Z1656,Z1656⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7663 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R Z5361 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1832,(R Z7000 u28 28),Z1832,Z1832⟩,⟨(R u56 Z2684 56),(R Z7851 u108 108),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4536,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z5766,Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z7268 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z338 7),Z5013,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z6779,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R u12 Z2258 12),Z7504,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3570⟩,⟨⟨(R u93 Z644 93),(R (R Z5204 u90 90) u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1723,Z6889,Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z7728 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3809⟩,⟨⟨Z800,(R (R Z5399 u90 90) u117 117),Z800,Z800⟩,⟨Z1860,Z7046,Z1860,Z1860⟩,Z2825,(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5864 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,Z7309,Z2067,Z2067⟩,Z3372⟩,⟨⟨(R u71 Z370 71),(R Z5061 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1546 126),(R Z6802 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2342 u125 125),(R Z7561 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3647⟩,⟨⟨Z683,Z5261,Z683,Z683⟩,⟨Z1756,Z6927,Z1756,Z1756⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7757 u28 28),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3864⟩,⟨⟨(R Z859 u89 89),Z5612,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1921 u117 117),Z7084,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u56 Z2897 56),Z4224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28096 ok28096)
