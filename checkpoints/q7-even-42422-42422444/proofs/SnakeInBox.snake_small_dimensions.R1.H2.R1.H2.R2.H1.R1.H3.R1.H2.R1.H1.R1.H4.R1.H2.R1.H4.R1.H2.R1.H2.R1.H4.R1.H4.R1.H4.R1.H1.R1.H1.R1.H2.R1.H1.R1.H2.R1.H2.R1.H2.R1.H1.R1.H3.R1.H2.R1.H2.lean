import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s18946 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 136354743648356) (lf 548875) (lf 548875)) (lf 16040452267) (lf 6510321749) (lf 3473729)) (node (node (lf 14026940557) (lf 127555697999884) (lf 14026940557) (lf 14026940557)) (lf 11584834534455804051498) (lf 1859747) (lf 3359103)) (node (node (lf 88521223397525) (lf 828759098794573850) (lf 88521223397525) (lf 88521223397525)) (lf 1468220762757849154) (lf 1957999) (lf 1026906483659030556)) (node (node (lf 125905692565637) (lf 127555698245674) (lf 125905692565637) (lf 125905692565637)) (lf 6107603027) (lf 958525) (lf 12482773050))) (node (node (node (lf 11074117765) (lf 9150593983432754987092) (lf 11074117765) (lf 11074117765)) (lf 3959873587) (lf 1826911) (lf 3375445)) (node (node (lf 5704491029) (lf 1044926382947483668) (lf 5704491029) (lf 5704491029)) (lf 35738356211743) (lf 1892455) (lf 1138752)) (node (node (lf 4228112411) (lf 882806692772347936) (lf 4228112411) (lf 4228112411)) (lf 1679437) (lf 974899) (lf 954857684640202796)) (node (node (lf 401445) (lf 1044953872617635888) (lf 401445) (lf 401445)) (lf 119311307415701) (lf 3350935) (lf 8265096210403906191418))) (node (node (node (lf 1155085) (lf 936836691275677728) (lf 1155085) (lf 1155085)) (lf 101167016476820) (lf 53332690018385) (lf 3375461)) (node (node (lf 188437) (lf 828750302432985110) (lf 188437) (lf 188437)) (lf 1441187619047604256) (lf 8781695141208057757862) (lf 100066027552796)) (node (node (lf 4362346525) (lf 7010555471708161441828) (lf 4362346525) (lf 4362346525)) (lf 8707854109071898132620) (lf 8121147495) (lf 8412634126500250615852)) (node (node (lf 26941055082509) (lf 8191291221909447508030) (lf 26941055082509) (lf 26941055082509)) (lf 5973401685) (lf 3326223) (lf 1035940071326974016))) (node (node (node (lf 1187975) (lf 7231799293808627335180) (lf 1187975) (lf 1187975)) (lf 135802102669463) (lf 8302034753247350751392) (lf 3375481)) (node (node (lf 120409073901723) (lf 855785094336987158) (lf 120409073901723) (lf 120409073901723)) (lf 1613893) (lf 130857723052202) (lf 116558702215196)) (node (node (lf 11476967587) (lf 882806693175001126) (lf 11476967587) (lf 11476967587)) (lf 14966972619) (lf 206716307144792) (lf 12214517814)) (node (lf 1433647) (lf 12765570287955625000986) (lf 3309867) (lf 125358553464916)))) (node (node (node (node (lf 1204357) (lf 8412670172889455689804) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 6241820701) (lf 3227973)) (node (node (lf 1812111379) (lf 6493929535256949604372) (lf 1812111379) (lf 1812111379)) (lf 104466155454618) (lf 13134604257418382426148) (lf 3473791)) (node (node (lf 88521223348365) (lf 6125057710773940551712) (lf 88521223348365) (lf 88521223348365)) (lf 126457193447558) (lf 16040911055) (lf 6863008545114027376684)) (node (node (lf 6912663591) (lf 891813893100847152) (lf 6912663591) (lf 6912663591)) (lf 14295916691) (lf 1711431637323710524) (lf 112162668904506))) (node (node (node (lf 13221798021) (lf 1117019159478976598) (lf 13221798021) (lf 13221798021)) (lf 1466515) (lf 53332690001951) (lf 3359063)) (node (node (lf 10537312389) (lf 855785094202769428) (lf 10537312389) (lf 10537312389)) (lf 96111964126363120197550110) (lf 131407277777123) (lf 1138774)) (node (node (lf 6375858207) (lf 7674701306558673305632) (lf 6375858207) (lf 6375858207)) (lf 51132727140421) (lf 2023651) (lf 1116987273641459756)) (node (node (lf 10994520702000933650442) (lf 999903583229689918) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 972894631594852500) (lf 3547567) (lf 13690830912))) (node (node (node (lf 1207006484530044938) (lf 999895882152001584) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 34638307581975) (lf 12986944728738600517712) (lf 3408231)) (node (node (lf 729109) (lf 6272631657866327261206) (lf 729109) (lf 729109)) (lf 5033730115) (lf 136904835916005) (lf 7822257242551085383708)) (node (node (lf 10625756967207516225564) (lf 7969849213937586257956) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 5436465223) (lf 974935) (lf 9150539918246993887276)) (node (node (lf 97318390292621) (lf 8191327260602071187536) (lf 97318390292621) (lf 97318390292621)) (lf 66526963769429) (lf 3277083) (lf 1008926169741606976))) (node (node (node (lf 1302667) (lf 828747003226963980) (lf 1302667) (lf 1302667)) (lf 135801968320663) (lf 9445746396616225063072) (lf 3473785)) (node (node (lf 8043618172539944263818) (lf 972878684648833046) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1459221260487139394) (lf 893029) (lf 125354795368476)) (node (node (lf 12013854883) (lf 972878685722574886) (lf 12013854883) (lf 12013854883)) (lf 16040845519) (lf 136905775456441) (lf 126456051843126)) (node (lf 3154468903) (lf 122610245066907) (lf 3522861) (lf 15033172054)))) (node (node (node (node (lf 1204363) (lf 8412697194487219961932) (lf 1204363) (lf 1204363)) (lf 401453) (lf 14832853197) (lf 3293511)) (node (node (lf 12013707411) (lf 1044917586854330388) (lf 12013707411) (lf 12013707411)) (lf 4094124077) (lf 125909316706469) (lf 11543830572)) (node (node (lf 990879889489084564) (lf 6494001599448057430048) (lf 990879889489084564) (lf 990879889489084564)) (lf 99739700883462732043010058) (lf 7449976881) (lf 8264961094718503436332)) (node (node (lf 127005875364007) (lf 7305766433879904206896) (lf 127005875364007) (lf 127005875364007)) (lf 1744981) (lf 17181802716) (lf 125356808634426))) (node (node (node (lf 106507) (lf 8486529214475047567450) (lf 106507) (lf 106507)) (lf 12550824099) (lf 123710025195727) (lf 3391835)) (node (node (lf 954848892909928580) (lf 8191210134026410508308) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015844192430) (lf 131407277777095) (lf 16644104312)) (node (node (lf 14966595743) (lf 1044953871543894048) (lf 14966595743) (lf 14966595743)) (lf 121509793849485) (lf 1859763) (lf 119858310889516)) (node (node (lf 12550774955) (lf 972886383511928902) (lf 12550774955) (lf 12550774955)) (lf 48934106488855) (lf 3244301) (lf 15033172032))) (node (node (node (lf 112711552835717) (lf 7010429357724455305228) (lf 112711552835717) (lf 112711552835717)) (lf 11437512780695877238806) (lf 123710025113761) (lf 3408241)) (node (node (lf 50031738724379) (lf 6494001593950499291158) (lf 50031738724379) (lf 50031738724379)) (lf 14161584323) (lf 16040960171) (lf 10469507100)) (node (node (lf 1008894837821505680) (lf 1044953871812329508) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6375989319) (lf 7986667575) (lf 7822257256844736544822)) (node (lf 130304007577765) (lf 136904298930389) (lf 3211559) (lf 119860458373196))) (node (node (node (lf 1433735) (lf 1044925282898968588) (lf 1433735) (lf 1433735)) (lf 9076626847213796245654) (lf 15504023779) (lf 3219847)) (node (node (lf 18143888236565) (lf 7453367393773962166294) (lf 18143888236565) (lf 18143888236565)) (lf 117111747289221) (lf 7315693613) (lf 918820091662532636)) (node (node (lf 8338730055520019054755) (lf 8191210143922015158310) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 123709085573325) (lf 141303956054201) (lf 8412634131997808754742)) (node (lf 7449468967) (lf 999920078253867162) (lf 3359035) (lf 123159932829786)))) (node (node (node (node (lf 1597587) (lf 8412697198885266473044) (lf 1597587) (lf 1597587)) (lf 11879694508) (lf 15101304989) (lf 3244363)) (node (node (lf 14161207443) (lf 7969714097152671875092) (lf 14161207443) (lf 14161207443)) (lf 4094009373) (lf 1062977070778040484) (lf 12483354682)) (node (node (lf 2214846491) (lf 828759099197227040) (lf 2214846491) (lf 2214846491)) (lf 13758980291) (lf 202317387923504) (lf 7822257251347178405932)) (node (node (lf 1035927981531652230) (lf 7969885249331675054128) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 119311307530389) (lf 210014640521278) (lf 8043699252721969889338))) (node (node (node (lf 1155211) (lf 792716005641420822) (lf 1155211) (lf 1155211)) (lf 12013838485) (lf 123160269275294) (lf 3408225)) (node (node (lf 100065692762246) (lf 7674755343157132083220) (lf 100065692762246) (lf 100065692762246)) (lf 35738356260913) (lf 131407143526567) (lf 7822194192156302082076)) (node (node (lf 12819095703) (lf 1044926384021225508) (lf 12819095703) (lf 12819095703)) (lf 130305886822541) (lf 958565) (lf 136350985551916)) (node (node (lf 1417261) (lf 127557845844056) (lf 1417261) (lf 1417261)) (lf 103367511432038939215151126) (lf 3211535) (lf 954875276826345536))) (node (node (node (lf 7527046280383705464964) (lf 6051207673089068548108) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 105015777091751) (lf 123709622460577) (lf 3506545)) (node (node (lf 102815008792731) (lf 828759098526138390) (lf 102815008792731) (lf 102815008792731)) (lf 15235342531) (lf 16040681643) (lf 1008892084880932892)) (node (node (lf 1335331) (lf 828759099599880230) (lf 1335331) (lf 1335331)) (lf 14027448519) (lf 2039929) (lf 954863182198341686)) (node (lf 1062946280693907620) (lf 16644833497) (lf 3457321) (lf 136353133035596))) (node (node (node (lf 1695919) (lf 828759097855049740) (lf 1695919) (lf 1695919)) (lf 16644513974) (lf 1892579) (lf 3441021)) (node (node (lf 18143888187405) (lf 1044953870872805398) (lf 18143888187405) (lf 18143888187405)) (lf 954875284410613892) (lf 1941677) (lf 8043735265026314502172)) (node (node (lf 125905692565667) (lf 1044957170481479718) (lf 125905692565667) (lf 125905692565667)) (lf 1008921229322190992) (lf 1153058410315055288) (lf 8486457137089800208438)) (node (lf 12819243183) (lf 6510321755) (lf 3350935) (lf 125359358771296))))) (node (node (node (node (node (lf 548899) (lf 136354877866086) (lf 548899) (lf 548899)) (lf 12819226791) (lf 6510321741) (lf 3522881)) (node (node (lf 11879587985) (lf 8191327223218675843084) (lf 11879587985) (lf 11879587985)) (lf 11584834534455804051482) (lf 1876069) (lf 3383707)) (node (node (lf 88521223397517) (lf 7969786158045244817434) (lf 88521223397517) (lf 88521223397517)) (lf 1468229558850871362) (lf 909415) (lf 8412697168098940895260)) (node (node (lf 15369281669) (lf 1044939578563608618) (lf 15369281669) (lf 15369281669)) (lf 6107619411) (lf 893021) (lf 954865381221597242))) (node (node (node (lf 13221601413) (lf 9150621005030519259220) (lf 13221601413) (lf 13221601413)) (lf 1499315) (lf 53332690034775) (lf 3391829)) (node (node (lf 10537312403) (lf 828759098391920660) (lf 10537312403) (lf 10537312403)) (lf 4362592311) (lf 61029808136231) (lf 13691314252)) (node (node (lf 6375596059) (lf 972878685319921696) (lf 6375596059) (lf 6375596059)) (lf 44535388921925) (lf 811059) (lf 94563771875372)) (node (node (lf 162730942447652) (lf 1044957171152568368) (lf 162730942447652) (lf 162730942447652)) (lf 121510330671253) (lf 3449251) (lf 8412670162993851039802))) (node (node (node (lf 42334217805837) (lf 101166881873968) (lf 42334217805837) (lf 42334217805837)) (lf 11946721428) (lf 53332690018337) (lf 3391845)) (node (node (lf 270359) (lf 7010483406417541988374) (lf 270359) (lf 270359)) (lf 1441187618913386528) (lf 9076843046387410583718) (lf 8412535038512355262492)) (node (node (lf 6509830173) (lf 7969786163542802956324) (lf 6509830173) (lf 6509830173)) (lf 8707854107422429315212) (lf 8121147479) (lf 8043735273822407524396)) (node (node (lf 90673421238059478307651620) (lf 8191327250706466537534) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 66526963769431) (lf 3162391) (lf 981901273039798336))) (node (node (node (lf 1302673) (lf 7453160222693544607756) (lf 1302673) (lf 1302673)) (lf 105015642841255) (lf 9445746397716005191840) (lf 3408249)) (node (node (lf 120409073868947) (lf 882806692101259286) (lf 120409073868947) (lf 120409073868947)) (lf 55531042086981) (lf 129757540335786) (lf 10469687324)) (node (node (lf 12013838499) (lf 891813892429758502) (lf 12013838499) (lf 12013838499)) (lf 16040714443) (lf 141303956300009) (lf 119858981978166)) (node (lf 3288719403) (lf 12765561280206010400794) (lf 3326251) (lf 126458065109076)))) (node (node (node (node (lf 1335429) (lf 9150539935839179931724) (lf 1335429) (lf 1335429)) (lf 3288719405) (lf 6241755165) (lf 3342661)) (node (node (lf 1812127763) (lf 828744804740546580) (lf 1812127763) (lf 1812127763)) (lf 104466155389082) (lf 13134604257418382180388) (lf 3506559)) (node (node (lf 121506840682645) (lf 6493992592248802672672) (lf 121506840682645) (lf 121506840682645)) (lf 126457663250566) (lf 16040911023) (lf 819749694476828716)) (node (node (lf 10847144912193109418018) (lf 972878686393663536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14698569923) (lf 2105581) (lf 12482953274))) (node (node (node (lf 1237127) (lf 8412724223781565628506) (lf 1237127) (lf 1237127)) (lf 12550856883) (lf 6510338127) (lf 3424599)) (node (node (lf 117108525670533) (lf 972878684514615316) (lf 117108525670533) (lf 117108525670533)) (lf 105015911309487) (lf 128108608643271) (lf 15301927012)) (node (node (lf 10805829787) (lf 7969849211738563002400) (lf 10805829787) (lf 10805829787)) (lf 44535388872717) (lf 2023635) (lf 112161729380396)) (node (node (lf 11745468587) (lf 127556101013566) (lf 11745468587) (lf 11745468587)) (lf 990909030104334484) (lf 3383707) (lf 14227767360))) (node (node (node (lf 95118293082253) (lf 127555160940592) (lf 95118293082253) (lf 95118293082253)) (lf 11437260579116744491030) (lf 12986944728738600517664) (lf 3424615)) (node (node (lf 729121) (lf 6493992586751244533782) (lf 729121) (lf 729121)) (lf 5033746499) (lf 15638249700) (lf 8043618171436002656284)) (node (node (lf 123705863954589) (lf 8191210142822503530532) (lf 123705863954589) (lf 123705863954589)) (lf 6376005711) (lf 974903) (lf 8265123224305089069100)) (node (node (lf 95119232770189) (lf 1044953874765119568) (lf 95119232770189) (lf 95119232770189)) (lf 6510288981) (lf 3391773) (lf 1026943867054456896))) (node (node (node (lf 1433739) (lf 7010456379322219577356) (lf 1433739) (lf 1433739)) (lf 7010591510958326464662) (lf 1859683) (lf 3506553)) (node (node (lf 8043618171440365453450) (lf 127555698081814) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 117111747289283) (lf 893005) (lf 126454307012636)) (node (node (lf 15235080355) (lf 999900283486847014) (lf 15235080355) (lf 15235080355)) (lf 1712209) (lf 136905775325369) (lf 136351656640566)) (node (lf 4228243499) (lf 122610245001371) (lf 3359031) (lf 15301640278)))) (node (node (node (node (lf 1335435) (lf 9150593979034708475980) (lf 1335435) (lf 1335435)) (lf 4362477613) (lf 14832853149) (lf 3342663)) (node (node (lf 14161191059) (lf 7010456383720266088468) (lf 14161191059) (lf 14161191059)) (lf 4094124061) (lf 130307766132901) (lf 11543863340)) (node (node (lf 990879889489084556) (lf 828753601639006240) (lf 990879889489084556) (lf 990879889489084556)) (lf 12175202411205714526218) (lf 7449747505) (lf 837764092986343468)) (node (node (lf 819750800901554310) (lf 7969849220534656024624) (lf 819750800901554310) (lf 819750800901554310)) (lf 102762974726248130400632900) (lf 7449862207) (lf 126456320278586))) (node (node (node (lf 221195) (lf 9150612001129799385178) (lf 221195) (lf 221195)) (lf 12550824083) (lf 123160269373646) (lf 3440987)) (node (node (lf 5838921751) (lf 1044939577087213588) (lf 5838921751) (lf 5838921751)) (lf 105015844192414) (lf 131407277777063) (lf 16644137080)) (node (node (lf 10671579287) (lf 1044957170078826528) (lf 10671579287) (lf 10671579287)) (lf 130305886871693) (lf 1728691) (lf 123156845821996)) (node (node (lf 12550791339) (lf 127556637884486) (lf 12550791339) (lf 12550791339)) (lf 52232641470535) (lf 3260685) (lf 15301640256))) (node (node (node (lf 112711552966797) (lf 7231790286609372577804) (lf 112711552966797) (lf 112711552966797)) (lf 11437512784544503480342) (lf 123709890961569) (lf 3441009)) (node (node (lf 85231410240267290920763402) (lf 828753600967917590) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 15235326147) (lf 15906660555) (lf 918820090991345692)) (node (node (lf 123156108132508) (lf 1044957170347261988) (lf 123156108132508) (lf 123156108132508)) (lf 7449731143) (lf 16712130791) (lf 8264979114614571089974)) (node (lf 130304007577741) (lf 15034163412) (lf 3227943) (lf 123158993305676))) (node (node (node (lf 1695879) (lf 828753600296828940) (lf 1695879) (lf 1695879)) (lf 9076653869361651826838) (lf 1876195) (lf 3375485)) (node (node (lf 18143888236557) (lf 7674728322658879438870) (lf 18143888236557) (lf 18143888236557)) (lf 125907840311429) (lf 7315497005) (lf 8265060165114212745244)) (node (node (lf 1351717) (lf 1044939578295173158) (lf 1351717) (lf 1351717)) (lf 123709085556881) (lf 136904835801273) (lf 8043735279319965663286)) (node (lf 7449600047) (lf 999920078253801626) (lf 3391803) (lf 125358956118106)))) (node (node (node (node (lf 1597603) (lf 8486484175180238897236) (lf 1597603) (lf 1597603)) (lf 97318457409680) (lf 14832804045) (lf 3178833)) (node (node (lf 14161240211) (lf 1044923084412551188) (lf 14161240211) (lf 14161240211)) (lf 1564735) (lf 1044961022799544484) (lf 12483387450)) (node (node (lf 4228128799) (lf 7969786161343779700768) (lf 4228128799) (lf 4228128799)) (lf 14698520779) (lf 958547) (lf 8264979109117012951084)) (node (node (lf 3288653861) (lf 7969903263730184568880) (lf 3288653861) (lf 3288653861)) (lf 121510330785941) (lf 17249018081) (lf 8265060181606887161914))) (node (node (node (lf 1269899) (lf 101165137043478) (lf 1269899) (lf 1269899)) (lf 12416491669) (lf 122610177917086) (lf 3440993)) (node (node (lf 100066162565254) (lf 8191327227616722354196) (lf 100066162565254) (lf 100066162565254)) (lf 35738356162593) (lf 127008828350631) (lf 8043555121041219354652)) (node (node (lf 14966579351) (lf 828755800930730020) (lf 14966579351) (lf 14966579351)) (lf 8707854109071898132676) (lf 958549) (lf 7822338316140471222316)) (node (node (lf 26941055131685) (lf 130857454469230) (lf 26941055131685) (lf 26941055131685)) (lf 1777753) (lf 3244303) (lf 981896874993221696))) (node (node (node (lf 7527046286980775231620) (lf 6272568601973985820684) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 105015777091735) (lf 141302345441441) (lf 3539313)) (node (node (lf 102814874558611) (lf 7010555464011580047382) (lf 102814874558611) (lf 102814874558611)) (lf 14161633475) (lf 15235375275) (lf 1026906483658850332)) (node (node (lf 2885984291) (lf 7969786164642314584102) (lf 2885984291) (lf 2885984291)) (lf 14966989007) (lf 1693419988264583256) (lf 1008906378532094006)) (node (lf 1062946280693907596) (lf 136354476007636) (lf 3195179) (lf 14227783764))) (node (node (node (lf 7600842271574581133446) (lf 1044931879968833548) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1531963) (lf 15504007363) (lf 3473789)) (node (node (lf 51129237020685) (lf 7010483408616565243930) (lf 51129237020685) (lf 51129237020685)) (lf 1026932878448541828) (lf 15906676941) (lf 8265096193911231774748)) (node (node (lf 15369281699) (lf 1071984265803972646) (lf 15369281699) (lf 15369281699)) (lf 123159329751184) (lf 1121531562716496056) (lf 8265123229802647207990)) (node (lf 16040468655) (lf 6241869909) (lf 3375425) (lf 126458870415456))))) (node (node (node (node (node (lf 1106053) (lf 8043735291414593568844) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 6510321693) (lf 3547567)) (node (node (lf 14027071633) (lf 5903633724897170210836) (lf 14027071633) (lf 14027071633)) (lf 105015911211163) (lf 59930162274341) (lf 3408255)) (node (node (lf 86322065875085) (lf 972878684917268506) (lf 86322065875085) (lf 86322065875085)) (lf 1468229559387799623) (lf 909391) (lf 8412724189696705167388)) (node (node (lf 1026915284114751620) (lf 855785096081817648) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698586323) (lf 892989) (lf 1008908577555349562))) (node (node (node (lf 11074183301) (lf 1117012562409111638) (lf 11074183301) (lf 11074183301)) (lf 1532083) (lf 6510338139) (lf 3424597)) (node (node (lf 117108525670547) (lf 7969786154746709934100) (lf 117108525670547) (lf 117108525670547)) (lf 4362592303) (lf 13208400242012121219110) (lf 14228185172)) (node (node (lf 4228112407) (lf 127555698163744) (lf 4228112407) (lf 4228112407)) (lf 44535388921869) (lf 679987) (lf 1008900880973955116)) (node (node (lf 1400875) (lf 882809992917844030) (lf 1400875) (lf 1400875)) (lf 990910679573217476) (lf 3482023) (lf 8265123232001670463546))) (node (node (node (lf 1206988891270258698) (lf 891809491094913072) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 12349374612) (lf 53332689952801) (lf 3424613)) (node (node (lf 729111) (lf 7969714098252183502870) (lf 729111) (lf 729111)) (lf 1597507) (lf 9076870068535266164902) (lf 102265050841116)) (node (node (lf 53330676293661) (lf 1044931881579446308) (lf 53330676293661) (lf 53330676293661)) (lf 8707854109071898083468) (lf 8121147447) (lf 8265096202707324796972)) (node (node (lf 90673421238059478307602444) (lf 1044953873557159998) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6510288983) (lf 3490073) (lf 1008922871206674496))) (node (node (node (lf 1433745) (lf 7674521151578461880332) (lf 1433745) (lf 1433745)) (lf 105015642742935) (lf 9445746397716005126304) (lf 3424633)) (node (node (lf 6862900449933387776138) (lf 909828289865531414) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1459212463857246274) (lf 130857051963562) (lf 119857237147676)) (node (node (lf 15235063971) (lf 909828290939273254) (lf 15235063971) (lf 15235063971)) (lf 14966972615) (lf 141303956299961) (lf 123157516910646)) (node (lf 4228259887) (lf 122610379350171) (lf 3391789) (lf 136353669906516)))) (node (node (node (node (lf 1597573) (lf 981896874993303628) (lf 1597573) (lf 1597573)) (lf 401455) (lf 15101305051) (lf 3211591)) (node (node (lf 10134659219) (lf 7010438369321756573716) (lf 10134659219) (lf 10134659219)) (lf 102816283967642) (lf 128108474425541) (lf 3539327)) (node (node (lf 121506840682637) (lf 7969732118148251156512) (lf 121506840682637) (lf 121506840682637)) (lf 1035941177349128326) (lf 131407076245678) (lf 100067101294636)) (node (node (lf 100617059360931) (lf 127555698294832) (lf 100617059360931) (lf 100617059360931)) (lf 14698569875) (lf 2105565) (lf 119859250413626))) (node (node (node (lf 1368199) (lf 8486511200076538052698) (lf 1368199) (lf 1368199)) (lf 12282388643) (lf 6510338079) (lf 3490135)) (node (node (lf 14295474325) (lf 7231979442191768993812) (lf 14295474325) (lf 14295474325)) (lf 105015911309471) (lf 128108608643239) (lf 15301959780)) (node (node (lf 10805829783) (lf 8191210140623480274976) (lf 10805829783) (lf 10805829783)) (lf 51132727140365) (lf 2023603) (lf 116559775957036)) (node (node (lf 102815948431523) (lf 972885284000301124) (lf 102815948431523) (lf 102815948431523)) (lf 990910679573102740) (lf 3178765) (lf 704576))) (node (node (node (lf 95118293049477) (lf 1071953476190060592) (lf 95118293049477) (lf 95118293049477)) (lf 11437512784544503578662) (lf 12986944728738600452128) (lf 3285391)) (node (node (lf 1261056276323024916) (lf 7969732112650693017622) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 13356277955) (lf 16644907238) (lf 8264979100320919928860)) (node (node (lf 123705863938193) (lf 1044949473765752868) (lf 123705863938193) (lf 123705863938193)) (lf 7449747535) (lf 7986798679) (lf 9150593961442522431532)) (node (node (lf 130303739125925) (lf 1044957173836922968) (lf 130303739125925) (lf 130303739125925)) (lf 8120901717) (lf 3490077) (lf 116561923440716))) (node (node (node (lf 1695883) (lf 7010483400919983849484) (lf 1695883) (lf 1695883)) (lf 9076653869361651925158) (lf 6913040483) (lf 3539321)) (node (node (lf 8043618172539877081226) (lf 7969849206241004863510) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 125908377182403) (lf 892973) (lf 136349911810076)) (node (node (lf 12013887651) (lf 127555698212902) (lf 12013887651) (lf 12013887651)) (lf 6510223437) (lf 141303956185305) (lf 7822338321638029361206)) (node (lf 7449468971) (lf 120410684874907) (lf 3424567) (lf 15435874390)))) (node (node (node (node (lf 1597579) (lf 1035944469373567060) (lf 1597579) (lf 1597579)) (lf 532529) (lf 15101305045) (lf 3162443)) (node (node (lf 10403111059) (lf 828750302298767380) (lf 10403111059) (lf 10403111059)) (lf 4362575917) (lf 128108474179749) (lf 12214919222)) (node (node (lf 990878240020267148) (lf 7969741125347505913888) (lf 990878240020267148) (lf 990878240020267148)) (lf 13893214411) (lf 202317522370608) (lf 102266124582956)) (node (node (lf 1035923583015338118) (lf 1044939578966261808) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 102762974726248130400632852) (lf 210014640652382) (lf 136351925076026))) (node (node (node (lf 352267) (lf 792710508083281932) (lf 352267) (lf 352267)) (lf 12416606373) (lf 123160269373598) (lf 3318163)) (node (node (lf 10256777044239291965458) (lf 7453367392674450538516) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 105015844126878) (lf 135805324288199) (lf 94568469331996)) (node (node (lf 12819095707) (lf 828753601907441700) (lf 12819095707) (lf 12819095707)) (lf 130306155323589) (lf 135255098540210) (lf 125355869110316)) (node (node (lf 12550758563) (lf 972888582535184458) (lf 12550758563) (lf 12550758563)) (lf 65427317907527) (lf 3326221) (lf 15435874368))) (node (node (node (lf 6346382602072256233604) (lf 7453151215494289850380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105015777091763) (lf 123709890896033) (lf 3457393)) (node (node (lf 85232590831888008332066826) (lf 7969741119849947774998) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 13624729795) (lf 15906660523) (lf 954848888547180572)) (node (node (lf 123156108132496) (lf 1071984265669754916) (lf 123156108132496) (lf 123156108132496)) (lf 7449862223) (lf 16712130743) (lf 8412553067204515938358)) (node (lf 130303739076749) (lf 136354476007636) (lf 3309863) (lf 125358016593996))) (node (node (node (lf 1433759) (lf 828755799320117260) (lf 1433759) (lf 1433759)) (lf 9076653868811560468630) (lf 15369789635) (lf 3391869)) (node (node (lf 15944730714125) (lf 7674755344256643710998) (lf 15944730714125) (lf 15944730714125)) (lf 125908377182341) (lf 1941733) (lf 8412634117704157593628)) (node (node (lf 6778363941) (lf 1044949473899970598) (lf 6778363941) (lf 6778363941)) (lf 123159329751244) (lf 1153058410315186392) (lf 8265096208204882935862)) (node (lf 11879702699) (lf 990912328639266970) (lf 3522875) (lf 126458467762266)))) (node (node (node (node (lf 7158066364012550996100) (lf 8412724220483030745172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879694480) (lf 14832803997) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 828753600833699860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738356244535) (lf 1062975421309026468) (lf 918836587893719098)) (node (node (lf 6375612447) (lf 1044931881311010848) (lf 6375612447) (lf 6375612447)) (lf 14698504387) (lf 958515) (lf 11543248940)) (node (node (lf 319525) (lf 7969930285327948841008) (lf 319525) (lf 319525)) (lf 117112149942421) (lf 17249009888) (lf 8412634134196832010298))) (node (node (node (lf 1400971) (lf 1071939182538899478) (lf 1400971) (lf 1400971)) (lf 12349489316) (lf 1843297) (lf 3490145)) (node (node (lf 819742003734659206) (lf 1044953870738587668) (lf 819742003734659206) (lf 819742003734659206)) (lf 1441187619047702576) (lf 9076870068535266394310) (lf 8412490002516081475612)) (node (node (lf 14966841503) (lf 1044928583044513828) (lf 14966841503) (lf 14966841503)) (lf 8117504253868195217548) (lf 2023543) (lf 8043699245025388494892)) (node (node (lf 26941055131661) (lf 7969876249829001691198) (lf 26941055131661) (lf 26941055131661)) (lf 53332287348821) (lf 3260687) (lf 1008918473160097856))) (node (node (node (lf 1216014783430770698) (lf 6493929530858903093260) (lf 1216014783430770698) (lf 1216014783430770698)) (lf 101717107859607) (lf 141302345375905) (lf 3359091)) (node (node (lf 120407060603027) (lf 7969786155846221561878) (lf 120407060603027) (lf 120407060603027)) (lf 15235375299) (lf 130857723248842) (lf 1035913683047809052)) (node (node (lf 2886000675) (lf 1044931881713664038) (lf 2886000675) (lf 2886000675)) (lf 16040730831) (lf 206716307161204) (lf 112162400469046)) (node (lf 1062944631225090188) (lf 1794139) (lf 3244331) (lf 119860995244116))) (node (node (node (lf 10805715085) (lf 855785093665898508) (lf 10805715085) (lf 10805715085)) (lf 34638576115739) (lf 15504007331) (lf 3506557)) (node (node (lf 85837127663781805736280084) (lf 828752501724708890) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1026937276495052932) (lf 15906676909) (lf 8412670146501176623132)) (node (node (lf 11611185285) (lf 828759099868315690) (lf 11611185285) (lf 11611185285)) (lf 123159329734800) (lf 958573) (lf 8412724203990356328502)) (node (lf 11745452199) (lf 6241869901) (lf 3408193) (lf 136354475212896))))) (node (node (node (node (node (lf 1138821) (lf 8265096220299510841420) (lf 1138821) (lf 1138821)) (lf 16040583343) (lf 6241820749) (lf 3178821)) (node (node (lf 14027202705) (lf 6124994653782087483412) (lf 14027202705) (lf 14027202705)) (lf 104466155454634) (lf 13134604257418382426180) (lf 3441023)) (node (node (lf 121506572230805) (lf 127555698114586) (lf 121506572230805) (lf 121506572230805)) (lf 113263053914246) (lf 909359) (lf 8486511165991677591580)) (node (node (lf 1368103) (lf 882806693846089776) (lf 1368103) (lf 1368103)) (lf 14295916739) (lf 761917) (lf 1026922976333267002))) (node (node (node (lf 13221666949) (lf 1117015860944044118) (lf 13221666949) (lf 13221666949)) (lf 1466531) (lf 6510338135) (lf 3490133)) (node (node (lf 14295408787) (lf 1044931880505704468) (lf 14295408787) (lf 14295408787)) (lf 4228341815) (lf 13208400242012120989734) (lf 1106006)) (node (node (lf 6375596055) (lf 7231979448788838760480) (lf 6375596055) (lf 6375596055)) (lf 42336231399437) (lf 13651122103079349665842) (lf 1026915279751872556)) (node (node (lf 10994466657705893576714) (lf 909831590682116158) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 990910679573217428) (lf 3514795) (lf 8412724206189379584058))) (node (node (node (lf 1207006483456303114) (lf 972874284387729456) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 1499191) (lf 53332287299617) (lf 3539301)) (node (node (lf 270357) (lf 1044923084546768918) (lf 270357) (lf 270357)) (lf 4765294659) (lf 9076870067985174806694) (lf 7527109337371195686940)) (node (node (lf 6510092321) (lf 855785095276511268) (lf 6510092321) (lf 6510092321)) (lf 5436465227) (lf 974951) (lf 8412670155297269645356)) (node (node (lf 97318390292645) (lf 1044957172092092478) (lf 97318390292645) (lf 97318390292645)) (lf 8120901719) (lf 3195163) (lf 125351037157440))) (node (node (node (lf 1695889) (lf 7969669056758351577100) (lf 1695889) (lf 1695889)) (lf 135802505322663) (lf 9445746397715736690848) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 936849887629803542) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1459221259950268482) (lf 1941613) (lf 123155772080156)) (node (node (lf 11476983971) (lf 936849888703545382) (lf 11476983971) (lf 11476983971)) (lf 16040714439) (lf 136905775456473) (lf 125356540198966)) (node (lf 7449485359) (lf 122610245066955) (lf 3457325) (lf 14630469718)))) (node (node (node (node (lf 1597575) (lf 8265123241897275113548) (lf 1597575) (lf 1597575)) (lf 4362477613) (lf 14832853205) (lf 3227975)) (node (node (lf 10403094675) (lf 7969669061156398088212) (lf 10403094675) (lf 10403094675)) (lf 4362575931) (lf 128108474425509) (lf 10470088732)) (node (node (lf 720662262378037388) (lf 1044925284241145888) (lf 720662262378037388) (lf 720662262378037388)) (lf 1663051) (lf 7449976913) (lf 7822239236948668891180)) (node (node (lf 127005875298467) (lf 1071957878195994672) (lf 127005875298467) (lf 127005875298467)) (lf 981901281160872082) (lf 1941725) (lf 123157785346106))) (node (node (node (lf 1630343) (lf 9150593986731289870426) (lf 1630343) (lf 1630343)) (lf 12282388627) (lf 6376087639) (lf 3359067)) (node (node (lf 14295408773) (lf 7969849205141493235732) (lf 14295408773) (lf 14295408773)) (lf 860289795624386718) (lf 135805726957799) (lf 15436144742)) (node (node (lf 12819112095) (lf 1044939577892519968) (lf 12819112095) (lf 12819112095)) (lf 112713566560397) (lf 1859795) (lf 11543429164)) (node (node (lf 11611234467) (lf 127556503666756) (lf 11611234467) (lf 11611234467)) (lf 52232775721031) (lf 3195149) (lf 14630469696))) (node (node (node (lf 112710479093893) (lf 999913474338046032) (lf 112710479093893) (lf 112710479093893)) (lf 11437512784544503578646) (lf 123710025179297) (lf 3375473)) (node (node (lf 1269787) (lf 1044925283570057238) (lf 1269787) (lf 1269787)) (lf 13624713411) (lf 16644907236) (lf 8412553052910864777244)) (node (node (lf 88521290514576) (lf 8191327236412815376420) (lf 88521290514576) (lf 88521290514576)) (lf 5302214727) (lf 7986798647) (lf 102266795671606)) (node (node (lf 97318390243469) (lf 1071984269159415896) (lf 97318390243469) (lf 97318390243469)) (lf 8120967257) (lf 3178785) (lf 13690912844))) (node (node (node (lf 1302663) (lf 7969714092754625363980) (lf 1302663) (lf 1302663)) (lf 9076653869361651925142) (lf 6778806307) (lf 3187075)) (node (node (lf 1286173) (lf 1044939577221431318) (lf 1286173) (lf 1286173)) (lf 125908377247941) (lf 7315693645) (lf 7822338307344378200092)) (node (node (lf 15235113123) (lf 1071957877524906022) (lf 15235113123) (lf 15235113123)) (lf 1513262256791076940) (lf 141303956185273) (lf 8265060179407863906358)) (node (lf 4228243495) (lf 999920078253867210) (lf 3522871) (lf 16643981398)))) (node (node (node (node (lf 1335443) (lf 8265123246295321624660) (lf 1335443) (lf 1335443)) (lf 97318457409680) (lf 15101305037) (lf 3195211)) (node (node (lf 12013723795) (lf 7010483405318030360596) (lf 12013723795) (lf 12013723795)) (lf 4362575901) (lf 1062977070778040516) (lf 12214951990)) (node (node (lf 990879889489035404) (lf 1044926383752790048) (lf 990879889489035404) (lf 990879889489035404)) (lf 120410282221763) (lf 1657385143260282928) (lf 7527109346167288709164)) (node (node (lf 1035927981061849222) (lf 7969876242132420296752) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 119311307530437) (lf 210014640652350) (lf 7822338323837052616762))) (node (node (node (lf 614411) (lf 747680009367633942) (lf 614411) (lf 614411)) (lf 12416606357) (lf 1008928926708908190) (lf 3375457)) (node (node (lf 86871553228934) (lf 7674728321559367811092) (lf 86871553228934) (lf 86871553228934)) (lf 105015575691422) (lf 128108608413863) (lf 7527046286976412385308)) (node (node (lf 14966579355) (lf 7969741127546529169444) (lf 14966579355) (lf 14966579355)) (lf 121509793800333) (lf 991349) (lf 126455380754476)) (node (node (lf 6862972516324592599178) (lf 127557308973136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 52232641372183) (lf 3162383) (lf 16643981376))) (node (node (node (lf 7526974222789667537028) (lf 7674512144379207122956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 101717107957927) (lf 141302345441489) (lf 3482023)) (node (node (lf 87421711769747) (lf 6494019608349008805910) (lf 87421711769747) (lf 87421711769747)) (lf 14161600707) (lf 15906463915) (lf 981870486714056732)) (node (node (lf 123156108116112) (lf 828755801064947750) (lf 123156108116112) (lf 123156108116112)) (lf 14027448523) (lf 16577781943) (lf 12214337590)) (node (lf 792728653582860428) (lf 16644776148) (lf 3424553) (lf 126457528238156))) (node (node (node (lf 1695903) (lf 1044928581433901068) (lf 1695903) (lf 1695903)) (lf 16711622839) (lf 15369789603) (lf 3416479)) (node (node (lf 51129237069837) (lf 8191327228716233981974) (lf 51129237069837) (lf 51129237069837)) (lf 1026937276964839618) (lf 1941709) (lf 954848888681562140)) (node (node (lf 11611185315) (lf 1044953871946547238) (lf 11611185315) (lf 11611185315)) (lf 114912791199888) (lf 1153058410315186360) (lf 8412670160794827784246)) (node (lf 11879702695) (lf 1810525) (lf 3309887) (lf 136354072559706)))) (node (node (node (node (lf 10000375941) (lf 8486511196778003169364) (lf 10000375941) (lf 10000375941)) (lf 11879678096) (lf 14832738461) (lf 3342673)) (node (node (lf 1220629) (lf 7969741118750436147220) (lf 1220629) (lf 1220629)) (lf 4362592315) (lf 1062977070777794724) (lf 1105984)) (node (node (lf 2080595991) (lf 855785095008075808) (lf 2080595991) (lf 2080595991)) (lf 8043708269824413548682) (lf 974947) (lf 918828887084367916)) (node (node (lf 401447) (lf 8191327243009885143088) (lf 401447) (lf 401447)) (lf 121510599237829) (lf 3318163) (lf 8043735281518988918842))) (node (node (node (lf 1663115) (lf 936833392740794394) (lf 1663115) (lf 1663115)) (lf 12349489300) (lf 53332690051105) (lf 3514795)) (node (node (lf 2214780949) (lf 6493974572352735019030) (lf 2214780949) (lf 2214780949)) (lf 1441187619047702560) (lf 9076870068535266394278) (lf 8486276978811053899804)) (node (node (lf 1318945) (lf 828759099465662500) (lf 1318945) (lf 1318945)) (lf 8707800064226900869260) (lf 991351) (lf 8265060173910305767468)) (node (node (lf 24741897609229) (lf 7969930293024530235454) (lf 24741897609229) (lf 24741897609229)) (lf 66526426882133) (lf 3293455) (lf 1026932871938015296))) (node (node (node (lf 1187979) (lf 828744804203675660) (lf 1187979) (lf 1187979)) (lf 135802102669479) (lf 9445746397716005191888) (lf 3252619)) (node (node (lf 120409073885339) (lf 1044931880639922198) (lf 120409073885339) (lf 120409073885339)) (lf 8338874188302428700867) (lf 130857723248810) (lf 112160655638556)) (node (node (lf 11208532131) (lf 855785095410728998) (lf 11208532131) (lf 11208532131)) (lf 13893198023) (lf 1693419988264583256) (lf 116560447045686)) (node (lf 1062946280693858444) (lf 52232909840411) (lf 3260715) (lf 123159530176596))) (node (node (node (lf 11879456909) (lf 972878683977744396) (lf 11879456909) (lf 11879456909)) (lf 34638576050203) (lf 1859779) (lf 3539325)) (node (node (lf 85837127663781805736230924) (lf 828753601236353050) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1026937276964839556) (lf 15906480301) (lf 981870486714236956)) (node (node (lf 15369347237) (lf 1044931881982099498) (lf 15369347237) (lf 15369347237)) (lf 5839167571) (lf 958557) (lf 8486511180285328752694)) (node (lf 12819226795) (lf 6241869853) (lf 3440961) (lf 126459138850916))))))
set_option maxRecDepth 524288 in
private def p18946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ade05b8019060d2ad616982fc95670da42e74ab188e6138a557c365060d2ab619580469557106c1d34aa9846a14d2553c1d50b212a9600d82fa82c7058c0c245cf840e14320a4c5cf02912a8e112828c9543180c2c44a9f89d2185254ec4f70b212a5e09c80ba94a30b3417e4a3f810a0542509c5890c060afa169c2d305a214d24e8c02103aa0ce402c467f824616da33bc207056d19d633e861f089119be2b984cc84e7042454b426b84d614b41394667806228fa2d0c34f0b41192e20f8a1286270d2418140d38066034a024c0310091069e01a81a681ab00cc06a40458062011201bc03706250c4601b8310808f00c402343958a760e520d4c0350351157629b855c8ac314dc2b043938a760e4a322c29513a1122e29c848a890f14e424344898a72122231fc6670c9518ae333862a8bdb199c2f645d78cce175a31ec6670c89185633b86748bcb19dc2f245cb8cee172a2dbc66f0b6d181633786148c07181430145f58c0a17d22f4c6050bd1187e31f863c8b9b18fc2e645f98bf2187a305c5f90c15162633f85888cfb19f42c446758cea1622339c6730b1119ee33d85888cf319e42c449f9805a2942228c08508a10c7e01f831e80b700e402d4059807201620c9c02d0325065e0168196832b00b40ca4199805a06620dbc03d036d277e01e89f8817b00ac05e40578072015a02ac03900a902de01580b686bf00ec4ef40e78076039a072c03b01c903ae01d80ea861300bc184430b805e0c2a16ac2d506bd2a6e04680b9805602e254cc47f00392a5e03e814e952b13fc19d4a93892a0bea548c45308b61642186c02f061910ee098843a8bbf13e40ed45c98bbe172231ac08506ed17de31a85f691cb259412488e494db07e453682b4950f00ec09b8a86951f04b403d4a8d82be0612545c06300ce10ea2edc5db035116f61b284c680bb16f402e4a8986d210ea543c08706b601ea542c3b7101928fe51f8048950707ec10e4a8180ce01e410e45a1806e168453a4a7f8cb6181430182c2856714dc15946718c1a185e338861694fb00f40fa807a94f7019c0aa4a798d0a165253bc067043929d61a382cb060529ce51f80448b83170402e4a7180c629be03a82168b6f16dc02e49e580ea01bc4f24a6d80c60872535c06300ea0872534c08d047d178631a85e094cf164c28a465f805604ec05b46098cbe1822309c5f90c25299603f821c947f28fc02e45b98b7201722e3c27f00ba171c0694a6394a60b0a51dc15f147529861fc838308460f8252fca4d0bb3068c2ec8668949b14dc5264a5d852a083c1614a5b851e0a7c15e464d8d0a17ce33b85f28bbf19342ef4a5984060ad252bc61f0bf216d252ac07f039e085a521c03900fe073c5214a538cca17fa528c1f70325293e2ae86578b12198c33b86748bb3195c2ec455f8a6e0e041e683fb0abd293629f855c8c6319dc3184a27842a0af2332c6670cc916fe2df805c8c5b18b431f868a8c4719dc31145f1857a289c2f84a4b8a92109c2cc4a4984420a9c1414a3380fa28ca51bc1350569176e02e8a370bb5291e03b8079056929160ae84a30315174e32f85d293f704e412d80bb805602ea340c08508b205522d7c6710b5d19062cc858913f61a022eac9e30c81149e24485270baa1902521c02100a9290633885da947f16dc33785ac8b43184c02e85a10b8116ee2dd805c947b017418185bb0c1f197c3074a338072042451945c38cde170a51dc203005a09640c94a398c9a1722313c0630c4d171e2e38a378ce216e2341c1f9056903a601d80e88cbb04bc15a45d58d0619722cfc59f0ba928d603f821a9467007c02a49e7805a080c4f2c15f03251956016820302be06522d2c5a50ca9189e03282b48bdf14fc2cb89e50ab503b601d80ec856714fc4f342b1856601d415845a988360e922d3c5a90bdd05ae0b4816b0a69157e1ca86270abe169c3354a31880a050c2254a2f81a203f22d5c6610b561a04516c53f0b3128ae10482bc943b088c11f444d8b12113450e86749453155413b8578944f16ac2fd4a258bf616ac3408a209447058401081849443152c2cc4a1f857e093c2fd85eb8d0617aa50ec6770c71286e03c82b68c5f10442c846258cce18922e2c5a70b8918a6341862e8b47168c2f6824e8c4318843418628943315441e280b30771285e1e8859b0ae918ee34086830c9d0df622486650cce18ea1bac37500ce0df250ac00900320be2509c41702a512d6033807702a10c1e0178306895712ac25a85349423089411e4a0f80da01cc00e4a0d8b121914333867882c7058c0b2853486bf00bc1af8306941704b40a74a0981260e3a0abc08d0161054e0ab806302a5281e27f859088a31144502c35b06f51176041821c88ab07ec286443588ba11542c84433886a01dc2194a038b120af433a86770bf928060c1817b003927fe27f89fd883e16424fdc6830ce527e60b381b693ef14dc2ae848913eb198c321c6770c85179e2c485e70cae19ea4f9c4ff13e3105c2c849ef8a6614ac099813504dd27b629980a9047d27ae1fc83e093d314dc29f84c70a02279e2ae859713cb19844f1c6830d01278629b8543078e157a4efc09b01cd2776297852b098612f4102819293b714dc2a2855e93b30e1c1c4801c93af13b4109851893ab088414e89d3851e0a024e8c21309da070a2adc5370ab5) (ReplayFast.packedGroup 6 0x37c1f94c2581be308e1f88533051930861b4820100f5307e06f8c04983b057c0c94c1b845609b260cc3d10af12d260ba84f11691095e12b8196982f057c0cb4c1588e613d424c4c138a3214842b04c11844a0a225cec15d1739303e20a83a6981b021c0418460981713a4245863d0a290fa604d83e89813201c0a186ee980f05840c24c05870a0fc2601c137167130061a68666945f0ffc5174bff88fa00725a5c53f16952ff6164832306212ea62588ba887db026c1f680ec84e704b41394bfb89ee11fc18c84dc97f306c40ec4bf78a06165c34385ed0c7e093429184a497eb008c02a4b918a8211b45c8855c97e7106c1d54bf187d6039a5f7c38f0a692fb627d89fc97d710441a040f981f2011a5f4c52f07552f9e238849697cb169430185150b0a0af25f1c50305462dc25f0c5430ab52f7e0cf89a097bb25a40cf898a8b5716ac5264bab81be2eaa5a5c55b169619825edc4710931131626784cd08e21272260c4c50a521302490c8e3018624825dbcbb5176d2f6618d84dc97af13fc029834497ab0b2c1884bd3881e16425e8c6230c722f3e200844a8c1b18340234bcd89d22d5a1c9c37f07252f2e2aa827717612f2610a82c2921b2334061890c922b23540618914912b22545e3c0c3018e222a44ac895018223025e2c2a314422f0e15e8bc18c061a325dfc41301be04425dec19f12f12eee038806104392ee62098590976f00b44ac81a112692ed60cf819d127d2ece27e817f165608f25d8c02d0056088c1384baf88e2130a26dc4d909b612f25d6c52f0a6605c25d5c22b051104ce09980b697530d9c1864a7b80ee29ea5d3c509174b11e425e4ba3859e0c7a1f4c3e901d92e860b58192816b047c04580b48b7f049c2df42dd85ba14d25cfc06100be0b3c013801c973b07a40c54b9b828e2e6657f85608c4b18942ff4b9782262ba404780ec972b2bf42324b93805a0654009807a9723198c321848688cb10642324b4188022d025c7c31b06852cbe24c849700522cba5c6c229014e090a0edc4ff00a6076a5c5c4f1052a05d410781c496c30a8c5b04abb807e00f455d463d8c7a194a479c4090142188243ac1c110e9219601f803b08260fca430c8f310ca0c8c43048f3864a0c9c479467586da19d25c4c533047d2d5e5ab844a90d321a40df88fc970f107c1a04b858a02165a5c1c53f149d2e0601c803d0b4f13f42d34b7f807200ec20e80ad02292df60368069007e00ec21c83f296f71514527c537149d2c2601f803b081e287a310c37f07820e522a8c4090aa202cc1e080a1077218841ca4a1f870a0fd247dc58f022512a62548534912f076c436c06b00be08722d3c17f03b9093e12785a70ab92146298824281e303c442840f58a8a287a078c0f1112e03d443645a38b461a1a428c85111f5287e127855b0b4f169c3364893851e1514110829d143d19ee2d2867a90d72c2433c4851912603e443540f181e203cc4284b7983fa059c0ca4b7783ee2dd20b7c02300b105b60b6816f0a692dd60af819486f310e4031837896e7113c21c4b718a8e165a5b7c083026201ea5b6c36706152dae0fa81c716d305840db4b6780322d444ec80b096cb13a45a44b63891627d42ae4b61852a0afa5afc6a305c61aaa429c3250646214a5aec2950426280a5adc5150a4316943344253833e2352125c24b0a42094a5acc325008d034e08f808b01a52d5e30f867c96ab13dc26f4b53805200725a8c47b169f155c29a415b83c6056c0dd81a6843f04cc04a80bc83a7074c03f80588433087c0328218969b107c02981169697278c2ca4b4988da12225a3c37f077a0e525a0c37f1681149e2368526968b112c5a1c61f0d152d061de8a4b072a18943434b3f8b3610542c84b3d882a0e9259dc53f0abd2ce604780e4966f106459441ff83fe0ada59ac38507492cce27e859085ff13e42c842f785ee003417f4b3181020162197c023065e2cbe16782f8965b15bc2c84b2b8a6212721abc46306ae18d2594c59b0b212c9e2078385074d2c963318a4c9647037c5514b21870a0eaa58fc17f04852c7611282429637088c1204b1985de127258bc1b105192c5623984dc96270a6c1444b1188220c6c1f74b0d88262c32587c5cd0cf92c3606f83f0961711dc00e4b098c4a0e52583c1ff05692c1605583aa960711dc23a801c96030e141f74aff94a60afa57ec14d029601ea57dc0ad04852be60d884de8caf195c2ad4af783620a1a57ac1b115e708941434af1807201f403d4aef88220fd2576c2cd060d2bae01180568c1b16bc30645c38b8616b22fbc47909b90aa60f282bb0b7e17dc1544ae98832045a573c133012a0392572c4ff0685119e1f4835e88c3119c2c6846095c7023c095810101c92b860c28227047d2b7e1668aae95bb0cac0244ab189ea2ac256dc0e501d2026c1f74a99825a05524d3c139016d197e2408a988c27023405b45db807204522e0c08d0cbd0b6616c82d70a69000e01a81eb0bb6170400186130601171e01a81eb0b8d176e01a81eb04fe176a472c8e5134d2b6616982f895af088c11e4ad5810e0872569c34b0b6d2b46015813900f52b3e27b84e2959b11cc24b4a8f80562a3a565c075029d2b260fc845c958f020c0a78ac580ea1172561c41b0b212b0615a82b7157f08ac1464abd8162024411e4abb88f2138a55cc2c70601)) (q (ReplayFast.packedGroup 6 0x231606080c71189343e16d831e934f09c44d3826c984711cc6114c73852a31ca686c38f012608fa685c2030329035e61b83f4813b035c088812d01393426147829f057d341e1478a4898f30c5c19d40a5814a036c63c48ed91da22ba682ca0119f2341267bc55719ee14d2682c0a3047d340e14f874e9a030b3467c4ce1828e29725dacce1176a24d2221c3cf088533fe13880990a6933f624c853108ea11dc1218cfb8146007267cc22704520072679c2ed19e533de1168cf699c306846704c239846137a67bc22f003925ce4ca819f12e52ef65de89a299eb08140ca4cf3815a33c65c68243044e0072677c29d051e276a676c0ad048933ae4c68ce9833e25b2673c41d13b2007405283a699cb0914121822304f1338e0298b8691db030447649d3853e274a651c3cb194533865da895899bf04342c840918122024c29a4cdd826210e266dc41f15c933660aa810e989b08545e24c2389f205fc6114b9787fa3132025cafd00f6012c5cb4cd7871a0fc2611c1dd03b2012c5414ac188e613e40d884df19ae037c2098c230516081c09e8ac099af335c23984f90362138c01f84df00a6107c0c081db063207740fd8179043a0184041801d01b6044a66bc47309f206c426f84e306c60c7c167817f0939334e66987aa99ab0f343d54cd387821eb215cc2b9056533463f283c10fdd333e3d680b30ead333606f83f49997019403182b699930b341844bdf97be25da663c1a502ea1912339c2e30fb118a631486728bd317a40e24cc584262f0a661c27904790dce30b861c86e30dcc1b8807a8caf10741d346418a6e195a28dc4250a9630a415186850c8218c428d89ea8ef70fec3bd4cc18a5e0e1c5a34bff88f62ffa65fcc69003932f606f828887c310bc1f04a2d85d60eaa316c01b03090ee62a480b3185218b41dc43e18cc6198431889e3145a0f824fac9f50911321614a8c848387070c15e4cbb84f208fa65cc279142132de17187d2996309dc6584cb585460af2659c57311bd2d165a28598996302b411f4caf804a2a32407c295101d32b606088dc995710043a145e98bd2191a40cc40107f2206253fca7f0a31327e64f82bc8c7b18f428c4ca9831212920e1c5fd0bca070a50fc41d01be287a653c0df18f118ae1c184230c562982652c2051741328e1e287da99430f043f44c9f8b4a180264dc589140617a414d8c9b0385327604c80b88cb319642244c9b834a2bca64cc2150e39325e1088514904b109c4124c138422304a64ac277143918a631483e0992702a4648c1830485323e2138c3a8cb3187c32c4c8d84b20a1a0ffc28d03fe0a22645c5470fd9322610a8514990f083c28a4c85841e2f12641c15f098529e630a8a78901f051c1614805901e201240bc111022a01f402c48078016006c17c4805900e100c1fc8804900f201c1fe8816969f11c45a74c818f9a100c3ef4c7d8422070a3e4c40107f61f2261bc36108710f2663e83c9186e1f9263fc233050d31f63ef87fd077e1fa263dc0b704d531e663a8289146b04bc08849c183ea28d2494c289051600f41194447807600f41454443878e1fa2220c4411382111c49644418886110449449bf925626fc22289c2846708c4119801c8bb700ec2ed4c7782aa044a63ac111022a01f40aa4c7384260af233ac4030ce931c6264857a97872f0c2cb4c6f96b629325a3c4c3097e0d9e1b383069463109c1e18b4a87c7033c1f14a19877a2d1a319c427146118ae319862b143131b600f8054985b10146164c6b8546292a634c55708fa14d2413c42f084a209a633c52f0a56319a027c41b009e0bc41a24c67831e131a632c2e10755318e2078385074a2c9c167802705f531860d681dc98bf08ac1558286944b289415f46d998be1ef420586d898bf100c20286d29627103c1c28029004a0eaa516ca2d019e2c4a3b9c77307f21dd23a1c74307f21d121bec37d0ac1311614a8c4498bb00a417e480f87f6101c200880e98b701f402a4b0b884e16522a0c46d0a8227da179c49f09320bcc5854a2b853628aa62cc55704e1315e02080fe98ab050452e4c258826309216ec2db05b91bee62a8c570dde100c37d4c57880a102c4034c55880e100420486f28dab1ee420586d498a705145094c5185460afa5e8c08100ad27d64fa8560968f109c5e88b4696af109c5ab4a0d941a1222627c553098d31362a4842f0c81312e5a184489893050c36d4c4780ee0ada582c41b05e22c12622c2a313b51316262849e8caf150c32b4a6394c6156a621c54b0546165a620c5030bdd30fe042837a987b13242388c3897cf13245f34c3b8a8e140c2ca419b96ca14540cd84a49873154c25e4551885e154261bc3c30fb530d603a815498670c1c2634c3180e200724edcaff13b50606179818109392dc62818b70964b18545924c2f83ea0872616c14501f9309e1de87ac87930f241de87ee97ef151c0c48bf697f3051448f46578786195a5cbc419172d2e6e1e78b9a952700a454945c78242171a1bcc35b06f128be1498a2e971f13e45fc4a9981062a625b9c411171d15461bf8550948b04c45b941ed83da291260fc413184d095e2078c1e82d305a412b4bfd868e2ff25f8c13717e12f5e20f8bd6985704b405b4133812a04ca614c2a314412d1e2008b46962b13d458a43e9826e0fa2233c13708cd277e0fe89de984f) (q (ReplayFast.packedGroup 6 0xb845d9487b993e145243bc17d163921ae204886a90e31024372486b814221aa0dfc1bf10f621c40dd8876904f08ac413488b91560314064888a896b12d421c4daf8a5614cc1374cf599ea137a6d6c07503293576099826e916f357445b4dab85da0bd41d18cf09b5308a40518b1e9b4f13f424e4da58a0234c21f0c38307c1069e0ae81e9034d03d611080b3078e03d26d1c2a318e536862ce89fc986f2c346668883186d367e27c81b109c535ee00e8481036a3182671c0af16262c72630c31b159d0d0e1128aa31af613fc040801d02ee3182040c17d015e090a02ac58d0b160cec1a1808100a92a1627f8ce282530d2c09485b692ff0c941ef80d5147216cc023493d87be2a120dfc93d12fe06fc4a2493d838206f449e43638a1a0d8c2714315862a367627b85f687cb0f940734d9b846a22e26ccc17f099d29f65dd8a7c9b2f11cc24e4ba9859a2ea26cac4f903bd364e52081a89ac711e429a4c67845a319c6344b5386a6128c1814821845e02644104923851e358a164c083151d00de1a382c9006d046e08d81e50b6d22e61698b52895f0194033850c895312bc2544713847a287401280b08e1706844a847098e121c2c1538712916f248c442c0c51181216606280c90196221242bc857037e06ec42e485790b206f44654855883e0cea429c853116d0c9e42a88b9064e215a42ac32b064621526c8c28d026a0a1a450c8a7033e22826c7c6e307821b82681c2a31a05363614b828f0d89322e2a48c8a98070a5414b86b4965f2cbc17b43bf853e300a1cac37f077e0e5233ec4fb1b19173633e85cd01f9363620d82ef1a35362e01c803d0b1607726c4c1471431361e20685909b0b14b429884bc9b0713b45ae4d81923e030c47048a9818222a22edc0390076043c034805f02aa10642ed42b580d601a415a4abf807a00ec55f42b595460ad26bfc3a105f92a8e01e803b15450bce27d82f297d3106c1778be91631286e2ce84390aaa286a6bec1c903f20a3409a807a98f324a40d68c7e88af0e141758b3d08ae31e2494c01d01c624a26bdc2eb062e2b92366c40308161b326bcc03d007e2ac26bbc1b1171e35d60ee807f00ad35ae50888c5004a35aa6b9c299080a18522e7c3630b9d2d8e2748b6295ff151457f4d718aae09d26b7c4f91adb11e426f4d6b836206d40c24ca98a9e32a2601c28f14052bbe1368271027233fc05b426395de300c1f7416b8a6a131c0b58262954b002c55242638406098c0c94d69803e016a66fc22704792f6e27e817f17b5307e27e849896df0da45b7463d8c7a122a4aec31b183d220e09b888282df337c19c84fd02dd24e649c819f033a251249cc939034225726b3c40d0832039a140c2a704420a026b2c5450ab920a620e83aa904720a41e088229ac7275414e85f096c3310c5e08b609ac3117c04284629abf14ec20486148a43148428c4d5d8196030c4744d5b8196030c46e48cd819623326acc199032a097c0b54d57802a0bea6aac16d036d354e09a828515b5354627684e90e69353e27684eb0e5535362a285430ec1352e031807706ed352604c80bc97cb00245f2413b827602ea5f2c01905f5182e30585b48e0f13e459b46dd8e0e051c36e49bf8b3611a2220c441137d07f623884c90931059e0b381fd032529de69a8199013201d405e468998ea115609681108893140c5b882150d122f9434641fb83f629dc22a435586aa0d342244d3189ea34c26a3c31b15dd351610281989a87180c1604d41815a2872628c29718a134fe0568b269963088c6584d3d8aae11e425f4d3b863a0fba2eacb710baa2d92592c5370526102c5924d398052226269bc4ff043134d60b581969a670d3c165830097e302545f84d3188e6137a602c40f1809233606188cc9a5f11e457c45a38a92168c525459f8b3e062a696cbc11a11329e2098ca694c3034453045218a421572126c221053a0932695c22b15ed34a629a839904852ec62ab8bb08d0f0a6c57a419b88da13a434286870d12190c31f85a50335349e10884ed18dd2be627c8af8985b0a5c6164d118826344266dc05319b533362098ccc830313fc0c04b1989f62c625b9c4f716e5335e2098cd682f313f40bc4b35881e2cd2692c08d18552d9e00d8b66800704840014bcd84620a1a19fc53917990aa608d82a8867b0cfc2c7833c968711245a185989a47009c50a80b09a43085450142f9804e0be257fcaff0ab92dbe0fd8b6e88970514202844a915722ac06088e89a3f10945104d1d89be277c263494f807600e44a74d1b807200fc1a14cd9807600e402f806919b1320623a82ed092d30c60358c308fa7320420084070fa5029611980a499e70bd467940a5883a029400e417988ee05e424c4d198126045261ac065186920be09580ec904f08bc0764825904e20944174d17803a036c494497792a206744bb4d058306341263bcc11025e07fa49dc22316a12086130853490270bb41c383aa9017204c41084031015204e2008407102521d64be88751275253e02f806918ed226601f8898910704f41444725929e220c0e0899e8e130a8c14f87088e431c8420087249a2b100420187b8842f017c03582169a27020c0aa4d118146037408a44c185aa130266bc0dd19ad251e0fa81fb09bd21f64c2887d0382251a462c225047d2266167801c911f231444c80c3111d) (ReplayFast.packedGroup 6 0x1f5420586e896af0ac411981fe8863103421883f2806b00d40f185ba8887110c1e287fc8ce32d5c3388d328b9b0a5c2e64c8788861fba5fac34117ea0cea63ec31b1b3931a66e084c693d706bc24081708a4b133460a42838be618c4141852513d5318e4a38ad498a7001c6ab4a53853e0afa446c0c511190afe15f8a531499075e0ca8b7903ee075a600c50b0bed2946014849514a128961518a2497f335840a7846297b310146294bd58f3610143634bd3843a075a5e7c1451a11226e44d80c1118d2f060eb8b79127120ee14f844883df20ec2b041eb83de07ac4ab4b678da2051c373425584aa0ac2072c0e507e92d6e2768c86879f051c1e74b0b8a922c2a5abc34f17a92d0e191803690d710544354ab986922ae259fc0af1921270627f862e839307244e04a238396288a516c41b14592c062078b00965b04245ec4b13820236aa566c4f515992c0e00a8b66845f08bc67f4ae78aa630ca53fc56d19a11fc621e8caa8fcf08b463443e58fce109c3f84107826e023c08383e493c3080c0cc43cf9a12294c1e7497b884e2d0a2d1c0b30b4523f60318438896b04c425a45a3854e08842d14839828a20e2464c14707962f3a45fc18f02e1066e281819b187516662a4829f14b62f042cc486b87a20e9a42ec3d1016e023404c8c0e8c530ffc068862890b72d6c2ae463b88e22c6228bc5970c76145a42bc53b10d5144628882bc907f0a5c6904679852e19e241ec14113c220ee5298d08907330a45e08c5082c70e145898162906f13b463e47db9ac20ddc22f47098c86188c24485830c41179e14c80430816179c0e2462b8a7214ec3f0458182fe3392131c31b04c60e34058857f804e007c5b9457d89c61374100850c8adb0f1c1e687da8ac7328c65087de8a37009c6bf433f9192215c42d42a1836a05c2125c9130186234a0f9c16715e60a341018135056d03ae075872d013e1cbc38e83c1049607cc184871d04320854150430984ee2b5a150c72f0e1a2a6c0598cb311b1092e2cd8d890e6507ce38e872f14521c3454d80b30432085446e40eb8e3a03ac27380ad0d6a0c24601814103e60eec1e8872f0e6610145ab41f3815a300c075858b09ce1ad451482190282085416186010b4a17fc2f686030e1a0c243978a9b0166232c45f8589033a28cc205824b14fe145442e81f305423002075c51b0e6a02b435a80eb070a0e6c398872f07fe2ca4399814308460f1419f8c030e3903ae05686b501d61c7410c8141042a247459f81528a3b08544c640eb815a146c35a80a7015e1a4c34884cb17fe154c29a8cbf044a089c11b8cf90e2a14742b180eb11fa06840ce890113f223fa2b1c6b5081e2ca439981530e3a0ac43848bf88a3b033c0688731081e0fd45e983170ada318a28dc0a7015e1a4c3488b0309321274176839d19f214d42b4823c861314dc29c87390e6a13d41848837107e07f441e43098e3a147429c873509ea14ec39685370e721a4c348851b1b2e305458e81fd19e60bb417a8ae719f208643978309048208542b98847108a0ec441c451b8a761cb429c873503061a4c348817b13b2147406785370e7215fc2be85810e3a32543868563164e303c398851b0e65158e386851d019e14e439a84f50a761cb429b873907a21cbc10f8733016618ac41d87310ae22f4a28ec5390e6a13d429d872d0a6e1ce434986911b8e147405780a7106e140458a8d31107e365c60a83a3113216442b1816c907f14e439a8501162a14ec39680a709ea14dc39c869102f634e45f3883d8a061cda28ec6910d2614e439a853b0e5a371c23985370e72147464a870d107a20fc29a823f0ad61cbc059871d181e0a8c2d18732907f14e439a86910d2614dc39c853b0e5a25ec395822504521c545008813081e105420e87310e660dd435a80d106da20fa41ec4f5182a09145548b2c906f14e439a84f50a761cb43498691015e20dc11c8cf905da365a41bc53b0e5a029c34886930a721cd46e384730a6e1ce429a85550aa61c3405c872f0e6e02cc0c4883d1a8a20da6e3c4f50a660e1c1c48a011b2e0e74121497b89f6106c4bd82ef015e029c5818b19092e28041c383a50ada16424fec4f713f9182e27a8d96808f0b943058046970b11ac28f8b8509bd3716630852f1a8d0f3e1e785609b870a7c5254d0189663512478c02f1a01039607280eb026e0fba46bc86111e1232602088571192070446b460d8c1a29d26e0c2d9060d36fe005801701612b2e0328aca85e7005c00d880705e60bf26dec0a901462ffa6ddc027156936e60118ab49b6f00940108114997f088c49d8cbe961f2c0c0bf8da6945f0a4c5878a2e9b6b05fc6784db3811e039a5e8c01f17a136ae047812b01cd2f6603e8b2b803e015a554c58f1b562cac121497b88360bbc5f483ab02f6060c4ec4979955215da4bac38d07162802488c4f717b1242e00d81b704022fea484c9090342067448849099216067c4844955802e00240c245e98bd212224a9c4f9036207724a6c1831639245e4bd819d12a921de43b890f12a611144a6487790ee067448b844512f121de0ce897490a302a443b45d98aba08542ec449b90a2126a648c533192136c61788bf293eb02a412145c582820afc301840b0b1103362b080cd0b8a19aa323c17509e212244fa86470c06032c52e49819356260413f89069157)))) (q (q (ReplayFast.packedGroup 6 0xfec3b147dd88120ffc3ee4cad8a12142c03d4ca59a061d5c68182a70f01236646c85f6993f00a44cd4c8787fe102c3e84c7f87fa1b7a63cc6c1080a1d92634c6c107fe1d8a1d5c3ab021e0e241c3817d02ee0072468cd8d11a21e025f2cbe51171311609680ba985f019c03b814e984313ac27487d4981f107459383a70712045a338c3df0ce1045e08b8114980702b4462491b9ab6246a5ffc36b17d529960ec8a6503b90a461488781052a1c52344c21f0d112f1e0568bc6979714bc2998c68946b04d451a4bc78a6632ea5dfcdbf0485039e0738db312aa2c725ddc6eb16921ad2002c005184123d600288f491af001446b4b57800a2d5a5dbc0051b8d2ec60028db492eb00144ba4b0f800a2c3a179c00505e52e560028b94973300145ff4b89800a36f2554c00515512dbe0028cbe868700141a148b9800a22e25afc0051b352c860028d7c961b001463c4b03800a33da494c00512512bf60028c7e95e300145b74ae5800a345a56dc00519f9029600280a49133001444c4ab3800a3412543c00519cd295e0028cf8947b00146794371800a0dc2500c00519e1012e002804a8467001411949dd800a2c0a4edc00515e127660028afc935b001454349a5800a280203dc00500f50076002801c933700144ec4921800a2772481c29702820b0a2e2c2970b89239e32f8af891cb09e446248e398061b4414c871c91bb0fec20387d091b30b5426348d1851e0a4c36848cb8812101c36f48c182ea20da452c40908021b9a449cc9f16b50f8e56d83f2861f014c66d8115061e0f8a443c4791a3921c61fd8870910b13fc02981dc90bf05cc184429185220a3c38e482f86d210e2358c4f706363184270847915651aae588895d0a5e1ac233bc4130ced01be69f80ad00dd19de00280df0d562c3405486768d63104418d8c611aa60fca339c7e50ce62002357c00511ae34ec00e46ab963a089406f895d1b6e2c5c40b40e3800a0bec6a380e31af51a9e29a865f800a197a34fc8510d3d0b8e17187aa8887110c64346a5834a3692317c4f70c5d1a8e0d6841f00a61a8c16882db15c91a8e0028d17003a0a1468c469f800a309458681ad11ad045e41781168d3304ac080814e8b530bac2d440e9850a03a234ac005015233ea348c083185d19be23c84f909ca277c62742e5858e0b92087c10f048501860568afb0a6620a2017c0ad15f614cc1d3402d8476223a015c0a1110d00160028061005615cc358866f08f200ac3378061000a15cc4cd829b04f2155c017802d13d11a3e2078b208d0308ec305466f80c20014337802a867f32b4452425381920314444402b97760014340802b0182094c19f823b1149094e002802d0342067c49b823b113d00ae016802b04a62372340c69f042a0314064800500560cfc11d8888867f00b419f80c5128606744ad433f805a00ac465819d11a10c7e062833e80e3285c1e8852b181d0186002802d00e2018410e893904761a7c10a807100c2087401688a10056030446f410f8a660eaa02cc059021d0abe05689028493014c27f81de80df113c5df400f844a32f2002ca3d0d3e00b401586b1000a0b8403782af02de1a3c14b814104962304442800f0d2a09244ed42af805601ce1eb88b680df00141708a3d0d621a7c037806102aa053c039816f815a2e244144073827e1a941e6800f0d2a01cc622869080e70b845d98a5709fe10d45eb400f805a00ac135829b1732161414a869117622b5c0bf86af02e61504355400582de28f403982af0d6201bc030800f000a053c6a086a505fa0f341eb89ac82df28f403982af00de01840a78d410d3e28f4157802b00e200bc0b786a707ae117446c42af96be00ac45b82af07420f5a157c02b124101ce01589a50d5601cc45b8a3d0d621a5434f806f00c200ac09f814f111602b40158545005a1a941e6816f0ab623a44b4866d0492350a0b7c209176e083c0bf869080e728f41eb8bc700de01840aa845b089e1a040a7813f134a1aac34a8a3d0d621a7c039802d0056003c35380b311c6224c47383a105de05bc34c82af0d46217c12b8325063e23925e3c6950d3e01c4037802b056e0a8c6c04b5f805622524d2c695147a1ac434f802b001e120c4d28b5f0776146c5e388c519de1a62157c07100de23141574b5f8d4e1a540598a3d0d6200ac1e388e8934b1a54038806f005a00ac4b088e304920adc4d24a3d979628f434a4a5796be1a9251ec69f00e201bc15b8061043a0a8c10a8984933f105422f499d922214bc588499b805a00ac13c82231ae119de29988d7036a0a32145c1b1162e0a2c298822b027a19dc57c44c38a6214b429984c3194a36124ccc02915c1080626e84e3040235523c4c36d0f11265e16a8b14920710741d6482788ee057c24c43eb864a01221f3c90311b903b61f580ec86c30f9c1b08d0e81db209c14380ec927b2a2c23049039332265c4cf899b133a240c191893c93230d1c192836f14ae012249dc41507590ec64c983b11321236646c898a86a70d4c51e48f58a6a235e1c6838b0039218e16d893a8a87150c527486190c2235c431832b11e923664c483b111b132ce234813108bd32ae2398c010af92bae1ce8a08866f0cdc57548fd80ce23f2240c4f9090206bc26f45df8362177a610c03d184119fe019867e9947018c03b837a9943102c20386e09923) (ReplayFast.packedGroup 6 0x11ee298847b08fa1e76472823e8cb3196428c4157847a08fc0128156897712ec1384799976605fc55e82448de320341ff86f08d731ae4205873a8e7b1cf420583fd0d751cf635b83ff0e791b2e3cc840b07fa1b2a3ccc79907fe1b1a36bc6d70f760ffc36946cf8f3a102c367471196a22e64581470f8e1e1004388481d807a00e444b430f813e0c3a36bc40b07fa1b5a40cc81d10320fec415481395ca2bac00e410f9026043c17a8a009893101c39f423188061e5a0d6c231035a2fa61468d911b652ec62ac8cb896af085452d499982de2662391c2110e452c865a68b1984921a444424149823605220b7c16f16fe0bb45594b0f85da295a575c0db146a2d5a4f3c9e702ce2bca44ccbd711322a124cccced015a26640b747cb970213f424c85310f95115605d821f1536115256dc8bd018e24c23e5cc9315b5016605d821f1536018c09680588cfb2c6433e8cbb17d1127e5c68b0f1b4e14c40404179970213f46408179093e0bd45d846db8db6050462487ca80df156403745ef954617ba51ec559197d19de43286768d3f219434f419b8a8e066a005c0130015204651e877596fe1dd209acb7f102103a609a80e8805f10740174ad385a22baa516c3871459098e20882628bd313c42f4434388220d0a389c2230e25183601c8b2085e70c94306400b80160bca50dc11d15a525fe091897e827b04f450d482389f235da40ac8151045308e27c8c22976f35e45db4b0f97022c3a57ec44715f92ace5598d048e0b2a6c34446db8db6051c3824abd804e2af251ecb7f14792f2e2958bca8223276408842f98a6a0b4c1ce82f898cb030447c479f82e608ec632848a8efb0d7c0ff47778eee10043be477b8f3e0fe43d047738ee610043bd481d9032207262bc38711c9298e53e8286861f0b84187478794c61b3c14b878694c70a3c14986da8eeb02b40308829030633423b8c0df03fd1dbe00c80b88e97026c4d282d780360b5c4904629870610bc314455b8ab6298c33182090b96315c0ef47038e06102c3a546c38ee2102c36142b795e6364415b40e181c21dbc1f9853311051dbe07083f48dfb220c0ff46bd99f631fc37e42998d7a0a6436d476d8eda1dbc20387748edb100c200876c9a0b08f412280a914ad33fe34a824299fb1a5452b823e8dab1b5420484070da533ee20484070de92efe1138bbe9907320c4904cf78f7e102c36d4cd182f6266a408c41d015a204c01783a7071226923f8c4ff15851c0e38183fd0de90a6614c87268e970ffc4084491892233423a1c7f10e860fec3a54ce796f2339a67ac09101612ebe2388baf059a2d1a679c99b074932ee23a8cba99e3086449c4ce7832a07dc0ec4bb191ca2ec2671cb7919e933461cb8534997711dc47246bd852a0a5c35e4815879a0f1c40a4ca187f2100440d4c87803600340c24c7f88162022634c385081e039404783f4986f0e1429a4bf393362c0a155c2ab055a01ea4eec00d13b92f1e0998c10961b08fc6578ad694d3088c12d8a0794d202da494c52f08f60e9c472c0af11c910e621c813707e90d061158d5d05110cee19d8db90681239e0a387f88f4b0fec20087a486b30d646e045e789e6179a472c0a70039232e1078a5a90af0dfc42b427584560a240998274914b11e4581487191ae2dba428c08d04e11b8604780b08d6b0c6402a469785362e12343c8a519ee1b8222bcc8718fe1b9215cc8cb19421f32141c31d1b3d01be0378cbf05061ecc27486d1154614dc52686630572238c38e8b831abe35cc1fb840b07fe1eac3d887a90f5e338c343829b15e618bc27b81b508ae24a2343ca4d0cc2278c1598b7110e10ae634382b8850732fc141806f0d2e2934336860305460acc28086650a6e13a428186b50b0e339a35acd830cf21ad469786ea8d2f1ba414b82a3149a0acc33685010a06180c3ff8cb50abf34bc10987348573293433089e305662dc42808d2f0f6901be65f8aa3044a0ae465f82250abe2bec0b980ad00de0a0c2a28b6305c22f1c414455f997e0a0c2a286970f5e1eac472809f0abd1a5e526866113c6310c280866d0c062f8c34b87f51a5e368c39846978cc2278c6218501185219b43018aa3085e339c14a872f0bdf08944288b1701b6239a037c2830f660a8c65f85ef00de1fcc2d5842f0fd517be65f822505061ecc1518aa30fc217bc3f982b981be0ae22f7c53707f6360c39a82b30892140469787fe8573003c0ff813d0ced0a0e65f87670eae13a415c85ef0eae1b0414b8a4d170619a41fb8c7918d2102c2d28ce30eba0a0c3868b5b0a02140c66842838d2e0a0c27f8a070566115c14d8b0c8bdf1b0414b84e919e61d7a15cc767197e17bc15c806f870a095c112806f186d0ae63b184e9057214fc11280ad15f62e0c0b983fd16c61d741708bc717e517be3b38cbf19761d7c27482b9001e33c414d8a7f0bdd33e606f8225001e1a7c09e81fe997732fc3b384e919760ae629f8757052a1c3414182b910b50a0e28085031a5e1da2068c293054e347c21280d105061a1267bc8a5080a1f7a620c31d09b90f961f28425085e1fa22f7cc410bde14046684cbb99762e0a679c409170521c6280887099e3101c5c14cef88f224443ea4ce7842a32d2668c76918fa1d72438c7a918fa1ed2187c41f061d1f7643887dd0dc132fe65282b1099e09e44d54cbb8ebe)) (q (ReplayFast.packedGroup 6 0x11f4116466f82fe1f2a24fc17f093d05e60bf81788c6711fc56745a9870e16a2306c4eb0ce9044620c81108bc72a8c67c43c18782215a2b6ca69152d149623e892887e70fcc35745078cde17da282c079195513f62a4897a89e701fc306449d8d9e2dec3aa436389f206c457c8d91195a0d8a24cc785149d06a652686630bca349c60988370a0a141c0d4836f0bf2178a1f9c03b007e0fca23bc3cd09e511d610e8a8b1819118e23b8ce6822f107400480ab022d08b611688be831b06341b143ed900e32821f1c31b122210446cf857d06d201dc1f142d1863624442be84af06ba2fd2150c55905420b44231847507d911de5bc818d14c911d61118c93170211d46d38da90f962044266855716de2b64351888487db0a84231822305a2324c5c084751b4e156440883ed0a4a155c56c43ed8446324c5c084751b52107c02982490932221458c811303ea2b5410e8b6f150a018c1f6446385422e0416884751b4e15643e58cc317622ecc29684cd194a27a413c846285a3182c23985590542339401384fd17020b4423b867d18d2310223bcce50f32348c2ab849c85a3156415084cd183d0a8630585590ada0b442928aa308ea2c741128cc30aae0b4c34a818f05410b462b68559102229fc2b682d10a4a155c10c8559102228fa168c2d10c1511d6298847508ee33fa168c56d0ab209e4168456d8c661c2c2ab890f0ada337c58e456d921e15b4319870b043215642ab890f147f13d460a83d7140228fa5d1cb7919191c2e4878559043213341eb8a7f0e15295e10c84cd1271243e31985250446295a292c5590a49222e36b888b18e61cf2445cc010d9518ce2ac888a87e310341f843c5878a18ca445ccc3045202e429682790c1630544878ced07ae222a366c6cd17a92e4e03c8ba2946f13ec51b416395f6093c0b1406d80d2017c035806d172624e2676c48d139d127627d8471139e1272595c0651655337e23989cf0c152f4e01e803900be01ac5e9449989f6133424c4bd9852e2f62668c8231639236623c88d88def085437b41c3852a070a40bc4ed0165039e112828d1b22039a39dcdb7102d1ca60bb817d046a23d237cc40308021cea127c81102de04d43ba8235092108862a28221049d1bde1088728870713ac27487be86ff0dfc37b83830df1330650084ce94df14bc4ba849c8f3309e43cc46ff832e305c66f437f87020dfc37f479d810208f40bb879c921f35e417a860a904f13d40cb8bb3104d233e48780c3119d216e4aa8a6e8167084442d402b831202cc0154cbb973234a265bc1b117d128de5f7849c945f0ffc5174a0d946e1974089499f882a28344cf4ca1836e01e442942df85be0072634c1af03b111a65968bd108d120b65c680af1059242e048801c820b089458e8b17020a254a411c823003e254a1adcbf915160d6c4854c4185da23925f7c2d317dd0b4623984f51af22acc11e82cf05a214b41004bf98fb601dc5fc48d7803e02c2135c26b05110b7e46b82de98030a7c36b4943928600f432f8c410039138e05380af003a0b4c2714b4b98d22392506ca8b121520b65848c008f0b147c50644a588da12922e4c3690af904666838c9f13a9035608c808b01aa17240d347838f0a10043c147a1880e1e8240fcca10d6b20b41fd881e88572a8c05788e509ee1ad21aac35508562d2a659c4ef09e21cfa64fc1a5019e3712623c4ef09e21c7a600c65f186d249e21088c38a02267237ec0df0dfa19da441c21f03fe04e414441079106041c0ff4861819603144614327864e030443048ad8742235205fc8b311de02fc4974867915a031c49341c190ce24340e0891a961f0e9c2958cc09587106c54e492d87ca22c246ac00d11a9242e659814f08d122c645880c71259219647e83e289c702bc67942f585ea2c3a1fac47918022da4271438b90ca235c1f8431d81be104c1c5831d07e9202603c8c468e8f11fc4858ace89e713cc27784f10e750b7e18e82de83b335d40ec44f38e8e13cc4044a0d8a72283235ac2eb0d6a2b0a641c4b309bd31a618e8c68836f06dc1b14acf86322b3a06bc0d707e11d0627684eb09d21d02632cd0502ee05f467e48e1840a1392454c8a911c1314e65b87de95530c6455844bb844633d40ab84ba91e313346754463848a23c21bbc46908c6021c1adc35b06ed22f663288bc954b2c7c0bf8531183d24561d08d22916b07dc5d0489b921a067448a48919136031c061889090a72e8c2be4327864e214c45a410f9552043a47bc199127121be63f82f718a62a94056802f193e0e9a433c867018621ba45dc8f7018222ea640c7d906da1ff263fc41d083e0bda5eec171000a131a5e3c197127109ae099826a9767059c6808d3094af2edc5a7479d94ae1e725a8c4cf19d51b86370828c95d725a406288d286cf0b541b384e4957b26dc4d7832b110129be6038942947f221c259893686c70d8c26f4a0f80ce15f2500c2d509622c524adc9fb178d250e26f84e1007e197a47cc931018623e249bc937033a067c4a1493792b6068449b49cf804e33d246ac02705f90cfe44f819f067d227e44f80c111a910d621a8a3e8c5b18b417e4629852618a2006c019001a02c24e5c3d714fe2f7244bcaa3044a23d20a8ca6f02a120ae16c8a0f1b810916013802904892036297852b19051c2e38589a08f77273c4d085131395) (q (ReplayFast.packedGroup 6 0x8ec177835d02a6112c0db807501762242225c15311061af21aec4f508e6166c3638d87165e214c2258b150a0a30bc1ae846085df13d423982ef00e22c9c0a98ca111062242100c219104e11cc2be8279182a15a42b786cd0d020804367c563126d080658e84f508e6090c2998227040206dc3638d8717251b3617a82ef05f2090a35fc00b178d1a060138569091a33d22bec2790d9e1b343ba86810d7e09e423984f5159a182c59b85690ade060c0bd82350ac623d429a8bed0afa016453d802c8d9b09e436686cf8ae62b32366c6810c16060c0bd82350d7e09e423984f5159a15a42b7853511ea164436681b700ea2b2c6a486bc8d9b220c3be80770afa105c365c1530d7915f6687857c8d9334d449c46c789f627c2361c1c10196242235fcb1f02fe14c46d346bd90b2223a35dc7cd0e561ea429d88dd1b0500ae193875d0dbe1f343eb802b0f9d1ae65b386b7828605043d846b180f62a3c0978dae86bb0d7428646af90fa21d413f8868881f14ac20745bd86d216f21a8c96306a225aa00bc4710aae088c2648c710d561a5456b858b002e22e45f346ab899215da320c7d90bcf1bb439c820f0bcd143e2aa8223143a149c0bd8ad687872de4685828686fb190451883c30a1e0df234bc36d0fa91a562aa859b0aed17262aa85c881cb104418d80e48cf7008462d467588e6244232ac4ed0a061952335c4ed0cab19ec64b4647879a084c3a1463d82be338a319c47913be320a23fc4250fe50a0e23f8283196d11de2ab84768beb133c4a245c98b36306224ec18f093909061118241143a149c0bb8ad68ab70dac31e4241844616a42ad824112aa170e4d3865516ea09bc03a80b68b53088c56b8a1d0152028c54689a68ab736fc293c5271a16150e42889a68a4f09bc1368dad0c25005e00b800900322fcc1e944f3886620941ba8c8108860f644e4449d8aaa103e297853315dd0bc629c84e9081d02ae2d48a8705e202ac1d6448b95560bec1d4440f8a9a140c2138a78826f1be4624874481af103c06b4005962224446308d4711fa04dc00240d7870a035a243c5390a4d11de62c808d134d0f363e483cc82d7155c111871302ae024c62c826f096612dc256816a863313e443185f685d701e41038c328353101c3e2404f89ee013c0d484f705d60c6442a446f863a1d1a225c5c909b910b602984f7083e2c644428249169a044c0d581af15aa023c10e8b87173e0d121e6c7c307f21f12070c3cd0a5e0382205c4f7083e346c66d831918c90fce2098cd707e500b601688b6879f2fec5aa81b500390f3618d8ccc81c3107c18d891112ba03844174355970a12220d4c1a915c90ca611280f481cf046448885f50a02039a071ca2d070a1a3c6d880e280a306c45c789530c6600e4028823315fa202427942a59886249c614429983620ada0d4c1b515f903fe0d88af50d621aaa07ec48300dd03d60d88d2f0a160ada05ac4f9044a2bdc0d8869681430a8405080f50f7e1bd414b8a4d0cda180c05a40f581ea0a84050878719a20a6207ac0ff0542028407a80fd0d7a1c0c52686bf0cda1abc36740f581fe156427580a1054203f4361840b19720a8c38080f5093903fe15080a109d633dc2a187c681fb13ac5c140e78d1a310a050c0e701421ae411182431046238a073c8d1014103363d68b970f5d028619480a109d229345c1866d0db2180c0668cd101ce101462a873e81cf1bcc67086b6819b02842748b830db20fdc19486cd01fa0a7c5cd86f2816b05045e440a1814202d466884e90d72088c19482a10ab229345c186630c86179406680ff01ce331c39e40ff963a02bc5c68aa31422088c24540b58142105419480b501fb13a405086b904460ca45c180fd010213e42c8824303b2362c0d78b4b0d961bc441e86d681fb293433686030cc6190c5c180cd01fa050452940fd98aa1c5a066c6d70e3e05d45a484890eaa1f0205ac6d30f0a1b1a050c1a90df62e0c27881a90df60f3c19482a1149a198c33585cb0c3e028458e8cd1013e311c6598477028a112c1aa8b9b01fe10b4152866681431ae40d486fb065202843dc87971812294a050ca4d0cda180c29f84f109ce088c1e680a1016a090c04f81410ab502d62788717179e32ca050c6630c46172c12387bd0286028447980ff019a03f402485c301690f3e35c822306521b4c3798a4d170619b427886030d6e121c1e786c683530ca427481a908de33445268b830cda1b5433a860318a911be5268b830cda1b54204860316ae1e5a0d4c4e9087a0ca436986ef17061a543638cd10cea05d41e6864708de06a234aca4d0cda180c5ab86d2890f2bdc5158b8e86530ca434a8487065233441fe840b0d720a8452686630bca1afc07386bb034a230235fcb1d015e2e346688aa31422088c2ac848b870a20b4388825f14ad121e1fe840b0d72088c24384f90102090c0ec8bd3035e2d2c3724487949a19b430186630c86102c11184ef11161b245c8848b090e11ac61b855702ea1afa364c2e116120e143478b4b0fce2eea194c6c919a21a5436a86750a7e05d410784ef0a420ca45b146c98d2a102c20386d50d921e1652686af0cd91d562358557186d1c2e2808d6e8d73156465c82a114791abe3018b568d4706944e9469589de2e0a33ac6b9080e102435b438b88260e2a2b6c1390ad9141627a8504845b) (ReplayFast.packedGroup 6 0x13a41e0406d8aa610345048d62805700ac08785db047621b4036814b0055043e0158069002202e402f8279029e043c11d802b00d6017c10e806d029735e4265410f8d7a15cc4484057994a0ac402b40bf82a63294158892b018e22ba02cc3e500b102ae17a88ec80b3252c0ce897080af054c219892c80a3334c1078c8511b60ec43b0402d890a280a015c05904f200ac016805700a2016e11a802902ee016c2b8856b13fe2f9202dcc7f10de02ac4ff85651569014611d8029182e132c13c821912aa18b40c280b9021e05940284057805601640168c7f04f2015c121816906ba2c84437857105fd015e63f84cb04f208dc0568dbb05ee002c2b28591032e016a016c059005602fc11d805702ee05f4016895b043e04ec05d89fb194a0e2c03a8077025a0444496402d8056016405f823b00ae052c60b8279005a1c1c1e9414b883a0eaa016c4cb026a1c1c2b1810f005a01c65628d1280af016401580bf047608d460b84cb04f208644aa80570172043c2b5807107a629ec0b1843b07ca2ef2038c4cb182e08640878b3700e2052c22c8199190e25540ff877102060e3c29a84f709aa134c579832705361aea087c8a1019222f205fc0bf00c2132c13c87070ac60f4c08281b681e3158c1e981b6817f086426580bf048605a449c40bf8432132c54d827901d624e40cb816713c22f3465280bf019b233c4c181bb132902fe10c84cb021224e40b381be80a315c42b5839712f100ae015805904f2014417b88d5017e00a462e82350c5a006416980b90aca15ac4f986ca817f235417b84cb00162c740cb82b1127234dc12185310452251c05c845d017d01460158059099609e4028823b005201c40a9805702ee266c066848b0ede0262066c571073e0bfa04cc153021d015e4aa80b9065d014602c84cb04f2014458e8071194a0ac40a9824302d224e449781fb0d6e1b74281891680a301640158279046e22b401380a707460e7402886a70aca0bfa028c02b073a2a6c02c84cb04f2086407580511272059c6ac806518da0c7c0e0405189962b2c47b402b80b201440d680cd046a08ec1e982790ae200ac4ad821f027602e405d89fb01323294004895500c604b41f889f300ae03c445886e5085e1b8a015c02b065e0f4c22982fe83f30a1c0fc82b68057305c2658219065e00ac0cccca5056225ca015cc1707a611642298acb0cf62ca415b84f709ae00aa05fc4cb194a02fa066c05900a206b419b82790ad615c426580cd14ee06645658890819b2c7431583d306ba27cc15c84f91b0e2a44066433784f215c46df8197066d0d762658cf0866f0f4c265862b066e33c44f982b919a213e46c380cd994a0ac42658939041224bc4688ca5019a050450184eb0dbd03363d4838301990cde565820188ba24e20d6c27900a201641e881ad047608d4347843309960f9419b82b104010cde4418153065f132c44841ad84f201441e88059035a1a3c58e84cb03370ac4219819a840332944e341ad84f201442b58237015e0e6405386a680b734dc49c405180b209e4028805b0b36054c19786bd12b604ec05c89fb01323294588892c80b709e4265805b046a04d40d682010ac60cbc4e0843307ca2732197c279099604d40a983750d7a256c09d89fb194a11044338c530ff108064f98200835b25540d680b90d950806100832f0d7a04ec05d8d4b08c10cbe65282b10996271462282f581922232100c8830d7a2b2c14c41ad92aa02e435e84cb185e2b2c28681ad03b3105c54e41ad985e04fc6a888e30c56086415c86350f76334c50985890546180c52e870c826b0ea41d6852b0b1a15d202dc4cb04f2090c29682290aea02e42cd86ca80a3016426582790476016c09a81ad0b3601420d6c4cb035a01462b181b700a233420dbc2b1194a27120d6c4cb0aea14a44f981ad036e163c20681d903be007c5e8893d00ad07664a38474836f27cc265846906ee2f020d6cb2d159613e46c3847503bd04d602c805b046e132c13c8b35026a16342cd856509c610cc0d682b1033732941f289c6826b2cd4057805b0476132c13c85750fe214ac59e83a502a610cc1ba858f03b20f940b389330db621dc0cd87fa80b72a6c11d84cb04f204d459a805b0a56285c0a983e5086603ac49986db02ea233209ac219099636fc5e3405b843208ec26580af167a2cd41d2841b02a610cc02d80eb07ca1c940658932821f216401640598afa09e408780590ae615c42b5866f17da093c10c8807142a065c5af893880b3043c2be8279026a11cc27a8827166e158c02c817f0cde10b4611856f03562ee44298067043a24da02cc10f04f213d459b8473040204d42be82f5182a060c0bd823500b216342b28b5f05a614d4409809b036e01d463a4059982a060c09a84f5166e158c2398bed177201644298a7b111d0bd627a84730ade12545f68bb9163a0fb2177ca7b187d080608781350afa09e411d82010cde0bd2100c027046e15a42b78bed15b1043e2be8279021e15cc2b88201154a15f408782790ae215ac2b9821905de0f4c17a8183046a1b1c56c42f584321afa177c2f5072e124436442018742245436383d2821f15f413c847309ea08040bf8c1f0ad215bc59982ef021e2c7c11480b9065e36540ee86910d790cbe19b832f141d0bbe1d189ce840313d4239857d04f208040bd8495046a))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb42ab801b0fde033427a82a10a7e23640b981870bb1006e111855708f214d4354827702021cbc055821909da04143f58175127e006c0108184820b265c61e402190861eb401289ed0042231445186e310f21e2c07d83be803711e400d8c6702c20d9a080c27708f2155c50e848106320c24012890a81e3002c2bb40db89f211e46b785f702ce0b542608c4f0fde156406d817f0199036e2ac82a1099d03363f787eb00de133c52686690b4a033428085030fda11e42ab84bf097a061c16a85f709f21cbc108817514bd03362748515042a1eb205fc21504221c9a04ec7b7053e1e5204cc4270b3101ee13b800a80db104427b83e305a101ae29186a317090186558850516d1016e0d2883680b305fc2164051856222a2017c00f06e62ff2016c4b116d900ae5bc818d19c5003e1a3832306dd0036553873a801709e40158553001a01ac2ed800f049e11c4264800b046a01b402885350b1a166c4f2874b18e9002e264800a801f003413c806b0bb600ac007802d00b22c740174059805a176c2a9823500b200a402d8185151a05940284059905204d4297857100d900be57d8061171a089c26182cd15be007416a8b010046045a016c56f0ae600bc32b82af070e00a44fe82fa801f09e40158553005a08d4007805913ce11e4028405984f200ac2a9800f00d6003403d83d30aea1634382805880f709e4015802d046a003c006806b0b361064036852f00f602e404e80ba80f7329459b8079056223bc4ca8215199d003e13c8573005600b411a800d00d6176c04c895b001e329c219856307ca22ea007cb370832279c2a9800f1012332c51a8dc100f6081c23c8c4e801f003c5798c11039a036c643838f1ac5026615880990ac6329402c813b0172270c66b83e48133106402c80b90176327404e407983a20862016c06b04f200ac0068b1d005a01e41e9824309860b5412185310a66154c38382191272059c4708ba080f309e42a985750b3603c2016c2790ae600b2035c27900ae15cc015857100d611e4036c2350aa625e4028880d183a01e46e0406b84f2015c006857300d601b411480b9112101b61138acb03260802005c55309362ebc0058193040a01e45768c3c80af003413c802b0aa600b411a80570aea16340368b0f026a0e9c0af8029101a0e24415406d84f200ac2a980570aea166c05f4057805a003403680cd164e015c4ad8098819b01b405fc00d0ac6054c05f895b0d7901b613c856f00561324016800d00da2c9c435893b070e1054014859105f60cd44cf40ab842a1c8a036c2790ade00ac264802d046a0034036895b01ea02aa057c20f038502ae0ec87410c56238c15c810f0c2a17f45e4813f0d7901b613c802b005a08d4006855300b232746b1402d80d6003458e822901720954016406b801a090a02cc2b1005b3294055400d84f200ac11b823b1536003401685730ae202b41e9855300da059c59b80a903e60164035870709ee03ac59881be80d7154c0548b3700da07cc02c8ca5056202b4035853505ae282405782d51b820d942188ae308c902be2a9806b02ce30e4490820500261c1c0758ba713b20332035c52f171201ac5d0405990da34dc45a81f703a60874033814d010e01645ca406d80a201b45c440518a6a0b5c5a3402d801a02b411b82790056154c01685750b1a166c4a78563171214d416b8b4703e606da016c2790056003454d823b046e15bc01680ad00a2059c68084b7095a02bc2b181f3194a0ac44c981a1129102be2a9853508322a7420c80af09ca0d841ab40af883226fc22f810106c231dc2834051815a1b3c20c8a9d0aa601441ac8419166e02a42a98707166211e429a84c70a12134428587db0c6a0adc02cc3e911f5014620c8b370aa626fc22f81010212108463b8051003611f40b885bd09a22b9a028c2b1194a24dc05480a3015a154c41580511b2a03aa016c00d005608ec4368b8904f208640568553046e13246dd80a9014600b40b38d011add00b62a98a811b8221b410c8c4f1506018c665810513d61c1c16f8ca5086e0162006ca9b047609e4006801300be01a4035814f032600b42b9806d90da24e2016c01300d6064c02f8bd3043a00e43618692801b08ec11b82790056154c0168573001a2e340578cba801b01b40068bbf0aa624e40c9820500f20c1c5d2406d801a2efc2a989f908f22d1a016c23704f200ac2a9802d0aea16342cd806d0a4a138c61b801b168e059c5f4819a80db00ac13c85530aea166c2b18153153623e2016c27900562a6c11d82370aa615bc0168b8d015e2e6429a8c3718ae01b41f28433020e06d45f4410782a632941588861138501b61cd8ac306b500b6016823b177e2a6c2b18153121a226c0d089f9123500b613c802b046e08ec2b7802d047609e42b7802b046e154c03681d91a9607fc0478d6717f2114423383770a6a12b449b890919a605046c7406d84f215bc11b8107153a08dc01582790992041c4df8c77019e08ec5df8acb032604fc2b7859109ce18ac04f82b900da24dc66985cd1b1d041e206810708c22c4c63b406d84f215bc11b806d158e0dda036c40d020e2fa43488460805b13242a98dbb00da158c0a98ca511a218ac34382b11256252408789bd0db60684016406d89920764468810f0c56329400682b900da16442738d20821f1ecc3d586d10f5a) (ReplayFast.packedGroup 6 0x1f4c00b806b0152005c0268587079a07e440c829d0a96083c49186a5178502a600b8247056202a41e681f9053a037468380cf002e1f4c1e6854b090613dc02681b90d0e0fdc2c3820f02ea08645e189410a0236dc42d40dd879a005c02685f30bfa368a054c0170fa601ae035831b09ee161c15381c90a0226742708421034a2884326828080d7005c3e9804d0f06070c6d14041853a17c408c40178fa601340dc8687002e1dcc070819d0152084c10c80dd0eee05d4020806b09ee0c6c1fa82b1053e250206ec68707ee005c4a787d3009a06e43b980e109f62fb46d0846f035215bc5594041809a02a400b82130fa61dcc2c1858716ca11b432185e90ca2010427b831b17fe1462054c017040901ae00b877908021dfa00bc7d30d0e037409b8da100d607e43438abf0fa609dc64a80a90146197c1e78501002e0f340268587103235ac0838af30cb60a6c087406b826e0f343e9804d03721a1c1fb858304f6232c14f87470bfa17ec32185f313c601ac4a78da104ee0c2455981730912206206ec3f70d0e1f4c5be80dd09ee06da0d4c1a9182906de6d0855504ee088c56b8a1d004a07fa0d5c54f0546140c5e141a9863601820cec75108021d4a09bc4f7100903560298b7301ba0c6c27f89110902138429785310a5206ac6a381bf11723652026c687033a04dc0e8880b100a03540268bab053616ac210869e809b067409b81d103b606a414f84f9100a202c3438587149a16ac159866d084214043018481057a0fcc104804d02fa077a06ac1d1100a0f740d4819d101604dc34380ef0b0e1db42a2855d0cc619842f985eb036e076c14e822113aa341c12680d515fd06de06f81b1036d07460ce813709fe36843434137833a07743438743026e03840e88721053e080421088c3056508060ce81dd0d0e1d0c09b80e103a21c8414f85aa83bb1d24200874c833b077439082010e1e161c343819d026e03840e8829d144e17f42f981188403067434383f70aaa253c1848c95044609dc05480a303ff170c13b82230e22127443840dd81ba0e346a341dd833a0fdc34387d316fa01640ee85e3040207fc1138401043a1e8a113c059043a1e9a0ffc2010d0e1f4c1fb8b7d03ba178c2c181ff0d0e1e0c10ec0531a2213fc21681c902fa05dc280894284031a1c3e983f716fa077402c8777040208163ac84010eb5080634387d30b0607fe10a8053085a0c6c5b98173150a0b842ad41dd80a634442aa8309044609dc0bb88b918ca0c5c66d41a99a2a06a43de41db83b61e843cd41db880208c20cec743079a076c0ce829b054634ac3b9419d8d0e201402c881900a613fc2c1858712a606c42ef817304120af42fe819d0bf5076e1fb86870e86201427f859100a60f342c1858703f20a7c0ed840107f2085451384490c02206c2d285150a0210b40ee8d6e83b70f343a181f90d0e201414f83f709fe1644029842d042a11240ee86b50e16076a0eec1ab141a2dac4c2856f1329076e3a183cd0d0e20140fc829f00b2206402984ff03ba076c0b985d50d6a11e44a382090d0e201402c881915aa2f5c1708c0a83f31e943bd41d18e32100438d41c98a96161c15385970d0a17cc1408c9f1491070e2fd89e3054907062aa8277048106fe20f8a85135a0fba07fcac101fd06ee2768c9a836f0a2c61241ad883a02b41d5419d8c86278c1aa419b85322bdc10385ee8333089415b4197844a07e20c9c4b3040a2dd20c6c38107f62f8433186230c620e5418783928303109c1be4171884e312c585416989ee2fd20b3c4ed192d05960b38d3082c710bc00d40ff88e6060407f81b115f2367c5548afd0466173c58b8d9101ea0d7c452414d884a2d120a5ccb10016300a09dc2770aaa0d0209ac5530d55005e1118555142223140bd80170a4d045e6968dc281b709dc2e440cd82fe0a82059c5031005006e05987ad003611243f640b38f5a02cc00d829b05460a7c3b0878b04462bcc5bc826a81671eb400d8c8b001609dc3f7855d0cda180c05982a102fe08ec397820f18e629744658903053604fc0a3878b018e030c3718af30fd2256c44481c915d102ce00582770199006e3d6801b0ec2036c3c5829f0165006e06d878b053e0a3c00d850118861a34087c603144d036e0878af501b5043e00d810f01b61aa4665820708f208941b1410f822e0a6c059c10f01661fac274801b0a02085428a86510c9e190c4f185970a3e217c244411784562bdc06d410f8166033206dc0db0e5d041e2788c9681b702cc3f584f1003614043d6817501b61fbc2a98c970ca6196c08785d70c061d8413b820f034631cc46581870536306c3c540db8166156406640b38036140435480b301b61cbc0838d270fdd041e111855708e2132413b8ad70d5605ec0c18b4f0b1623d424b8ad3192902ce06d80b3020e1fbc3d6872f0422154c3b0801b0a02002c14a84ed0aee166c3f4854b05462d845e284450a2d043e14a86510cb61794301883718e6069414d829d15e61e2a083c0db0e5e006c2808d4d102d02ce06d872f09da006c28084c90fde353405940db82fe2f6c26482a10fdd02ae27c8d6f0043059c46c401b80361eb406d872f052a083c010876108f204143f5853909e205d41518c73015e280c2fe8601034a17942d28b5517161f3c19689d680431eb43b087ef196a17fc3328d648037)) (q (ReplayFast.packedGroup 6 0x258c00488d3076e00fc4b2812f12be00a40348035006e257c47f84d90006255a01fc3250ce10066004801915d500de2c9896e803300a400488d310e6003c489800101822274564895f029e344c34c80ef0216113c22d88ff0b2225ac045834b12fe171c4b284d712ad0026014802d12c2003c4898001025a3494099889d019225a44b6800907ae0f6420a8115029d002609680b70032002405d8567045e2a64246885d05f900a60078913008e2ed40248037005a25844ac805d12ca00fc1678ce9005212546328ae080bb00dc0778873005a25844ac8b590b62144c675860f12de12545d484cb12c6128453a40498092234c0078d251225012601b80ef005a2584060889d19d60e840248a511769012643989630092146c26582cf09420bcc4b24049892a2ed2023c96915d60324692889c806f00040078913006e282c575403792da00040168961001e244c5da8495115a22740608a0b11a500b6439832b05c20dac0078913005a011c5648036808f003c48980350656011c0dc8add0b6a17e41b7843d00e1011e00789131592257c01a80310002011c0778aad0b5a181410d8a7103c207d42db8129024a04844b58b4311a623fc4b2809501da087a023c00f12262b244af8035065600c400080470c3a186c30b821b03c216dc0948125024225ac5a188d311fe2fc44b2404786de10f40a8403792be00ec01e803f088e23fc4ab833d04fe1a72016c87312b200dc304895910e600b401bc32b0b6218640248513037a25bc4ab84d9006e2592016c9590656183c67481a1008e01744b18513005a25ba02ec2c706920c0c1728ab905ce153423687090c92144c2524047801e244c04f80c111a604b450e80ba806b0d341a5896f15e225aa019c32b008d003e09f80c7049622740468035001e02e405b847700ee0c2a007c035027e032c4b4800f12d6031c44e824b12c60d4402e805f00ca055c1c883a112c204e44af88ff006604740468c11047a05cc0338a4314e22dac43981b903d603cc5394067858e00cc08e895903ca046c2dd86070c1e0b941748301060613bc1d983b50172121c123827d0551019609c807506a225ac08e808d047a02b403280b907aa1554136406581de257c47f8033027e10f420c811314aa256415d814880bf04fc035405d827e04cc1254035827e031c44e824b04462a6a000c063000200d402e889d0002030402f405d800208e40418bb4808b00c451c85b300ba082c022405f91a6013604b8c2a806b092c04b822301790006000896900c62bac064804c800300040338035148a244a01ac13f001f03744894001810a259c033896b00021114489808312b2003c4b18ce9005a0c2c5e584aa801f018c0328067010a259c4b584451226276c439808312b2003c4b2803506420cac4b082cf19d22a4c5da4035801e2594031806500ce02144b384451226276c439808312b2017c0de803480bf018c0328067010a259c222891313b621cc0418959069601242d8860f19d22ed4106866708522ae4182896109421254265400f810a259c222891301062564031806500ce276c439834b05960c9410883eb0b6216b430786051a66108c1884001810a259c4b5800110e6017c489808312b2003c4b281ab04162642007c08312b2003c0428967069601f41b7861d0b5e0464024407d81062564018808512ce0d2c0318321065613644b0895703c601f452085e10b7216fc09188d311fe025405b407d859e056c49a8a9319d1017e09f80e0801f25bc05480850a26259a000c05f12c625ac042896700fe2564000800f0a2625ba007c965010a259c4b5800f00fa2582007c00f0c3a185c5a1407d92ca01f4489811d00fe2564042896701f2255c0f181270b4103e6011807f176a072c603849519d500d62898106800301f4489811d00fe25640428967069603e41b78513064225b44b784d912ae078c01a80010c1e0672000c07f12b2000416385b912c229040118136833b02144b3807f12b2144c4b78313024f128425740f980fa02144b3834b0c36067403f812680bf25ac07c805e824f049c4ac40f981f2259409380a992b2020c054412783ce078c083c10712dd03e604289670696018c093861d0c2e16bc0d4895900fe020c4398913064a03e444e8613049506a60f3820919d625bc042896717522d0c4b04127810a259c1b78325064621cc4b0807f12b2079c0df405f80be21cc03f812712b1067633f81c30495049e04289670a2625bc4b684b1095d017e042896712d60d2c033803100be234c09385b70c360dbc195819c80bf02144b3896b0696019c032805f0352244c1648959036e19fc0e1c13311fd06fe4b78ba912d906de04289670c360dbc2898ce9065625bc5d4896083572564018808512ce0d2c032832513220dbc0dc81bd0c362ed44ab867f02522da447f828512bd06a6018808512ce25ac1a58a1b010a259c30d836f064a0b544b2419d95da258209bc2cf09b20bec4ab849502b624d208cc1bd020f13644ab40e180c601aa06ec24b018e170444e4085810a02a6031891300d7092c063804d8c26227200bc7d309ee005c02681b90d0e161c03580e1079a0a8c2a580a91032191c0d582bd1786207c2fe850108f2179466384de8153005c34387d3009a06e403580e10a960f34151858717da167432381ab1786207c280810480d7) (q (ReplayFast.packedGroup 6 0xc2439a86e90aee11dc0c985ee80e709dc34a406b809e04ec400404f845614fc027807100aa293c03587b280e314fc2ae866113c614dc14d82b316e21ecc28087ff1b0634bc39a404f8a7e157433686030cc2278c115858700e2013c14d82b316e21ecc28087ff0abe0af2038c6ad0dd2324420483ff0fc21fcc2ac802701c5013e3568cbd0512036414387f307f60ff43f087d5009e06cc1b8406b84560a5457b873480ab2bdc6a8400b84f60a7c14780550e6a084c52d887b0bfe140c33287ff149a11e4400859b0aa608640058a2904ee088c1e8884315de1f846c186330b5213dc67d400b853e09ec158800b13090156267805507ee1054033c62b0099015627c8b288087157433186690bca1694033403391be03044534031844a009c11f8279163a2a8c26784cd091e124c5a7895b00620a246b8809b0326269416d84dc8063133c013894d163a05ec1128aa3047e09e42668b4f092a124c537817f006228044cd895b0aae002451d82ad11b22a241af828d09b20f5c01980550d8e1b2a019ca7f07ae1af421a83e7033e227a018c027163a133c0bd894d1546089411f8279099a2d3c249855700620b6c00e8ae5013628ec14684d911b100c62678027163a0894551823f04f2123c266849509262d3c5378a010aae2ac428285f70326142413a829b050a04446d089e909e5009e0188009044a2a8c0138b8f02ee05f40d88b171646023c141801c804f00c40048225154600cc0388043054211cc0138173004a25d40bd8073112e01ac29e8ceb0aba133425486631a621794471805a80e72a8c18e8ab280e300cc018809f001208945518043054211cc013802512ea05ec29a853d00d633ac2ae84cd092a12ac254866305be19d431180a70146006c39682b90c4101ae27a8473044a01aa021c033006200242678043142232bc6754043844a09e411d893904be09645d1818f175611e444b857f014100ce39c87b70dee00c40048225154600cc23984f5004e28444ba804319d601ae4f38b4f0c79010e239822500622a8c0138a1112ea05ec01281730dee002442184cd092a12ac25482df0cea028c320402788e600c413c823b182a182c26680270aae225c0da822c8067133c4c6823b0bea05d44004031844a00c401982790aae010c267806b169e024c2388bef006208ec021860b099d01ae018823b0086133c150803304f208945a78557049e18ec1ce8399073613cc262858b06b5011627f824911ae077a021c03104f208ec0048c15171e08ec112893904ba09641448b13008602fc46781751931010e46f80c3123900ce01882790476002411284cd174624e2018c225006207cc0358031008a28440198161044a2a8c62b807108f614d4039817f085635a4508817f0a7a05cc004804311c6115c6a78a4e80e708940f9800916a101c6112803103e60024478403180fa0024112803118b223c2018c045142200cc0b080250012089455183c30942155c4ee826f11ca03a40b584bb19ea11c425c8a23156a26ec4c6888111d626bc4d9890703ce00c4163811f06a50116508803302c200940048225154609ec07780ad19fa01c403e80731626042414480830786099c43182d914fe0f5c4da89b1120a21fc4c588e9069e047c02280d28107089462c84cd14fe01fe1eb89b880fb01f4112856d04d501f61328269068101c6056822503e601ae00489ca806708946c8828d17d22c4c05683d70c2622da004c225154608645358071118a284404f8025039e071c0bf8177051a065c267808f00d6220400e89b7058a002403e8db301de350417b89af157a19cc0198b3b0fa101f650888c5004a2a8c0bb808f003a089406f828280132314112828d011e28440bb8025113200241a18be880e308645408a6b044a2a8c13c8071010601fc03e828704b6169c267808504762242042c219154608945358a8104f201c403f895280fb06c410c40718556298a035ca8114d6021c56a8a7d18bd019e32286a516b501962648bda80bf09dc2aa8223048a2ad202ec42f0771013610a83be80871f6439c86ed0f6e010c10788350bcd0126526866d0c06161428882b2808f2d4c251859f0c2100fe20b8b28806f14045e140358dfe0002017c5391b0500a613b8213052a06e4508821902e6210c0dd4023852a083c00cc2a31785003e20b84190141003621c8432801302c40128a1080070ebc00d4001801e244c023800f122600044b3845905dd00060008009001e244c006814f001e244c09688d300062bac060845b113a2cb44f98a32801b003c48981530013000c00789130002042444e80c111a604b40aa8003001e244c084889d019225a4086800108b6164400489610046274419c81d317690026001800f1226040c47f8109113a03244b4844f12d6116c21e800912ca0f7c0174009801e244c001810d0b22042444e810311fe0224077800912c60d2419984d7001a255c5da85c71592257a004c00306d6003c4898009003222745968109146613fc1398aeb00520cc42c8802d88b6054a014ca33165a192c54a40198012258400789130182234c096813311fe0b5455b801b12ca0d944b583df084e00ba004c003001e244c0008009113a0304469812d009a02ec2078cc9095625b2004c109029e01dc5764003805a258400c807715da21cc0078913003204ac47f813112d6) (ReplayFast.packedGroup 6 0x98412d825d12e609d404e40458832086403c8a6b039e00242c88ae9013a1a0c22d88b301922712015c01d003e28744c6802714d6027434189aa803f155413b857b0d2a32c41e9401d803e0074376401f801e05cc077801d0f6e085414b81410586007c2fe85ff0c06002c2f285d702fe068c10c80bd0e72061c02b823b09da07142c480fb1141007e27480ef003a1edc0a08297042a1acc0078173001a102416183f707fe1f942fe87f7070a190c5b2879f1006008c05e401d84ee1a5405d400d89d214e410a800c801f003c11180bf04860c240138bd3003a234400f802b127207ec48b8c15001602cc52680a10cc62fec03888e504c61f72015c46303ae065427f8b2a803f003c11180bf13d613e4231401d844602fc12180a313ea2f4c32f80bf04462bec007830907ae29fc27c802b12ed003e111830915ae003c57d83d714fe25dc4a8825d03220684044845d1341003e184800f016e054c35c83db079224c2007c0bf0612088c121809f17b6002c29c802709d2030400783090446090c04f800b0a72009c27480c1014213fc4ee8bd30aae11e40488535014a02c4472801d008a007c6318344818323443db86ed013a1e5410a814110f6171451785010fb231f43fb40bf8446090c1848ad7004e0864023893904ba09644ca809d0542251446f800b02ea0314061871d03de1c5205ec219008e263205dc27702a61ae449240b987b2110c4dc823b19b222f456d825d186a29ec1648bde816f088c1218309047a02b41ec844302a625dc12e808881630b4c4728dba815330c40ca40a786d23372040c081133502960bb818f035e2eb204dc843123218540a98999002d02660e68c0680af14ec3f285390d66002c04c87b70a72002c359853b0fca088c39c820f0432026c2ab8471169e093c61b8389070e2cfc4cd86ed00da26940c78141109224240988aaf1516015a04dc4cd109502661118081093e16040bc82ed091a0e7458184cc812f155c04888630039025611286fc8127104c0898c050262035a047c0c7114d02363c7808b844a066a044c8f9018a032c46340878ff60f2c3f14085801613a436887810c521eba041c3c7003501b60b187f680bf094c19f404784223262014c1f1008d008e1118a1d13ba1e72006c2971542240a002c427080a0014275836d0526003430680cb089900360a1843d001a0014190837906da03bc25a8840801b0014190836d087a109c1ba884e800b020c01184f70526101413d84270a92001400684791576017c2a980290a7213a453c850117f62d5426e8ae7060e136c3198101015500a6014800a801b0214043802905261014318807114c220c2002c083004613dc01480ef04f610f4208831b000a01b429785310a522c44072800d11fa28141b4816917d60cec27081cb1719001618d841109ee11e402f8553000a14cc1c2833b06f6328c4324083804613dc04380290526020c202843d100611e40448411063631f400285010a5614cc1c2833b07920dac0b84089810a0a4c04184050c6201c45308832810f00a4149840505e2002a014c087053e0a4c04180ef04f6109c2a4843d01121a1464785950a0200a408287b4811318c45308023010e0a7c2138549078a18dc4f185950a0219d43d7408794961a2c30f83c48047008c3d440858c720f12041c405030101f65bf81ac80e314e454f406b8562019e03d8984801b0c6c0068b1080bf142418a405788fa2f7202accc10999013e03d816e809313a40054041819a002a014c7fd0f2a1bb43db8023828a045a005c7b3001600a43b3806f0546200401187f9008220e451086e90d16052c30f88c90fc1010601187f9007f109c00d4023805201bc40087670546008c37480410fc218ac204883f09ce00fc6104041804600a403788010b361d9c15183d108921ffc2a980570af1008e014806f1002002c0a5800b044a18ac3f080290ece0a8c2a5800b08921ffc07a87351b06008c1fd84070a0233bc3f9402980160104014859b00922cdc273814b0fc2070403583fb080e1fcc31787d480930104014800b04ee172434a88c502d60702014c041001608ac3fc807d04ee239c01488c50e6a027c02486e9052e2f242fe85cb185a033c58b404984ee231404f814b0fc2286400d4041801608ac40085370a7e013c2ae87f90b3a01f4336866511ce01c4301805514ba085433c87350a421ba44ff869680171e4414f828f0016010440085ab00920afc5c1843f0ff2017c04186e88083002c3c8804100be1ba2020c00b0082166c3c8808303b23082020c00b0f220a7c4738277042a017c0a9891f14da2462005c79100161fe400d82150131002e3c88cbf0ece0104005829f00ce154c22487fe80cf166c078404189ce308402086e910761ffc23c80e70fe6034401f87f8808330846a8828f0e0e1fe410a8c4d008211fa02fc29f00ce35446108049100209dc658805f0815019e147829f00ce200429f855d00e7043c336406780ce002c03940679962005c033408380160a3c14f883b0ffe155c23c80831002285c00d83c10fc1020e1598b25170614043ea83ff12221fca03ec22b0ff21ab400b83f9080a100c3f986e90faa2eac06f8257070a287c4fe813d160a0c5c146816d014901ae03585370c56036c400406b8446155c026879100d6013c14d88011b0620fc2cd8277192a)))) (q (q (ReplayFast.packedGroup 6 0x1da43da8c6b10721a143758623009e01ec64280170fc61cdc1de88ab0725000e00180010046009c5fb8756804f000c224802380020a6c57a8ca48007008c2508013004e00a414a82130a8e140c10c86550056059c421884b16da193c2b9884513c6211c0018594805719ac10c884c8053009c22482a300021c32013c4a1002600043ab818900f600d2011c0230002009c0154023848e008c5fb829b0546329457981b10e39008e0118029000200ae3ab8d03089100a6011802787ee007400980010b22166c00b814b18f1008e2a381890a06059c329864f0bda18fc4f18ca9094e30ec2918251076e006a00ec01d000208940f984f50046132c0128a1100f233aa012c07b0025008e27a801d0026008c03d8aa3044a2314508847b1712009404c86e0804713d40098553003a13e403d801f800208940f98d6b142206645798c8705d5007627c8219008e00040098ca500d500563d4836d0f61004e009853f003a00542c38001003e0a4411280950aba009c14a80230f5d009e00a801d0026007c29f855d00020a4411280950b0e1cc4011c3e10035007e000801d002603340458cbe803b0054009800111c603f4020401580260054000806e802b004c00080cd054205cc00a871d0eae151440b8d650a02198c69885e500b500560098a4d00e60a840b980cd000214fc15180430e19004e3db80010ed608542a582a317ee200c00e86ed052e006451385010bfa11e42f9801f1a6206944ea8795002a2be439c80af02e6004a00fc0010ed61edc1518bf71006085400e86ed052e11e42a580190a02133c65f8af904f202f200ec0010f6e007414a828f0e72022c3ca401d80021dac3db8215178a108400f801d197d007e3db80010ed60a8c51385fd0be6152c10a80190a022f142108d31034a27543ca801d8cee01b200ac01509da1ce200ac6b309d213ac00580ff0fb1004e2fd89e30026310c2808be3100613d46b68c15034a27540188794802700043b540118b3601ec09a400f88e2059425f4009994a0142003c7890f1d00060008277001200c4000827700121334000800f0476001c13b80090446155c23c8535099e05fc0c1817b1af22edc10c804700c223d41eb805f05ba20841c7400f8022000413b8009044613342ab800e8023000413b8009099a0a4400082770012155c267804700aa0a8427a88870f6e1ce404e85011125001e00082770012001c0c9801113be34c426740118002001c00482771b31001e00d800104be09dc0048223000e003e26782430c1611cc17c809100b219f41318a36800f0a444ef84cf054234c43db8739013a14042a48cc48003088c11e8001004a2872000c00900021334004800f0326057c00382230aae12b429a88f513363434004800f0326088c2ab800105ba002458a84ce800f00f40038011002a004c6b780a8802700ec01e8aa3056a1a6c3508693042e083c00e400f943a0004004822308ee1332000c2230aaa08fc2a1800115ae05dc11180090326003c55181010785003e0008ad702ee088c11f85550012003c034807500c601dc5ba84ad0a6a020435889ef0026075447d816a8027000456b800f00d2088c11f802502ee002403a8b75095a025c0c984dc801f1554111800f14b209ba007c223140d000610c800f0012091c009827b142223140128c07030a2a340ac80010996011c250897d173a07a46c985d08027011c007800b004605d400f8555044624fc009827104062a3432e80251129004e007800b004605d449f8955003e189c52380130aaa088c132813915a20004583820712fa05740138dc1131e091c4c48c67005222e41638986804f132c0044023803e189c523800f0026155411182470e3a1c540118173190e011c52d85ff0bae068c0c3827102722b4458381e1040e25f44c781a702ba17742e9818b03da12841868988804703ac58d401f801e15541118b0d04d90076480897d04fe2612009c03b002600f4003803915460ad434d8693042e0614357400f801213242874009801e05cc111801d0ab2002400f80bd02fe08fc005802709d2150446884990056147435086d10f6a102401187aa805702f45218a6b038e220459c8683120e260407b86c4803f00ac10a801d001e007c0bf800b09d205cc2a08009149a31bc33685010c06240c52d86eb1a5e1b12015c01d001e007c0bf800b09d205cc2a080090a6e1a843da853f149a155c23c89f70cc2006c39489e3016a021200fc00f0476002400e8219008e00cc453808f0192096c12e891d134225cc0a98453089e00b44d1859109ce164c6374009803a003c004801f047600ac10c80470e3a00cc693825d0a02140c69e87b48057007c00e80090a7e1a84007817302fe002c274854113ee2d8c3da846b05c2155c394807d0036020c3d787ab05c606343d4401f803a00242ac8d4119aa01fa004c01d0ab2003c05c8215001228744c680bd004a028c013886d150229ac0bb868318f62ddc0fb88710095002600e8559001e02e420c8173044608ec00f821900f229ac0e7800902fe164457481150d06002c22d845d09d2150460781f7026635c440a88bc803f003c11d8215003a156405c84190066229c047825b04ba032448e89730ac22f7c334845b089e16942c889a309ce299a00ec01d003e00ac10a87b680570074007801f017200ac11d80450066) (ReplayFast.packedGroup 4 0x22c3d780470432109432c801513fa007c2b8856f17bd001e003800f0dce0a5c011854b0012004c2a9801d042a0064010c501004235b2007c0070046009c007802b05462d74399804d011900ae01182a307ee005c014c013029602b403d845500a1009e00985390a76002c02787de800f008c0a38007007e2892003c1470046152c15180130b0e0a5400388e30522052c04a872d0e620f2c0a640078012001c19488d0800f008c14781470546003c00e881d042a0b0430085fb0b4a278c64485191a3e1404045800701aa1e32011c023004e0a5c14786c101161d3a013c765028e009c00780290ebe14ec30a85fd179100a63b28147004e008c0048013005200ac3608065001a002a015c14b002500a63b281470e9e045c00d402780461d9400b8c7908060fe43ae87630036014c049811701be1d3a011c2190e1a084c14a8765001e051c40785fd004a026a007c009001e004c27484ed00160194386400f8b0a002400985530546152c0118d510992011c01b800e80470024024806500250026011800b09d2000c3b487fb0046002c3da8027054614e40098bd90dd61074056814b00f61a240044027802e000c3b487b50546008c00585390ff6152c017873709d22f6469086eb051e1e4c2f187f5028e021c0a6402380061fec00d84270026)) (q (ReplayFast.packedGroup 3 0x4a004c0050022004a003c14111e6189462840058002001c00487b1001e001400580150da2101400b832911c5005e00d84270a721d5c2a580130aa60074274802114f1005600387b10eae1e042d1801a800b001c3d8800f0da200543c08005003500560098009003a2f9c0fe84c90aa6279c5d7400f800e005400b800f0f550056009841d0052052c652400f800e1ec400480130aa6003c65282b10032006c03d8c270156109c5a084fd1352027c00a80a71699006600980470432019a007c0070f62004c0048553003a08940f983cb001e002c5f384c9175d003e0048007044a07cc00987b10aa6120c2748479012a) (q (ReplayFast.packedGroup 2 0x142cd801d004a006c6c38591082a000c2a985790776001c368837f0dca0174360400780020014009859b003a164420a8d870036001c3ab87ab0aa21eba003c0130006002400580050b3600742c883f70019000e00280130b3600742c884150036003c00080030f6a1bac3b480070fc5003e002801d166e) (ReplayFast.packedGroup 0 0x780010026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18946 : (runProg 6 (evenMask 217) (s18946,get4 s18946 0) p18946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h52 h56 h63 h64 h68 h76 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18946 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5696 u36 36) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1171 71),(R u62 Z2360 62),Z3617⟩,⟨⟨(R u71 Z364 71),(R (R Z6999 u28 28) u52 52),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1469 u61 61),(R u121 (R u117 Z2551 117) 121),Z3880⟩,⟨⟨Z679,(R Z7343 u28 28),Z679,Z679⟩,(R (R Z1787 u3 3) u36 36),Z2825,(R Z5023 u107 107)⟩,⟨⟨Z909,(R (R Z7650 u28 28) u52 52),Z909,Z909⟩,(R u57 Z2089 57),(R u62 Z3190 62),(R (R (R Z5509 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5772,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1248 57),Z2401,Z3707⟩,⟨⟨(R u12 Z453 12),(R Z7105 u52 52),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1559,Z2613,(R (R (R Z4424 u36 36) u96 96) u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z7445 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1924,(R u57 Z2941 57),(R Z5237 u96 96)⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R Z7728 u52 52),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,Z2177,Z3328,Z5544⟩⟩,⟨⟨⟨Z247,Z6329,Z247,Z247⟩,(R (R u90 Z1338 90) u122 122),Z2459,Z3775⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z7192 u28 28),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,(R (R Z1631 u28 28) u64 64),Z2662,(R (R Z4954 u36 36) u100 100)⟩,⟨⟨(R u12 Z770 12),Z7513,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1974,(R u57 Z3020 57),Z5262⟩,⟨⟨Z1088,Z7788,Z1088,Z1088⟩,(R u12 Z2246 12),Z3390,(R Z5603 u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z6909,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1377,Z2502,Z3858⟩,⟨⟨Z641,(R Z7248 u28 28),Z641,Z641⟩,Z1712,(R (R u117 Z2769 117) u125 125),(R (R Z4992 u36 36) u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z7589 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2018 71),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z5445 u36 36) u100 100) u107 107)⟩,⟨Z1129,(R Z2318 u61 61),Z3524,(R (R Z5666 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5711,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R u62 Z2367 62),Z3635⟩,⟨⟨(R u1 Z392 1),Z7042,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1496 u94 94) u125 125),(R Z2582 u52 52),Z3884⟩,⟨⟨Z689,Z7398,Z689,Z689⟩,(R (R Z1815 u100 100) u107 107),(R u117 Z2863 117),Z5208⟩,⟨⟨(R u20 Z926 20),(R Z7690 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u121 Z2119 121),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5521 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5809 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 (R u90 Z1271 90) 121),Z2408,Z3716⟩,⟨⟨(R u90 Z483 90),(R Z7128 u28 28),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1574,Z2640,(R (R (R Z4480 u36 36) u100 100) u107 107)⟩,⟨⟨(R u7 Z725 7),Z7456,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1935,(R u121 Z2955 121),(R Z5245 u96 96)⟩,⟨⟨(R Z1049 u53 53),(R Z7738 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R Z2186 u122 122),Z3339,(R (R (R Z5587 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z6521,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,Z1358,(R Z2475 u64 64),Z3786⟩,⟨⟨(R u12 (R u4 Z561 4) 12),Z7203,(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,(R u1 Z1666 1),Z2694,Z4969⟩,⟨⟨(R Z782 u8 8),Z7535,(R Z782 u8 8),(R Z782 u8 8)⟩,(R u7 Z1984 7),(R u63 (R u57 Z3030 57) 63),Z5275⟩,⟨⟨Z1105,Z7843,Z1105,Z1105⟩,Z2254,Z3446,(R Z5625 u96 96)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z6922 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1387,Z2506,Z3862⟩,⟨⟨Z649,(R Z7253 u28 28),Z649,Z649⟩,(R (R Z1736 u2 2) u36 36),(R u62 (R u56 Z2783 56) 62),(R (R Z4996 u36 36) u100 100)⟩,⟨⟨(R u65 Z851 65),(R Z7593 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2023 71),Z3106,(R (R Z5449 u36 36) u100 100)⟩,⟨(R u7 Z1141 7),Z2334,Z3534,(R (R (R Z5673 u36 36) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5726,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u56 (R u20 Z1195 20) 56),(R u126 Z2382 126),Z3649⟩,⟨⟨(R u65 Z421 65),(R Z7051 u52 52),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u62 Z1509 62),Z2596,(R (R Z4206 u36 36) u100 100)⟩,⟨⟨(R Z701 u94 94),Z7412,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1893,(R u56 Z2882 56),Z5215⟩,⟨⟨Z961,Z7698,Z961,Z961⟩,Z2136,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z5526 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5823,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u121 Z1279 121),Z2429,Z3735⟩,⟨⟨(R Z488 u76 76),Z7142,(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R Z1601 u96 96) u127 127),Z2645,(R (R Z4506 u36 36) u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z7484 u52 52),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1959,(R u121 Z2962 121),(R (R Z5250 u36 36) u100 100)⟩,⟨⟨(R u117 Z1058 117),(R Z7750 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2198,Z3375,(R (R (R Z5591 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨Z292,Z6892,Z292,Z292⟩,(R Z1365 u28 28),Z2489,Z3827⟩,⟨⟨Z609,Z7216,Z609,Z609⟩,(R u65 Z1694 65),(R u117 Z2749 117),(R (R (R Z4979 u36 36) u96 96) u100 100)⟩,⟨⟨(R Z806 u76 76),(R Z7562 u52 52),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u7 Z1995 7),(R u57 Z3034 57),Z5421⟩,⟨Z1115,Z2280,Z3500,(R (R Z5655 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z6957 u52 52),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1391,(R u121 Z2535 121),Z3868⟩,⟨⟨Z653,Z7266,Z653,Z653⟩,Z1756,(R u62 Z2790 62),(R Z5003 u107 107)⟩,⟨⟨Z859,Z7602,Z859,Z859⟩,Z2058,Z3116,Z5458⟩,⟨(R u7 Z1148 7),(R Z2344 u125 125),Z3589,(R (R Z5680 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5762,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),(R u126 Z2390 126),Z3665⟩,⟨⟨(R u65 Z428 65),Z7078,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u62 Z1520 62),(R Z2608 u122 122),(R (R Z4374 u36 36) u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z7434 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u117 Z1903 117),(R (R u56 (R Z2904 u52 52) 56) u64 64),Z5225⟩,⟨⟨(R Z968 u84 84),Z7714,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2166,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5534⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6189,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u90 Z1322 90),(R (R Z2452 u107 107) u127 127),Z3759⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z7158,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,Z1608,Z2652,Z4927⟩,⟨⟨(R u71 Z748 71),(R Z7499 u52 52),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1969,(R u62 (R u57 Z2970 57) 62),(R (R Z5256 u36 36) u100 100)⟩,⟨⟨Z1076,(R (R Z7764 u28 28) u52 52),Z1076,Z1076⟩,Z2212,Z3384,(R Z5598 u96 96)⟩⟩,⟨⟨⟨Z296,Z6903,Z296,Z296⟩,Z1372,Z2498,Z3831⟩,⟨⟨Z628,(R Z7238 u28 28),Z628,Z628⟩,(R u65 Z1701 65),(R u117 Z2761 117),(R Z4984 u96 96)⟩,⟨⟨Z811,(R Z7578 u28 28),Z811,Z811⟩,(R u71 Z2010 71),Z3071,(R Z5433 u96 96)⟩,⟨(R Z1124 u94 94),(R (R (R Z2293 u76 76) u100 100) u107 107),Z3512,(R (R Z5661 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6982 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1445 u76 76) u84 84) u96 96),(R u121 (R u117 Z2544 117) 121),Z3876⟩,⟨⟨Z663,(R Z7288 u52 52),Z663,Z663⟩,(R Z1760 u100 100),(R u126 (R u117 Z2807 117) 126),Z5013⟩,⟨⟨Z897,(R Z7630 u52 52),Z897,Z897⟩,(R Z2080 u120 120),(R Z3120 u122 122),Z5468⟩,⟨(R u71 Z1163 71),(R u62 Z2351 62),Z3613,(R (R Z5687 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5700 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1172 71),(R u62 Z2362 62),Z3619⟩,⟨⟨(R u71 Z368 71),Z7031,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1470 u61 61),Z2560,Z3881⟩,⟨⟨Z680,Z7349,Z680,Z680⟩,(R (R Z1788 u3 3) u36 36),(R u63 (R u56 Z2830 56) 63),Z5030⟩,⟨⟨(R u90 Z910 90),(R Z7658 u52 52),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u57 Z2095 57),(R u62 Z3191 62),(R Z5511 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5781,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 (R u90 Z1265 90) 121),Z2402,Z3708⟩,⟨⟨(R u90 Z472 90),(R Z7118 u28 28),(R u90 Z472 90),(R u90 Z472 90)⟩,(R u63 Z1560 63),Z2632,(R (R Z4470 u36 36) u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z7449 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1925,(R u57 Z2946 57),(R (R Z5238 u96 96) u107 107)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z7730 u52 52),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,Z2180,Z3333,Z5545⟩⟩,⟨⟨⟨Z267,(R Z6493 u28 28),Z267,Z267⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2461,Z3776⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z7193,(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,(R (R Z1632 u28 28) u64 64),Z2663,Z4960⟩,⟨⟨(R u12 Z771 12),Z7518,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1975,(R u57 Z3021 57),Z5269⟩,⟨⟨Z1098,Z7791,Z1098,Z1098⟩,Z2248,Z3422,(R Z5609 u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6911,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1378,Z2503,Z3859⟩,⟨⟨Z644,(R Z7249 u28 28),Z644,Z644⟩,Z1729,(R (R u117 Z2770 117) u125 125),(R (R (R Z4993 u36 36) u100 100) u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z7590 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2019 71),Z3102,(R (R Z5446 u36 36) u100 100)⟩,⟨(R u7 Z1132 7),(R Z2320 u61 61),Z3525,(R (R Z5667 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5715,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1183 20),(R u62 Z2368 62),Z3641⟩,⟨⟨(R u1 Z398 1),(R Z7043 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1497 u94 94) u125 125),(R Z2586 u52 52),Z3885⟩,⟨⟨Z691,Z7400,Z691,Z691⟩,(R (R Z1816 u100 100) u107 107),(R u117 Z2864 117),(R Z5209 u96 96)⟩,⟨⟨(R Z943 u3 3),(R Z7693 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u121 Z2126 121),(R u126 Z3201 126),(R (R (R Z5523 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1274 121),(R u63 Z2409 63),Z3719⟩,⟨⟨Z484,(R Z7133 u28 28),Z484,Z484⟩,Z1590,Z2642,(R (R Z4490 u36 36) u100 100)⟩,⟨⟨(R u71 Z733 71),Z7457,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1937,(R u121 Z2956 121),(R (R Z5247 u36 36) u100 100)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7739 u28 28) u52 52),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2187 u122 122),Z3341,(R (R (R Z5588 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨Z287,(R Z6525 u52 52),Z287,Z287⟩,(R Z1362 u28 28),(R Z2477 u64 64),Z3787⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z7204,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,(R u1 Z1672 1),(R (R (R Z2715 u84 84) u100 100) u120 120),Z4971⟩,⟨⟨Z788,Z7536,Z788,Z788⟩,(R u7 Z1986 7),(R u63 (R u57 Z3031 57) 63),Z5285⟩,⟨⟨Z1108,(R Z7844 u52 52),Z1108,Z1108⟩,(R u12 Z2255 12),Z3452,(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z6923,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1388,Z2507,Z3863⟩,⟨⟨Z650,(R (R Z7255 u28 28) u52 52),Z650,Z650⟩,Z1743,(R u62 (R u56 Z2786 56) 62),(R (R Z4997 u36 36) u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z7594 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2030,Z3107,(R (R Z5452 u36 36) u100 100)⟩,⟨(R u7 Z1143 7),Z2336,Z3572,(R (R (R Z5674 u36 36) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5736,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u56 Z1197 56),(R u126 Z2384 126),Z3651⟩,⟨⟨(R u65 Z422 65),Z7059,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u62 Z1510 62),Z2599,(R (R Z4208 u36 36) u100 100)⟩,⟨⟨(R Z702 u94 94),(R Z7413 u28 28),(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1894 u53 53),(R u56 Z2888 56),(R Z5222 u96 96)⟩,⟨⟨(R Z964 u84 84),Z7701,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2157,(R u63 Z3231 63),(R (R Z5527 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5826,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 Z1280 121),(R (R Z2448 u107 107) u127 127),Z3737⟩,⟨⟨(R u12 Z503 12),(R Z7143 u52 52),(R u12 Z503 12),(R u12 Z503 12)⟩,(R (R Z1602 u96 96) u127 127),Z2646,(R (R Z4508 u36 36) u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z7486 u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1960,(R u121 Z2963 121),(R (R Z5251 u36 36) u100 100)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7752 u28 28) u52 52),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2200,Z3376,(R (R (R Z5592 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨Z293,Z6893,Z293,Z293⟩,(R Z1366 u28 28),Z2493,Z3828⟩,⟨⟨Z620,(R Z7217 u28 28),Z620,Z620⟩,(R u65 Z1695 65),(R u117 Z2751 117),(R Z4980 u96 96)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z7564 u52 52),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,(R u7 Z1996 7),(R u121 Z3046 121),Z5424⟩,⟨Z1118,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3501,(R (R Z5656 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z6961 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1392,(R u121 (R u117 Z2538 117) 121),Z3873⟩,⟨⟨Z654,Z7267,Z654,Z654⟩,Z1757,(R u62 Z2792 62),Z5005⟩,⟨⟨Z864,(R Z7603 u52 52),Z864,Z864⟩,Z2071,Z3117,Z5465⟩,⟨(R u7 Z1149 7),(R Z2345 u125 125),Z3591,(R (R Z5681 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5763,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1231 u84 84) u120 120),(R u126 Z2391 126),Z3689⟩,⟨⟨(R u65 Z431 65),(R Z7080 u52 52),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1553,(R Z2610 u122 122),(R (R Z4376 u36 36) u100 100)⟩,⟨⟨(R u7 Z713 7),Z7440,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u117 Z1905 117),(R u57 Z2936 57),Z5228⟩,⟨⟨(R u20 Z971 20),Z7719,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2169,(R u126 Z3302 126),Z5535⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6193 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u90 Z1328 90),(R (R Z2453 u107 107) u127 127),Z3760⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z7167,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,Z1614,Z2655,Z4929⟩,⟨⟨(R u71 Z749 71),(R Z7502 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1971,(R u62 (R u57 Z2971 57) 62),Z5258⟩,⟨⟨Z1077,(R (R Z7768 u28 28) u52 52),Z1077,Z1077⟩,Z2242,Z3385,(R Z5600 u96 96)⟩⟩,⟨⟨⟨Z298,Z6905,Z298,Z298⟩,Z1373,Z2499,Z3832⟩,⟨⟨Z631,Z7239,Z631,Z631⟩,(R u65 Z1703 65),(R u117 Z2764 117),(R Z4985 u96 96)⟩,⟨⟨(R u1 Z817 1),Z7584,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2012 71),(R (R Z3092 u52 52) u64 64),(R Z5436 u96 96)⟩,⟨(R Z1126 u94 94),(R (R Z2294 u76 76) u100 100),Z3519,(R (R (R Z5663 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 Z333 71),(R Z6990 u52 52),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1447,(R u121 Z2547 121),Z3877⟩,⟨⟨Z670,Z7298,Z670,Z670⟩,(R Z1761 u100 100),(R u126 Z2815 126),Z5014⟩,⟨⟨(R u90 Z899 90),(R Z7632 u52 52),(R u90 Z899 90),(R u90 Z899 90)⟩,(R (R Z2081 u100 100) u120 120),(R Z3121 u122 122),Z5481⟩,⟨(R u71 Z1165 71),(R u62 Z2354 62),Z3614,(R (R Z5688 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5709,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1174 71),(R u62 Z2364 62),Z3620⟩,⟨⟨(R u71 Z369 71),Z7038,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1487,Z2579,Z3882⟩,⟨⟨Z683,(R Z7358 u28 28),Z683,Z683⟩,(R (R Z1790 u3 3) u36 36),(R u63 (R u56 Z2833 56) 63),Z5036⟩,⟨⟨(R Z913 u84 84),(R Z7688 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u121 Z2115 121),(R u62 Z3192 62),(R Z5514 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5794 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 (R u90 Z1268 90) 121),(R u63 Z2404 63),Z3710⟩,⟨⟨Z473,Z7124,Z473,Z473⟩,(R u63 Z1562 63),(R Z2635 u52 52),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨(R u7 Z722 7),(R (R Z7451 u28 28) u52 52),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1928,(R u57 Z2947 57),(R Z5240 u96 96)⟩,⟨⟨Z1023,(R Z7733 u28 28),Z1023,Z1023⟩,(R Z2183 u122 122),Z3335,Z5559⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),Z6505,(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),Z2463,Z3778⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z7198,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,Z1659,Z2664,(R (R Z4967 u36 36) u100 100)⟩,⟨⟨Z774,(R Z7520 u52 52),Z774,Z774⟩,Z1976,(R u57 Z3022 57),Z5270⟩,⟨⟨Z1102,(R Z7792 u52 52),Z1102,Z1102⟩,(R u12 Z2249 12),Z3437,(R Z5610 u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6912,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1384,Z2504,Z3860⟩,⟨⟨Z646,(R Z7251 u28 28),Z646,Z646⟩,(R (R Z1734 u2 2) u36 36),(R (R u117 Z2771 117) u125 125),(R (R Z4994 u36 36) u100 100)⟩,⟨⟨(R u65 Z847 65),(R Z7591 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2021 71),Z3104,(R (R Z5447 u36 36) u100 100)⟩,⟨(R u7 Z1137 7),Z2325,Z3528,(R (R Z5670 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5717 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 (R u20 Z1189 20) 56),(R u126 Z2377 126),Z3644⟩,⟨⟨(R u65 Z415 65),Z7044,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1498 u94 94) u125 125),Z2589,Z3886⟩,⟨⟨Z693,Z7407,Z693,Z693⟩,(R Z1817 u107 107),(R (R Z2876 u120 120) u127 127),(R (R Z5210 u36 36) u100 100)⟩,⟨⟨Z954,(R (R Z7695 u28 28) u52 52),Z954,Z954⟩,(R u121 Z2128 121),(R u126 Z3202 126),(R (R Z5524 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1276 121),(R u63 Z2411 63),Z3722⟩,⟨⟨(R u90 Z485 90),Z7137,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1591,Z2643,(R (R Z4492 u36 36) u100 100)⟩,⟨⟨(R u71 Z736 71),Z7458,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1939,(R u121 Z2957 121),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z1054,(R Z7744 u28 28),Z1054,Z1054⟩,(R Z2188 u122 122),Z3372,(R (R (R (R Z5589 u36 36) u96 96) u100 100) u107 107)⟩⟩,⟨⟨⟨Z290,Z6529,Z290,Z290⟩,(R Z1363 u28 28),(R Z2478 u64 64),Z3823⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z7211,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R u65 Z1689 65),(R (R (R Z2717 u84 84) u100 100) u120 120),Z4972⟩,⟨⟨Z799,(R Z7559 u52 52),Z799,Z799⟩,(R u7 Z1987 7),(R u57 Z3032 57),Z5296⟩,⟨⟨Z1109,(R Z7849 u52 52),Z1109,Z1109⟩,(R u12 Z2258 12),Z3456,(R (R Z5653 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z6937,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1389,(R u57 Z2509 57),Z3864⟩,⟨⟨Z651,Z7261,Z651,Z651⟩,Z1746,(R u62 (R u56 Z2787 56) 62),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨(R u65 Z854 65),(R (R Z7595 u28 28) u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u56 Z2044 56),Z3114,Z5454⟩,⟨(R u7 Z1145 7),Z2339,Z3575,(R (R (R Z5675 u36 36) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5756 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u56 (R u20 Z1200 20) 56),(R u126 Z2386 126),Z3661⟩,⟨⟨(R u65 Z424 65),(R Z7072 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u62 Z1515 62),Z2602,(R (R Z4322 u36 36) u100 100)⟩,⟨⟨(R Z703 u94 94),Z7419,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u117 Z1900 117),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z5223 u36 36) u100 100)⟩,⟨⟨(R Z966 u84 84),(R Z7703 u52 52),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2159,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5530 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6057,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u90 Z1316 90),(R (R Z2450 u107 107) u127 127),Z3756⟩,⟨⟨(R Z519 u3 3),Z7146,(R Z519 u3 3),(R Z519 u3 3)⟩,(R (R Z1603 u96 96) u127 127),Z2647,(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z7491 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1962,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5252 u36 36) u100 100)⟩,⟨⟨(R u117 Z1067 117),(R Z7755 u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2206,Z3380,(R (R (R Z5593 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨Z294,Z6895,Z294,Z294⟩,Z1368,Z2495,Z3829⟩,⟨⟨Z621,Z7223,Z621,Z621⟩,(R u65 Z1698 65),(R u117 Z2752 117),(R Z4981 u96 96)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z7566 u52 52),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R u7 Z1997 7),(R u121 Z3048 121),Z5425⟩,⟨Z1121,(R (R Z2291 u76 76) u107 107),Z3505,(R (R Z5657 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6972 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1393,(R u121 Z2541 121),Z3874⟩,⟨⟨Z657,Z7278,Z657,Z657⟩,Z1758,(R u126 (R u117 Z2803 117) 126),Z5006⟩,⟨⟨(R u20 Z877 20),(R Z7625 u52 52),(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z2077 u100 100) u120 120),(R Z3118 u122 122),Z5466⟩,⟨(R u71 Z1158 71),(R Z2346 u125 125),Z3596,(R (R Z5682 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5768,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),(R u126 Z2393 126),Z3690⟩,⟨⟨Z436,(R Z7097 u28 28),Z436,Z436⟩,Z1554,(R Z2611 u122 122),Z4380⟩,⟨⟨(R u7 Z714 7),(R Z7442 u52 52),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u117 Z1914 117),(R u57 Z2937 57),(R (R (R Z5235 u36 36) u96 96) u100 100)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),Z7723,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,Z2171,(R (R (R Z3315 u96 96) u120 120) u127 127),Z5536⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6229,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2454,Z3762⟩,⟨⟨(R Z545 u107 107),(R Z7168 u52 52),(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R Z1628 u28 28) u64 64),Z2660,Z4931⟩,⟨⟨(R u71 Z751 71),(R Z7510 u52 52),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1972,Z3018,Z5260⟩,⟨⟨Z1079,Z7772,Z1079,Z1079⟩,Z2243,Z3386,(R Z5601 u96 96)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),Z6906,(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,Z1375,Z2500,Z3833⟩,⟨⟨Z632,Z7244,Z632,Z632⟩,(R u65 Z1704 65),(R (R u117 Z2766 117) u125 125),(R Z4986 u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z7586 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2013 71),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5443 u36 36) u100 100)⟩,⟨(R Z1127 u94 94),Z2295,Z3521,(R (R Z5664 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z6992 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1459,(R u121 Z2548 121),Z3878⟩,⟨⟨Z675,(R Z7310 u28 28),Z675,Z675⟩,(R Z1762 u100 100),(R u126 Z2816 126),Z5015⟩,⟨⟨(R u90 Z907 90),(R Z7633 u28 28),(R u90 Z907 90),(R u90 Z907 90)⟩,(R (R Z2082 u100 100) u120 120),(R u62 Z3188 62),Z5488⟩,⟨(R u71 Z1167 71),(R u62 Z2356 62),Z3615,(R (R Z5691 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5710,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1175 71),(R u62 Z2365 62),Z3632⟩,⟨⟨(R u71 Z370 71),Z7040,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1495 u94 94) u125 125),(R Z2581 u52 52),Z3883⟩,⟨⟨Z685,(R (R Z7360 u28 28) u52 52),Z685,Z685⟩,(R (R Z1813 u100 100) u107 107),(R u63 (R u56 Z2834 56) 63),Z5037⟩,⟨⟨Z917,(R Z7689 u28 28),Z917,Z917⟩,(R u121 Z2117 121),(R u62 Z3193 62),(R Z5515 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5800 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 (R u90 Z1270 90) 121),(R u63 Z2407 63),Z3713⟩,⟨⟨(R u90 Z476 90),(R Z7126 u52 52),(R u90 Z476 90),(R u90 Z476 90)⟩,(R u63 Z1566 63),(R Z2638 u52 52),(R (R (R Z4478 u36 36) u100 100) u107 107)⟩,⟨⟨(R u7 Z723 7),Z7453,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1931,(R (R u57 Z2948 57) u61 61),(R Z5241 u96 96)⟩,⟨⟨(R Z1046 u53 53),(R Z7735 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R Z2185 u122 122),Z3337,Z5566⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),Z6517,(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,Z1341,Z2472,Z3783⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z7200 u52 52),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,(R u1 Z1663 1),Z2665,Z4968⟩,⟨⟨(R u12 Z777 12),(R Z7522 u28 28),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u7 Z1981 7),(R u63 (R u57 Z3029 57) 63),Z5271⟩,⟨⟨Z1103,(R Z7794 u52 52),Z1103,Z1103⟩,(R u12 Z2252 12),Z3443,(R (R Z5619 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6913,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1385,Z2505,Z3861⟩,⟨⟨Z647,(R Z7252 u28 28),Z647,Z647⟩,(R (R Z1735 u2 2) u36 36),Z2772,(R (R Z4995 u36 36) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z7592 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2022 71),Z3105,(R (R Z5448 u36 36) u100 100)⟩,⟨(R u7 Z1139 7),Z2332,Z3531,(R (R (R Z5672 u36 36) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5725,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z1193 20),(R u126 Z2380 126),Z3645⟩,⟨⟨(R u65 Z418 65),Z7049,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u62 Z1504 62),Z2590,(R (R Z4074 u36 36) u100 100)⟩,⟨⟨(R Z699 u94 94),(R Z7409 u52 52),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1871,(R u56 Z2881 56),Z5212⟩,⟨⟨Z958,(R Z7696 u28 28),Z958,Z958⟩,(R Z2131 u107 107),(R u126 Z3207 126),(R (R Z5525 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5821,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1277 121),(R u63 Z2413 63),Z3733⟩,⟨⟨(R u90 Z486 90),Z7141,(R u90 Z486 90),(R u90 Z486 90)⟩,(R Z1600 u96 96),Z2644,(R (R Z4494 u36 36) u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z7459 u52 52),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1957,(R u121 Z2961 121),(R (R (R Z5249 u36 36) u100 100) u107 107)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7746 u28 28) u52 52),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2194,Z3373,(R (R (R Z5590 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨Z291,Z6677,Z291,Z291⟩,(R Z1364 u28 28),Z2487,Z3826⟩,⟨⟨Z599,(R Z7213 u52 52),Z599,Z599⟩,(R u65 Z1692 65),(R (R (R Z2718 u84 84) u100 100) u120 120),Z4973⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z7561,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R u7 Z1990 7),(R u57 Z3033 57),(R (R Z5419 u36 36) u100 100)⟩,⟨⟨Z1114,(R Z7851 u52 52),Z1114,Z1114⟩,(R u12 Z2261 12),Z3469,(R (R (R Z5654 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z6942,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1390,(R u57 Z2516 57),Z3866⟩,⟨⟨Z652,(R Z7263 u52 52),Z652,Z652⟩,Z1755,(R u62 Z2789 62),Z5002⟩,⟨⟨(R u65 Z856 65),(R Z7596 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2052 u8 8) u36 36),Z3115,Z5457⟩,⟨(R u7 Z1146 7),(R Z2342 u125 125),Z3579,(R (R (R Z5678 u36 36) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5761,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1229 u84 84) u96 96),(R u126 Z2388 126),Z3663⟩,⟨⟨(R u65 Z427 65),Z7073,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u62 Z1516 62),(R Z2607 u122 122),(R (R Z4324 u36 36) u100 100)⟩,⟨⟨(R Z704 u94 94),(R Z7421 u52 52),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1902,(R (R u56 Z2902 56) u64 64),Z5224⟩,⟨⟨(R Z967 u84 84),Z7708,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2164,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5532⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6181,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u90 Z1317 90),(R Z2451 u127 127),Z3758⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z7147,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R (R Z1604 u96 96) u127 127),Z2649,Z4926⟩,⟨⟨(R u71 Z746 71),Z7497,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1968,(R u62 (R u57 Z2966 57) 62),(R (R Z5253 u36 36) u100 100)⟩,⟨⟨Z1070,(R (R Z7761 u28 28) u52 52),Z1070,Z1070⟩,Z2207,Z3382,(R (R (R Z5596 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨Z295,Z6896,Z295,Z295⟩,Z1369,Z2497,Z3830⟩,⟨⟨Z626,Z7227,Z626,Z626⟩,(R u65 Z1700 65),(R u117 Z2755 117),(R Z4983 u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z7568 u28 28),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R u71 Z2007 71),(R u121 Z3059 121),(R (R (R Z5431 u36 36) u96 96) u100 100)⟩,⟨(R Z1123 u94 94),(R (R (R Z2292 u76 76) u100 100) u107 107),Z3510,(R (R Z5658 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6980 u52 52),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u90 Z1424 90),(R u121 Z2542 121),Z3875⟩,⟨⟨Z661,Z7287,Z661,Z661⟩,(R Z1759 u100 100),(R u126 (R u117 Z2806 117) 126),(R Z5012 u107 107)⟩,⟨⟨(R u90 Z895 90),(R Z7628 u52 52),(R u90 Z895 90),(R u90 Z895 90)⟩,(R (R Z2079 u100 100) u120 120),(R Z3119 u122 122),Z5467⟩,⟨(R u71 Z1161 71),Z2348,Z3611,(R (R Z5685 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5769,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),(R u126 Z2394 126),Z3696⟩,⟨⟨Z440,Z7103,Z440,Z440⟩,(R u63 Z1557 63),(R Z2612 u122 122),(R (R (R Z4422 u36 36) u96 96) u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z7444 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1919,(R u57 Z2939 57),(R Z5236 u96 96)⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z7727,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,Z2173,Z3326,Z5543⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6273,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2458,Z3763⟩,⟨⟨(R u12 Z547 12),Z7191,(R u12 Z547 12),(R u12 Z547 12)⟩,(R (R Z1629 u28 28) u64 64),Z2661,Z4932⟩,⟨⟨Z758,(R Z7512 u28 28),Z758,Z758⟩,Z1973,(R u63 (R u57 Z3019 57) 63),Z5261⟩,⟨⟨Z1082,Z7787,Z1082,Z1082⟩,Z2245,Z3388,(R Z5602 u96 96)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z6907 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1376,Z2501,Z3854⟩,⟨⟨Z635,(R Z7246 u52 52),Z635,Z635⟩,Z1706,(R (R u117 Z2767 117) u125 125),(R (R Z4991 u36 36) u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z7588 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2016 71),(R (R Z3094 u28 28) u64 64),(R (R Z5444 u36 36) u100 100)⟩,⟨(R Z1128 u94 94),Z2310,Z3522,(R (R Z5665 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z6997 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1461,(R u121 (R u117 Z2550 117) 121),Z3879⟩,⟨⟨Z678,(R Z7322 u28 28),Z678,Z678⟩,(R Z1764 u100 100),(R u126 Z2818 126),(R Z5021 u107 107)⟩,⟨⟨(R u90 Z908 90),(R Z7641 u52 52),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u57 Z2086 57),(R u62 Z3189 62),Z5489⟩,⟨(R u71 Z1169 71),(R u62 Z2358 62),Z3616,(R (R Z5693 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18946 ok18946)
