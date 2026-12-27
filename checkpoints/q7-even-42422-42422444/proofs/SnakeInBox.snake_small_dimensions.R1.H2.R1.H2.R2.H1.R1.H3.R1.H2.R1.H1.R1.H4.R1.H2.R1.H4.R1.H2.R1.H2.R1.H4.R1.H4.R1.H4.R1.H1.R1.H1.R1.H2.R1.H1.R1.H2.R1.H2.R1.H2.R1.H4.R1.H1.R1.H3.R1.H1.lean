import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s37361 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 127556101013566) (lf 90117)) (node (lf 8338730055520019054755) (lf 918836583665713176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906183) (lf 8412697194487219961932) (lf 128107668906183) (lf 128107668906183)) (node (lf 107598678076771388835266596) (lf 7305676339897124077576) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 352267) (lf 102263909990407) (lf 352267) (lf 352267)) (node (lf 130304007577771) (lf 7527109337371195686940) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 1130512367248523272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892973) (lf 891813890684928012) (lf 892973) (lf 892973))) (node (node (lf 1812127763) (lf 100064886947894) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 9150485875051465343020) (lf 105015642841255) (lf 105015642841255)) (node (lf 1540279456575832086) (lf 1130514568150859812) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 2105581) (lf 1044957169407737878) (lf 2105581) (lf 2105581))) (node (node (lf 51129237069837) (lf 9329000532) (lf 51129237069837) (lf 51129237069837)) (node (lf 13624713411) (lf 9150611981338590085174) (lf 13624713411) (lf 13624713411)) (node (lf 6510338139) (lf 138004682850378) (lf 6510338139) (lf 6510338139)) (node (lf 3424553) (lf 8191246171619522560036) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204363) (lf 3408231) (lf 127556906319946) (lf 1204363)) (node (lf 6912598055) (lf 112155823800344) (lf 6912598055) (lf 6912598055)) (node (lf 8560262142083443769480) (lf 1035947767908483156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 196819494387782) (lf 127555697967112) (lf 196819494387782) (lf 196819494387782))) (node (node (lf 112710479093893) (lf 5637341195) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 8043699236229295472668) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1130512367516958732) (lf 14966972615) (lf 14966972615)) (node (lf 24696946736) (lf 7305631311597431685142) (lf 24696946736) (lf 24696946736))) (node (node (lf 1237015) (lf 918836587625283642) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 981879283881033772) (lf 34638710399003) (lf 34638710399003)) (node (lf 48933972287513) (lf 1130500274902138922) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 6125057710773940551712) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 123154631311456) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 918836585679126586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610177917086) (lf 6272523563778688778248) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440955) (lf 891813892429758502) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3506545) (lf 7969885260326791331908) (lf 11074084997)) (node (lf 162730942431240) (lf 1117012562409111576) (lf 162730942431240) (lf 162730942431240)) (node (lf 927853687049044106) (lf 9150593986731289870426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407143297191) (lf 7969903241739952013320) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 819740903416971292) (lf 1433739) (lf 1433739)) (node (lf 3288702993) (lf 9150566931048665137180) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573325) (lf 1130517865746268182) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 1071947980845924374) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233353) (lf 1116994971498381370) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576148527) (lf 8412553067204515938358) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287955625001034) (lf 1130517867491098672) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260685) (lf 1044939577892519968) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 774704900767711256) (lf 12819095703) (lf 12819095703)) (node (lf 5302198343) (lf 9150593969139103825978) (lf 5302198343) (lf 5302198343)) (node (lf 123710025179297) (lf 1044917586049024008) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162439) (lf 8191291208715307974694) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3375485) (lf 1071971073811677254) (lf 1630343)) (node (lf 837765199679471754) (lf 8043555121041219354652) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082885) (lf 1117019159479009382) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355080077512) (lf 7231799293808627335180) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5435957257) (lf 981879282806915079) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 8486322023603420708908) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 1130493677161185312) (lf 5704933395) (lf 5704933395)) (node (lf 136904835801273) (lf 8191210135125922136086) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407194837147) (lf 1035940071326973963) (lf 120407194837147) (lf 120407194837147)) (node (lf 17248542897) (lf 981884780365381686) (lf 17248542897) (lf 17248542897)) (node (lf 6241869901) (lf 1130514569895690302) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 1071950180808736804) (lf 3195163) (lf 3195163))) (node (node (lf 15100813469) (lf 94563637493784) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852103) (lf 8265123239698251857992) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746396616225063072) (lf 7231862342004387381256) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244369) (lf 972878686393663536) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 936856486981271620) (lf 548883)) (node (lf 6778298373) (lf 1026922976333217816) (lf 6778298373) (lf 6778298373)) (node (lf 128107132035269) (lf 8412724216084984234060) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474425509) (lf 7231916385199915925512) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1400971) (lf 94567060045848) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 8412553052910864777244) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1130525561388253192) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 127555697999884) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237139) (lf 1008906378532012043) (lf 1237139) (lf 1237139)) (node (lf 7010591510958326464662) (lf 8412634126500250615852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 1130496976098770982) (lf 8120901717) (lf 8120901717)) (node (lf 3129438) (lf 6493992588950267789338) (lf 3129438) (lf 3129438))) (node (node (lf 10478164998020239958042) (lf 1008926172627337306) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14161600707) (lf 7527172404258653405242) (lf 14161600707) (lf 14161600707)) (node (lf 778331) (lf 1130525566756962392) (lf 778331) (lf 778331)) (node (lf 3244331) (lf 8191327236412815376420) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3359083) (lf 127557308973136) (lf 1597587)) (node (lf 127005875364007) (lf 112157300195352) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 1035951066443415636) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608643239) (lf 7305793433487435923464) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7526974222789667537028) (lf 123154362794008) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 918820093004709916) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 138004682342412) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 828752501456273430) (lf 811091) (lf 811091))) (node (node (lf 2080579607) (lf 981886982408585274) (lf 2080579607) (lf 2080579607)) (node (lf 11584834534455804051482) (lf 1008900881645305900) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769369) (lf 1130512369530224682) (lf 66526963769369) (lf 66526963769369)) (node (lf 3482023) (lf 1044925284241145888) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 1035953267681312868) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1026922976333430842) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 7969624018563054534664) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244349) (lf 999900283486847014) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 7969930296323065118788) (lf 13221601413)) (node (lf 32438747488291) (lf 1117015860944044056) (lf 32438747488291) (lf 32438747488291)) (node (lf 1679437) (lf 1035947768177016922) (lf 1679437) (lf 1679437)) (node (lf 9076843046387410583718) (lf 1044949471886704648) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695879) (lf 1035913685262712860) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 9150593952646429409308) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 1130493676758532122) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 828759098526138390) (lf 958549) (lf 958549))) (node (node (lf 1261056276323049480) (lf 1008916276754251848) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 4228309023) (lf 900819986669961270) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 138001461477438) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7969885240535582031904) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 918820090991050776) (lf 1318945) (lf 1318945)) (node (lf 113812943986883) (lf 1035930175990972474) (lf 113812943986883) (lf 113812943986883)) (node (lf 123709890961617) (lf 6493974564656153624584) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342663) (lf 130857454321702) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899151881) (lf 3473789) (lf 130857454583878) (lf 4899151881)) (node (lf 26941055131661) (lf 774704904928591900) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 16846274677) (lf 112713566560397) (lf 112713566560397)) (node (lf 58830516477995) (lf 6272586616372495335436) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9731940489) (lf 94565113888779) (lf 9731940489) (lf 9731940489)) (node (lf 1466533) (lf 7527109346167288709164) (lf 1466533) (lf 1466533)) (node (lf 119860928987282) (lf 1130507970812559392) (lf 119860928987282) (lf 119860928987282)) (node (lf 1121531562716496056) (lf 7969876227838769135638) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 102815008776339) (lf 1117004865827602443) (lf 102815008776339) (lf 102815008776339)) (node (lf 17248493729) (lf 100062672355382) (lf 17248493729) (lf 17248493729)) (node (lf 6510321693) (lf 138004280098878) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 7969786163542802956324) (lf 3391773) (lf 3391773))) (node (node (lf 2885984291) (lf 94565113888792) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 1008916274808094792) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181492323) (lf 1044925282630533128) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 7969876242132420296752) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 130855038550084) (lf 1138821)) (node (lf 11611185285) (lf 918844280247222296) (lf 11611185285) (lf 11611185285)) (node (lf 128106595131529) (lf 8486529206778466173004) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497435301) (lf 8191147077034557440008) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 80999653353768227677749252) (lf 100064886702104) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 7527172387765978988572) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 1130488178260787212) (lf 6375989319) (lf 6375989319)) (node (lf 16040902862) (lf 1044943974596919308) (lf 16040902862) (lf 16040902862))) (node (node (lf 10403111059) (lf 1035927978913873974) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 981879282807242796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 1130507971215212582) (lf 6510288921) (lf 6510288921)) (node (lf 17249018081) (lf 909828290133966874) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223397517) (lf 1117012562409111563) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 8412616119798322495546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 778271) (lf 127558247948382) (lf 778271) (lf 778271)) (node (lf 3391789) (lf 828755801064947750) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3506539) (lf 130856380727384) (lf 872488965)) (node (lf 1035927981531652230) (lf 125351037141016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979607107) (lf 125351439925332) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805324288199) (lf 8191237149027105013768) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647215) (lf 126452897726488) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 1026906483659014172) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 1130494776001740822) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 1044925283570057238) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 1026922978682372154) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126004372998078618) (lf 1035922479409578028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15034163400) (lf 138004279935018) (lf 15034163400) (lf 15034163400)) (node (lf 3178761) (lf 1071947981517013024) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 1117018059967332363) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 8265123232001670463546) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517664) (lf 6124994647185017716744) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244351) (lf 7674728331454972461094) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1044957172494745668) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 126450951569432) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928551710789) (lf 1026943867457142880) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108608659657) (lf 1044957168468213768) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7600842271574581133446) (lf 1116978478823964700) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405347) (lf 9150620974244193681436) (lf 3691405347) (lf 3691405347)) (node (lf 941365585509941392) (lf 138001058578458) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136356019617974) (lf 855785094336987158) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 50031738724379) (lf 1117002667811340360) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 900819988146356278) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 118759604789336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 130857454272544) (lf 3326223) (lf 3326223))) (node (node (lf 87046200935750735069642768) (lf 1026906483658555416) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486430125394151096454) (lf 8265060189303468556360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709622460577) (lf 7674566185375712411656) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244363) (lf 909828291207708714) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 1044953874765119568) (lf 900799099506311300)) (node (lf 26941055082509) (lf 7527091322972686172188) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1130491476527284232) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355929156955920744490) (lf 828753600296828940) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10805715081) (lf 837769590141796363) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 8412553061706957799468) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486623812) (lf 1130525562998865952) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958557) (lf 8191246163922941165590) (lf 958557) (lf 958557))) (node (node (lf 8043492070650799079562) (lf 123154362794068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140750240546976) (lf 8486484158687564480566) (lf 140750240546976) (lf 140750240546976)) (node (lf 15101305051) (lf 138004682801220) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 936849888569327652) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 918834384642424856) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039078920) (lf 1117002666804592712) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15369789603) (lf 7305658325498614562824) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 7969930285327948841008) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 999907981276201030) (lf 1138823)) (node (lf 1026915284114751620) (lf 1026930672914726936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 9150621000632472748108) (lf 128107668906121) (lf 128107668906121)) (node (lf 1062975421309026468) (lf 909828288926007304) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 95118293082253) (lf 109960223064088) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 8412616103305648078876) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 1130496974353940492) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 7010456384819777716246) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 94565114216492) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332425) (lf 1130517866820010022) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 127555698114586) (lf 3187075) (lf 3187075))) (node (node (lf 14832378013) (lf 1026943869671735392) (lf 14832378013) (lf 14832378013)) (node (lf 55530505183301) (lf 8043699252721969889338) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708908190) (lf 16846274792) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 7969786164642314584102) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 7969885257028256448574) (lf 4630618117)) (node (lf 3288653833) (lf 1008926169741606936) (lf 3288653833) (lf 3288653833)) (node (lf 120410416455883) (lf 136347495776340) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526567) (lf 7674737322161552801800) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 136347495104523) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 1130507970141470742) (lf 6510223433) (lf 6510223433)) (node (lf 2056403) (lf 7305658333195195957270) (lf 2056403) (lf 2056403))) (node (node (lf 819742003734659206) (lf 102263641948218) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094124061) (lf 7527109351664846848054) (lf 4094124061) (lf 4094124061)) (node (lf 136354476007624) (lf 1130507971886301232) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326217) (lf 972878685319921696) (lf 3326217) (lf 3326217))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 1026930679425286276) (lf 9150566947541339553850) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025212113) (lf 7305586267904576503816) (lf 123710025212113) (lf 123710025212113)) (node (lf 3547567) (lf 8191246172719034187814) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3506553) (lf 1071967775276744774) (lf 581639)) (node (lf 6862972516324592599178) (lf 6862963500321660567580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 1117015860944126048) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355080093924) (lf 6124994649384040972300) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 837764098019508268) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 7527091331768779194412) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 1130517866014703642) (lf 1728595) (lf 1728595)) (node (lf 206716307144792) (lf 972878684648833046) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 85232590831888008332066826) (lf 1008918476045942860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819308721) (lf 8412634131997808754742) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956382669815962) (lf 15973417077) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424537) (lf 7969741127546529169444) (lf 3424537) (lf 3424537))) (node (node (lf 123705863954589) (lf 819749693805658136) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 1008916274136907848) (lf 1646665) (lf 1646665)) (node (lf 8302034753247350751392) (lf 6272631650169745866760) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457357) (lf 7969876238833885413418) (lf 3457357) (lf 3457357)))) (node (node (node (lf 109960827576452) (lf 3506559) (lf 130857454731352) (lf 109960827576452)) (node (lf 90673421238057828838834188) (lf 8412535038512355262492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 1130500272620437512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 828759097855049740) (lf 7315742797) (lf 7315742797))) (node (node (lf 14027071633) (lf 900819985864507403) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 900814489111822380) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376071191) (lf 1130496975964553252) (lf 6376071191) (lf 6376071191)) (node (lf 1711431637323710524) (lf 8191291199919214952470) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1286173) (lf 125353386082388) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 8486511180285328752694) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 138004280164422) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 7305793448880598712356) (lf 3326241) (lf 3326241))) (node (node (lf 12013854883) (lf 1026920777309929496) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 1035940071327039564) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 1044926382142177288) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 130857454403632) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 130854635896894) (lf 155653)) (node (lf 1351717) (lf 102260219002904) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 8486484170782192386124) (lf 119310502125705) (lf 119310502125705)) (node (lf 13134604257418382180388) (lf 8191120055436793167880) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 614411) (lf 85770966892568) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 837755298235498524) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1130514566271811592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 909828289194442764) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570224147) (lf 981884780365135883) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 918828887621337132) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 1130517866685792292) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 130857454190614) (lf 2105565) (lf 2105565))) (node (node (lf 33537319477261) (lf 136348502523988) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161584323) (lf 1035927976967716918) (lf 14161584323) (lf 14161584323)) (node (lf 6510338139) (lf 1130525566220091472) (lf 6510338139) (lf 6510338139)) (node (lf 3457321) (lf 1044943976207532068) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3424615) (lf 130855441203274) (lf 1335435)) (node (lf 6912663591) (lf 981896874993221656) (lf 6912663591) (lf 6912663591)) (node (lf 8560262142083443753096) (lf 119853881704532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 196819494387750) (lf 130854232850440) (lf 196819494387750) (lf 196819494387750))) (node (node (lf 112711552835717) (lf 9328820248) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 8265060165114212745244) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1130514566540247052) (lf 16040714439) (lf 16040714439)) (node (lf 202317387923504) (lf 1044923084546768918) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 30238247673875) (lf 918836587893719098) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576115755) (lf 9150566939844758159404) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426865689) (lf 101166479220778) (lf 66526426865689) (lf 66526426865689)) (node (lf 3285391) (lf 6493992592248802672672) (lf 3285391) (lf 3285391))) (node (node (lf 4228128799) (lf 1117015861950873696) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 9150503897146556252218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 6493884492663606050824) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 909828290939273254) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 8191246189211708604484) (lf 13221568645)) (node (lf 1400875) (lf 1026943867054456856) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 8486529214475047567450) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9076870068535266394310) (lf 8191264170624869285896) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695883) (lf 837755301926486044) (lf 1695883) (lf 1695883)) (node (lf 401453) (lf 8412724189696705167388) (lf 401453) (lf 401453)) (node (lf 123709085573321) (lf 1130525562327777302) (lf 123709085573321) (lf 123709085573321)) (node (lf 1126035161941164210) (lf 6494019608349008805910) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1261056276323049494) (lf 918844280247222279) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 4228341815) (lf 837769593363054646) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287955625000986) (lf 1130525564072607792) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293453) (lf 7969876233336327274528) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 819740897712504856) (lf 14966579351) (lf 14966579351)) (node (lf 6912811079) (lf 8486529196882861523002) (lf 6912811079) (lf 6912811079)) (node (lf 141302345490641) (lf 828747002958528520) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211591) (lf 8191327237512327004198) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3391869) (lf 8191327255104513048646) (lf 1122313)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 137997837049864) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930565173323) (lf 7674521151578461880332) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 3288604689) (lf 981879286095626284) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 819749697295401004) (lf 12550824083) (lf 12550824083)) (node (lf 745555) (lf 1130496975696117792) (lf 745555) (lf 745555)) (node (lf 1153058410315186392) (lf 1044939577221431318) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 102814874558611) (lf 112159515033676) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248542881) (lf 1008906378532257846) (lf 17248542881) (lf 17248542881)) (node (lf 6241869853) (lf 1130517868430622782) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 828759099465662500) (lf 3244315) (lf 3244315))) (node (node (lf 15100813457) (lf 1008900880973791256) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453641) (lf 8412697192288196706376) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859683) (lf 7305649318299359805448) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 127555698294832) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3440993) (lf 972885284000301124) (lf 548899)) (node (lf 11611185315) (lf 1035930175722176536) (lf 11611185315) (lf 11611185315)) (node (lf 114912455598217) (lf 8486511192379956658252) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307766132933) (lf 7305703361494888349704) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1663115) (lf 94567328481304) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 8486340029205837201436) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 138004279656456) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 130854232883212) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269907) (lf 1008906381418037302) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925158) (lf 8486421102795223040044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 1130500274633703462) (lf 5973385241) (lf 5973385241)) (node (lf 3129406) (lf 828753601236353050) (lf 3129406) (lf 3129406))) (node (node (lf 85837127663781805736280076) (lf 1026940568519524359) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235342531) (lf 900822185693216826) (lf 15235342531) (lf 15235342531)) (node (lf 6376087631) (lf 138004280311896) (lf 6376087631) (lf 6376087631)) (node (lf 3260715) (lf 1044953871812329508) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3391851) (lf 130855843856464) (lf 1597603)) (node (lf 819750800901554310) (lf 1117004865827602456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829040083011) (lf 123152416637012) (lf 58829040083011) (lf 58829040083011)) (node (lf 135805726957799) (lf 7453367386077380771848) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7527046280383705464964) (lf 123151744958475) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 9150503880653881835548) (lf 11879702695) (lf 11879702695)) (node (lf 44535523156041) (lf 1130488178931875862) (lf 44535523156041) (lf 44535523156041)) (node (lf 811059) (lf 7231862349700968775702) (lf 811059) (lf 811059))) (node (node (lf 3691192343) (lf 981886982677020730) (lf 3691192343) (lf 3691192343)) (node (lf 11584825526706189451290) (lf 9150593961442522431532) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426767385) (lf 1130514568553513002) (lf 66526426767385) (lf 66526426767385)) (node (lf 3514795) (lf 6494001599448057430048) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 1035953265466703883) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 1035930175722389562) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 8190984947447971807240) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277117) (lf 127555698212902) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1351813) (lf 3506547) (lf 8191291225207982391364) (lf 1351813)) (node (lf 58827831894059) (lf 1035953265466703896) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 9150621008329054142554) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 8191327221019652587528) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433759) (lf 1035913683047514123) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 8486529180390187106332) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085524113) (lf 1130494776270176282) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 7305703369191469744150) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1026930675263766600) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 8043681236124437119030) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066907) (lf 138001998348358) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 8191246169420499304480) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777241) (lf 85767544340504) (lf 53328528777241) (lf 53328528777241)) (node (lf 127007083520195) (lf 9150620990736868098106) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709890961569) (lf 828750301493461000) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408201) (lf 828759099868315690) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 8191291228506517274698) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 9150359765465805717532) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1130480481410842632) (lf 130305886871693) (lf 130305886871693)) (node (lf 1630362445917470794) (lf 7969714092754625363980) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 10805715085) (lf 94567328989228) (lf 10805715085) (lf 10805715085)) (node (lf 1515685) (lf 837764094328520748) (lf 1515685) (lf 1515685)) (node (lf 51132995625029) (lf 1130512368859136032) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058409375531192) (lf 1044942875756363798) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120409073901723) (lf 1117004867103031372) (lf 120409073901723) (lf 120409073901723)) (node (lf 17248428193) (lf 1116992771199762486) (lf 17248428193) (lf 17248428193)) (node (lf 6241820749) (lf 138004682752062) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 1044931881579446308) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 1116987273641295896) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 9150593976835685220424) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181459491) (lf 6272640657369000624136) (lf 7181459491) (lf 7181459491)) (node (lf 3473749) (lf 7674737344151785357360) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 909835988728627270) (lf 1204357)) (node (lf 15369347237) (lf 109956800512024) (lf 15369347237) (lf 15369347237)) (node (lf 128107668971721) (lf 1026932872340865100) (lf 128107668971721) (lf 128107668971721)) (node (lf 1062977070778040516) (lf 1044931879700398088) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81000833945388945089052676) (lf 102258473893895) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 900805693018800156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 1130491476795719692) (lf 14027448523) (lf 14027448523)) (node (lf 16040902830) (lf 1044953870201716748) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013723795) (lf 1035927979182309430) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1008900880974118956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 1130511269750145062) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 936849887898239002) (lf 2105593) (lf 2105593))) (node (node (lf 10537361549) (lf 1117012563684425818) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 900822187169611834) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 138004280361054) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 1071950180942954534) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3539307) (lf 127558248497246) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 126450682986520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1117018059967332436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805324288167) (lf 1044942874816839688) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81605370723245044590002182) (lf 126450682494987) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1035913683047972892) (lf 12819226795) (lf 12819226795)) (node (lf 5436448841) (lf 1130496975025029142) (lf 5436448841) (lf 5436448841)) (node (lf 2023635) (lf 6494001593950499291158) (lf 2023635) (lf 2023635))) (node (node (lf 86871553228934) (lf 1026922976333217803) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998013082) (lf 9150620983040286703660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16644833497) (lf 130853293170730) (lf 16644833497) (lf 16644833497)) (node (lf 3211529) (lf 7969786161343779700768) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 1117018061242564708) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878649893058) (lf 8412697184591615311930) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 12986944728738332016672) (lf 6493929528659879837704) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277119) (lf 7969876236634862157862) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3424633) (lf 7674755370644922777670) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1117019159478976536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 130857454075912) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187857) (lf 819749699241558060) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 1116978477548781596) (lf 1499315) (lf 1499315)) (node (lf 1008921229322190992) (lf 1130507970409906202) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 882806692101259286) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 112159246417996) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 9150485880549023481910) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 138003206307928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 6272640672762163413028) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884652048) (lf 1035913683047514136) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035937878814244998) (lf 918844282260521032) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345441441) (lf 7969714090555602108424) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260747) (lf 127555698245674) (lf 3260747) (lf 3260747)))) (node (node (node (lf 900799099506311300) (lf 3408255) (lf 1044957173300052048) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 819740899725983772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 1130493675550572552) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 7453232280287582666764) (lf 1941613) (lf 1941613))) (node (node (lf 11879456905) (lf 837769595577647158) (lf 11879456905) (lf 11879456905)) (node (lf 1396149973036711974) (lf 8486340038001930223660) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 12544308438262509879364) (lf 138004279853088) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 893021) (lf 7674755344256643710998) (lf 893021) (lf 893021))) (node (node (lf 8043618172539944263818) (lf 123151745449995) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140750240481440) (lf 981884781439172662) (lf 140750240481440) (lf 140750240481440)) (node (lf 14832853197) (lf 1130514570432561222) (lf 14832853197) (lf 14832853197)) (node (lf 3211553) (lf 999900283352629284) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 100061195714584) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 981896874993287244) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504007363) (lf 7674593206973476683784) (lf 15504007363) (lf 15504007363)) (node (lf 3408215) (lf 8191327243009885143088) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 127556637884486) (lf 1204359)) (node (lf 3691307043) (lf 1035937872303685656) (lf 3691307043) (lf 3691307043)) (node (lf 8560262142083443769540) (lf 1117004865827848268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1062977070777794724) (lf 936849886690279432) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 112710479126669) (lf 112159246352408) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 900805694495195164) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1130500272888872972) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 8191048005539336503318) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1286291) (lf 1116992771199516683) (lf 1286291) (lf 1286291)) (node (lf 2039993) (lf 1116987273641623596) (lf 2039993) (lf 2039993)) (node (lf 66526963769429) (lf 1130525563401519142) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 8191210137324945391642) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084556) (lf 1035951068658057312) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 8265060181606887161914) (lf 55531042054213) (lf 55531042054213)) (node (lf 123160269373598) (lf 5903588682303826657288) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522871) (lf 1044931881713664038) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 7969930293024530235454) (lf 4630814725)) (node (lf 3288637449) (lf 1026940568519524376) (lf 3288637449) (lf 3288637449)) (node (lf 120410282221763) (lf 8412724223781565628506) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 7969885227341442498568) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 136348770959384) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8412697168098940895260) (lf 16040583343) (lf 16040583343)) (node (lf 6510223377) (lf 1130512368188047382) (lf 6510223377) (lf 6510223377)) (node (lf 2056371) (lf 7969741119849947774998) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768329) (lf 102263910383674) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094009373) (lf 837769591886659638) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 1130511270421233712) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 999900283084193824) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 136347495776263) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878448541828) (lf 8412724206189379584058) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025212065) (lf 7674521149379438624776) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195205) (lf 1044943976341749798) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 3539321) (lf 7969930297422576746566) (lf 1122439)) (node (lf 783720904639398026) (lf 7379472334386467536924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114947084) (lf 1035953265735155812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542600) (lf 6272568601973985820684) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957261) (lf 900814492534374444) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 819749695819005996) (lf 12550856883) (lf 12550856883)) (node (lf 696403) (lf 1130525562596212762) (lf 696403) (lf 696403)) (node (lf 136905775456473) (lf 999900282413105174) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85232590957989897477251082) (lf 1026932871938015239) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819308705) (lf 8486421108292781178934) (lf 12819308705) (lf 12819308705)) (node (lf 1810525) (lf 16846274744) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 1044926384021225508) (lf 3490073) (lf 3490073))) (node (node (lf 15100813471) (lf 837764092583575576) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453701) (lf 1026930672914825288) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746397716005191840) (lf 6493992579054663139336) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490125) (lf 7969930282029413957674) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138699) (lf 3539327) (lf 130857454780510) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 819740901202378780) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 138001058430984) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742765) (lf 7969786150348663422988) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027202705) (lf 918834388870463542) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 8043681230626878980140) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973270551) (lf 1130500274499485732) (lf 5973270551) (lf 5973270551)) (node (lf 2105595) (lf 8191327228716233981974) (lf 2105595) (lf 2105595))) (node (node (lf 18143888236557) (lf 125353654517844) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 1008906379203444790) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 138004682817606) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 7674728330355460833316) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 100062672109592) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013063) (lf 112157300260940) (lf 119311039013063) (lf 119311039013063)) (node (lf 55531981545509) (lf 1071947979906400264) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359067) (lf 936853188446388286) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 891820490707484740) (lf 548869)) (node (lf 6778298403) (lf 981886979388424216) (lf 6778298403) (lf 6778298403)) (node (lf 128106595147913) (lf 981896876067078220) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307766132963) (lf 1071950178929688584) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1155211) (lf 85763786211339) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 8043618171436002656284) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 1130517864806744072) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 936849886958714892) (lf 7315693613) (lf 7315693613))) (node (node (lf 3422773267) (lf 981884783653765174) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 8043699245025388494892) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 1130525563267301412) (lf 6510288981) (lf 6510288981)) (node (lf 1941725) (lf 6125039693076896153626) (lf 1941725) (lf 1941725))) (node (node (lf 51129505521677) (lf 136347495596043) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235326147) (lf 9150620988537844842550) (lf 15235326147) (lf 15235326147)) (node (lf 794719) (lf 138004280246352) (lf 794719) (lf 794719)) (node (lf 3522857) (lf 7969930278730879074340) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597579) (lf 3457383) (lf 972891881070067792) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1008918473160097816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1117012562409111636) (lf 1663051) (lf 1663051)) (node (lf 131407277777123) (lf 7969849198544423469064) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552966797) (lf 119855827861528) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 8412634117704157593628) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1130517865075179532) (lf 16040845519) (lf 16040845519)) (node (lf 202317387923504) (lf 6272631657866327261206) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1677910035) (lf 102263641767994) (lf 1677910035) (lf 1677910035)) (node (lf 34638576050203) (lf 8412724198492798189612) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 138001058709546) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 828752502127362080) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 1117015860944044043) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342723) (lf 981886979388637242) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690051153) (lf 7231754255613330292744) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522875) (lf 936849888703545382) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155205) (lf 3391859) (lf 1044943978355015748) (lf 1155205)) (node (lf 58827026571307) (lf 1035951066443415576) (lf 58827026571307) (lf 58827026571307)) (node (lf 981896882577490058) (lf 1026940568922259546) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9076870068535266394278) (lf 7969930263337716285448) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302663) (lf 900805696441352220) (lf 1302663) (lf 1302663)) (node (lf 401425) (lf 8486511165991677591580) (lf 401425) (lf 401425)) (node (lf 123709085556937) (lf 138004682424342) (lf 123709085556937) (lf 123709085556937)) (node (lf 991349) (lf 828755799991205910) (lf 991349) (lf 991349))) (node (node (lf 1261056275853262856) (lf 918844284206678088) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4228341807) (lf 9150422830154240180278) (lf 4228341807) (lf 4228341807)) (node (lf 12765570287955624935450) (lf 138004279984176) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326221) (lf 1044942876427452448) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 837755296490422296) (lf 14966841503) (lf 14966841503)) (node (lf 6912794691) (lf 1026922976736215098) (lf 6912794691) (lf 6912794691)) (node (lf 123710025113761) (lf 6051252706886319079432) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227975) (lf 1044953871946547238) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1677795333) (lf 3416479) (lf 1044953874094030918) (lf 1677795333)) (node (lf 26941055131685) (lf 8412490002516081475612) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 138001997799494) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930565173291) (lf 7969669056758351577100) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 5436088337) (lf 1008900883859898412) (lf 5436088337) (lf 5436088337)) (node (lf 12416606373) (lf 9150404810258172526636) (lf 12416606373) (lf 12416606373)) (node (lf 14698569923) (lf 1130500274231050272) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315186360) (lf 7453367393773962166294) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407060603027) (lf 1117004865827602439) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416589985) (lf 1026920777310175286) (lf 12416589985) (lf 12416589985)) (node (lf 6510321749) (lf 1130522266477199422) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 7010555471708161441828) (lf 3277083) (lf 3277083))) (node (node (lf 1008894837821505680) (lf 1026915279751708696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964745) (lf 981894677043822664) (lf 48933166964745) (lf 48933166964745)) (node (lf 6913040483) (lf 7453223270889304653832) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 130854233178160) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 999906881764573252) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 102261695397912) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906181) (lf 1008918473831350348) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307766132901) (lf 7453277314084833198088) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155085) (lf 100064618266648) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 837755299711893532) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 138004682309640) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 7969876222341210996748) (lf 15906480301) (lf 15906480301))) (node (node (lf 1466515) (lf 1026920779659116598) (lf 1466515) (lf 1466515)) (node (lf 9076653869361651925142) (lf 918828889097732140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 101166210785318) (lf 6510288969) (lf 6510288969)) (node (lf 25636356158) (lf 828755800259641370) (lf 25636356158) (lf 25636356158))) (node (node (lf 10478164998020239958028) (lf 1026940568519524363) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14161633475) (lf 8043681238323460374586) (lf 14161633475) (lf 14161633475)) (node (lf 6376087583) (lf 130856380178520) (lf 6376087583) (lf 6376087583)) (node (lf 3309867) (lf 1071975469576552484) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 999917876880851032) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 119852807913496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 1117015860944044116) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777095) (lf 7674728314962298044424) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046286980976582794) (lf 123154631229464) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 981870486714220572) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412365) (lf 1130491477466808342) (lf 53331750412365) (lf 53331750412365)) (node (lf 1666395640378834994) (lf 7674584207470803320854) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 84022336846697872777953286) (lf 1008908580441292858) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 1026915280154820652) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930377) (lf 1130517867088445482) (lf 136904298930377) (lf 136904298930377)) (node (lf 3547567) (lf 828753601639006240) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 125351439925259) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342661) (lf 102261695610938) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332287299617) (lf 1071933686255026184) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309885) (lf 130854233096230) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1613957) (lf 3252619) (lf 8191327254005001420868) (lf 1613957)) (node (lf 90067113590792198824411146) (lf 125351439925272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140427) (lf 1117012562409242714) (lf 51132727140427) (lf 51132727140427)) (node (lf 9076870067985174806694) (lf 1044953869933281288) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 85771235967004) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 1026906484061798428) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 1130496975293464602) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130743) (lf 7969786155846221561878) (lf 16712130743) (lf 16712130743))) (node (node (lf 50029859676187) (lf 1035937874518523976) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 8265042165009354391606) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 138002266783818) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 8191327234213792120864) (lf 3260687) (lf 3260687))) (node (node (lf 53328528744465) (lf 981870486713761816) (lf 53328528744465) (lf 53328528744465)) (node (lf 127007486189767) (lf 1116994970223198266) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709890896033) (lf 7231844327605877866504) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162443) (lf 7969786166841337839658) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110510650499205) (lf 3539325) (lf 1044953874362466378) (lf 110510650499205)) (node (lf 33538124898317) (lf 6863008536317934354460) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301381) (lf 1130485978969063432) (lf 121510062301381) (lf 121510062301381)) (node (lf 1630362445917470762) (lf 828752500785184780) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 11879456909) (lf 1116987273641295883) (lf 11879456909) (lf 11879456909)) (node (lf 12349489316) (lf 8043618180232095678508) (lf 12349489316) (lf 12349489316)) (node (lf 102762974726248130400632900) (lf 1130514567882424352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056411) (lf 1071964473520586774) (lf 2056411) (lf 2056411))) (node (node (lf 120409073868947) (lf 119856096297044) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954111648) (lf 8265123229802647207990) (lf 104465954111648) (lf 104465954111648)) (node (lf 6241820701) (lf 1130512371275055172) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 891813892295540772) (lf 3490077) (lf 3490077))) (node (node (lf 3422904355) (lf 837769590141796376) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852041) (lf 1026930673317609544) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504023779) (lf 828753600028393480) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 7969885249331675054128) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 936857586492899398) (lf 1335429)) (node (lf 125905692565637) (lf 981894675969933336) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013001) (lf 9150611993433217990732) (lf 119311039013001) (lf 119311039013001)) (node (lf 1062977070778040484) (lf 882806691161735176) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 81000834017446539126980612) (lf 102263641554968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 8043681221830785957916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 1130493675819008012) (lf 14027448519) (lf 14027448519)) (node (lf 131407076245678) (lf 6125012669280108625942) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161207443) (lf 100064618692662) (lf 14161207443) (lf 14161207443)) (node (lf 1515703) (lf 1026915279752036396) (lf 1515703) (lf 1515703)) (node (lf 5973286937) (lf 1130512369261789222) (lf 5973286937) (lf 5973286937)) (node (lf 2105569) (lf 972878684917268506) (lf 2105569) (lf 2105569))) (node (node (lf 14832345243) (lf 1026943867054456839) (lf 14832345243) (lf 14832345243)) (node (lf 55531042021443) (lf 9150485882748046737466) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195679) (lf 130856782831710) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522861) (lf 828759099599880230) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 130856783380574) (lf 4630585349)) (node (lf 3288653861) (lf 7114227736) (lf 3288653861) (lf 3288653861)) (node (lf 99740291179273090748661770) (lf 126450951569492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608413863) (lf 1071964472581062664) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 126453166161944) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 85769021194268) (lf 16040452267) (lf 16040452267)) (node (lf 6510223437) (lf 1130500273559961622) (lf 6510223437) (lf 6510223437)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603))) (node (node (lf 100065692762246) (lf 1026922978950807610) (lf 100065692762246) (lf 100065692762246)) (node (lf 1126002723126591642) (lf 1116987273641803820) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16644776136) (lf 138004682588202) (lf 16644776136) (lf 16644776136)) (node (lf 3227913) (lf 882806692772347936) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 126450951569419) (lf 10805829783) (lf 10805829783)) (node (lf 918844288368394372) (lf 8486484160886587736122) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944727638820388896) (lf 828744803935240200) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309887) (lf 7674737338654227218470) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3449251) (lf 7969903275824812474438) (lf 188423)) (node (lf 102816082665643) (lf 136347495776280) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162629) (lf 1035951066711900256) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 5682272791614206427148) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140957193) (lf 819749699509993516) (lf 1140957193) (lf 1140957193)) (node (lf 1532083) (lf 6863008545114027376684) (lf 1532083) (lf 1532083)) (node (lf 1008921229322158224) (lf 1130512368456482842) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307144792) (lf 891813891356016662) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 50031738707987) (lf 112159514853452) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819292319) (lf 918834385179476022) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 138003608961118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227927) (lf 828753601907441700) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 85769020735512) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1035941177416278150) (lf 9150503904843137646664) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 141302345375905) (lf 8191075019440519381000) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342667) (lf 130854233129002) (lf 3342667) (lf 3342667)))) (node (node (node (lf 109960357789828) (lf 3441023) (lf 1071978771064275024) (lf 109960357789828)) (node (lf 90673421184014633310388236) (lf 8043600157037493141532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121509793800333) (lf 1130494775062216712) (lf 121509793800333) (lf 121509793800333)) (node (lf 893035) (lf 1071947980174835724) (lf 893035) (lf 893035))) (node (node (lf 14026940553) (lf 900819985864507399) (lf 14026940553) (lf 14026940553)) (node (lf 1396149973036711958) (lf 837764095804915756) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 12544308438262711230532) (lf 138004682506272) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 892989) (lf 1071967772055519254) (lf 892989) (lf 892989))) (node (node (lf 8043618171440365453450) (lf 123154631229524) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140749837828256) (lf 9150566945342316298294) (lf 140749837828256) (lf 140749837828256)) (node (lf 14832853149) (lf 1130517868967493702) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 127555698196516) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 981884780365135896) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 1008918473160163404) (lf 119310502125765) (lf 119310502125765)) (node (lf 15504007331) (lf 7969741112153366380552) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 1044953872617635888) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 130855172767814) (lf 1335431)) (node (lf 6912532515) (lf 109958276907032) (lf 6912532515) (lf 6912532515)) (node (lf 7969930299079227113608) (lf 1008926169741606996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 972878683709308936) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 112159514787864) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 9150485866255372320796) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 138001058463756) (lf 14966972619) (lf 14966972619)) (node (lf 7315529777) (lf 6125039690877872898070) (lf 7315529777) (lf 7315529777))) (node (node (lf 1286277) (lf 1116992772475125814) (lf 1286277) (lf 1286277)) (node (lf 1531963) (lf 8265123224305089069100) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 130853024735270) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 1044943975536443418) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 1035951066443415563) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 8412634134196832010298) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926708908190) (lf 6051162634893771505672) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359035) (lf 855785095410728998) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 130857454518334) (lf 9463472261)) (node (lf 162730942447652) (lf 1035947767908483096) (lf 162730942447652) (lf 162730942447652)) (node (lf 120410416439491) (lf 8486511200076538052698) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805726941383) (lf 8191246156226359771144) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 774704907143184412) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8486484144393913319452) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 909809595953266710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 8191102048734865047574) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233367) (lf 1116994970222804999) (lf 48930482233367) (lf 48930482233367)) (node (lf 1423171021246398492) (lf 8043618185729653817398) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 52232909905995) (lf 1130512369932877872) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 127555698163744) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 136347495776267) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878649892996) (lf 8486511182484352008250) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025179345) (lf 7969669054559328321544) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227973) (lf 1071967773129261094) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3187075) (lf 8191291226307494019142) (lf 1237127)) (node (lf 837765199746654346) (lf 7527046286976412385308) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344827939107644646129676) (lf 9150621013826612281444) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117020816129425608) (lf 6493929530858903093260) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731785) (lf 918828891312324652) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 8043600165833586163756) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 138004279803930) (lf 6107603027) (lf 6107603027)) (node (lf 141303956185305) (lf 127555698081814) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85232590957989897410068490) (lf 1026932874287022156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248542905) (lf 918834386655871030) (lf 17248542905) (lf 17248542905)) (node (lf 6510321755) (lf 1130511271360757822) (lf 6510321755) (lf 6510321755)) (node (lf 3522841) (lf 7010528450110397169700) (lf 3522841) (lf 3522841))) (node (node (lf 10805813393) (lf 900814488306286616) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964805) (lf 109958277005384) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005126304) (lf 828752500516749320) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178833) (lf 1071975469979205674) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106507) (lf 94567060045835) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 9150404801462079504412) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1130507969201946632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893029) (lf 1071953477733056524) (lf 893029) (lf 893029))) (node (node (lf 7674638256168252833928) (lf 100064618512438) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091735) (lf 8265042159511796252716) (lf 105015777091735) (lf 105015777091735)) (node (lf 6375923735) (lf 138001058660388) (lf 6375923735) (lf 6375923735)) (node (lf 2056429) (lf 1044953870872805398) (lf 2056429) (lf 2056429))) (node (node (lf 33537319477275) (lf 126452897726548) (lf 33537319477275) (lf 33537319477275)) (node (lf 5033746499) (lf 9150593966940080570422) (lf 5033746499) (lf 5033746499)) (node (lf 1008927827197264028) (lf 1130517869235929162) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3227943) (lf 7674737337554715590692) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 1116992771199516696) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 1117004865827668044) (lf 128107132035271) (lf 128107132035271)) (node (lf 13134604257418382426180) (lf 6494019600652427411464) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391835) (lf 972881985465417790) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286739) (lf 3375457) (lf 909834889216999492) (lf 286739)) (node (lf 6778363941) (lf 1008908577555300376) (lf 6778363941) (lf 6778363941)) (node (lf 119311039013061) (lf 9150566957436944203852) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474425541) (lf 828759097586614280) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1269899) (lf 94560952975367) (lf 1269899) (lf 1269899)) (node (lf 130303739125901) (lf 8264979100320919928860) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 1130522262853320712) (lf 5436465227) (lf 5436465227)) (node (lf 7315497005) (lf 972878683977744396) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570256915) (lf 1008906381149601846) (lf 5570256915) (lf 5570256915)) (node (lf 135801968320663) (lf 8265060173910305767468) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 138004682539044) (lf 5973385289) (lf 5973385289)) (node (lf 140754267504860) (lf 6272631660065350516762) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10478164982626875817996) (lf 136348770959444) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13624729795) (lf 1116992771199942710) (lf 13624729795) (lf 13624729795)) (node (lf 6510338127) (lf 138004682899536) (lf 6510338127) (lf 6510338127)) (node (lf 3195179) (lf 8191291207615796346916) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3539303) (lf 999913478834339920) (lf 1335443)) (node (lf 127005875298467) (lf 1035940071326973976) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 1026943867054456916) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608643271) (lf 1044939576281907208) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 6346382602072256233604) (lf 119852807421963) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 8486421093999130017820) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 1130525561656688652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958563) (lf 6493992586751244533782) (lf 958563) (lf 958563))) (node (node (lf 30238650343447) (lf 102263910203450) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455804051498) (lf 8486511174787770613804) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332287234073) (lf 1130507971483648042) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 7969732118148251156512) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 1117015862219309152) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 1008908577555513402) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018385) (lf 7305541231908302716936) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178813) (lf 972878685722574886) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 7969903274725300846660) (lf 11074117765)) (node (lf 58827831877675) (lf 123152416636952) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 9150612001129799385178) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8781695141208057757862) (lf 8191291192222633558024) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433735) (lf 918820094950866972) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1008892085552283676) (lf 11879702701) (lf 11879702701)) (node (lf 114912724066449) (lf 1130491477735243802) (lf 114912724066449) (lf 114912724066449)) (node (lf 958565) (lf 7969759134248457289750) (lf 958565) (lf 958565))) (node (node (lf 10330573015638421454856) (lf 109960223162440) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4228309039) (lf 7527172402059630149686) (lf 4228309039) (lf 4228309039)) (node (lf 12765561280206010400794) (lf 138004682637360) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162383) (lf 1071964474191675424) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 900805692213133336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 9150611983537613340730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490593) (lf 6125039683181291503624) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260743) (lf 1071975469710770214) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1677860873) (lf 3441021) (lf 1071978770393186374) (lf 1677860873)) (node (lf 33538393350187) (lf 8486276978811053899804) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886871749) (lf 138002668888144) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930564976683) (lf 6051225687487578062860) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5436219409) (lf 1035922479140667403) (lf 5436219409) (lf 5436219409)) (node (lf 1515699) (lf 7379535393577343860780) (lf 1515699) (lf 1515699)) (node (lf 14698569875) (lf 138001058627616) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315055288) (lf 7674728322658879438870) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120409073885339) (lf 1117004866834595916) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248493745) (lf 1035927976699134006) (lf 17248493745) (lf 17248493745)) (node (lf 6510321741) (lf 1130525565012131902) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 7453277329477995986980) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 1035922479140667416) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 9150566955237920948296) (lf 48933703852101) (lf 48933703852101)) (node (lf 7181475939) (lf 7969732104954111623176) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 7305793455477668479024) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 127556503666756) (lf 1106053)) (node (lf 15369281699) (lf 1116994970222805016) (lf 15369281699) (lf 15369281699)) (node (lf 119310502109321) (lf 9150593979034708475980) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474179749) (lf 7969786148149640167432) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42334217805837) (lf 100059182202891) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 9150422815860589019164) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1130485979237498892) (lf 6375989323) (lf 6375989323)) (node (lf 130307430383788) (lf 7969885229540465754124) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1728659) (lf 1026920779927552054) (lf 1728659) (lf 1728659)) (node (lf 9076626847213796245654) (lf 9150503889449974857772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 138001058676774) (lf 8120967257) (lf 8120967257)) (node (lf 25636356158) (lf 1044928582373425178) (lf 25636356158) (lf 25636356158))) (node (node (lf 10805813403) (lf 1035947767908483083) (lf 10805813403) (lf 10805813403)) (node (lf 15235375299) (lf 8265042167208377647162) (lf 15235375299) (lf 15235375299)) (node (lf 778319) (lf 138004682965080) (lf 778319) (lf 778319)) (node (lf 3375405) (lf 130857454305316) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3457387) (lf 127557845844056) (lf 1089541)) (node (lf 1035927981061849222) (lf 123151745450008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 1035953265466703956) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407277777063) (lf 7969876220142187741192) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046286980775231620) (lf 125353386082328) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 1008892084881096732) (lf 16040468655) (lf 16040468655)) (node (lf 6510223439) (lf 1130493676490096662) (lf 6510223439) (lf 6510223439)) (node (lf 2056439) (lf 7969732112650693017622) (lf 2056439) (lf 2056439))) (node (node (lf 100615985488019) (lf 1026922976333217799) (lf 100615985488019) (lf 100615985488019)) (node (lf 1126004372998078634) (lf 9150611975841031946284) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136354476007624) (lf 1130525563669954602) (lf 136354476007624) (lf 136354476007624)) (node (lf 3383707) (lf 7969741125347505913888) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 125353654567012) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 1116994970223018042) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517712) (lf 6051207670890045292552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211583) (lf 7305793449980110340134) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 1044953873959813188) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1117018059967332376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 8486529217773582450784) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 1071975467697504264) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695919) (lf 1116978477548142603) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 9150611967044938924060) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 1130500273828397082) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 1071953478404145174) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029725442067) (lf 109960223342664) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819325103) (lf 8412616117599299239990) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 138002669437008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 1044953871543894048) (lf 3293455) (lf 3293455))) (node (node (lf 10625473221738958618640) (lf 1008892084880637976) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 927851487757353094) (lf 918844280784126024) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 141302345441489) (lf 7305631303900850290696) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195211) (lf 891813892698193962) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79174032212100) (lf 3359103) (lf 8191327260602071187536) (lf 79174032212100)) (node (lf 33538393350181) (lf 7379517370382741323804) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 1130488177992351752) (lf 130306155323589) (lf 130306155323589)) (node (lf 1630362445917274154) (lf 7969732107153134878732) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 14026940557) (lf 1116987274916986924) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 8264979109117012951084) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230546) (lf 1130517866417356832) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056379) (lf 7969885235038023893014) (lf 2056379) (lf 2056379))) (node (node (lf 6862900449933387776138) (lf 123151745449991) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140750240546992) (lf 8412697182392592056374) (lf 140750240546992) (lf 140750240546992)) (node (lf 6241755165) (lf 1130514570298343492) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 909828290805055524) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 900819985864507416) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039095364) (lf 9150611991234194735176) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369789635) (lf 7231871349203642138632) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 1044943977012838448) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 972886383511928902) (lf 1597573)) (node (lf 15369281669) (lf 1008916274136809496) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035209) (lf 1035940071595622476) (lf 128107132035209) (lf 128107132035209)) (node (lf 1044961022799544484) (lf 891813890416492552) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81000834017453136398098442) (lf 102263909990424) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062944631225090188) (lf 8265042150715703230492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 1130494775330652172) (lf 14966989007) (lf 14966989007)) (node (lf 16040706222) (lf 828747003898052630) (lf 16040706222) (lf 16040706222))) (node (node (lf 12013756563) (lf 100064887128118) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 1035922479140995116) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 1130514568285077542) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 999900282681540634) (lf 3162371) (lf 3162371))) (node (node (lf 10805813389) (lf 1026943869403299936) (lf 10805813389) (lf 10805813389)) (node (lf 46734412161093) (lf 918836584202731578) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160269373646) (lf 138004683014238) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359031) (lf 7453277330577507614758) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 15973810360) (lf 2483134469)) (node (lf 2617548809) (lf 136347495596056) (lf 2617548809) (lf 2617548809)) (node (lf 113813212455107) (lf 1117019159478976596) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526599) (lf 7453376393276635529224) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 136348502523928) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 1116978477548601372) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395921) (lf 138001058545686) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056419) (lf 7231871356900223533078) (lf 2056419) (lf 2056419))) (node (node (lf 100066162565254) (lf 1035930175722176523) (lf 100066162565254) (lf 100066162565254)) (node (lf 4094124077) (lf 7379535399074901999670) (lf 4094124077) (lf 4094124077)) (node (lf 136354476007624) (lf 101166881873968) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260681) (lf 891813892027105312) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 1117019159478976523) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 981886980462428218) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212121) (lf 7231799291609604079624) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 7969885243834116915238) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3473785) (lf 8191264204709729747014) (lf 319495)) (node (lf 102815948431523) (lf 6715389547731715719196) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 9150621011627589025888) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 6051207673089068548108) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731789) (lf 837764092583575559) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 7379517379178834346028) (lf 1466531) (lf 1466531)) (node (lf 1008921229187940496) (lf 1130514567479771162) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 25233924212) (lf 936849887629803542) (lf 25233924212) (lf 25233924212))) (node (node (lf 85231410240267290920763402) (lf 981896878281670732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 8265060179407863906358) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9224362949183415074970) (lf 16846225592) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 7010510435711887654948) (lf 3277079) (lf 3277079))) (node (node (lf 10805829789) (lf 1116978477548142616) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177349128326) (lf 981894675970031688) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9445746397716005191888) (lf 1044923083607244808) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375437) (lf 1071961176327831594) (lf 3375437) (lf 3375437)))) (node (node (node (lf 109960827576454) (lf 3473791) (lf 1071978771601145944) (lf 109960827576454)) (node (lf 90673421238059478307651596) (lf 8264961085922410414108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 1130496974085505032) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742821) (lf 7969759128750899150860) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879587985) (lf 900819990092513334) (lf 11879587985) (lf 11879587985)) (node (lf 1396146124410372118) (lf 9150422824656682041388) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6376071239) (lf 1130494776941264932) (lf 6376071239) (lf 6376071239)) (node (lf 761917) (lf 7969930271034297679894) (lf 761917) (lf 761917))) (node (node (lf 8043618172539877081226) (lf 125351037140999) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 8412724203990356328502) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 1130525565549002822) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 130854233079844) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 1008906378532012056) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147973) (lf 1026932871938080844) (lf 128106595147973) (lf 128106595147973)) (node (lf 1035953273856082082) (lf 8191102041038283653128) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473751) (lf 1071975470381858864) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 936859785516154954) (lf 1597575)) (node (lf 3691372583) (lf 1117002666804314136) (lf 3691372583) (lf 3691372583)) (node (lf 8560226109437932765320) (lf 1026940568519524436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 56631493189671) (lf 999900281473581064) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95118293049477) (lf 9060384792) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 918820091528314908) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1130507969470382092) (lf 16040714443) (lf 16040714443)) (node (lf 24696946768) (lf 828750302432985110) (lf 24696946768) (lf 24696946768))) (node (node (lf 10470178948) (lf 918836583665713159) (lf 10470178948) (lf 10470178948)) (node (lf 34638710399019) (lf 8486484153190006341676) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426865737) (lf 138004682555430) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 1044953871141240858) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 123154362876000) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 8486421110491804434490) (lf 55531042021381) (lf 55531042021381)) (node (lf 123160269275294) (lf 6124949611188743929864) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391803) (lf 882806693175001126) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122437) (lf 3482023) (lf 7674737355146901635140) (lf 1122437)) (node (lf 162730271342600) (lf 119853881704472) (lf 162730271342600) (lf 162730271342600)) (node (lf 8043708269824413548682) (lf 1008926170412744794) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726941351) (lf 1044943974328483848) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302667) (lf 819740903148535836) (lf 1302667) (lf 1302667)) (node (lf 401455) (lf 981870487788011548) (lf 401455) (lf 401455)) (node (lf 114912858317001) (lf 1130514567211335702) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 1044926383081701398) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346057) (lf 1116994970222805003) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 8264979114614571089974) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1130514568956166192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 130854233047072) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 136348770959466) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1008908578226700346) (lf 1630279) (lf 1630279)) (node (lf 141302345490649) (lf 8191029983444245594120) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260741) (lf 7969930279830390702118) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1368199) (lf 3219847) (lf 1044949476047454278) (lf 1368199)) (node (lf 837764100167843978) (lf 774704903452196892) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114897932) (lf 1117018059967381604) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136355080093896) (lf 828744804203675660) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288473609) (lf 94567328809004) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 8264961094718503436332) (lf 12282388627) (lf 12282388627)) (node (lf 5704933443) (lf 138004682457114) (lf 5704933443) (lf 5704933443)) (node (lf 141303956054201) (lf 130854232965142) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 102815008792731) (lf 1035940073541779532) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819243169) (lf 9150503894947532996662) (lf 12819243169) (lf 12819243169)) (node (lf 6241869909) (lf 1130512370872401982) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 7969759141945038684196) (lf 3162395) (lf 3162395))) (node (node (lf 123705863938193) (lf 918828887084204056) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 1117002666804412488) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746397715736690848) (lf 7010501413119470108680) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211601) (lf 891813893100847152) (lf 3211601) (lf 3211601)))) (node (node (node (lf 221195) (lf 100064618266635) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 7379535384781250838556) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 1130511267736879112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893005) (lf 882806691430170636) (lf 893005) (lf 893005))) (node (node (lf 1204243) (lf 100061195714571) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 900814490588217388) (lf 101717107859607) (lf 101717107859607)) (node (lf 1540282755513466902) (lf 1130507971080994852) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 2056413) (lf 1071975468637028374) (lf 2056413) (lf 2056413))) (node (node (lf 33537051025421) (lf 126450682986507) (lf 33537051025421) (lf 33537051025421)) (node (lf 13356277955) (lf 1026920777712959542) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 1130525565817438282) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 7969885242734605287460) (lf 3260711) (lf 3260711))) (node (node (lf 15235113123) (lf 900822184887795736) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 8265123241897275113548) (lf 114912455614601) (lf 114912455614601)) (node (lf 13134604257418382426148) (lf 7231889363602151653384) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440987) (lf 999903583229689918) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p37361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475e3ba91d5909a1cd28e9c05d026d474602e915783820bf48ab51cf81d201ba8e6c13b039d472e68b90eb1a291e76438879ca39303341ab51c781c6037c63851c58342069c6634c9584ca32528e1c6ef0d761abc0db835b061e0d5a8e0c85f0e79429e35686f9214e210a8dfc70d10df1be4853886ea37b422440951bb9aea46cc6c1516f8d5a45bc40951b981de46de02380a68ef71dec42f8786a36b07841ba51b38942469a8d8c19f02f602cc04991af8e8e217439d5169810a00f405347c9892645a2392c7c901661c943a847218e4246b63a580b2a35721343e251a980ae016468a5169810a1bb48b451a78dda16828d2c02704c1468e69f90eb1a7945560439154a34343ac6bb50c78082431a8bac18f22e9467e01f806ea33b06dc1ba5199a33202ca8cbd1970165466e4268754a3331d54426874aa32f1d34870812ca32b069c0d58cc2a32701fc0408ccca32302140cb9150a31f21743a95181856e017c17d822aa2e320d43b2516d8df603ac1ba512f8dde463a38ec6fd0dde1c748c08085225e45c415b916d0526463e0fb8260a31b07a4040847108ca35c46c0803b06f600328c2c7c10ee145c68978d07230245c468f8237191a00f4866512fa3021c741448d47008e45c48978d1f04724612897c05f056e07bc897822aa317069c0965189832245d28c3c2391a8d46168668c8ca307217c3b051818e3a45b437e86ef052a0a6404482b322fd45c638e86fd0dde02d405d82c922e20a5414c917f83e209828b8c71d0592351c8a386fb01d603a41ba9171191945f624e85a08f8321743e04719891201640d580b30e8e1c643ee917b8b0212f28bcc85f0e911c7638e8d5aa2ef1dc40e8513d8df644f2391c0b30e461dc28bac6ef0dda05ce0438172a2a7454c0bd8085195145ce35d86af00ba017c187914aa2e30bec8b5c2391a3d459e0de9132a2af0424098471d8e3a45ac69a83591a8e09941758d068e3b1bbc38e8d5b062a452c1ab80bb22ad1c768b3871ca2af0adc1568d1f1a8e08e411a8c8d1a0e0104037471d8dda238c470915722d634d405c81c5038206f40db8d97198a337c080871d1b0243ac27e8d7aa2df21c4421516d86b2356a8b5c6ef22b702248ad516988ca110a8b3c1c522cb16246cb5163807a01ba8b0c87322bf2194415515d81da0b2a8aac6ef0dda45528adc2b304b9455e8ab8cf506b6356a8acc40f00e9455e0ce86ef0dda067c0d08cdf198a021c8aac11102ed1c8e42e87468e3b337c67a9153229e01fc37f86ef0dda14fc5908aed049629840ac819b0ec21d9402280ab0e3a1c8c22487490fa610cc059837b01ca35c42388d86a2a705e40bd8ca922a30114053514f8dda1244247914d9af643ac6c0514b8dde03140638356a293450468351478dde02e48a2c0bb06ad450e02f82b7228307bc115407580b601d289fc05f056e07bc116483d90ee1a84394c729107944f60798374a2771bf435b80410086186289cc70b2117422c36a440b8086102a89bc0f100dd44d62548478a2671bbc3769131810e05da897c2fb1ab51e6e29284b921ed1cb6396879a83f707e40fd86c2a20b15ec882472b8ca61b8a36cc4ef0fda1b643958858a25b15a40e585b0a257026c241512982a20622893c72f109d448e3669122a24b1b34389912386321b9a890c1f30059202e2d886c909b6202c3f484ee8e5f1cbc437870c8f2f21c43cb511f819e167a88ec5af22371f9c4328808a23315cc383511782560bd2423c8470d591fee3b587e990aa1fa23b3c7fb10e21d9a3adc72b0eb5445603485151b79444e3f2911190e21fea887c1e10bc11c9e393879905e944363f287f190e21fc2885c6ef06620ccc170825aa213009c01485f6a20f15ec04d81df033544160ee809b0335440e2889101825613fa87fc6b7215943f61598258a1f70ac412d50f98e121a7c4378871106d43de36a85af09af214c42a880a899b133405e84d6a1eb1b2428384db09d943ce0098029076943c61988335011207c4159825aa1df016c079806ea1db016c20c8074a1d7022c24d8387088d0cd63778334a1d312840e18598a1cf02f406681e4a1cb0f8471f50e380c20f3a870c8350ead437e31386310d85437616a82eca1b7030c064802c83eb1be440b885510cd07ce0f981f50d854366030849b079d435e25280d0a1ab043c27450d38aee11fa868c7130dd51ba636586e8a19f03c4866c05b00dd01c6078805b081e01c2865c109023d43262bb8482a18f016c20b8072a18b14b437550c38d1a1c1a860c6610cb61b2c37386fb0d8542fe02d90bd882201ca85dc2af0d3117562ea85cd0e0d42e62e185b90e0d42d6641853f191116ee0dc81e50e2a16ec383459b81160e0485a45978b3603342cb50b78372171424b859c8817016c07a840b00e142d62308493087d42ce10b820f005942c629486d8a15f1ae4856c57b0e0d42ae2a090a98df21fec853c87110c1429615a825ca14707dc12c50a18cf210b4337509f8d8a1b5c2ff909d90a220564328814a1371be43c9883f10d1426634690978aee1c1a84ac6c10d6606ec0de830ca12715842168546a12315742a1508f8986132c068508d8dae1c2c845c84f211321c44375087823205c2842c1f7056208ca841c55d0b02138c2a050818a1e144c5a6507f844608f236ac6c50da941f625984b9181d) (ReplayFast.packedGroup 6 0x495c3bf925b04891dfe040808309fa476a122c24524764982122d205036606f40ce80bf00a61bb4377924b048a04ec6738ce919260a94018810b016605d43a3817910ba1cec048826b05d63382122d24b0efe48140de819d00a6091400191fd025a0a948cc4245a496495c3bf9205037a067406580c5017e014c37686ef048a05d401380ff025a1d5c41a874d01660a941168d6b0c8213f46af5251854a0a7469c424582f2495c0de819d019a032c02982452496495405982a524a149560d9819d0e8e21743b88c930b0a0742649d1fb1925492e0d99207819a032c92a424582f2052c90381b3037a067402986fb01aa499c122826b01661d1c42e877124960bac1b8526781aa495c90281bd033a03340628053012248d439e83d910be1d2405984fd054a357c6b5864107a9495e0df80cd01961a5c6cb51c7819a032c2468d771b2e364e320869a8eff495c0df877f1a36364c8e38d96a4af495c932c77f24c7033406586971a3d472e37691caa4b71a5c8a7525581ba495292bc2ef24ae48128a4c2ef019603148a452578196031411884fd24a635ec31a8d98a4a719048e38d78a49f187411651c7819a032c317869a8eff48140d9806324ae1dfc06e91c719c91dfe92b9253036606fc0ce80cd0196014c11c823719ca45fc3bf88350eae1ddc9275257836608dc92d80cd0196495c93186971a0d498e91c9261819a032c34b8d34a4bf20d43d9525d99c648e4670525b8172032c06e80d519c2324c92cc2890595495e92981b3037e067406680cb00a61dfc41a87570eee493c92ac69719e9493e0ce80bf00a61bb4377813b025a073c07f924ea4a706f406680cb240a0bc4928c6971ad548160659204a49f05e40ba524d9a720bc465a524b833a073c670477f854607ac040874d0efe02cc112861d0d3649268a78d96a2f30ab48ff471b801a02cc8bc871a8e9f1d3c126878d900a1e328bfc6ef19f63484044917ea48b491466f523983e248e2923c05d038604ca922c3251a691ef642687bca4870214377827f04b949061578696a35f46bc059523f8e9202ca91ecd21064a34e291dc089241948e6377808904fa097a8c0c1ef230148de1928156a46b014c06a809100d648ce8ea873ea4630404096522f864a0932916c55d09c648ae2c085429823310c2168c10a453020412646d78d8a1b5a906c6ef2419481e09b8315240d489e439879f90ca1e7a90ac05301ba06840e7812d23361dd2903d1eb22aa04dc35d86af23ca0c328f5c1370df6481c667921523d631bc11c8cd11996489617d8372a3d7016c01f806f017647ac66f5215a42a31bc911c05b243f00fc89b5215a40e333c11d9214a417016c9055207a40e04dc35d86af243e488618a830ca43f04dc35d86af243e0c54185521f826e0bfc668521d8fc61edc3a247438f1a20143a15215a44233428dbc08501da0a248db520d83ee0ac41305205a2aa48528a3c2ab0455450636b912f8df2214443288628f0720fc3c14137a28e04dc911833f0dda1bbc906808722aa47ec08581752266063c06581bf243e4864912912f027633c41a18b730b06487467a512f8df60cfc1b986fd18d6489c1788c75228244bc6398c77052e09ac902522799120cfc3768b730b06323490ed21d16f5489666186ed068616245b9522386862452906c137228e0cfc37d920d1956487c9118c6f00b600fc03780f301e20dca911c13b19a2331c1b28ccf047648861758cc8a43f0d0c4fd5219817203148cf520d80ba042409880cb019a24e634b8cde826f483490c8cab243e336c0e186ef127204da90fc6ed0dde16245db521d8dfe1bec1b985dd24370abc8ce5219a2aa48340859133242f032c90ac0cd0d2e3312906c6ef168604ac50646d98d8a1374291855f0db145061559140a29708d467f5147a41a0bac35d82ed228e47948a583591992333c11a871d1996337415d862f0461451e35d82ed0dda334c043810b226603140df9147242a359a908c8730ffb21943fe515787fa13428a3d21119a60d6c8a39157198e04ec8cf8c6ea4231bb4377810b23ca05d48999211031e047405c8ce900de04ec63e520da41a352290ac589147d214e42a8852a4271d3c059521199a6455465c5157a2ae4794655520fa2aa33423fcc7f9101e21e23f3c8650fcd48368f28cd0a41703cc8cf520984c2349a902c6ef240a2bd2903c35919a148161a18ae2a40707841b952018b0a1c328ffc1bd06ad45560dd9154a3f7021c37686ef23f547f604386ed0dde00c464f91fb8216064c0ba51f9859e0d0c194519181d646428fbc2bb233b126434b4cf999f21c7289ec0f1227933e667c82bb233a343c11a823919fa31ec02091e2a16b42d4637519d8dde0aec8ce835719f20c1434986410c5e32dc8fa8d5509fa35e28fac4a50d2d467667c82bd0df646728f9c49901a147c614e829f1a1147be252859ca3db34bc27e8d28a3d700fc8f151dfa3be0d5a8e5c491091e472a17ec6ef03820bf41ab51e9847633da8b4c0e922d1479e15d8696a3cb042c8b35151817202fc8a851e380b601bc05e8696a3c3121434b4cf98e3a0aec67c91df819a1a5a67cc71d05761bbc67c51c5821644ca67cc31506ad32b68e28cab033e32b264accf9192a3262876c04121d947760e285a0a3b71bb469590eb1a51476611a823918e533e6138826919f1)) (q (ReplayFast.packedGroup 6 0x497465f81c50e6a02c4122923b2326067405c805301661d2442f87610f0e1e228a9d20924f132fe0e38cbf2412032c066925d0e3a1cd265fd209038e49748e380b1048a48ec8c9819d00a602cc38e874910be1e1c3b09193033a32fc0ad8d3519d70c946b54cbf833a02e469a878999ea35ac8a9832504c60574003824c8ea31d4405940b1a4ba02c40dc9274884f330c29f8cbe816349740e3819d019a032c93b81c5038602c43c484271b260f3e6b58325198a0f3c67a44278386071492e8245038e48ec8c9819d19d632ec213813b23f91e2691d8d291b2634d239ac735054a357c6c98d6a8e6b48ec6938d291b264982213ccbb1a52357c080923681631cd49048cf5038e48ec92e8d35249a09148c980b900a605ec058814f02a21bbc8a691531952121c217842704c60a246c38ba104a2341c8c68789109a1c7a39ad277038a071c91d92530e6a323e9308d6a8e6b49dc9298245038e48ec8c9819d00a602cc3a3874910ba217c3b8878719ea05440bc81c3249a09140e3923b23260674376817b0e6a04ec2cb85a303a91cd664791b70e6949e60e39255a47634d2929d25d038e033406592530d35471e06680cb0dda1a5c8a78d77238e495293bd25d24eb48246cb853f229b1bb48a652738dda357c6b390eb0a7e3582934d1db0a7e34ba92ed2090e3a49749048d6aa2a3464c922815d0202331239accb3191e32bc8a881e90e6949760e3923b241234d49049263048a071c91d919324ba0674029926101661d2442f8787064a49a4126826324e549a69049263064a09140e3923b232649740ce805324c202cc3a688350f66032c06281e724764984934822aa4e74934938c0b924df032c165526d80a602cc3a688350f661d2c42687c507be0de41e3926b8c3a08c4934c2ef0695499e00a822ca4cb13f465f5263848a337a930c2a51a69497690483bf038e48ec122819d092212249028cdf1a6a1c746cb8d870f9235ac0dc81c319520c9467a8cc502f60f3e09d83cea4b7111c6955259a3aa1f82926d24d019a032c34b8d46a4af0cec8534431854a0c94004800b02ba10c4129524d819a032c34b871d1ad6071c91d871d22fe493412281c72476464c0ce805319ea49140dc8d97229e02cc3a688350f660d2c11d9148a4ab43ac6bf524d819a032c34b871d0df607241b952158276485290bc13b246148166bd848d1b01470e3a380b2a3431f246b0517fa4a20a8469341c7819a032c34b81c69a8b35143168d3c9acb0c945d847b18dda123c2488d6121d6357a0e3c1c703821ec449ccd1f054e35aa3d8c939038e06d40e087b1019602fc3778d1f19ea35ac6cb8d651a6a09840f882371a0d35961228cdf00fe0674029914f01661d2442f87870ec2033405c80bf0dda0c940f5824d04c6454c0ab815b000614fc6c090eb0886111c6bd8449070246c46b88ca907be1f2438c8d869a0b46846bf4cff83e208dc6824cfd846e45fa663cccb0472333a49cc1c7036a037467a41c7838e485a3d8c1c70386485a0e3c6bb0d5e04840e3926312720cfc189824504721ec46638cd106ca333a3d8c23704720bc4153819d019a032c0298cfd19ca49740f5832506961ec4426877d044a338467a4cfd846e08e417881b919fa35541b28d4299fb032c67f832522fe0d94692923919f933fe37686ef0b122cf249cd263038e24e467482391a920d9469c4939819604840e39263238608e4673835919c9211643288450d591d4e0f583250e6b098c12641c7838e033406583c18d2e1c720e3c13b01ba09140ce80530782071c11c873519a634e40809231242a1d4c0bc817b10ba359464f873100d646dc0198cfe8e6b071c1e08245019a032c49c819d02760a9c11b81c9019a032c02986fb24621d5442687b106e60d2c34b83251925071e1e081c9024209140e3813b033a032c0298ccb1a2204049188735242a1d5464b8179109a1ec48a892051a120a94925c32506950f061e09262a41303340658696a40b490c14191e91a151cd61228ccb00fe04ec06e819d019602fc377817b039e0f3c3bb8325106a34243a0825d04c600c404843cf820201fc8fe815687830724122813b01ba067406680cb018a014c37f86fb05e2334c902807f020248240bc819b039e0dcc3ba87772486213441a8d270e3e1cd43a682a30166492c035800d07b20f041bb83cf1abd492e05c80cb0066496467f520985e248140908d652412492c0188033193e33fc8db82392499492e1228cd3020201fc0e48121038e04ec06e80cd018a02fc02986ff0dda1bec035873110ba1c5c0068377088e165c6b085e106f60df46ae8d5f07ea0f3a904cd65048a334c080807f039204840e3813b01ba033405f80530dda492c035873110ba1c5c0068377088e165c6b085a32411492e05c80bf005e00c401a8c9f24aa3572904c24519a601fc06e819d00a601ac398873510ba213438b8775001a07441bd92571ab9481606580bf0dde079c0f592089acb07240908245038e1bb41ec924b1ac648146ae83eb1aca16f42cb5205848a07240909205038d495e05c80bf02f6327c022925588e202a2902c0cd018a1bb42cb85bd1aca13ec9028d5ea4970f6406680c507c60fa46af8d5d240b0dfc1e751fd8dda1d8442f877303a246662d1859699c3187434d4c939a6a48e46834245a4ca481406680cb2476) (q (ReplayFast.packedGroup 6 0x466430e8449085a113c933893b04a2168413180bd094a02ac65451f782a6476c8b28d80a3b74524152807f0352014c059874910be1e1c3a3885d0fba0c940a991c701621bb48cc842d04a616840f584a51a3d471e05886ed0b4246c624b84a51b0d466637683e3233212f28c3c0cf0b4145260a991491a6a02249068d1f230e324e69a8089241a347c11b8c92a29312948a4918d85721a5a8a4c4a522ca4524675517ba2f635cc694848722a635d28bdc48d091234ac8a98d7ca2db0a841538d0aa2cb12949204d6b8552490a0a9c15322c933b604586ed092603ec67684469a77344411c8d389a271c746b54cffa30e347a3e4c03101290bf611c8d4d06b234fa0a9c15305fa1f248d042fd82a61f248ce815305fa1f2615782b90ec7350c3abc2391a350bf617e86968e43121c029837d0e411cf6029872187c60f1a17ec1531afe360c06184a31aee1cf46b382451a5e1c8417e91948e431bbc058835707c6054c6bf837d090e014c39082ef1afe121c070807f00a61f143e3884d106a1d2c3ab80b3053a0a8c6a18d1b06be0c146789217084d1cf60a984a31aee0f8c1be80c3090e038403f80530352091469782a501661d2c42687c50e430f1c124c61d0d250916377920d0e79054e124815305720abc14d80cf018214fc0d5807f0dda1d8c87584430f92118422383771a021a4430e824500a612443908cfe9a03037c06a8c9a99ff014c3e283c707be344c11c8d3a99d734843d8c2391a111d8e15c82af038d1c6613390a68493054c15c82af0536033c060853f0dda071c8758443089209241e7cd1904723502124cceb048b345411c8d3c838f34fc11c8d1682a71a5c0a9853f0946127c6b9824509fa109a0a9d19d02a50556377808904c200743b14153a342055415287190a7e06ac0a9807f00a6109c6be810101c2122c05987470e921d2c42e885f109a1f743b087870f8a055c34b8d7d0916038406180c9017a128c6b983e3079e092412641558a7e1bb40aa81c70116127c00f84468e33467438c47638dfa1bbc044825d04c203440f8918c8e3301740a981c7054a468434b807f0a7e35f407081ab00a6122c059874b109a1f143a4885f0f0e1d843a3885d0fba017405880c3017a128c6b983e3079e0934124815701fe04ca1e7c05303ce002c0f583c7249e345a124c1790dfe1bf41318249014e02b40248478849335f42458ca3011e45ea0e3c53f02aa32fc68091da82ab1bbc6958089241a1d8a0a9c15102aa09240a981c7057633fc6b341c7998602c43778cff1ace0d5c177921519e20d6c6aa415382a2054c03f8053038e1c64254916d05360abc15d82b5079e349c3d88d3901aa00c413491af012133b600f80d08e33071c03f86ff0dda1bf4676808b093e110c22384490702120c046916d05360aec1e7871924e545b68d08ced838e14fc124815502a202c437784271ac20aec1ab82ef242a33b41ad8d4c838f14fc37686ef064a071c00e8019003e031c064826124b509261248cff1ace0aec17ec2fd1aa933fe37783251a5e022490682b50e7b098467f8d1a849301740e3824924e60aec8d8424980ba071c29f815502a2054c03f80530dda12448b691c7095212648fb83cf1ac20354018808b0886111c224837701261cfc39e884d10be1c7c3a4800d049202ca8e3c53f00ba071c37f86ed0dfa0914045849f0886111c2248381090602348d8829b057633ac1e751b18a7e09148d0c49f0d2d09166b082bb048945b68b6849922a6479c693516d80ba02c437f86ed0dfa4684045849f088632fc2238d2707020aec17e848301a203b48b651a19a563584159824585fa35320e3c53f0dde0c9412292690112483415a826103e232fc0e3518d81de0a6265fc6ef01120ad4130802b0dda127c22341c7838e345a122c3250a7e05440a9807f0162014c3768491231a32fc25480f90932454c69582450116110c06a803101a21124049829b235d32fe29f80b10dfe1bb437e8cbb0116127c2218447089200ac1c08483197e03ac67580d1056a34b28c6c4910a7e01fc02986ed1a0212a424c91531a56338c122808b08860374018844923620a6c34b51538932452615a86969a0314fc05886ff0dda1bf43778cbb0116127c2218447089200ac1c08483011a32fc6758245056a0982675c07f0e3303841f18718997f1bbc14d82a101a209840768d2099771bbc6958089241a0ad43b1c2611a2e07c40e3c2371a0102c606580cd01621a5c93140b1819a032c0e381b90d2e365c3b186ef0dda32ec06580cd0162038434b81c7036a33146c384f90b0a363c2e88bb09977454c06580cd0d2e071c0db8cea8ec7482405880e101aa32ec3b18d80997732a43e48d868ec7071c0dc92090e6b14fc6cb43cf9ace358c64f853f234109166978c991a5a14fc3e48d2a838f481c058c1c7048a0334065925d016233546c992628163497412281c72476464c0ce80cd0196014c05883cf036a06dc0dc8735238e02cc3a4885f0ec232ec6c98d35198a1d8c6b54cbb997634a46af876382020c940ae43cf833a32fc0e281c324121d8c1e792788ec7482465f81c3038a02c492e8245038e48ec8c9819d00a61bb4377915323fa33146b58101064a2edc0ae876319ea4534426817b0276121c214871f0eaa32a49188d87173246348a451fda2a6482406580cd038e) (ReplayFast.packedGroup 6 0x1ecc0598c9d0496161461f4c9d8dda1bbc2c28bb08f67127c39e800b01620aac3778357060a49943a5884d0f8a002c1558cb08ea713f4659473d8e7a1d4c0d48ca10942357a3a9cc9d1a26002c91d8c9d191e01fc02980b30ea61cf600580b10e7a06a40d38ce319711cf664e8d13001648ec64e8c8f00fe014c059874d106a1ecc3a5884d0f8a1d2442f87610556017c0a98c93064a0574004926b0e79338e6a4805f05fe451c0138138993b002c91d815300fe014c37686ef094a127c2518ca1193a357c6328d291ae60c941528bb70166199c334874910be1d843c387cf02b605742188cbb886615bc0038107020a495c1264ca1835206ac6b34c9d80fe014c64e80b3194232ec1528d489977002c91d8ca11a490d1625486ff0df607242d585dd0689327624f8c9c9943127c252800b247601fc0298ca1193a02cc1b28ce9054a338a650c4a9001648ec0a9807f00a61bfc37d81c90bba327405983450b56359c1528d2e868b1bb43778bb1187e092c1a28d26993b002c1558939849206063a5884d0f8a1d2442f87610e421cf465d8d608017060400584850781002e005818107830ab41e047898d8a4232122c35906be339a005c00b0e3a0602005c18106b212646a7818106be129412284a306b2002c6a542458356067c678400b83020d646878181093e0ab41ac807f00160a8c1248d4d06fa1c841ac815300fe1f0c42f87cf0866113c6928d6b1939002e05882ad0dde0d5c177805301661d2c42687c50efa091439e800b044909161568248830306041228d148c3f15bc8534245848a06046b184991a25060605886ed030212142d09249090a49020c0c181048a471a0c0cca12482347c0d4807f00a609146509241127202cc0c083bf035201fc02980b30e92217c3e787870ec2054c37686ef1b0e324c8a680fb064a07ac21884331256056c1268449011e05e413180ad1951060649c82450d6e1abc3268d7b0e92217c3c387610352054c03f86ed0dde31a46c38c9301f60c940f58bb702b605741268bb50f12041c0828263067619ec30f90a7030246446544ca1848a328449c9150a36335ec24a8d86a2a3347c0d4807f00a602cc3a4885f0f9e1e1c3b081530dda1bbc6348d871926124c6c0832503d610c45db815b02ba09346c7c4330cce19a42b78107020a495a650c245016212642518d831aea13f493a8cc0848b328412280b10dda46c42d04d6d90be1f3a650cca1090a122424392412299328612280b10dda32842d04d6581120aa406844438116110a650c245094a24e425280c900fe06a402980b30e92217c3b081530162324c192815d01fe04040998cc4848b09146508d15a482344a682c6ed0916121c6824ca1848a490465783651ab51d1e07b81e4848b09143a38d5f0946344a3a3c485048a054c03f805303521d1c49c80b30ea71d2442f87870ec206a403f914d192610c43a4885f0f9e1d840d48485017a030c0a9807f229a324c21983250892112c227815b1ae232a40bc804901511d1e0d48485019e030c03f86ef093e128c6b98d15054e02cc3a3874910ba217c39d87610f0e1f3c3a98433000a10c46948d6b04ba328413180948ea70a9c05e80c300fe1124225844f1ada32846b580491a521d4c0554245848a49046898245248224e4244815300fe052c05880530dda06a4059874910be1d846b280f71b1e022c223801f00520344154813322a1363e244815324d21d2442f87cf07c601fc37686ef1b2e360464984f708660c946c7844b1b322e342068d70a4d30df46c04d65a48232be25486fb0dfe17740a986ed0dde365c67a8c930b563592122c2451ace34440d58d13019e12240a9807f00a6127c6b0837d195e32c61248720995f1f0c3e2885f109a1f3c3a584330166113c1518c9f1ad6349a122c48924ee24e412280c9016249a2122c07f0352014c059874910be1d8406780c302a6052c8a88245247213f46578237196149de0d480cf0192030c244807f0162014c377927701660a941538d1b1a1213f41308cb1004e04ca93bc49f019e12243a4874b10be21343b087c51976092439e5275819249a60848132997706a40a9807f00120df40ae83251975071e8f38d1282a7054c37680b1038e1682933c6ed1ac642dc67452638d2e0aec69d4cad82961bbc0cf8cad19d249861828356a4bb1bb485b835f1ac5496e85b819aa4a71bb4927c08b088d45ce8b980d0a48708e468a5237847234620e3c1c702a646c62528d12838f054c0e380dd01c2037c91b91b12485493602f82ab01a1490e37692411b0e42dc67a52378dda339485b8d40a46332946b58d2ca42f34d46b58ca8a363071c07091b102a548568c6914c879f1bb424e833f0df649041e7920da16e0dca0e3c6ed02a602c48be81c6a40f0fa425e51fd81161bb42238381003e110c37e82ab19da034407690c8838f054c05886ed038e12142d04d938572364a8edd1d703a9071e0e391daa3ef0aac34b51db8dda054c0589187a30e16826a2c691047235128c3c4a1094a35ea128c0bd019e0b2a0e3c153038e09446c09149894a4632128c15301621bb48c38250838f45248ed81c6905720ac432919990e61c228a4c15323ee0aac12891f51b01094602f9149054a01fc0d4805301661d2c42687c50e92217c3c3874710ba1f74192815301621bb437791c70e42)))) (q (q (ReplayFast.packedGroup 6 0x38400581051a0233946a080850e3a0aec24c835b22e50416005800901ba0912005c1051a26002c00480df020a351c00480d5242e041608284992482002406f80b101c205540058d38820b002407080d501be35046b1923100170c9400481530dda1bbc0338a048013002438e8009038e12148f34009838e002437686fb0016453c125920d1b2d002e0e3800b05724782005c00b00121bb437d920d05fa1d5c08242fd838e041411c91ca820f09a4576400b838e002c05886ed1ac6041c6ba90eb1afa123c8dd4107838e12148c6800b091a12446be83cf1b0504160e38485231a002469c81c701620bf469e8105091e041a17ec1c70016002424684911a7e0f3c6a1424b8016361a0aacd411a420ad40aa41c7838e1c740e382bb001602c437783570b3a467468c8305231a33041e084fd0b35071e3338d130cd2199c00582fd00fe014c0e38009049648ec8bf80b30e92217c3c3876102a61bb43778325125605740ad800702f20934131826904ca361c65491b91a0d19a633392550495199e00582fd00fe014c0e38009049648ec8bf80b30e92217c3c387610572199c3348d6309321a6c3178d688cd30ae4005815300fe1bb43778325125605740ad800702f20934131826904ca46746528d03231a012c05e80a68ccf0ae491d8d2d09321a6c3178d308497092c68f859d8472071a125c00b04960bf60d4819f24ce3282125c2fd0496002492881c702a601fc02986ed0dde02cc3a4885f0ec21e1c11c8d11064a24ac0ae815b000e05e4126826304d2099464b91b919ed0bf60e3824b22a61ec2125c1c7001648da0e3c0091a8e092c19f800b0012350424c81c6849700246a380091a7206a40058d4122a60bf4690400b801202c400584850912121c6829215020a46cc244924283030c941788b3c820b1bb48d1400b80161c740824107a366350a082c1050016041c91d8c8f1a2606a403f805301661d2442f87870ec248ec0058762820f0414005916a820b00246a3800b801602c4377810505760d5c083918d05f61d4a083c009020e16748f341079a7a128c8f34105801600240a9807f00a61bb43778181049648ec8c6917f094a127c2518ca118ca35cc6af8d2901660c943a48bb710be199c33487610f0e1f3c218815d0866001c0838105089a1c64126424b8016060405886ed0b3a1ecc00581810b3a00241258d451a21092e03f80530016060415080b30e92217c3c387610496002c0c0859d0d2e0ad43d8459d8946490a0c0c0091a7a128c6c98d451a15002e0c0871d001602c437687b30302344c0c0859d2476323c03f805301661d2442f87870ec200246a387639a6a092e192824a8b3b002467f81818016479c004800b231a06040d492628303002403f805303024944059874910be1d843c382fd04960c9411c8d1085fb01fc029800924a202cc3a4885f0ec2090c0a980b10dda1bbc91e892902ba03fc08081331969060600482fd030245b414f8d1083030bf4005807f00a602cc3d88cbf056a33840c042fd801234e46908cbf056a1672005c00b0c3e002417e923b00161c746a38c8f00fe014c059874910be1d843c38d3504960c94689424b82a601fc0ae800705860932005c2fd019e02c437784a50016328493091948017127c25282fd2476033c00480b10dde002c1ab82fb060a092c3e2829d0ec51f166aa87c524c91d8e6a184fd1969092e1df91ed1965002e24f80cf001201fc029824b093e0bf491d80cf001201fc0298d271a420a84005461f8352344a17ec00919fe002425282fd03561d8a17ec0091272090c17e91f10546342a17ec0cf0c3e127c3e282fd1a2d1f1603f805301661d2c42687c5196124e637780cf0186002403f8ceb04c207c46338939053e47a249cc0cf001224e2633c0cf093e014c059874b109a1f1463386930c3a08e43908d1698cf033c49cccfd1a15187e24f80cf001234ec2cec00900fe014c8b6800a84974944005c93901650026058800b05560024242824b0d2e453c0588d97236635ea125c24b090a0aac1df848d092216746769241240916763768d831afa47f42ce424b890a1bb424484871a0a45342ce8d9323fa35ca004c00b055602c41258009035232b41af925d19410026004824b00160aac91d805f02a602c463386971a2634d437686ef0c3d319e8d883c18932128c6ba400980120f04004800b01620aac3778357060a092c38e84990b36255e27e8cc08013002c15580090d2e344c00582ab0496002434b805f02a602c437686ef1926187e192892b01a203ec6c3459b894a12646c140098496002c91d815300a6255c6478d1300fe014c059874910be1f3c3c387610496002c155805f02a61bb43778c93064a2edc936815d02b635c40048007020e04146348d870b3609346c0833b0cf619a430f843292af01fc37686ef093e12646be8d6318ce34b41be82a5064a02cc5db87490cce19a442f87610f0e1f3c0ae8cbb02b51ece2d08ca08497092c4ab87b301621bb42d08d9692af255c689824b00160aac91d805f02a6052c05886ed0dde32bc07b80d1248a24aa657c57f195d255e12587b3a3ee002a39ec44f12ad092e39e835904961c743a9c4a31a95092e39e871d0e7a0d642528d550e7a002c05882ab0dde0d5c18284a509520d7c37d86ff0bba0cfc656923b02a601fc02986ed0ea6) (q (ReplayFast.packedGroup 6 0x602126c009239e31e20c0c00923b231d2003d209001645b40d4807f0012001c6418d171a56015c0f58325079e187c6958d3f0012320c37f86ed0dfa1bbc14a8ca304d20364576824d0f0e217c3a480b30b1635fc85b8d7d08fe12245748d730956115c57383f91add001e00586ed0782109c85b86690d3610bc30f86ed216e002c8b681a900fe002463a8181216a322402b81eb091e001c42f87490f5e02cc02e8325035201fc92582ef026203fc0ae8765106a1e2c160824c885f0c94005916d035201fc37686fd0dde0a54083844704d2036457688d715ea14fc2178d1b016607ac3a7410780121bb437790b5020e31aa34dc3250dda42dc00486fd0dde31e46a1853f08620a4c67d8aed04d6464464d46698012488c63b459b8e9a02ca1e0c00b0782109c2cd84a5234d199e2168ae88b37166c30fc03d219d167601e805b239d166e37f86ed0dfa1bbc14a847f0b360c94223859d1a82360c134853f15d9111e37e82950dda1bbc64d8ca70a7e111c576459d8dda1bbc2278ae9173209a429f8d428b371bf414a86ed1a4232646978d2d0a7e113c5828447992a10c602090ce884f002c1e7c6fb06e50f068b681a900fe002463a8c8518ee31e402b80e7090e0c940f580b30e92217c3c3824d04c609a46359191064a1bb403884a50b41071e02090ee8017002c0e3921902b5071e904800a80e31bec37f85dd00121bb437790b51912321463885ab1761002e377800b01120aa4130801d00e2056c07981c685fb03ec0abc49701a101c6377800b01120aa4130800902ae02f403882fd18dd01c60058157094602f4377808905520984004807105fa31f20abc2a90d2d01c603f80712436002c04482a90dde09741318d6b2472090c8d4917b02ae490405e86ef01120aa417e826082af00240ab8c8285fb00740e3c01500dd055e0048c75190a31cc63582a7006e113c06d8105a35e0252005c00b00e2187c66f407180e2334c8b2810480e34594650400b838e002c66f807102ae344c6c083bf0d761abc18982fd064a1bb43778b3d0a7e461c6cb41578012055c125d20b18f9055e0058d8100e2002c66f86bb0d5e071c1898157234e125c19286ed0dde092c17e8b3c84970c940ad824b05fb347c1788cc4849702f406486ff0dfa1bbc5a1842d167211fc23c8d99007a42f20abc3250d761abc189818100b6092c39a843080e334d4005c6bb0d5e071c18980090dfe1bf4157921b001647ac6698cd718de332c6558cd900b603cc17880710946034404283c1079d01c6655916519aa13f466d400b838e0bf40058061077e128c8d9921b055e1aec35783130dfe1bb437e818101e60344042847f00e235849398d630e7a327a038c6ed0dde0c94479892b1276248c213842d05e2345a005c6bb0d5e0c4c005919322ca06040388d5f1ace13f465c4071a2ca490490d832502ae10c42138071088d10c637686ef167a0d94502812b196d01c637f86fd0dde109c29f8d1b1aee0bc45a1842d09f62ce46c4847f08f200f40384157a3521bfc37d85dd0862109c0ab84479ae613f46bf44318dda1bbc59e8c9d1a360bc46614157890a1bbc29f84271a3633c42cd810105e2039459f80b30e921d2c42f884d0ec21d540ab81cb0259060635d86af0626002437686ef18ea31b463e90b503010bf690d82af0d761abc18980090dfe1bb437e8c771a4e34ac6848cb300b603cc17882fd094603440428917120a0f0623f842d11f50bf6659916523d9071e0e3815b01e6094e02e919e84971abc35b864d01e61bfc37d8d970a7e366412585dd1b0e1bb43778325176216ac67a424b882e196c89d807282b7002464640078f9e1e1c3b0853f001231d463e8c6303d60c942188253000e05746c7815a838f49d492041539ac6039467440b1801231c40728c8480f3010c03c400b80160a941518d1080170f046934007849a001c0f5815d1a2e14fc68d400980164794005815301621bbc15b835705f6002466841538cce071c005800901621aec35786ef055a0d5c1ac920f061d002e00480b10dda1bbc17e800b02a6092c376808b01621a6a125c49f2319054e0a9800b0dda022c05886ef038e05dc0148669088d002e2ce8667001646340a981c78012331a005c15301621bb437780c3038e002425281050932092c2518485019e333c66b8cd919aa0a8400546678dda1bbc04386668e330d0c4ff415382a6167605891c50b391a6e37781c70b3919a637780c30dda199e05881c68b3b002466f43cf8dfe1bb437e8087010a022c648847f0e7a335a1e0c2a71a11054e00480b10dda1bbc0a982fd848a334a0a9c2af2436092c0a986968497002405880dd01aa03846778ca5231233620a9c009094a0414251849f090a030c0a982a524360abc05886ed0dde092c17e81c719b10bf600480b10dda1bbc00581c719ad092e00480b10dda1bbc0e38cd482a7486c00480b10dda1bbc0a9923b199a091604381c7821605da0aac7c10e61054e920824b055e0024061849f094a128c0e3815302aa04141538244849703540709230848b12141578009001633642cd915512ad054e00480b10dda1bbc66a81531a51071e00480b10dda1bbc66581531a11055600480b10dda1bbc66b8d2b02a746940bb4105835a06c4661915519b5002e124805301061c9439040098162002406980dd01be) (ReplayFast.packedGroup 6 0x65c022828918e132461eb841e991f0424923438b898a01ca1c4c38b07121b0a646c3850769322e1b5870690db0a344364c8989ba1502643c2d305d9321620180729907183c3304c8180620fa422b806b18ff48cc0494c7d86ce1c1a63dc011219931e615782ca98ef0ffc0394c75808a029a639c35101a10bf615681c505f931b60e28c6c98e3047c08682ec98df0e141dc4957894a255a636c2bb21ad31ae25083d498d312848714c6788ae024a632c49521c5318e2d681d097330a3c3834b438f3a1f3a502c7cd22ed255e15d869892730b5419a492980824332438c379078d21b623980aa90d719f43ea486986fe0fdc1dc48678fba12f2432c3ab0d1243fc30948638c1e0ee2430c1c123a5217e0778471015521761bf83b8870b0e141c186c290ab011c1478477015521360d587cc9097210c40685ae8cd31b8432f4311808a065c334430986121ad4188478b8f16497c1a5410580fa0412424c081245d211e0709206907f01f491a48358dde43c23e4c07d0f9120be00490b490530fb4872406b80a601aa300c6c70c01025603e8094849f0204127415980fe05620aec07f02b90f1e02c83c6812301f40484435810610d2112c057044904b602a812c8867020c219409380fa024a04bc07d012d13c636484f089eb1b2427a44f38d9213ca277c6c909dd13b636484ec8c071b1c30145fd8d8e17f22ffc6c70bfd208e42a8846902f215441147f590aa1fd23ccc8550f311e0642a87808eb321543ac480f90aa205a3eac8650fa91e4643287908ed321943b4400d909a00323e6c85d23851c5e42e87168f7321743e647a58f721e923cac7b90f291e163dc87848edf1ee43b7475d8f721d72406c80f1019200e40788028fdb203c3f647db901e1f6a3b6c80f0ed9209641f882e903f20fc41247d9907e1f6240cc83f10311e9e43887a6900b21c441447e390e2207a3dbc7b70fc51ea640287a88f5720d43d54777906a1dda3ddc85f0f751be643686f8908721ac37c47d590c61be23e7c8610df11f1643486f88f83219c37c46ad90961ab23d6c8490d591e9e42186ac867b1e9c19e47ab8f560cf23d4c7ad06791c7e3d4833c801b1c7c00647178e2e00323dac10100aa462a3d9c05f228d1ec604490fa8f5f022487e443f811610fa057c085015d02ae04280aa8457017c115444181161102222c08b088908ce02f8232845f017c117422d80be08b2118c05f04610986044826084b3022412c425b8112096a12ec08904b91e4e04490a284bf022412f43318dde0cc22a9c6ed0aa5155637685548aaf1bb42ab45518dda15421e8c06107a104e602e813880ef016c03b40a9810a02a2053c085014d02b604280ac82670174099407380b601ca199c6ef06650cbe377832e8f0f021c8434171810e05c20b7c08702dd05d604381748ab31bb42ac43d380c20f4a1eac06107a91df61c390d88ecb03d4863476380be42123b0c00919111d7e0048c868eaf00246404755801231fa3a9c00918f11d3e0048c748e9b0024639474b801231b23a4c00918f91cf634487068e6b05040e84725836a474a09ac05d02691c8641f87928d37017408481348cd303ac04280a9014e12ac0f246678e2a425a30fc68d052504c6084805d243204c2255c7152131111e3468478885f172c2e98706884f06e42e081e487af01841eb43c1900a1ed2125c70306dd05de3db87d4820f02c4059c359000d01be39d800b90ba1d7a003c00701661bec1b9800b00be001c8aa80870dda1aec35786ef00de06cc0bb8027228e0d94186406f8df60dc4005805f000e0c548a38015004e44cc05c806f001600240838c8c849300a41dd41e7810e06fc17e4107884e054a005c007001602ce0d991748163002463d400b80160024125400b800e482c005407180b6467a005d155010e002463a8c8318e231b415381a305e23234041805700121bbc157921b190a02c424380b30e9621343be800b044a079c0f5826118ed002e1578248800f001c0058cdf05721a4c3178cdc801701c4003800b001231f4078810680e3002c03880f1000e041e02f919e80e310bc19280710016056c00386fb06de0f0400a923b020e03ac042800918f2017c37686fd0dde0ae41e081ef18e60a4c13280a715da075c86b90b4878300241e08c810572017c11582ff23ea31b427e8c88820f002463c8c830dfe1bb437e86ef052a31ac0838269216e2bd4576847f0ccd10be00580072476017c004921f18ed01c600580072476017c37e80f7085e111c03880f705560b2a223c05f008244da217c00906ca31ea213c2ab0c5e1a4a005c6fb00160dca1e7c1ef04310d1605c82c1817a1682005c0070582002c00382ab23e9054e0048c8a8017001c91d91931942002c6b08d670a7e344c6b3848f001231f40798ce92476017c90d83c11ac6054c6af834500b20df4059874910be1f3c219844b1aba010c037400b800e002c160c2c102b5002e003923b24360b0400543c18946364a160c1c701e60aac91d805f0dfa0b2c038d163052d002e0048c77064a01c2003c427000e002c6658ccf001231bc21882351991093604490a4800f002c00384271a2234e40048c7d0862452a003c00b000e109c0048c8d1a8e10c468f82351a0d001e37e800b000e022415a86ef04ba09840f88299003a005412691cf0dde0ad4044826103e2))) (q (ReplayFast.packedGroup 6 0x21c0cd81e11176269c4c3851d010a0224299812b1cca3abc1358ec69ccf021404480871cce3c1c1348f08a2ff0bac8bdc0850112021c148829706ca45de382819aa2eb179c2ff46258c4a1b0a3d1c7c50e521a7a195c67b048e0cac33688250f4545ce3e288190bf945b6412866ca2d7084c14b4d019a0219b242dc2f510b61b5a437c86f0e1507fe19b81fea2cb19d434088eaa2c719f433a89ae8e4f1c9c43a515385160b2a8a8c2f50daa216e396885a968705445a18328a29f19ec48b514d89aa11fa8a5c03100d648cc3e451479202146c485513b804202fc09c51378e521f12683cd070f8144166b384eca1ff1b1467850fd856207dc11650fb855643920ffc67b048e1f3c3ce832683fb07f40ff86c2a1e31ff440485b0a1d7020414e9212a1cb07bc11650d98b82167a86bc083091e1f326cdc0d901c6366a867c04501da09fc05544678aee119c38350c781ee42fe0dc80d0a017402c1f49024a17b128c1ea50b7892a134285ac029023d429e33e89b492bb427436b46018bce18024a2d0a7128a0e6c4ae50a7873a0e5c4a550a58d42428e3948856a12f48442a1508784723aea842c031089e024a835c80d1085415e04482b301a1414e15b822a9fcf013c0164fd78be63c6e36786c29dc30b24346809d05293a6e30c86890d1602ba74cc0cf017a08b400a80729cd306ec08881389b2f19b46c9c33f04860cba6c7c80310f21c226c4c28d1b0f03b40554d83848e3f5a6c0c37103321c1a6bfc34d05b60cba2c5c58b0e1135f61a18d61a24e1b526afc2ad06ad26de4db83749a7b1bdc4d5858519d7345c3f24ce18dee1614459880b067e33824dbc2fd0bc1202e37b8505101526d62f285fe9357136c28284ee933b188c3f188129167136c459498f8b0a24de90085b11197203443c48b38a0a480427787e910e909e6085816e830f01f403f88b3136e09e446589371ac220cc412876f10ee1c4c18d818703920dc44bfc33f0e1524de13c88cb0ada25fa13cc279126e26724b0c6af0e0d09e613c898f00fe020c040855d1a2a357c4004937916626dc13c898f0e2601fc04181e112fe16242a3880310f21c3418d88e7867e0dc213cc8b3136e1bb42ba8d73116626dc03e80810ce609e44d5868b1a7a239c4198795058609dc13a8337040624dc18d90dc84f319cc041808104f21a344da896119ee20c43ed8d7d010601f422e839d12fd09e645989b711ce09e419b893719cf0c6c0b382d50f5f20d486e427991ce1b1c3398ce719d6258413c87951afa1be213cc8e70e0219cc45989b700fe01f4040827904ee080c15e831b05da0dd41b790dd05ae065c0c787af1cd1339e36387010ce622cc4db807d010220cc41287950f8a09dc67382bd133a078418d83749afb15ac4bf4d7b8fce136c2774d778bfa35d6407882c9abf20946af43bd9ace13d21d9c3b3002e0ef26b9c7130e0d35c607780aa9adf01242348381076935ae35f86189acf1fb44214d638e221c1a6b0c0830102357e67b89b49abb160c2ae85b099d319dc6744d5582ce24e26a7c7e7102a17f435484ec9a7b020c04086731a7919be33d87cf100a19ba6a3c7150bad35163e288250ce13486402878e916722cc69086f31a8a26ac6a38d4d90a21b526a3d15f1a8d3516690897f0ad625842b2899d1a8a263c6a5c6891a7135262bf870c916722cc4bf4d4799d226d26a2cd210abe25fa459c523116534ee42986d69a4334844c7897f1166148c6854d219a76348469c899c9a8715fc2a94d3b8e0234ec690899d0ae2020c04089b50cde20b4412915f10a621dc41c87090afe1a7c36a84a90a06175a6a0c5091a7f344c2774d3d8cde26d269dcd21133a19cc69cc5710dda336269ac71503c20dc2698c33f066134b62ba8d269a5320242d74d2782ce154a690cd210a5222ca690c5851a35347e2f8802c9a371b5468cc84f1a2f42243844d158b061512689c7ed1a23216436a4d0b80fe020c2a38d0989ba1ffc683c7e909dd34162b9873c88b712d433f845a9a0717c42f7802c9a0320143e74cff895216ba67ec51b09dd33ee041808119ef19d433745478abe151a0efc1df03b2034267ac6730e0d33c689786d499df0b541974ced83e2096a675c689136a26ac674c0830102336a673c673010601f404086f70ace2584346868911ce26d44d585e70ce220cc3ca8ce5840e09e2671c853105933860e4837099bb214c36a4cdb8bce19c266cc7150e0d151e26e854699ab0acc19691fe99a715ec88280d1010a066a668c5730aad333e1bf83f521c51eb6311881f0f59332e02480a88357332c0d381aa9997332c74c81af1e35332e0d681a903623a6a0d5c1ab03523b820abc1b901f2055a664d21307820d2a663c0d908a600e404a4155806a0f7c1e3815500d533166618fed07d63f9a661c3df07ca3fa2660c03d015132ee24c869499731a3424045df817a02ec34b45d98bbe1c0c2ec4cb5855a0b2a08bc11705aa05ba658c0f3008642fa657c10b0366063c0b74c6986fe31a2656c0db0072115c04a4cab82de05cc08c855099530b2c06784d0994f173c3834415882a01da652c109194307040994c9f838a167a334c4130cd1327607d82ca9937125c2cf463d8c7a122c24890528c7b41ac24490568c6f00a4086810f07ae18dc31e86c2992f04240994c958a761682649c3652322) (q (ReplayFast.packedGroup 6 0x77e0ef892c93331f14412866a90032094400497580ba04cc01080d092db1bbc3834941807e01d249dc5e70bf924b62bc85dc925706dc82b490f8cea160c48786a9124f20ac33549138e3a0aec349490f8b06363c45a49018d5213ba459c5651165236619d88d891f71c14479c19b008a02aa475c5ed12d92366343808f0f8a1f6422f48c38cfa179c6bb866a916b15742c185408e8717a4335426d8d1a029414a4249874e0ebc01640c180260922008c0190022244c3a1890f0182179433e80850112429c2fe8203052e1a3447d839d1201030613680110e86243c33e8713102a20e445d80c1017e0d5c44bc36f11030af43504743a2d60062214d0111c460f7c80e4011a27622ec21488b50182004405f8089010e04ac7628e97064a0d5c768442b9bda3e7c1ef8fa0885322ec06080230456030c060869504463eb2136c01904da45ac32c426d818222ec0618695206d048e407883a80cf1b2c012c7130dc9004649d801922d624d433e81230406225c4798263117644ec04280890bce17fc40e8785002211243468295057a08f4120821f0436019c0128ec51cbe48a43a187c8804b225c09588f2802300648b58935227622ec479889700220094491892707760e740958ed28247225c44088f3003222ec89d80c1016a022c042807b002202240118087052e1c14346822b219a248c49d812305da1b042ab892b085a3e8c11b8e1882473dbc7aa8e6d1d5237742158429043e086c093812301aa00c438d4019803223ac4a088bb0dae230c36288d9231a21443ea88d9018202d4042808905960b0c73c826d1f95230e4ba892d12f6230c2b6892692eb159449346658fe213fa00cc01912f63b1a331c56d2219006600c88eb11de269c3328663130d25b632886128cc726fc2b286c90cc525661118f9092ab185435f82ec922f01a470a490b840e180a482c4b30d3d23ae38988bb018202fc05a835705960dba472c08b010e15d42aa48d591aa398c2258e6091ab113c2298ee6918304ac76d466591aa19944858901229e0cdc2b288c091c741ac2d848c18d92359c4d546658032247445d88e312f623040a8866511a9238e38988bb0186030405f808b010e24142b885550aae0d5c35986e721b20dc246fc57f119b345c3e746658112021c7868247122d198e16788cc8033198c00c88bb0cca3b1a46ed0890e1523361a181fe915b17f4451c6a909e519964bd808b011219942bd857512b226244d08247085a3f42448c7ed09d919964bd8975115a3d74332488b8ad633c2356c7ed0d59199636c89888033198c33288bb11221b140458087119a00642ad85650aba228c4b690b10aaa155c427857f09b21fc488140198b460cdc00c888b0a362372445c88b1ea523760e483370d8a022c0428d11101a16d425486d510a21f5433986871cce22762bd847e8033168c19b80c3018202fc00c808719a622743438f571ea5233645d88910186030405f808906ae1a5c1a18d83119922462d183370d8a453c46091471202159442187ed101a22442b28085010e237c0e4819b0aea237246fc565011602142da85b10afe237c2bd857511f6241426e895509d9237e2b2808b010e155446ed1871209199633286630ad20cdc362912f111719ec4c046658cc6146c2b483370d8a1b5442891650fa9198e45d899911aa237c8c988bd0ada0ce4167866311ca1c5444588df067215b436288dd23461992445c8e50ada0ce4362857719ea19963ea885111161b52331c6c50116022428d86d510a21f548d188dd11c6211447586630cca3f42471c08b010e136426e8cd111c5464e4bd91a511c945fe3f384ee92ab115c2258e829177266418d88bb12aa464c8bf88d5235222f48d891af11ca1c5467a88df067215b48dc81510d8a46ca8dcc08b010e238c2aa857f0a1235f28d7c56911be146c8d751b1a362237a8d9c6f90f4a47e28d8d1b11117148c44551b18ab646be689910d111546a64bd88e511be46962b2851b0daa214442c87e7101a46a40e485b1111615fc8d285650116021c2aa918711c546a60428087033646962ba917b11c5468e33c88eaa2d70214044868b22d5464e4aa88d922ff45fc7634955863622ec4aa8ec712f624b48c98851233e249a4bdc085010e25ea8cfc7e7232b15944d5512fa25e464e28786d4a31b19ec49d518b8a1233c263dc0b518f5423636283432119255689d831b117625547634f658ad2377a7aec0c3017e022c043859f0aa9377e36291409333030405f808b06ae001a4aac085010e25544bdc57903c2066a4aac0b500224334060802304560cdc06180bf0032022c0438955113a15ec66982eb06ca0d6c1b480070e0e19cc344897b1eae242c6ef899892f70304011822b120225ec6efc2071bbd3d5e2b28f5692ab255434383370d8a3d4c7ab88ad0a4633c27abc6c50a3633c27a9c6c5114625d489790b092ab15ac2b38974913b0cdc362889d12b242c44298e670f8215944aa4e678cf6258a6efc0891cce3d4c1928f571bbe08e47b24f539eba3a941788f52a31310b42a051878a3a45ee26e84eea21b136c28584ee917744ec4a088bb1d8d3c262b6812b0a163c1e27f910d09dd3b1e0108011023d22ee175917b11de3b1c2ad857b0aea15e44c3896b1326269c3648f0709ba13bc28e88ba9e0f1a1c19b8d669d8f24748bd88ef010a) (ReplayFast.packedGroup 6 0x31c00e825b0d1619827dcc05b0e0e054c7dc8f871f621c1a7dcc05b0e0e1d5443191d89f63032402d801f24a6041a7c3c05b0ea61c1a7bec53700b6386c72486e107b214d24bcc94512a60e644bc4f7b8abe45ea7bcc05b0a6e018402e8db91c2e38fc3708ef102563de448c805b00c20c5470b4f798a06346a778c8b71a33346436b45378a563bc429b4f4b819202dc23184d09de30f7c1f4839300120f6406480b700c201747bc85bd0ba217242e78ef11e9604ec44f87070736134434488ae9ef3018402f888d1f6a3c3617582371ef9238e1ec806100be0f8c80d8fa110c63c3229bc52b0a6e16fc2de800907b2018400f800f1ef21cf447190089ef314ac29b85bd0b7e16dc00483d900c2017c17587071f023dec1f18faf046e3de27bdc05f1f6208dc7bd4f81803e003c1dc868907691cf61dc83b50d1226a229bc06100be14dc80c8fb905d608dc7c0453787b20f8c29b85c90b9e002406480b70e7a414480686e10e0e3be626886890cc11cf6004801f001e0ee439e83b48a6f017c8258fc120e6218c11b8f868a5714dc8a783d90192031429583e30b3e3be2295c0c9018a016c295859f1c954596175894ca29f149c8b284a900ca268c030805b12e2147c8c9914f2275464e1ec8538a2cb019478291648a57149c032852aa2cb0f64030805f00b640547da8e390a723cd28a7ce3b202e3cd617582371e6944ee030805f1f6e44ec7da4f359efe0fb47be48a9a0be0fb4832452b915214ac4d14f0587b239e2293c5a30a4d192e2f386770bfd149e32583d9019202dc26a85269d7b17b430a49a98036003c856811e8a4f12e4032805b0a6e149c722494d8cc2197c2f686189223031c05b86610d160b2a325c5370c9522c62f285fc8c97192c1f288b109720f6406480b700be1354485cfbf05d608dc7c2464b80ca149c25c83d9019202dc03084d520b5191e32586b10c8d23f60d08f04916314dc25c83d9019202dc458806109720f6406480b707ca135480a48c99da604ec79a48b189aa4092446d01507be4022431c01f001e218a293c5250a4e22da29bc3d90a6d21fe34680a5090514de03285368d2b04ac1118eb48b67016c7104065863601944584221806a01ac1d187bb0e650876342890a80cb01942d980c9018e017c10e865304421a547d6422180ca451c446421da29e2262032d14722ca01944648ebd0a6216cc4a68ebd0dc2194c20688fd1fa212ec25789a9232621fc4888221043a017402d80511b6a38540948125073e0e5438d519380ba016c8c6c12b1b6923262d9916500ca253475e86e10e2614c432988fd1fa212d400489a9047208dc33e88c91222429c83dc81512bf20e435048c989b6031c05b805d02563c241118ec91d5223244af82cb051642b2471c3e307d24012032cebd22ca1b8402f805b00ca37b2037c67d11c5019683d80c9018a166429d8ebd22ca14c4206805f0dc216cc02e8eb501c2031405b805f02763e7c0328f2d03ca063c0cb81791e1639c46338101034e01bc0ac5165863622c64589032a2b31b3418c8024a0d71a2c3834ebd8b6612a4030805d00b63af48ac912520d6108444c88f7116204ac77d506ba2b245948358898a2cb449475e805f0ca641ac44688b11f8541d611b823920ea0d947b4506b863641aa8accebd0b6622c48ac4f499e92453a8acc06100b6392c1f190629e93018402e83e31dde04ec7a4514f897222a275ec06100be451c389831b0dce41ac45886cb12fa223475e84fb1f71451e36683171ed92536327894d09723f420aac37902a944ee030805f00b60f841f68df0929b193c32a894c9353243411189a8a25f08d411b8e0ea0eb017402d8f279d5e379c09d8f269e5f017c02e805b1bea3c0675d813b1e5d25f64be85110a2a25224bec8a90a1a226247ec97d044623f22d9c31b0b653af602f805d1d7a41d43298f00a0eb22342888fd1920e088c4cd488d9fa222322d9c5b3116241d277cc05d00c2032405b84d520de3be427d905ca0eb0174030902d203213ec76d506b8192031402e906b20ea04fc2cf8edaa0eb0324062859f205941ae06480c500b6167c70f4f3b9c3a04f46da45b38b6622c606480c50b3d225609d8f3a8b6716cc18d912e8b6716cc06280c90b3e22c402e9075063641ac44a88c1122141ee02f831b1f5141d606480c70c3a1a6483d48b18dc2104c81345b38192031c06285b31162187489d84130d32167c83a513b8b660314064859f0dc244be73c9026916316cc37080c9018a02dc458865309aa167c8134d279a2e201a44ac0c9018e018402f86cb0d2e192a2d9c5030192031c06288a9063641ac4468713004a1acc35a859f0b660cfc1ab870d10f220342d7855b0aba15a44528d27110516ce45480c5016e3ffc1a1889506620dc40a581c903ca16cc0b38809114a43663fe922ca0d71b340124ee79dce440a7e8c22311613f2e2ba87069ec708e411b8f62929b23dc111894c9edf1a2c1098d6b9ad60bb27b6c05f00ba0b4c1874f538bda1922786c06100b6385c11b8f6c9dcf1fc44034e79819202dc26a4e67883201da731c0150455360e35e86c1040126860dd8132807b00f44d04d7780864562688c487089610cc1d087bd0fa10f4625183d0887f0e0421f4cf583f608aa4d5c35b065d08961518224934f064c13c49a181d201ca122c2450335))))) (q (q (q (ReplayFast.packedGroup 6 0x454c7c1446784b216e41f4846d07b21b8448884670dbf032405b8ef888cf018423346dd84e202522dcc46d003e09641ec8061200a16e482245c38e2a177229bc6e1232511b600f83df007613f402f805d1da63adc17582371d55007e1ec801f001e0ed4236825907b2007c0078f8107720bac29b86150b731b8429a45378d6e369436f853488db14dc1ec846d00b602c412c80c9016e13543aa8ca68b67174473c453780b60f6402f85371c363e948148863046e3dc229bc03b0a6e0f64236805b016209642bf83e30b66170c2dc85dd0dba14d22dcc05b01623e042dc87068a6f018429b90148b87007c00783b51b4a174c2dcc6dd0a7114de02d806111c6385a236c3d900b602c4381873c84b3096400d800f0a6e11b2267c01b001e047a236c2590dfe1c141ec846d019202dc2678703135111b601d80610b8616e42368f35227516e627b805f0b720f8c485497d8036003c29bc579023d119e11c8fea84b3096401d805d08ce14dc1f2897d198608e47664cc3807613f429b497d80be017427e8eba8a6f00ec030805f00ba14dc7db84f91d7114de12c846700c2017429b82391d9514de01d825900c214dc27c8fec8a6f08e4233452784723f82233c03b00c2017402d84670a6e38ea233c03b00c2017402d84f708cd096601d806100ba016c293825900c201744be901709f23b524bec05d07ca13f476c45c380c2170c4be83e507c640924bed01707da4052293c03b06ce149a391d04507d64192295c3df07ca413a293c57f06ca176c29343b787ca0eda293c3d91cf2149c295897d0b73017402d853789fa36f2295c05d07c60f9427e8ef68a4f0f6473c806108da25f47a4905a88db018402e805b1c76119e27c8db8876f0f8c838403b87b214ac29b803b0e2a0edc1f183df07ca11b42338527204a0d942f0452787b20f8c1ef83e508da1c5400480c9018e02dc6e984d088db1c8c82685b92091119e01d83b70a5614dc38a846707ca0f7c00483d90192031c05b805f00ba014400e87070eaa41347748fb3198617147a580df053e3d0c2689047034211243468473091a096c7468dbf1fb1119e1f283e300be3efc11c8ff0876f14ac29b803b0e2a0184236913b076e0fb47869014876f44ec03088a900120f6402e8051003e003c80b8eef20b60fa407090410e460bac2f08f7f00661c1c3058365076e3fb422484670d1a11dc14f90551d1e121c6cf446d807614dc030846d00be3edc80b82370a4d1d5606480b70ea911b601d83eb0a5614dc23685b90e2a00241ec80c9018e02dc03084d11b5637346628dd3a1860b2a6e6c06100be08e47d74dbf806237326d5c0b707b20324268852b0a6e00ec23685b90e2a11bc6cdc0090e0d11b638a800907b2032405b806120c60fac1f6904320ba11b46d5452785d63dfa01dc5370a560f64030805b1b7e149c01d85c31b3638ec89d8e391c7e0f9c714871500b601841758de30e4601746dc8e3900a2007c00785e10e0e182c1b283b71c16112423384770d1a039c14f8e371b4e121c01b8d9f84e2374c0824d9b8b86016c1ec805f1b3637d472283db1c5e1c8c1758de70e2a17841b28d9e9ba704a44444d9f846a383a6cdc05b00ba0f8427d8dba90fb449c36b473d803e003c39e4723803e003c2bb83b48b87018402d8e171c3a0f8470d403b8a6e018402e805b0076096670b8db509f6387201dc3d9019202dc268852b0a6e36fc12c82eb089217142e185b90a4e0f6406380b700c2017402d8051003a1c8c71d8dbd1ba6379c71781a100761c1c7a5868d08e63904165825b1b5212347078deb01ae3754082472385d6170c2dc85270e4642e402d80611bc6017c6f880c7016e1a3416582351c151c8e06380b700be016c1ee8def1bc21c1c34682cb046a3822293c0c9018a469a12cc46f08e21184224852b0a6e36fc2e285c30b72149c175896d04b242e402d8fb10ea5096615e82991bee016c6cd80c700c20174028801d04b221f46cf8deb1c06378c6d78de71b8a37940d08dff091a1c8a701c05f00ba016c01b80950e821ddc11a8df51b8e36c46ffc13d034207526f5c05f00b60a7c14e8dea9b3f016c02f8d9d046a367a6fbc0c700b6007413182591baa36741328da09bab09a41388dd89b7f0f64030805b1c9638f41f083dd1c8e38c423687151b7d11b600f800f08da0ed26dfc05b00c238f472583dd1c620f84723876107b2032405b8dab8e0e1d5623784d08a6f14ac1ec805b0a6e1d542de85d10b92173c70f8dd51ca2016c3b086e11b56384448887069b57017402d8dbf0342038c06480b709a2016c3b08da51c621c1c224805b00be37dc14f80611c7a031c028801d1e961a342398e4304b636ac2468e030072373613481048eab14dc29583d900b6007c0078f790eaa1d8472383db1c620ed47c0871513511d5629585371ef20f642e085b70b7e3df41ed805b003e003c6e6875501621cf470a4dcd80be016c00f800f0e9e1cf46f74da59f0226a23aac0c9003e003c6e68da50eaa0ed44d492531f62001c67c8f868eab016c3aa87069b4b02dc02d800f1f0238cc37086610d121a2c30680ab1bc200dc6d24dcd80ba016c7dc8f811c6636dc6e681a101ca1b84244805b00a23f046ff808105461f3439d8661019202dc02d801f001e1a24345860d015611046f08da51c5609ac22780949f83) (ReplayFast.packedGroup 6 0x2a8e55190b1153e159c55750b18ad215bc5fa4aa38ad615942b68aa2a0e72adc2b78bfca0bb124c2ee50558cf219dc60a5051a13a1b52825c7ed09e941166a78d4ca0870e3c2fb501989ce05b42a9501589261102809c50518a5402e1c3849b08813fbe20d804308413fae2f3867703ea17fa4ccc5e70cee26627f0c365219a02c27efc15118993f6624984d49f9f054454c4fc1919616ba7ddd24f0926120a7dcc82d101e24ea4a8c01f12a1253e00f894e9f6f009c0148261019e493a786c0cb019a3c327dac7fd1a513ec633e8cf09f5f052c0cd4f8789721a7a7c1c4c701a1336e33b8cda9f03057c0cd4f7d90a21f9c67e4f7989aa03e40cd4f7189521a7a7b3c5e9108a38f27a5c4f31e931fb440d4f43893e0ad47864f37a152151a79ac38f0702184a786c2610056493a6e7cdcf19993c261d588ea83770c34088c1bb022205c2782d0832226465277cc0f909a9342628c8d091169359e6b384f29dd3457c76ac8390d3d3b2e85386a1046a188a75cc12b1dbd3ade0959114916b137445a4eab98b2160c62649c7938e3a3e8058e1c900f44444034e818b12230273cc1b306e5399e68984f49ca3146c27a4e4985920a6226bc4d70da9208e1e186208ce3208c41686709c8f07c430c4e4387561862720ccf71c7f209443b870a842b0ec410a86189c7b214436b4e378cfa377a718c5e7213d38ae6ba85fe9c37146428d8bf0918b007c4624ce399c633da709c01f128d35163638d449c2312e43524e0d83ee0ac413049a9844626a26cfd2270e15351633b85e71a89344633e8c5e848b15e412248d98ade236239ac37b1a210cae19b832a8e47037439a4637894618da36ec3391b3d00de01b86dc8a5714ac3914e098abe461a633c0db18cd378626d8f089a2b157468a4c8181b63202424c2a5109120fe018883e9a1715d47044cdf83f23782653c487194d170e0df85c290ff15ec43f4cd7836a04ca300c6770c01268608889a0999b19d43a14cbf8abe342a436c0ef10d91f2606a87c88ec31c44862475780fe020c66b8081199a32fc66f41738dda1bbc0ba802902e6033492781bd000d1cf6062805b00c21d5c37680c90e7a16843b04e0b8d8a42c23c9c2b10f2511ae23582871c0202ac00a801704b6033c2204e0982ce1552701c1670aa61b0419a4e01817602f412d802b088137967008de504723d9a700c235046e3832667c4a1199d37fe25a85ae9bf30cb41b94df7857a0dca6f9c1e112591b8e32786e50dc6191432182b705f6128466786171be307bc1154defa13609da6f5c2070d0a26d26f1c2ab0461378617c822e9bab07bc1174dd38cfa17f26e7cce30da9373635290a30da936fe16a8330844b07ac1124aa18abe2a826ddc6750cfe19f46094db78d022c62280c50909b61402550c56d0ad62a82660c9cb138e147c4eb48a98d9e17b43214829866a09f441a43b7876e39244148e4c876f0edc45440e981d233026d5c03f2195369e0f882189b4b06fc13c4d9f8ac644a26cdc6c3070a33162fa802c99870dfc6324ca786f6112c21947b1866a0d5a1e8c62d07a11a4e0fb87b081e303c473346918d22033c34949a98e1621d43cc881705e61aac311499d8bca267485349798092029a4b8c50b0a22145c616491199b20792079c0f31ccd242e34185fc915f14242878970911b1a0c84f48638192031c34b47558abe137427646df8cfa1a7a2e7cdf91c2608d46f445998a7616622e1c54d02e116ce914878d21d514de27486c288db1a248564467867e21f2188c77703a909662e785c90e0d00ee10988ae803f0f6406480b700761354233801f00c2016c12c8e171c2a0f6c70d4259803e119c14f803b0a6e096214fc06100b638fc71983db1c9100ee233801f04b200ec06380c500c2017402d8051003a11b42d985c30dbe1d5c7148dcf1b7217440d78e390622122c6d3803901b6115c1b28e0b053e0414131826904b6380236fc05b0eaa17446eb86e10b9e1cf44be83d90e0e15fc36f475589fa1d522e1c5b308ce007c12c806100b6385c70a8dcb07b6174470d45b388ce00ec2d9805b00c2385c02e84fd1b6916ce2368467003e096401d83d900c2016c4be85b31c7e018402d8e2910c6369c01c80d70eae06940e4857f0b86173c44648638dc2016c0308757039215fc43185dd11c71c048b248638b9e218c383488d8e0e032406380b700c2016c028801d09a21124346846304b638dc700848f0546041413482cb1c1516ce12c801f08ce00ec27e85b290c7032405b847309a11d5602e805b1b6e0f6c6dd474b87b225e239ec05d00b613f43a546df8e021c1436f85dc8b731b54851869e8b670f6402e805b0e9636dc1ed8dbb1b8217242e786e10b6511b6233801f04b20f64030805f00b637c46f68def07b637cc6fc85c90b9e1b8402d805f0e9e16ca233c25907b2018402f800908da16e41f484671f423ed47dd86e11cf21cf42e785b38dbe1c1a233c25908ce16cc3aa85cf0b92366a3aacf050b67119c2dc83e908da007c12c83d900c2405482f82eb0b651cf600d800f023e15e429c45b38dc22532233c4670b7200d41f4846d003e096401d83d90192031c05b806100ba014400e888d1daa3d2c2d981af09a2404c79b84490d1a11cc24780dd04b63a047e782a3020a09a41658fde88cf11b423380c7016e018411c82371fde)) (q (ReplayFast.packedGroup 6 0x4ac3488e691dbd345628c829f1a2a48e43448f090e262c8c70d8c4a9a2b14649258d15180e3e1c5914d15a49634545888bf31f0f0b0c25a92d30d45345616a871306360bb441a818f06e2149619f88b28a330a7c28c85250d123c2468a8b2b18ae386e16a867b1c230b0c3508839258a20da68ac7132471149628c92950a4a303c943842d1a29149694882d50a4a4aa268ac5892469149626e82d5053e195494a871306360bb48688835031e140c1b884ef067e23743f24519853e146491c8713244e1a241d5857b0b06147e487842525563dc423c45198a324b2c28c85830aba243c2168a2b0a3a45fc8cc4519853e19548d3871305aa0c6c17690d1106a063c281814b06e20cfc2ae85830e1a21cc43a87fd22fe1fd468a842d257512c624e8442853f4b0428c829f096230fc6118be51642386c36a88570e52495470844b1853e14642588be91856157c26e851f1a7d12c62ae858325921e6c5ee429f8a324b0461c8bf1189a31642b2829f0b0612c228cc51925aa14945f08b1d183a19ec28f92d895f70b0c35045258a4a2bea708c2c31c21149692a85250daa215c3948f8695f72bec5eb867b0a364b6636a82c321494b5e25a85b8a5ab14649608b2317ce310433d8f8725a7161495552cf8926110a966c4b5100f0b0c6e645198a32201c34492cd0cea4b3c968d28f16254b3e96786750af6147c66e87ff107644e434f86d5067e12a44288dbf0fce052c3aa92670a8d4b3e33a928f15f94b362ae8583259236dc3cd92ad15f1201e16a9295100e4a4496692a996264aa45fa52cda5224b3428f8cdd1076147c95783971a261d52957d2af0d414b3694882d517a22bf4954c42d1a130b0c95486a0900f160c3cd92c924ae2f3a28cd2c1244e146459582c30d4216249554519a44e160c96684b921f10a7e2ae92390d1215ec16a8519053e342421288070726183c3aa90dd0fca0d748888dbf029648aa403c5830aba253423c88350952052c2d78807245534262ae8d08a59b489c58092ad85864ab2965d25717f94b262c185650a3633743ff8875258f48ac386928b82960cfc6df5267884a0e4c23c429f8a32160c2b282d5023a49f4945814b24561ffc3fe87e910121d542d7839307d212a4309829f24cd12c62588c1aa2ff13748bf52c5a2be42246cb52c1a5821c4c37782d506360bb441a860d032a1c1a961d1110a854b06389831b223b14c437544b1872e12c428c911d0ea94afe3ff87e90ea921064068840a57b160c38452bb96aa440c51052b996d228d4881c4e30b02440a95bc4b50d454ad61248612a5670bec19752b1875e185a957c2c3160d4ab635092ab9a2e20da954c839106e457c844914f19ed4a9e3808374a54b159442552a3893a1102950c39721e94a7e0f8925ca53b17b430b51af848646ba94dc44f0d454a568dc9294a5330aa41b9509189ba424294bc01500560ed294ad2950ace15745f9529597ea158460e5113a22648aa945d28b106a185278dc5ed1e354a4e5e7856717b1492e92586790cf62c12915c4dd24554a4694886790cf62c1a948cc0d0d0e2ca2933c5f10bde499a6dbc6751b6d02862bd8689002e02841d88fbaa51f0b0c922528d9a2613c2945c6bf0be247fa944c5650abe3102943cc4109ba30b2920c0bf24814a1624b9283887211e293dc49d0b3d4536042808b016a030c8a64899803e226293cd27b0a0a143c93c4e518aca394293fc2e1065d49ee93f850924f54a062ae8c24a4ff30b42898bd8a4fb021c01191fea4f7141c5f545279f4e149c70e52798a1a2f7a93bd127069a057c93ac13306113ed691685811f6949ce2f4866ca4db0cc4199808905c149ae28889eaa4d3021c0448332a4cf0b84016926582c647fa931c5170a26285a170c2e105c600b2930c5f104013eee7dd8480a4bb0aa412d5257885a243a907c675241d365e2f48d970e15495633a86811641489e33a9226a4a3494433c867b161d494659a868718353f067e08708a4972c843438c04a49310b4850870b0cd6090c19f86a90666052c849497f848642244bf832ea48b429436b52438946438a920c0cb038a442a91ec6891e1148e634491caa46f16142878d1aa46b363c2a052338b121c22918c7e9107548be8b4841ea44f1a0459a521f8aca1574611521b8b0a44b290bc5690ace2aa290ac3810889483e33f8681161948363fa87fea40f1a0433e8b2ca40b1b3c2fa86c2a3ff0cd419882b304b547f612b8296a3ef0e4c3004d318e1a052c6984c21984215845fc51f19c7e1d0a723ce4704b547b6588855d162547ae8f5855d0ac62aba8f5cc1d0ad22ab24aec67712ba24ea415c82b0e8547a634287d4912324ec448881a957315b455c512b8af644aa8f0c6b5045619328ecc39d07362f4a723c5f11c8d473e2af8565187d2ae62af85651571472e37790aca38f137488251c3873a353a8ddc207213d46e62af856b0aca2ffa8d8c0eb014d46be1668334a353412c40d51a785b635fc1a686cd06321a4c18551a58b0a1c228d1c56b0f8929de2b28a76a3271f8c42751878bca427a68fc61b0c2a0ec468f517b8d9e0c3a882c6c922090636046818ca29f364c385513b82561fbc3ae8142a253011c0574e038aea380a862c6772189449e16d834d066143ae87586850d062c32875cb2d0d0e304a862c67b0cf22c22858c4d909dd) (q (ReplayFast.packedGroup 6 0x3a0626e8e0b8b1234c2700cce7163919960b3857506620cd419f82430cc9373e01582188ff31fe427f4d3190a2213c3fe8d15a11234c42a14cf18486457c9484ce78cee3ada66dc5e70cee46ea470d0510bfd1c7e84592008ccb1b54428884f22be422466d870d084a15fc2aa46018cca213a006c5250c02159428d92c91a2a00345908a3f1c1621443f386850a3615941038901213d137e33b8ce6801b159428d8d15259205e418e867719e2339c36a88511fd6457c6a784df09c233a41cf820711c21c7c102800c9a2b059c198833f0daa214442787e7211213bc84e870c8c0314943008dcf184628d42c18d149b9f180474085251c0214a46e74e018bce3a048dd89e09b9f1b5442790891d6e4af458846018a4a059c1988335106a47fc19f82b321ba0074700835106b6143c66986d50872213c68590891a91149614f81950c0230cc6298525188e4aec52745258c02065414f8c530a4a30ca300d175032a49dc62c8b2b255a06545958c5905aa059c2ba8dbf066a20d419f90dd1b9e081c16192af0c014ab69448266a4ef06548ba8525255a27ac95d8b22a1b30b5486c9276a55b45d42928195255a313452a92bba5761f9470452c18586090295dc5830aca422488892c6a55b45d42b282668a4b059c2928dbea4571a1433b8b34a37f15942c1922b24221c32397c72f0fc945d60ca8c2d22ea46fc61252779afe0c543499276a37f160c61c85e716363a048df833f19de090c38491610cd946fe2c1855d0d8e4abc8df517585aa06544c18c3916363a040b38dbf066a20d41a8834f21ba0d6c6e7820719a610e4685857f212142762bf84d91a5941fe90e84bc9fd7146c2b28d3e84cf1a1436382670faa1f3c7f58839100a1a8413292909f733ee49484eb7840e339a2d9c29d0b653a0634286771631339e36a909d22e91fd62988a2f17b23adc5b14785903a1e1483f4195853e1fd40ca8c2719ce06543fa829f1876157c0ca87f5053e30ec389831b0f5e052c0c788e72571237646e8836832b06543fa871306361ebc0a58167031e30fc6158371239e0cfc95c45218cee0e6c2908890832b3a04389829f0f5e06548d3c68f12d93a062bd8ce70b2e469c38987f505aa0c6c3d792ab05da052c101818f06ea0dc415e833f255a1bdc95d855f16c63a0451752bb963a1806300870aa55b4ab495cc4e30b12425c38652ad8e1628e460e926590e645b63f3910ca1b3009c93246018bce19dc4398877102a1e448af87290c0209ec335916d0d451fd686c8713053e0b5418d87af05da059c0c9818f040606541ba837112da0af419f86730fea4ab44598c22a55f1bd4133c20722ea048c13350d9a34e1c4c14f831b0f5e4aac0a58167031e165c1b8833f255e161438690d910e54abe5b78a3b0b0a2302955ce69026a009c8fbc2e323fd424638491bd22e91fd68d38713053e0b5418d87af05da052c1018195031e064c4b68371067e1fd48fb868e8feb160c900887310ea1ff43fa9091257147de3898375057a0dc419f8583121e109438792ab0d4621cc254881523ee11ea956c68f0bce161438792ab10e61a8c40a915f095218043358393084a11ea954d2911c574584387426f84060bb2133c5e70d42099c1378e2b2521481e33a9206a2db02341c9842522d9349e69385b0a54b15948f64e3f9c7e4a462f3866c83eb07d449d52878aca157460f524b825601a40a385b524931d74408523582461a928ccc39b238d45b6254847aa26b1f142f3916ca22717a4875c2230c453e0e25f8f82a18b151c841c8010cd53d262798f491275411e86290ea9f6b2d940958a309f0f1b1c7f54f09873a1d54746cf490c051ebe16a831b0f5d386e1cb9049208e113c746450d8a1a1444509429f853e059c16a883521ba386c91c835d1b7d3b9e283850b142d386e14f8e0185aa059c41a90dd066a36fc6e7c57502ce0d441ae835b12da23ec05e8e010b3e342a678c6c90aca33c2371c5ed0dc51ffe77385ae8b730cfc28fc24319dd14669069082853f1ffc344829f1e120eac28f85190b722ca4684c681251d16e633a92d10d1215ec94789e3164e148c6e785b9084a44d23ffc51f252214643ff928f16391ffe28f85190ffe28b661586d9148d1ffe28f929105aa4aa428c851f25220b543ff8cdd0a4628942168d0913c51ffe3ff882d107621d492492ae8a3f28b414f85190a3e386c5909255251d386e2c192c9146a34562948d1a8a3f1a24784851f24aa34549478b109a2b495416a851b0daa214442b884f22be1ca48448d9715f62c7a28fc689075615ec2c192c91b6e147a516c519145a483c68a8b21180a386c51f4d15a41e4b2458c8bfb1c3628d2516c519241e34547c38b1117e6386c5164f878a364a3c96b8b049a2b345428c4e1b8a524b3268ac5832592243c2168d1b0a52288228cc5191a2a316461f82d5148e469c18d8b7b05da165c41a8589025639a476d4d158a32345491c8713166a31342c192272559345628c8d15189a160c61c8c1b243e12d452a851d1a5345fc6944d159a2a308c9258c050d9228fc28e84b50e260c6c2c28ce12549345616a829f0caa487c68a8bfb096a0c6c17690d1106a140c0a58fb49a2b0b5432a921f09ba0c6c17690d1106a140c0a5911309dd146614f85191a2a310416a865514721c4c8d3831b16da1b9417686cb106a) (ReplayFast.packedGroup 6 0x17c02e8f6d8d7e1ac418749a389b634fa4cdcdf30406090c14949978fce13d24a4c6cf1ed901464318050920f0af41b7405180a2268c032801f1292018402e8907132e195478184fd20d1241e00f8949120e266c02f8ecb0e160cfc9978fd106363eb2997c05f00ba0c641844ecb8bca19f4439887510ee205440b87291d95267e11a86a0920f018402f86530c8d0146997899b0dae213c84488570e52207c428915f00be0174384870b03620cfc68480510686241c18a830880a301444cf93458cea33342f4866d0d3e4914247862303d64d0a997c01f1292018402f80510c8e19444cb932f0c9a1b3c483899f0dae213c84488570e5221448af88150cfa179c385870919b6192c922866d0d3e42340d8858f040a4d0e07385b2a65f007c4a4805f00c2191c32889970cfa016c2f1909f248a4bbe11d82351bf54aae367864ca52319049774cb9814a32e26fbc6771bed47ae2ba92aa9be719dc9484ab98e2a37ca49dcab923d50856346821481b319dc49d403781b200da992c5752649465e345932e99af042466b51678dde459a037c6c700dd1b8e02a919688fb1b2c371447b88fa1c1423d51e987d200d403548cb8d8e47a22d7c5af11961c329a0c2c9058e034299fc5610f814cf602690f3023d4a862b592a0a67701341da47fb8ac6137427787fb0db9431e15790c6a673078c1b953378cea19fc60d533585320a5c16382609c9302647245333810a022c240452b8a5639328e3c55f238d4cc635f86b106194a4e31f86c297a34a4c2b2856b17a119263678648a65f17c41068614a65b136c7834c418b121614620532b805a058c9364fc59f16393411b8fc4a57f4afc45a532985a63f5a5fac52917e909ce1238272a4d749ac5954cf999f21d4a98ac08701120cd27afcf5f185a159c5fe4f5f8aca15ac6074e7b81164c5273bc1c5066139be7378fcd1cf609ac7b44e6f9cde09941388e769cdf39bc1348f5ea64f15942da532582ca4b2a991c2a904b9471638391c503354c86175902ea63f0cfc3c44c678072319a98ec1f104bd4c6e1ad8dbea63306f489853178e7a066c0439167021647940268007262b0e040165313888a17bc1c08618a623088c614530f85660982986c3431715459e01580270dda44c48b380cd2617494c0034ca1861e32841855309856e08b2983d27b0aad4c1619b91f8a60710ec23c53018aea139c0b293012546155a980c57525aa154c220816521b54bfe27184db18494bf60b08552a5f7046c85952f98d9e4bac36152f78b0a2f027b1c8050cd9381e7038ddd1ec63d52931c50f24c5045618781150d854bd630a85ef0be24bce08d802ca5e30b5c16c802ca5d70b74978485f8092217a703d2eb1c0d4bc616f802ca5df0ae411652e38b0a4b8a976c57f25a94bae11d82351bd94ba67108fe325cf08e47d552e584260a6244ec0a511394b8e2c48c1ca5c316142c48a388a1b14142864e079f2a3d8c70352df8aea05842ab52dd8b122e9296dc5791ac54b66086810f0d854b5e0dc859e997315ec65c52d58aea1542969c09903354b2e273855291171b14284888aa2eb19fc6ef4c73869e31ca685c57919b11306160800d0af2140c38a81e10bb645d42f084c105aa342c2d052c78b123462962c50925954b0e96392c4a5774b0c28592baa5a3142428b89e0a597145c51a52c78a16141c50e52c5946a14545ee52c3946e14545ef52bb8a0e287a957cb1b0a1627aa906c4e3085a15842c49205241a15027f7c4211fde4332956c661205d236e00f88daa557059c2ab527d8cc2190a880c37f07a537de2f3866a858343646fb800d0e2a0b042bc86ef05aa1c1c3478d0b24fa44042af84dd1a7d44065908a3f16e61b54428884f102a1fc48808be507360872880c715098a44046f9527d96d2308c51a86d5109e1fc4902c589240937de006871503c20b0433b9139214a0cfc6fb527782563b62920c55f0ad63012880c57f09b64402852d0a50da94816271910085830b5416046e1873a1b828ccc55f23313b5640a8ed4a34f15fc2ec4fc39fe63f0c11c8e4a858300341608cf18e2a15e48d342c1858233c28bac15f248133c66858cf1187231342c490d914aa34845c34cf1a2ea138c67851bba5861f3a678c589245643648dd855f19e146ee51b8b6b02563c1a8bacd0b184a136c006871503c215e486c8a4116ea04ac783857f1be6176c26285349e0f1fe43844d218abe136c0958f068f5f348413b42c19a161ebc0af82c0a12f0c6c1b842c1858200323efcd6d0fbd1cae365872a91230e6c448472b8e2214b43954cf18b12425c384814b10e633c419a50978b12138c84b870885830784388831b06e20dd41a78c9d05960b046f94d0b82ce0cc41a7835124fa00340b391ff220e007406884390b26342a400c8010abe15845fe4801984a15ac60346e187362f52292ced30dc23baa14fc4c9098203420cac801212500360068525053e06546298c51164a3a0633d928e8a4b48dc292400d85aa0032662c5f319891996902802c801b149400686651856291c29186d522ea30fc8e78e80a2eb291c86c8b7b165206540b3883506624aac29982ed06b204ac1618ecca13b0cfc845c16706611996292800d0cca336c589852313c5380628b8a2e8ccb149400686650daa21443f38ce71ef62c4a332c5250cca00347004eb78abe)))) (q (q (ReplayFast.packedGroup 6 0x4a04616541d8e061c0423c848101de029a44ec68d1139506e35f86b106151e3e34085e90f1d506624581b10f99485623492148e47042c3914c85807e3212a0bc1ef1fcd5056268941509aa502e3468cd88087010c8664e998552502a202c4050c6a3a641ea487189120f6c43843d186fe0f42a0ac4d10aee135286bc1a521ad47ce07d91f2a827493c22085730aa54a4e19882608c7318e494951f3855e47caa08c0dd028201aaa07c7b7097900160358005078d50360fe8260a81709f41654435890e0dec21a540986fa0f1aa03c1a305421f328d6c081054a46b27f3c3851fcd501605d80bd0d31152624e854880f30fe403c462b8512217a312c62b0c493916328868b12990f461fb83d09c5f391471783e3209139161ed83df1c89500e4e589cf0a36275aa00c2ed27ff012c08f53fd8a4614a46134f8b975e14745e04e9f84763e2a6e5cf391b9604fc74f51cd81ba473272ed3fd04d6099472e53fd9cae09a4753526ba6da49aa97ec57525f94fee2719082a7f315ec23c53f798b2147461c514b81aa452a9fac16b1b7d3dd67ba8fab046e38829f9c335037a0cba9f8c4150b9d4ef62b293bca7df2be42b68a5aa7db15b42b78bf88b6b12d42da53eb89b61424277476d90861db40c45083885a19e48418540a29b1bb42b8870693331b1c4cc4f638d1a42b26edc6b50d7e190a3c7c273048e3d8c3c74da389c6150a6d0c689229a0eac9994011927200426cecda11bb636741328da29bb709a41358dda9bfb15c42ab4dd982f6074249cc089010e24e26d0cda11bb209c46fe4d1f8d12347a9f4c6b505d94f9e3448612a7cb19e42b787d4950f4f94543856515054f962b4856d174d4dfe01484e519a24dfc2a85051a0a203629f1c6f30daa42944cd8856a7c32adc2b28ac8a7bf15a42b28ab0a7bb120c23f8393084a230a9edd3db04ae49fa9edc02d02da49b29ecc4390b2615426fccdf905294f5e9eb86ef0dda2eda9ebc68b27aa2efc61f8ac712da02940b3819b06c636fa9eac68b19b14f4e14b80ed01514f4619d85690fa94f3e1ce80d8a79b19f435053cb838e0dd29e4ca49096a28aa9e3c4251bed4f1633e90fea787095419748278e5a209a9e0c167224d4efe23280ef092613429dec56714414eee0f085daa2df45bc2fe53b988e2332a8f4c0e123d107d633b81f4a76f30a42948a32a76b146c2918a44a7670d0c19c886ea37b1c2c8de864a9e6b3cd422053b183661d1a4cdc2bd133507e615b9143045607e417653af840e192a67ac2b719e915261c68549249d4eae96c802c822b0c2c18781c1022a04ca139c33704e507ee361864d03f64eaa9d6c25706694eae15b830104554ea602280aea74f0b5c17653478d16084c75e52358d1618527f4c3e91fd1431e25290c69f3748d43014e77837e39da7b5c223268d3d6e2bd85790aea2ffa2e7c5cf1eb608e411b8f6a9eb73d6c11d8f9a9b73014c6dc4dd181be038c0738dd09b73015402c8db8853b014c06f829d0b3543de2c090f68ff31fe438653a58ae215e40b853a3808e35c2985d30b0702001a9d0c343059e0c9a9cfc4e323114e7625291e6a7371a2430d52cb82164b2a9ccca530a1630da787c08100fe3c3a9cbc2b504c13f8e7ba8fe3046a3eaa68bc5831a2d4e562eb80f90bb54e4e364856d0fa941a683486a4a6a300cc0354f3b9e76050409d8ed89b670bac1ba4daf9b5e050409d8ecc9b5f36bc6d9454d8a9a05049a84daf827a383a2a6cde7027a36ba048c031012110fe24e854d087d4e460d0813b039d4e3e29d8170a71b1b4c330538b86ae02ec2685389854e1f329c3c37d091a0f1a9c2c03100d54cbe99781d4a70702e406684d086530b3c19453819aca33ba9bfc1bf02dd4df60e191d285ff0c1417f836c882b03d420a4c638d16184a24dc0e518c507de0fb82b104550f5e6f8804101764332039d1d3026a02e40098072870f126c1c383d6a6f7012c1e7438f871e155c2a9861726f30e04951537780aa015c17b53758d3e329c6fb53738b0e1c229b8c2b904614dbe15e86a48e3f143c38f4d4189b635021c7c6bd0aa6155c1c792a2a6db4db44f1851b13c14db6294852316254abe96892aea6d73b54325478b936a1e2c40a8897867e20e444b536989660e6434f812312154d9e5dd834316ed4d963c4890724894d8e483870aa68b25746fb844b0d3d241e19f8906999306c42458cc8a4530d541b65141903e21da7b3c67d13351e2e38591bd214d14f619c87d4889b1b1419c856f22810c8e18a8c8683db1b142f486d70f1234649228d0910a2215c0d882bf058a457c40f872919f6333433686210c461a7c247805906fa088c3a8934503da05dc18f8f67228214f4226843283db0c8c0f6878b2451266e2f38819104a266c2ff5361a63e0dcc9afc2bd2489446637691189dd33ba4335535d809e39ea89ac6c722694d6e2848e668e4f1c9c38653598d06306a885c3330112472c346910aa6af09540065355836605ba391c19302e116a62d481a50e454d4e1b187068f971f9c3e5535182763aba7fecfa705e23ff2498c68b12614d3e393920080cb1614032534d8b0a40b29a5c1670d820cc244acedb112a387a9a4c33f1ac146168c283c69bff159c6ff522d82a248b2081c10309dd4d1e16782f2839f03740e7932fa3ae01aa851c58500a141a685186d69fa3) (q (ReplayFast.packedGroup 6 0x25b2092c129024a1c6a82dc33b0d021f025a1c2cf1685372e6e5905aa88f193c8ac5395a72a13442eb50a58cea4292a22c8150fce17fc379910c846708cc3b1832ea8873cfc76f813b1c4549d624c84d4827349d409c509b8bd2188a83dc1a503463582773c33b011e15bc84d827a9dab0b0c83d4e5d8d8e1b245ed48dd8cfa3b5406c451591ba1a7a289c5130a2e1424509450d8a1a3b9c5ec8515145d396e02683b884e309c472e8e5a85ef088c09582f6a88308c415b832ea87f0ab416580b91abd50f67968eb5027637b2119c2b7046550ee18d943a9da304ac768543b85da1ad43734195885a065433554398ad2297aa1bc34315ed507e1678844a83720ec40b90ea828f01540298146a3df506c32248638a0a507a41ec8630bbe47ba387c83d0e1d50d62d0816706ad36a609d813d1b5150ce0d081d0a3df07146368087033625ec2ba91eea12f1c4c84b53718c5e4dc2a18c3ab27353b9619d833915ed0ef636483bc915f25c445788b69d8705bc0ba81bf0aa13a9646a8ee484e3023472e8ea504e23b0aa17c38921c550b600a8027023d50ae013802b252e347c1dc5429823a046c6625427809a31baa12c0eb0159493e2418573249e11ea425c71512d9114622584511095475e1f585a923ae50427b5c2470ea93d261ce8f48904f3dac41390ea8ccb0b4c9948664a817042c0b852fd821606cc0b850f181d602a602280a89e57139c27290b29e47301c3438b229e4315742c190f10a8537262ca92fc9b8f1abca054dc59b8a371c6e482371e55371e11d82351b8d37167918dc504723c82a11c027002608629ebc04100e941ee340907b1bd54f1e19c90fea76f12d434f51358cee44d29dacfc91f1e08dc729490b873a242a958c5ed0ca24ac2963c04b064549ee36a81430eb62162939c56d1a0d2a562b68a94a3732cac25a8b0ea30b4ed49db50bf8116127485f51518e020dba81cc4c5219130f62c28c3c9eb73d6c5248505146d3d9e0df91309eb7143c2848a2e9e772884512851b14553ade873859e9c771acc360830c9c17032c1164dcb9c5e0fa471d4d438d9a34c64d0830c983b1a342684bffa73a1c724c4cf3b1b951d5633a92728c7f1a2c30c450189c6382a0e9cf670d6a1acc280927b230a1acc35a8f670a0249ec28484db0daa213c84487f103a61c3427f834317fd074e28486d510a21f9c35986b50d9e3d9c0e9850124f626243aa86cb0afe4c9497e8139278e0d0c60e863f1a620bc46a1923d173615ac9f54d438a5e3bf2698c533140e04ac75d4c1d8afe4f1c7b383430a024c9436786b325fa04e428486b524f61b2c2998a0702563bfa5ffc12b140d26265dd8e01148514060e986cf0d6a14046138c3b0a12162436a8d611d6e4d9a280c755268e3d9c35a8bff0daa140426d8989163a16242af8d7d1a622bba4c4cf6717fe14043aa80510d6230742af91b913121a249f383a925f6185260ec4db0daa1b14358935b0726184c339918b001a0cdca118bb097ff3d9c28485008eab1acc35a8f6703a630749638bff24f615d43aa86d710a21e7c71e8e011a86278a71ecaef1d022efa60ec6cb24f214243288c2697ff1d5436b88510fce074c36586af163a30ec60e86510a1214bc5f0811d25420b0c5ff8f5b0d1228e403a80691c1e31f470e47558dae1ad4359863303a63d9c36786cb0eaa49ec75b865124f244e419f8e3d1cd20cc275bcc271d6e30ea3aac6d7109e1e5c84488510fce074c7b38755059e0d0c700930522a221f427e8589148618c436586af0ca21a2c2979039202e0d7438385751eb630749508be08eab1b5c42b872910a21ff43f381d302f22e9c5dd850909b619443458b8f25421d545cd853b0aea0294a1293d7090619d47b84e3d8d961ad435786b30c4a194493c852f1f8e0bc477f41d383a638f2982c2f509f21c320e9cf6703a64c147b38343278f142489c475589b62ec45cd85890abe1d542a08d7b8726109465c41d39ece074c982915f1af6136c2ba85090daa213c3f88f670d6a1acc93d8a0702562efc27f857f278e15429f1c55f22fd35ee28486d50fce3d9c84094270b122c745ff868d187e4f8c6bd542789b6213c3f886b509fe04ac51c8a070abe34c2982c5010d6a1acc93d9185974e28bc700c343059e04ac28b915083a71e7c7b386b50d66074c280927b18562e9c673c247059e0d0c19b83268a03307470086d5109e1fc49028a2e83a71f9ca1388cb03a6156c284879f1ece1acc2808ce71a874c141a1814b1a863582280c55f17624e8412391ce83a7157c35a86b324f6136c2848f6702f21874278839b072a28e428486d510b21d6c42787f109b604ac0a281430a0213fc06e84910b2246140e954278dee4faa673cce7177d508e42787f10d6a16249028d31140d4206284941e9ecf1b3c8408b771ece1b5c4288adf22be2dec0068b3f2843091c6f94f678d9e42045bb86d710a21f9c42b8b630a12507c5ab868d16f619f485282bd1ecd241633f8904a103508c36594210d9e42045b184db268e50941098e44a84b0e4c94654238d9e2b7c7408b7aa8431b5c42887e70d9e1ac491e865116ae2d8c26d85090d8a15ac2768393073a2ddc30986730d16462c0068adf066e2cfaa0fc4db073a15ac276527b9a5a47ac73b927aa3fb082c8fe53e1a7c215b42b48c2ca5131a340065281a512) (ReplayFast.packedGroup 6 0x25c9eb4121810e42541bb940a81eb16ac86b409785d60f5c02090cd0176439436780f5016a18e491181ef00b6025c329862905d20ddc0908303868a1762090c62f11aa40c204bc041219a03d431c809702420c0c0f7841b252218ea31cc097024207bc18184190082433405d90e505d60f5c3678ced05d2100c0e38639061a22a41e7859d0dc6098c05e83d923ce187432185f30882408c80e93870f8647048088fe5198e3a2a676c04107ae433405d90e505d20bac20186cf012e048418680bd243233b48f3859f09fa40d2676d1e7203922a605a84190bbe22a25ffc6c70d9230ca04ac487089e12f490e809492e31b4c46a488b8cfe222a46ac9711eb510166298c5f121e311a1bbc6ed0d860c1627384e50059025e74a83d70082433405d90e5012e194c8ac409787ae0c5404b40d3871a4ca204bc3d70082433405d90e50d9e187407a80d3017a02e405a859d038e10c418183d903de016c18288d521da101432886290c5e0f3c13182d3061a042c8f281fb005a0ddc85a84e5071a05e4a2e8ced052a1c0472f85a1125a025a46ac041219a02ec87280b500b623540858cc491ab0104866913d07ae02ec87286cf017a02d40f793ab07961a5c32143058082433405d91e30c760f5c02090cd01764394367861d01ea034c2ce843106060f64a3b83cf04c60b4c186871d17fe0ddc2f99329216a190c1c6817910fe066c87685791cbe025e04b88d51d4a115c7794097812e35a477b830519e535a64b88f3a99e71cfc3a291ab0f6e0f1c25e8eef0b5a3a825ffc3d70082433405d90e50d9e02d40f793ab0c523c0a31dc3d70082433405d90e50d9e02d40f7805b0c760f2c975830d0e3a4eaa371c68d20710c0e20883028c73433405d86b723c6190a183ca9f15562a848c543058912121c82c4303881e0fe42058cf306060c1c182907109f6417a183c13d26410c16182810b01fe33cc18181a107ae0bbc20783f9025a466c3ba830720ca3c742d68dd90b3a3a42183c0ff03420394087810b05be07bc244830709f6362c31c9078860f43f478786e2860b0c0c1eb82ef19e6103c1fc840b07b207bc02d935d060a1bbc3768d8b1b0a35e40039319027a1224984861d060d0c161eb8041060a4332183c3070f8e438427d87b51e3d0c1ea0484fb20d90c160f7805b016a02ec74e8bfe86070f5c98583031dc6460476e430380b60c14129810906060c1c6b480b5282d4c2e1eb805b067e5134129810906060c1c05a80bd2616505aa26c2eb1db93a7636790e49d2b042490c813299e7488c679804103de016c1eb90cd016a02ec87286cf17fe0b7c08786391ea12ffe1748fe691531b3c45485ed07124eaa151cbff000d099636b885122be4914132866c849f11d466541eb83d60a8c12748fd817a51320d3c8fd033e069c74e48fd91fa3a52a3dd00b0aa151e63c9915b061551de32888a8909b01fc42650d7890e039486b8866a8eb02e406684d488ab1154225866aa757016c01f93aaa8e715bc2b58a92a8e3195c8175073a0e615b42b58aaaa8df29cc7008a82a8db0cec575546ba8d6142c28489fca8d727cc28b8b6aa8d315c42c98554a8cf0e9481f546581f61352931d26317d6144450f51a98ad60e748d4890aa4a706fc24e91330052494a4bcc47f12f211e2915d22b182a1a1c597522b8d0a1a0c58750f5a4562cbc33d8c5e8a0f138c0a8819487df141c87a87cb07dd33760e5851d0ff51dae363867d0a7907d636381f48dbb072c29486dd19ba1daaa31c51b1ef551863288ebc90d3013c3078868a7b32e5c28d8b9aa77719d45fd52b58d7e0b7c95a4bf58a462fd29dcc61907ee1852153c67d0cea2932152c2a7054a3e420fec6bf0d6a1aec36081fd1c1a4e5c322539f9d86155a900c343240137660cf8dd8a3871a0c8e151d7806a475a9bfc43b26fd4e1633a866c84e719ec13953178ac24e7a981c67d21f147360d091cc853b020414e5041804e4102980c6ef262d13062fc84c0858317e41604435889610d297ec7152775371e2bb8dc6a59b1a3488c52bb8ae24f62954c0d5270943c60cb90f0a54b063c97e528581de4ee2690c50b1a41462e364918a9c7f19dc71f48918cee22428aec6772551424633b9090a2431a1c966504180264c02784c6831e1140fe2b993028a27144c95d445b8ace116a7dcc5a3254938e633b8fb89c5f15cc9424e2d8aea25b25f0c58517c1330e3be8cc308fd03ae0758cca9c53012c8904dd981ae3762371c22f045a0bbc14d86e29b970a248ae409184d20242676c32d07cf042c98c43e1837a415a15ac2b519d90f761f38e2f07ca0f841ee8e2c87cf372c71483eb07ce38e2714d03f07da38a26e5cdcb2081517e2bb8689098a0eac23c543b8e2650eaa2ec417082221fa118c2b7046144b62b3839d0a36411226bc52909ae44b2228c843238e200c2288540a8b710949fc45b58ace16d22d7c5850b5d5166a2c800c85e71e6417954598d1a472aa2bc12b24f551560958ef6a8a70d0c89c545183e24e5a07ec51b0aca268a04cc09901f9513e3298066a89b02e42cf4eb783723ada8a4c67f276d3d4e2f68f532292190aa25cecb0e11512616791169a0f1b2468349b78e2a15e44db8d348c03180436a51bb8ac605448dd510f8af2443a8e1c56b238549ce3649272a77715e49dd536f8dea4dbc1ba41298d1a))) (q (ReplayFast.packedGroup 6 0x38a60078e289d67003c95a43e1801e0f824dbc00f136d3ab60078f2a9d4f003c85f4e9d801e50aa0efc00f03bd33160078cc49d2b003ca144665801e199273dc00f1fcd3896007935c9c27003c8f94e03801e4f6a6d8c00f25f1340e0078d029b37003c9c04d65801e49fa6b0c00f2681353600790c69a5b003c9954d1f801e4bd2669c00f1cf531ce00792fa98db003c6394a97801e4bc214fc00f053d2a5600792ea9523003c7c142e1801e0b824cdc00f24d9260e0078d1e92fb003c6cd4249801e0922495c00f1255259e0078d6492ab003c82b4951801e334a0abc00f02ad253e0078c6c85fb003c17e41e7801e079a4a5c00f2165034600780d09293003c847402d801e00b2498d15f1041207606c864b0726080c40e48f7899a0ecc3a5cbd50e9623dc5f5412982521302492c56d0ad62a42490c56d0aca2a5a48cccab0aa9245624584bc921b1a346b948f7896a4122473d1c31a99236e2af8a9491a7140c2f0427384e6192a463cad71ec629ba462c68d014a0a5a45fc7290cfa266c35048b78abe3ec240ec87f19723bbc07d8fd884e709cc40e48af885a230a44fc4b517b12266101943a911712a42bf8ab890830cdc6ef4823a69647aa3a5cbdf0dc22fba17dc11d00c90316420914880cb003c7018d2d04ae0c12028c6892191007617d81f68037003c08e92f2801f003c062801d0036019418d914721ba31c40288d5f1a69006e00e831b0036019201dc33924e5006e00d800f1b6200ea032c06500391cf62f4882280770074389803b0e0a3a72352c3790741150628b945688cf136c68341fb84261a2c4aa40c78cfa4e4a02ec6890ccd016e2bf846680a3006c007811f003f1c548da401d803a254400e873d03f6007c70985230daa21443f3805b00a21c5466388c50af21c1c02e868d0d16253c3a5895d1295016e0fd801d1c26148c00f805b11ee168c29c80c6899f215c394914880bb19cc00e928f11b5016e0fd801d1c26148c29a86d510a21f9c66388c500b607848ca805080b7017402d8315131107ee00e8898819315fc97e40c780ba04ac76c88c711cd02de225854080771cf406380b70e0e454c1ba401d8076007406480c5115e14cc2cf90a31d2a0d948164061867e251a019c033272100ee00e85330075017e1ae87068077007402880c9018a016c457859f269a0bac01d8f2f20ea1614725403b916e03f444f401d80760c5401d87150e7a017c02d801d12fa1c1c3458061099e4ba200ec7150e7a031c05b805f00b6003c00e82cb1c0e07ec10c86a50e0d133e4a4865880c33f4406480c700c2017c02d828b0d2e3dd49558658807700ec48c84cf117e222c48688a58cfa226e0f0871526c1222e2bc87150e7a1c1c34588d31d022452444c2d32801133e0bc84ce91070cec6ef46a58e2a018402f805b25d20dd430785cb0b9a10720fdc05f00b6003c00e8e0725d2183410c403b807607ec38a873d0d4a15fc45b86d70b12215c45287290ae21c1c2eb86731ee11a960fd8ef0807707ec45b86d710a2215c42787e70e524224384889f0afe162445285710076078466388828077227c38a873d00be1c1c2ee86730952131420986a511360af4161908127e200ec44441fb8e2a1cf4445857f03f6140c2e085b70e0e259c36a88510fce031c05b8d611afa0cfc1b982cb05021a346778921124a420449849678afe260c095932c918f017402d836506b23cbc17590751b7a0bc471241fb83f6017c02e805b0256231c28b850b1305222e44592fd099d239e02e805b1d6636f2463cdbd1d760bac83a488b83f604ac02f805d0036003c47388c711163afa473c05d00b6006c0078dc11117104c44548c7847208dc46382eb1d4d231e39e80c7016e017416588c7095209641458eac918f006c007888b9572047a0fdc0c7016e017c02e805b1dee222c0fd88c702563ad46da8239046e3b247548edd05960a24209840d0dc6397c76b8ed308ae259a0fdc7150e7a031c05b806100be016c00d800f0b8216dc08f8d3506ea1c1c165828b0d160bb47ba939d0d821ad435f81fb0cb1231e28186d510a21f9c06380b700be017402d812b1d6a36d476e8239046e104c2068ec91d522ae476b8ed305960a243718e5f08ae231a445cef7116e1b5c42888570e52239c3f385030036003c6d8889f09b61c5444585dd0ab613ba445c715095213149b7888b1135239e77b88b70e2a15fc2e088e710f93bde78f86d7109e4224030805f00ba3bdc76c8fa7202e0bc427e870c9e3f22dc007805d00b6006c6d889889e3b14b48924f0f89b6224277bc5170a12227a6d8c1e1023d254e28584f4918f254c66388c68a9b37146d78141027a153411a8db09d67017c02e90871d993a9e02f805d1d4e08dc759406580ca0142756cead08263ac2779c67524893bbe052868d05313a2e341912c9a271424689856d1d153a960d281d09d433ff476c494785aa422a4a2c6cb0dcd1d2e4a2874b128d3a7639e801b001e4b6c08f4e9580be016c7e14e918ac614f2745c50909e9361611d8df49af307749694543814a15ec29d857f0dee15042a184250296496c44e4d75866e0ce45354a5b866e0ce452d4cf3819e0d5a56acad5067629b2676c3ab27cd115622a869e998f15b49f548a9889e1f2231dcd751bed18e693c902e84e71e54139441b87720ed43448ebc87af) (q (ReplayFast.packedGroup 6 0x19fc9dd4ebd848e3f52605c6750d022cc25fccbf9181615ac6144ccfa53a3d4c2038ebd0e0a1c0494e85e1199e17727a9cebd0e0a1c0494e85e10bb60fcc7a94fd98d164b927e8c0bb199508b611682ab05253f3e05d80cf09a5025e04b8616999f333c7a94fc384521a5a7d8c5df24e92f5e5eb80069f074b8483b4f5ba5c240b2799c50f174d3cbe88492d89e57142428b8a32954f15ac5534bf98aca159c5fc4c119822316a521ca430a3628c278fc33f1a913bde18285589dcf15842f393fa9d2700ac00b82189d0b15bc5fb4e378b1230ea698c56b184d332666b83089983075c2ba816111e52fbe169831506464dec1854be985a648825f3d39f0216155a5f1d37b17c3325c18749758ac22ab2097c6cf06160c34114812f12e92f5e0838cf8812f025c20f4997932e21ca5d8d2e30e112e4600b90b4971f167c0df8556971b16245424b8b85b634c41984b898abe15945d84b4fa7ca4cfc5564175821605d20ddc2db069a06ec8934b4d8d0e3b9a5a5c4db24e52d1e28b850914612d0e2b6855f15752cde36782ad055e47ba189c2db06260cc2580c5930aa24aec55c843d20290c4e4d0831293ff089c32449438ace15945fb4925860a1992490c109061d23e61aa80d091eb4f7c2b68ac2914b0cec9c940758dae01d458080c70b72342457f45b9909e4224428915f1be616e4385489f8216047a438ce4d1f8a3a7c3d98ff4903b24844ff8a928fa72494a398bce8f7f227c5e7465783c215e438a80c90bc20cfc2548329057a41a203ac0750dae213c84488570e5221448af881504c62c0406386c5063a19f447a86570faa1efc34688bf15364e4c5ee47bf8f7e2f4c2b78a9a8caf031c58086d710ae01d437786570d1a22fc54d866717d228742c284d68caf1bdc0638b010dae215c394867d11ea213c844885122be2054131831d0f7e195a3e3c1cb0b691efe33e8d1912ba192c6f9870b1bee4f3434f848b03d20d24073844b128616ca32bc8510fce20545e98bdd23b2228c485454383963cf203ac0750dae214440a8b010d8a19f43ea88a517a220745f4856517b901d62a192790dae21442a186570c3a198437b817904c6031c18e8539023a1eac03a87c70e821efc3e98e4d10e2112405287c91d2521c61d984cd209e41c4438803520ca402c836837b194e112c8bf83a08caf195c348853920f123d618e88f511f24f343c48d190d3e0a840738cc896031b5c0638b0110a23a145ed8b3727262a6259bcbdb109e422450c85230e1601845f14b0197b61bdc06386d7109e4224428915f17da1c2c19f8cef04864e143548a19142b148c69f49ff924215a45ec48cb8676232a4f7c3371195236e2c48be0916f02942bd819a8e4f04ac9a747198256162439346e182a2158c8d943298e2a480a063ce5d018e2fbc5a98b9517be0d0c5f884db0e16179ca0f8872818f1c6437083291cba031c59b88b717b62d241a1867d1b3e2a4c9d093b328e615a45e78bd90e2a2f74966824727dd22de38c86e10a12031e45b86d510a2213c84488db018e2d2447bc3430e15031e36a885128a6031a46dcbdb15323a149c940c7818e29ba45bcb91171629fc33e856d21fd1c6628987190dc2236c45b8b491c02284a45bc67d21fe1594a29889b16991c663708b91171627fc33e90ff0aca226c5c746e18dc21c645ca833915391c663708719116e0ce45498b8d28a522de5c88b8b14fe2cdc473833b0daa2e2457388570d1a22fc5c946e1865222dc5ca8513066e2c045a9834317de2f7c3708bef0a7223dc3468bf10e16231e45f88768dc31bdc37a8715259a1b846a788730e1522de19488b7118e140c4f78343019249e2463c8db0daa214440a833728a605e43768b4715ae231c38a881d16a1236ea298b4e916f2e445c589ff0dee1b544738851171220542a18b9304ce207457345438dea226a194c54306522d4c5ca8a9d06860ce45a14329916e150c46d8e5d16962f9c71b8ef706522f5c549867d02a246ca194c5230686236c33e87cf0f3a0ca450a815119813bde5ed8523143138de2a188b713de2d2a5f3ce3717212d2e46d8b4b17ce43fc36a834310a21e7c194867d1ded2f9e9e28b90916f150c45b8b3706722a4c5c6c52319812cde5c589ff8a4627fa45bc5430e32514c36a8f2f10a11c6659b833914dd150e72e85430e322f7c5f78b53172a2f9c33e82cf09ba157c3e787a70bce2fc238cc543116e140c93c92fd0afe27bc38c887c916f39745a586d517c6514c5c588b717192f8e42887e717b63dec5f14b4b9cba2d3c78f8fb0936f07844bd89b725f9150e37b8b4b17be2fbc5a98b9517ce0d0c19b84dd16021c2c43987e70ffa3ccc79585430dc213ca799d3e317bd2d2e36b88510f122d2c4f787198e32148c98649ef9692148c4f74b4b96960d0c797c7e717163dec5c64f2b8a064bf493c40c9819221f25a5c7e716923dec5a54ef79f9e2f8a46dc8db1dee2a4a5a1ce5d17be2fbc5a98b9517ce2a7446d867d16853c7e5a4855f16952d1e5a488e7168d3bde2b6856317ad3bc636391728f0b1e146f54671848e19c2764c813100a37ca75fc70505313a1633e867517d939fe7428ebf089e112c73f4ebfa00e115c7414e859d0a407c2299008839f00d40e74daf9b5e3cca090c55d21ed02b607680ac801f003c0904377801e0dda182c00f0609) (ReplayFast.packedGroup 6 0xc6c29289750dca0fbc187869b0e2603cc2e580f1016241ac464d20f261a49d423340f386ea0dc4079833f288627ec4d48a5087df304c5f6910f09660e5c1f746e58bf2476432d83b3201d149618d85770a4a1a2466c86911ab51496389831b0cb61b9435a8dc720ed045e18d830f0d361c4c0338117146a2da45ee91bb00d236d407980f106e9045e18d80670c9e045c4ba8dbb0a4a29346098bed096601a41f845258636019c3278117076625d4187869b0e26476429288c923b2193c1d985c101e2403470a84f509fa1fac80288190c6a180c11b8f9e919347646a7883906ea03cc70a88c9143a28a426d84b326de441208bc31b00ce193c187869b0aee357c08b80f1149a2fb45bf80692319045e33e85770636019c32787131abe170407881db0162430c83b86c105aa045c93a855316962a6c8cc8abe9abf0c6c033864f061e1c4c1ba837101e602c48618cb520ee02e416a8d5e861f0c6c19182d30d9a22248ac90ed285a043c08480b117d20c3c361862926111f2ea0d914887e30e5c1f887cb09e90f0e1cb83c307dd4d8e376857520d530a68c986d68cf31bdc33c8c29153d4d7652f856f16054bb6976856f0ac22982976ca5d0ac62c12933c81522be03649338df696872d0c60f856315614bae16d92eb15293f5e7eb8cc51b61389677788c5055250323a1c6f30e861c2421292ec9a5b3bbc136887f113a07c4044804f0702389469693251f6d4d5e56d856515bd4bc692092f0a69f2c3458c92a115fd487690e85650ada2b1a97dd2fb0ad6159460648ad902a1f9c4564f7d89b63df25a7c089010a0a5a33cc679169d4a1e3798306a3df47bc943855f18754d3605d9292a69715ac583403d807a32c414c4b978ace2e5a166c21322d63dbc17683a7075e2a5a137c5e7102a211432582cd04dd39ee1058e7aa0130cd49f9940a930740244a58982a6831a244a6939aa67f092431f5339801a2e9a995c67b0cf2277a457c39d115d4ca6847820b0035334e43f889d0416334a986d42d05aa43748ff8217113d0bde16782f6a61721fc669889ca603011444f52fb97f6159c615525ba4b62b3297ccf2f023d4bd65e288e717414bce3489030a5e32fec99f8c22a21f316c1e18bec9a3f4a84095873d144d23968b5868b11c92cde0958b36822704d48e98e6910c2044c01380cb252527262b689c8966f1a6c77e48e5823a347a0b4c67b27a10086010816885570aac59b40758da601d2032c8e500c90bee47282fa825315ec094409181aa024274ec0231d390486287812083db19d40f64983a012260a86ac715221d22c633e88b087070e0c86a52eb8ae64dfa820c02920814b9637f9300a01317bc8044bff8d8a2ffa092c67d26e9015602a81249b3731b46cd4f7d8aca3df26a1c3191a853d263418f489dd319d477441958cf2065274ec0151d39038e0719406a107158484152d38d064da2966cf2b27314aee33e936a9c0749a47014c7398e6423a95ac67d0cea2dfa955c33b16314a460268c7095072a0c19c946c95072a0c19b8a5ea4eb49d419d8337151949fe19c8a56a4eb2bd419c8a68a4e74fac55a45178a12145c501526d8a02308a92dcaa911ce2ad25aac9d514f6481455f439987360e645aa812b144148be46a902ea4430e141ddc04d0775487e36b88bf10ad487661585691569485e7008a4696c32d842b6855f14e92d865b0856314e5480e5b2856516ed47b659285651629473e8e791eca3ef15c42bb8c04a3e7140c2f088d4974b2e942ae8ba6a3df4a1c61351eda43e30aa8f5c3432891478e41c887326c61a828ddc12b146946d68da8abf0ac22aa28dac5630ade3012836d21720da15bc60651b388624f2a8cdc1e10af2042c0cd4e678dee399a8c5d18b15120cec578518b866e0ce45325189962a0cec55850b1a1621b0a8bfca310ada2742660c0b9198145ce28b8a209e3f3c7c55c4d878512361a8a9cab9080e4bf28a3d1d310c206d41b8513d89c616248dd512d842e4ac24e4c56b139142fe2b9868d090611e4051809d087231b470150b3a17e146c29489f2860f2a84183856f1853158c5f94ac5985215942b68ac4985330a42b48ab2954f42cc9f68aa692eb25d455a856b155125d62b6856f17f50c1e37b8aa112ea0c1a87bc3390dc143869f58ab0a1af4f0c0684e378b0a38da0b1c1630059431e6df8cef02be4d5c0684f5b93123d6a6b2c42108460f2c1dd41698052004c6b2899b04aa05a40684e8582d2266a195c5e90655344e6898e84a17f27dc2918b62987b162461e4d3189ba46224a1c9431a623022742ce85156142ce9f68ab295170e1c9174a679516299c19c8af295170cec19b8a8aa12b05b48fb4a43a7fa290a13cc1bd04f12d5e84a8b570ad62d8a851cb7b0aca2da284ac5670aca2d52847c2ed023a2a5a843c9f30ada270a53bca7716c615a45394d138ada15ac5524b8da272346c6898b8d066e0d0c52b4d138dea4f1c68992dca0ef41dc17650818a462aba83ac0cb04b641d283bd42327fd41d61a88ceea0db485c5634a7194e22d542b78a7294e315b42b58a7091eb4f7c47a8c268ce30b3c3385065868a177282fc6892231415e33a868115fd29de2b68a76a0930784006461b8426186a7dccfb923da157c58e500987524f9a803c297052603b4054422da1fa08b27fed2d9023d3f9e6b093389ea7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc16cc0670d2240da137c71506360b641cc864f1cba0c3c34d8941073609bc0588675076a0b5483b90990fa644343f391e2876b1c5418d830f0d360b641cc864f12820e6c72e826f0cea478c3d088d884df19d41378a18873719d45ed83971b6a3b7c8f1862f102a3ad411b864a87330c6c18787150d2240c46ad865b128250b43728e23045e4c344fd8fad0b9635cc30682371eed0e5e509812b16910b6618d82d900ce009434886af0d6a0bb49eb804b023e00a41e98429076a017472d42d98e2a0c6c1cb86cb0c9e1b9c4a080b105b20b5486e90770096047c085833510520a14217837485b30c6c187871507320e5c365864f0dce25041cd869b128202c433a871509b60b6484c8a99025629c42908b41007629e216cc4db0cea1c5483b89fb0d820b642e585c126aa154c54c812b16c214844e9439b81620e6c16a90dd284e012c08f810f25b2189431384288737136c1cd89f9210e22421cdc4db0d9219d41cd917f13a24ecc50443978e2a0e6418d830f0d361a4432d942d0dca08bc98689fb04be078c03b80b100ba0e5c76f812b0e7a29b475e8a56872f0e5c4e483ef07850e5e36489c313e20e5c4ec43ef86861a521ccc31b061e1a6c38a83ef0d96193c37389410162128c1cc909920ee0b544f9439987662a647da8399122d27ce05884a30d361c5483b89fb0d820b642e585c126aa154c54c8fb502562b6c5b08266894719d438a8a310bce478c96988151442192c2bb90c3040e27821f7c65b07de1b9498684a313e6280c51989e7868626a24e9ca7923162d2a251c12b09451cf633187eb103e1cf45ad83bd80d20ef24acc7e30fc91e863f386628d2b1a543d0824712b2274a1e1ca010786282a3d0c339059e1a5412383271d8a33843d046958d2a279a670c7e9102e347a65bc56d1e1d0e6e36486750bce0e6c448916f0ada0b3c4e24a9980d236d2251cb6716762b6c39e89311ed50c3e187912487df1a4476f41178a1a0fbc18a831b1532128c08b84b90cea2f4e2c290f89533143454e8bdf17d6287c5a981cb2276198a08bca4915922a6408b866289474f8455b8a37185a072c51b8c2d16d612e492543ef8a1a19d41f784a3153a2f7c5f58d3d1695128e1f786750a1a14c42518bd306e20db438087032062177c9048fb1055e40948d091f520fa25e423f902d188209fc677891897a714c42868d5321ce3adc77c902d204a41f425c8ac9185a31045a5833b206215cc59585df2412254e346891089470cfc9f0850d0a6240c47d891e70946409480b84b907b62924616870b10e61f9c4a943ef8a1a14c438983ee953329240958b7c9527091c58d4a6f8ada157c560426f89b609bc8f148d994de2a4c53f8e5d1532136c2f3941f23c51f6606791c88dc307146798c9e8d2b17a4413424188be090207cc0f909a51496176804b2195117e2928a5508be142c61c445f8a4a2b4c52a8c390cc61fbc3f3875d1012486c62c87150d2a0c545c3812b08be378234ac5250d2a2954370869b24ee2e1a34ac52515a61a5418a8b8714aa04ac2818c390a66198c6f087150fde1d7422fc143028a00240e486630fd61f642bf87e90ada1b242c4905b189a2cd42b8906b2186177462f8d11183612a45a5839d0306117a34ac5250a061a54370cad314aa30e444486c90ada136c331810b0fd2449c82d8bcd166a00ec1668d108d2b149452a8b870d3604ac65b8a550256140c5698c390a66378433187150afe16243f587ef189a1ca43ae8571028633640e486730bba2d2c254936e8a4b0c6ca2787130dc2140ca1d90d10caa1b9c46c91251baa080c35a869b0a4a41dc28286951b8e36ec285878b14992366528850b18691b8618d944f25e60c6ca278691061e1a6c29688d90dc229ec4ea8ab50256136c2c28f068dc30c6ca27852d061e1a6c34888d90dc2195481b48d9948e3ae45bd46e18dc24874187871306360fc415392b50b0a3782370cc2b186a30c429cc585289514965b4852523763ad2292cb69044630d21cbc4b3072e23621f8c4db19c2341a120d2c304810f564c490e707aa110c1ee8e7f17a509060798a5515a62fc4120831500d214e41f889411c990fc65f88a550cc230e403483bd18361a242928c590e2a15dc1f8453994aa2fc41208069062a2e1c29c812b0d3625046e0453994aa2fc41208069062a2b4c3308bf1187214e438a83bd183615dc34483f19096199c88c8bcd1fbe04da1dec56d09660fc2120c6e1205e1b845f88ad314aa30e429c86c90ada357c37283bd244e4c3459a8b8724ea0c8c10187c500d20b0c3c182409abf30e45f88c5f0736403c02690b51cb51b8629a8d5f1aa62b4c61c86e11112042c78a9127179a0ce40a88c4d0ae233643398b4a8dc314d46af86e1170d357e5f88ad314aa316425c81cb204a2fb479c46e197e219841decad3187215b436486e5244e4c3493a8bcd077a1b841cb8c4d23ee306c376868919b103ce389831b01e60fba5f6d0e71df11a565238b7b0d2a3152464c12b1d6903ce07985308dcb3dbc10992908a4b12e40e58069264e49240a440f38e260c6c07983ef8dce1b2c97941178fde1d74034814481e70c6c187869b022e14940798bfb146a2da45ee91bb096601a476b84151b690f0e25983c281e70c6c08b852512ea1b941f780f303f623224fdc375287e0dc2079c1170d22) (ReplayFast.packedGroup 6 0xa44fd8cd90baa0f4c0e4857107ba03aa089c03b258603cc089932087730c6c868411385d6044a1dbd27521fd0c0e34089e8822700ec18186610426487407992c30ebe044c986865f0cc218241cd860f042e047c7fe80290c6223641ee87a110520db21cdc31507dd0c0e079803b06361c4c89186e713861acc35a86b10d964304025811f02161b94306860f261a00a44fd90e717da3adc46c91912826493c2ac83d51439044e54d8aff20ae220c5f840f38076140c079853481d72f9454d8bdd0ff62e4a027ca35149a28fc7848a2880930ce489e403b9282013ca16803b0da6144c29a80eb0ebe0c0c191839b06c20c0c01d86d30a6a144c075804f285a0c8c1cd9291009227c4089881c87374a741178fc486c3017499e411387360edc1bf924320f1013e1b080eb00761b4c29a85130ebe013c191807502260ecc333857708de189a027c3610e2a00ec36985350a261d7c089804f07660ee484c8dce822700ec36985350a2603ac8278e4d022610a403a4113862a044a1b0c03b0da6144c29a80eb1c9a0c0c191807506c2413c214c52b07d241c45c88c6486c31b5442887e70726414447a869b09ea3ed477e435b87d23194838430385d6044e075803b0da6144c29a902e81d700ec9c686d30a6a144c3af811300ba1c544ec83610cbe50b407582d5267a25347228705060626ac12d80cf272a15fc68d43038da6253438287150bc2176c214857f26920dca075c03b0da6144c1b083150daa214c9c685350ebe044c02e871513b2197c2f6942d0d8a03ac907825f06060e4c30587070ab615c45c687c08607483c36985130daa215c39488510a6a2534382824f03920d94a128e6f06061bdc3e98a7126ba4e4c482945315010c0e36985130a6a39bc36a88590eb621443f38853138e0c0c0348148860727049e389da849f1c542f085db08524e0c24b938b06e503ae31f868b19b24cd42b880eb250a0c0c127411386c211d41ad803b271a1b4c32f89d9022650b44e9825b19de439c1b28513103a1a5c36a885311fa1b4c5f685130a6a1b144a6934107ba19cc55194250efa1e6c7378e1b1c9e01a44ef447580764e34369865f06c22764089942d08ea266c4f8c2d523fe013444f499b80761b4c289836108ea4e3432f89d9022623f636a88510fce0e4c18a88fd0de613d46db48fd8daa0e4c36288fd14ee514c54348fd90a21f9c42984f50f351fd617390b08f372a0c3e0447580761b4c4ec894d0e0219cc9b0416f867e44e2089c5ed0c7e01261c9868b062a00ec36985350a261d7c0b7805f18fa3f6414980491ade044c44f8dbe8227044c36985130daa21443f3942d04c2032c067859f1956155449d84f50fea11d4a37867509ae4f1c96e4475a5c21e6c509416f8d16172ca16816f009a047c014810b21e6266c23a83591fb105be99a804908ea093c6b790f30afa02e447e816f1ded27661758360938f1b143e08a5b1506331c53f481d8da6144c36a88510d8a207482b87d514b63424573436180764e34369865f0bda14d4289875f07de0d84638804d129a19cc17686b50d821d7c9af915119ea149a1b0c03b271a1b4c32f85ed0a6a144c3af83ef06c2271c38a836f22861b4c29a85130a4d271e4e3836100764e34a1686d30cbe17b429a85130ebe0fbc4e9822b0a4d274e05d89d2938f0d8401d938d042e1b9498686d30cbe17b429a85130ebe0fbc4e1898906ea0db438187150e7a1b8408f92cb1f0520a63ec9475228a13521b0c03b271a183430786e5261a1b4c32f85ed0a6a144c8db87a110521c541b080f718f240c21b0c75f06c20dc2414c829138d274e06581e4938f1b4c29a85130ebe270c4c489c706c20dc4381848315464cac87f833b13a30ce44ed436187de0d844fd49c992720b541bb49c38d360b4c292491784fa4a7a46cd0e717da438c1ee48bb85a62246367830b06aa0b4c3678be0905303dc93781e48fdf18c41c4c38921b650ba3d0c6610426327421480cf28ca017429a85130ebd1d7621485d106e91cf615d91de8c7718ec32546958e26045c1af89fa8c5f03740ea46279a8e31a41db45cb862a24e445d45c19c9a148674f8ff4885303ec65443c385862c8a1dec589188d0e6e7d89078872313f480e430f9c4240a41f1901a84df0c8c169835517c5045e18d832305a61b341a9835521ca2f82039c6bf072100ee08b87150076140c289912328760c6c34d86e70d961a44025811f00520f4c76f84fb203900ee08b826f0a6a0c3c54e8bdf143e198c33a87ef0eba00ec18a807316a604ac0a2942d05d63abc11b823b1d761ecc766403b97be2a7426d853507322224085803b224e2e521ccca1f0d3649dc5a9430f822e09bc29a83c3062a0c3c1cc842900e619d426d839b02560ef2039c71523a621849be8073019602e406681db06e617643af84a3a82a0b2a1cdca7d0736017401d86ef168910a629a83b500d20ef48e980732412393a1deceff222a177c03b43998cea275c51b856d0d920ef4377805d14564a849188904861f14d4330830f0d360e621e1c675022e09bc29a8d5325e64ab4372805d0bda4c3481885df00ee38741e183ef91121b3c96c43c3a0e6354403483bd93ae27f49d98a0e876b04ac5b5439987323bf40958a7d196e2e021cdca7d077a2d7a1ccc9d7196e293a187c535146e2cdc5b5426f8636)) (q (ReplayFast.packedGroup 6 0xce03482eb0a2601d40198e9d064621c2034c0330a2640ba019c075007600cc4db80690af6198430783a91b42423a034c033007626dc266927900d20804259902480d300cc01d80750cc2183c8799297064604d486e860b136e133493c875f131206648788c8b1fb2097c737806906b6286457c4069a4f201a2019c075072600ec18a85cb0cc2197c305860f0a261d7c019857b07620ea42368c7d152e0da4777811b0d3603bc1f7863312fa27c426c8155143e4a3450941559e4e36bc11d812b1b7903be01d80750cc2182c289875f1a1600cc2bd860f18fa3bbc0068315023611b41b4865f01de0904127863526e20f540aa8e0f1fe20f8c7f6424f8a260fba120ceef0af6144c42f846128ea066c64d913125aa13641f781f71cde278c4f08feb13d503be01d860b0ebe342c2bd860f18fa3bbc2e583a90036003418a869b08da0da43038f271b5e0b5c077937102ab08ec72740ef8d6603bc6c1824d0c99026e7328da91cd500ce03a86610c1600ec289875f0c1e197c879809b00660d9c0aa403380760c5409a875f1a1600cc383420197a21b2a019c57502f2066446d859700663e2204dc03b0cc201d4289860f0cbe026c1b3875f02ab0474173879b191901a603483ef26e2393a04dc03b0cc2144c3af80750c161c1c2ba8d0b099a197c17383830c4a270c0348e4e80eb026c289902f00ea026c01d85cb05d6185c063c5f10bde006a04dc03b0a261d7c03a809b018e0c8c96382d3062a084c107860d0236197c45d87ef07ba08040aa8cd7026649c417f41558d9e0c545f4833f06c60552100c3150ebe00ec6c08707067e0d5464b819902ab262489c8a1e818f00ec04d90d524f201d40638f6f128a31cc100870102aa4fe481f877d0c4d080601d809b21aa49e43af807508da05560aa803b013643545e880c70d3649e476c839913460e5a0aac03b018e026c86a8240818f238c01d809b21aa49e43af807508da01d432f85ed0076026c86a92790ebe031c100906b0e0e19cc306803b21aa49e40aa865f0ebe1a6c1ad826b0c660fbc15e824e86b72d4c50d945484d72f4436a88510fce1fd45ec8bcf22422be2127cbd10daa41a442887e727d61efa019c59711b6392c77d80331e990806382916482ab284450f8a1722422772063c0750cbe17b401d809b21aa49e43af83dd0c6a18c4063906b0e0e003430680ef82360474173942f0712033c12e8200818f49e432f83dd0c6a09ac318862d0ebe1c144a6821305ca50bc06780bd0596393c11c839a813701d401d809b03c215e438a89b725fa0c5424b85130ebe0174835938309a203bc0cd92fd0af207842d08167049d026e01d92790ebe13342bd80750d12026c6d09475018e0c8c96383150426046c3d0865f0266199430e88bb04523ab471d800d0b2e4d4c98c898912a24b842428ff31c96418c82680df02a9031e26680750d12459401d84cd0d1215ec6d08f6f1ad631cc3d0800d105210dc1b68197090101d6330803b06b61c5493c84c911b2287493c80c700ea1d2c43f800c899300ec1ad871524f219843808703013614ac25484c9062a18e2264d27900ea1ecc5f58b5317be136c2b285850ffd026e266877d092a120404d84d4886f51d4266802908764efc21b91311ef10d6e01d85130ebe14842bd90ad06b607844bd89b725fa435424b8473099219840cd82eb037e17049268fc486b7148401d851328b2198440e88d9018e0d6c191481d944a0d6e330803b0a425164289875f0af6430c749835b018e207418a937b11752896290803b0a261984a2c8323018e14ac24a94650b81148601d8513144a078497e90d5092e134433080fb1c9a36cc2904a258a26133433088d90e9601d450ec315205d1d2e266874a94372f5425a8bea943303f457e42d785ae009c00a85cb0ebe25f463e879a86b7413c295835b1c9927ce2548dcc93e32d4c56b8e8116a1276683282ca938f268418449c38b2e12cc970906e8973286c3c58a18896712e42598a248dcb1b946f6499b8b12301a4a2c9390031241689f90fb06dd23f62c48a4091b3413c72683e920e1189e2cb83dd0c4d220e4e9836c903b498c34890788ff71c4c4a247d39f4e04fc75a47b380ea287a3cdc63307dd1b967d083e31f491b2e50f8d411425189e46d902c8c130c6c38983748bab3d3c726813b1df911d618d93e9004910a63d9905306e50fbe1f7912f1bce08e47b443ef9f3236147ac43d59bce3e141f18f7e87373fa47f8426b84d637d21b0c04b03e61b0c71485ef043109ae7d983e91f7d090693c8e8e82273d54738826b1f2103ce7f282391c4503ae7ff8edb05e23ea201dc941007603cc96180eb064650b4438803b01e603aca1d92c30ebe1984120836102260174907897525861b5442887e7269e49cc19d90fe82274b0c36a8859101a21443f3921d0cc2044c939894d268219cc441934e86c303cc075943b0cc2197c2f6803b25861d7c31f836101e603aca1d86610cbe17b431f803b04824b0c36a885110b21f9c4068113a43a0e4c27a9273146a486c61540eb80764b0c0799321022603cc01d92c30ebe03ac330865f04261824306805d073633642b88241241e25d496186d521fe214442787e70fe24d3c19d8b5481d7044c38a80f300764b0c3af831b22461b9c35986b50d621b2c860804b023e084c306860f261a) (q (ReplayFast.packedGroup 6 0x18523bdc59d038e0a520f5c77b03d527de520842d1455271e5238a45138e27da471ce03074a238a53fcc15188e10b462f4a719c86197a13ac2c304e91e1e764864a84b747fc12d878694df159c2b28b028ce3378c1b942f791aa1b54427879710ae1ca46ef83370ce20bdc537914915b129be6ef8337138e1da68a48b0a85ef2b8c4f482f70ed1286650c8a3314de271c5799121173d29be57a9121174128ce5198bbc94b7457c3ea86c90d4e30e4295866c9467271c5df4047808e361a4e2cbbb275e2efa420cb19138e2b6a195c32b17551da64208b308dbb210458c432b975a271c59d41fb859a197c0fd418d938a0634195893b0daa43fc428885706721f9c40f86dd1ef62af44e38a748dbb2acc8898a72865724ec36a90ff10a20ce43f3832a831b19d449d86d510a21f9c0c6832b956a3dec55f418d8fce1a2436e818d1ef628fa0c6c7e70ed21bd47bd832b187e084c0e5818d26691b766158c230dba28d24e2ca33138a42cc4e39184938b28cc52d86d510a2215c3f3881f1ef62712536c9c714cd296e5da89c7167928ce5068bb714631b645d64a25a38620242da4a1fa80614a48404a1194122eec2948a1090b70b3c42d4a1d885a24c250dcad5066e49fa50ccb3f22922ce250bc2231769284e328934694232eec5448b9d14121b5c0e58859101a16d24f8c2472269278e5bf8b6916f63a2c5ae49dd8cc629324ecd2f5175924c6666893122250e5e99b839692b32f2c5a28a8f175e283c88989590cc5271e36b91932225271659d91131755270e1178dd5274d1c868098c32865749547bd8db684ef494413b8467187109de928832b04ee21c461b467193c62c9c56f82f715dd17067948eb1027637a2283d2230b824332195cae516662cac4e28b0e84ef0b0c35088391076457c40b8f6b22262d12056c0ad0ce229aa056c0ad16662bdc5918b0f0bd2141a056c32b04020b0c056824704ee1fac33142778e42209413b8755138519c65608aab151e2b4453e8ad309c610b433840ad97962d145dc8ba3179a088c216808f1f2e02b473949c58bd21f2a1cbc397187119c62f486708657275c5298a0f13fa290419589ea9387023c60c43b7a50e0edc4c1c983255d0ede90786d510ae1ca440f88510fce0edc87f8a8314ce444c57d8f7b15b9260e34088410a2d25f6161878e818b03142da494d9d2a1fd2471c68d127233bc70193f504aa2a4481f48db8cea344246ccc390ada2b4a462cacf0ad2314a195c2cf02a20caa45dc4db09e521c634084668a431484621483d8d9214ac699482989b6359a29ac53518bd0e5e61b85e9072d2076a1686328fff2c6c5fe808f156d0ed63648a370d92309461c83b517fa10b465e467998661474629453792ea2a8442888530cf10e161c285368fdf011408f47bf8afe45723d9c10f0ae215223d0c9c706611e6e299922e8ebb30842af856b18051d2e2f286228e7b1a7c38ec4a924cd1a5634a856d0ac62c42371c5091e651b2e4738a1514011a5652f855f14c119962b28bba8c9f15ac5d34639934628c231ad05526b118ce8ff940b04b7032c12d93f28c630e747a5890a8c4f02941d286e28c4b3724068460782763b8a2e0c4cb0bc116be20485e08a934b2c9518be68a6b2f1c1238b2e8a5730e45498bae8a43304462d890f189d144e5fc92fb0e864a52039c6c100e513a63768fca85e71c2c1798874899b4f4c14944c994de30942b18ab687330e6461c44b98ae24062259c6c70d9228c223ec67f0cfa305221bc58518ad0f8e734886106610f7655b8baf16362ff461283b5011e054472a43d58b0a31621cdcb3506762b4a1ccc39d18350e5e55b8c25175e141c5fe43898b5e2caa1adc5330b2e0d6a1c1ccc906d90d86983855286b73104816430f94a630dc28e8c5685ff2acc19d8b1685af22cc519429f82be093a137c70306d6066a135ce211e7a04ec76e424f86a236fa120c33b066e2712100cd751dca2a3a0aaced71ff60bc47d241178dde0ca439e871c81df046c08e82e71a061b0a03acf27046e3c02034cc6d261d019e7a28e3302763baa019c941007601a418d80330e2601d42988d35003e25ec08d80ef00ce084c4c192390c9e1a52033c03b006601a403a831b0a620474077811b1a6a007c156897b00ce1b341aa829f19a609ba033c03b006601a403a831b0a6203bc69a801f055a372c01d803300d201d4389831b0a620474077801f0d3615ec69a82ad05d2080c08d897b03c2066c0de91e5238a0a7c84c86730bba20f408b806718d60c3ca2184b8822f1b6c63783610a9211ea077c31b1a6a007c156897b0646423c86e802b261e23148bc9107059501d601d80690e260c6c019807503c215e400f8d35055a04740aa80ef0426361c3ae819b0bba20f423e8117040227ea077c11d064603ba0aac03b00d20c6c03a801f12f600cc08d811d04820c8c16991591b0e0554662865a848300ec08e8069006601d418d8d35003e0ab42bc81e10e2603bc6c3819b037a471414583570403059c3ae89d882ab1c4c36d8d35003e15e40f0819b037a47948e286c305161d7474985dd0a9613a2077c31b1a6a007c0f090dd05da1aec96d8d8922f245da03ac531006501a629a8033807600cc18d871321a250ec89186e7136e1a6c357850d00d218346b985750332165c7ad406980660c6c3fd865b21a1) (ReplayFast.packedGroup 6 0x2c948ca8b1480eb0b0c95b403b9a121b5c42887e70f3a00ec3d08ad913be148c03a8e0105822ba203ac9df0cc6297201dc79d0c2e2b6c4f0803b0cae140c70082c115d500ee4f08adb0dae185c42c875b0e2a1b4c01d942d14be4d7416a8ddf07c64ea403a8503025615040a281c9030610a472b82371cb101d616a83e321ba297ca1689e1128a1b5c42c875b0e2a19a496883650852026c03a818302911e8696888e68f3b045c58a8b090ad635023aec39d0c051cb6347884a86cb0d944d581f707dd1be68a48b588d2715fc09584db0c0119a616a803300e200fc05d889f0459185e08b90468c2b0aec1b94605810e022c2aa45d790a6214497887d4812b036c04a45afa0da2aa429e8ba0845f011411745378d8a1b5c29b8dde8a2f4bec0f68bf8822335fc89390fd0221144e31f840d246914260f0857911e513c616d834d1afe1a4c3d0411182220c2226bd313000d117e1a6930e88bb14248b94411881a16ba1dbc651199d0ed6204840d0bad0cae2b7845c860f06fc0684303881a14ba08bc6d3016645ac0c688e5018e18fc019840d0812435446a80b3031a23948b580c70c7e00cc1668a13081a1044345875f022e15d463e8a80822f063436980b322d6031c31f83230066284c472840d059a046c17384110ebe045a117c4cd015202ec130418d816608bc31f85ed0646063436b8857103e0eda116c3312636093c19f8949234e21f20c6c0b30d1608bc7b7863f0d6e1afc0c683070ab61b5c42887e7060608b42b993eb0dae213c8448bb0845b02cc345822f1ede18fc35b86bf031a0c1c2ad86d710ae207c428915f0fce0c8c2f685e327d608b46c99138860f31f402f829926020cc2181c0b3045e1b5c42b881f10a2457c3f3863f0d7e0634191868b0bda1adc2f18cd91a7201742ad900904864fac116cf530cda2da48758c34831b02cc117863f0be21afc34585ed0d621adc2f18323266a011444f894100ba1b5c42b881f031a42cc8759184831b02cc117868b0c7e1ac42f68f6f0d7e17c435b9335008a227c4a0805d064608b430f836720be0632116c0b3045e18fc35b86bf0d6217b42f8868b266a011444f8a471282017419186d710ae207c2ce822d076908be059916b00660ebc1d38a97113e08bc98f8330845f02cc019942d0d160ebc1d584cd266a3f4413040b3845e02cc49c80c7060e185c181822f016624e406383070c2e18643808705065643721cbd2fd08262ae2195c00d1a321e242bf833f1b7e063c2ee86690bb50c1e11780b3006600348a982f78afe3462059c32301660bdc94e83038ca200ca17bc6d305ee51ac846851685ef0e4c17b84db25190bde17b83031d022da47008a3485ef0bdc575430395b638044f042f79d022eb2059c323045e1b4c4a280c70c2a02cc9078396816702cc11786190e020c0c17b86c10daa2144427915f2112144c0f082e713f50bde907936103c21b5442b8729241e1b4c17b8a1886071b4c368822f01661864176811d0daa21443f3920f060e0c0c66086fd128a0ddc36187f50aca0cac22f83292646378c6c1445fa2b60d5c15b8d8286071bf436983030da21fd2059c32301650c0e3ae81ed248102ce11780b306060e5e44d8d0926d903be0f09360816708bc4a28033074e31cc1d583930daa21443f3920f060e13d4728832b22a64de405986d3045e00cc1d58945074e31cc36a8851241e0c1c3f3839309e2136436880ee86570cac5ab4307a51e0c1c56d41178da20e12059c0b3022d0e3e87e92b286070c0c2918db6845f0c8c1c786ef05aa4374019942d23fe227c01f92b1045e1b5c42b881f07ba0e5c02e83b4872f0e3c16a90dd285a0f7436b8857103e00cc8ff889f256208bc01f881d0b9e0e5c3028d39076b1b4c1db853307dd0e5e1c790dd00660b54a1691ff113e4ac490783971bbe0ed437786d710ae207c42887e70da61b441db87f487bb49741ac832e876f1b4ca3592c522263caa1dac2ff1a1221021c7c6d3007600cc91e86150bc61adc02e838f143642cc53b90ff0cea1a04571438f8dae215c40f8307065643ac5338c0b1ead0cae4e38a330a46514a183d08d065509de2c184d684bf15c42a940af8a22486a056c34310dd00ee01d825f002602bc084845f002602bc08492510066043c0859073040200a405694610ca21c1494e838f0726111413b83b5105109de1ee8a36815b042483982010052009c11780ad0f66235413b425f8076042c087825f0f3a20f212fc033076e5184328920f0e0a4a741c78393060e377c54189831ccd00ee12f8959275204d408f803b08bf117c9158bff20e6080437c87d50e5a21cc536846728d60d0c167930494db28dc8f58b6a80774ac401d495984be047c4ac8033225a1e763ce8aa30e2a1a3c8a64959823e00cc896883da50e1e768238ddf1a822a0a22fcb45151e283c5e38af7174604ac103808f1cad097e08f803f285a097c1178033241e1a441db820120e6117c41e87cf10de1e744ac8a6d064a091c8fc8ae494db3e4c7b082371c090ede907839714da377a1cbcaa703da25d2056c44500660edc907845f072e0ed40564a6d943629b493a43038cea0c0a540c29321fa0fba538ca9109052506345942d1282401c523d30f05524a4a4a0d42d1fb22504054930f2699250614982910d16011497c45078a0e250230ac68914e2)))) (q (q (ReplayFast.packedGroup 6 0x28b461f43ad927200cc34685730a3e519c85f83ad11c60cfc43e857f2596047a28fc93905aa00cc25f84c718da4fd486b451b84aa034213dc075024a13cc09b86d710a2487413d86d710a21dac36b8859101a02bc50641378d1a1b5c42885770e2a426469c884b026e146c0a88a311419146e5db8c230ada1daa279c12500ea29ec2798ac701fa2ad2279c68d0aee212c5468e0113a90b76a3390be824b1b5c427908910a201d422486c70bf2481c16e803307b23424279851b0b72049474892bd15dd049668c86d710ae1ca434f848b109e422438581b1248a0a84073885122be33a44ae86c70a1e04942b481770a7a235c3a8451b8dae214440a84f30c96179c684803305ba17e4903884f2112215c394915f0d8e146c748858b1a3249142dc93850d3e163407388d703d216ca28dc0750b460f642fc92070892143e4ae86d710ae1ca4428915f1a32491434f812501ce122c3dc886689e70b7468485f9240e1b5c42887e713d213cc331851689e71b5c428939316310b7636b82dd1a1216e453442dd85ba13cc66d908d14f513ce8468a5685bb2a3466d8a5880eb00ec10184f30dea01d416e909f0bce48dc60644f385ba19f46ef803b040638c483640758076080c34186d710a22054301839d10b2203416e888d0bce30ac287807485bb13cc01d82030cfa427c35485e717f62aa416e8a2888bb342422e44f389e61a0c01d8203111a1b5c35585e710a22054301839d12ea377c28b884f0f2e2ad419c8bad05aa49b469c8285065e0cfc8dd82f48a2f4aac55a44f38076080c34186d7111a21442f388150c060e745b444cf873a13ca22ed35d0ad615b452e44598bf218d222ac21311c90b7e37d86ff0dda165c2f084c5259e001c26191dc801f1b0400742658cf60992097c2df025d10a633a936087cf19f43c54365816a3f9a17dc50b16950b762b68a14845f0b74759421d8ad63d220e9c705051a06061f3819a82df0b0c5a6414392f615e4580862481df33548bb409ba1ba0b54677835902dd016e0c08752807700cc191809b0076045c36986d710a2215c40a915f0e5236ec077805b043a050c06c864b0726074c46a85331be6491412182bd04761a7c14884a90b3a393c211862d0839074e36b8851102a03642f38dbb109e422442b8729103e457c28b8ddf1be61c2c22a831f167243ac5cf4143813603bc10e805b0646045c36989e311aa27641a1885b237603d647380fd1819016e08b86d70076016c07a85b9252a0b5436b88510fce1b4c46a81d281eb016c16a8dbb0dae16e436b88510fce1b142eb86f7045e195a077c117013600cc1ec80ef028603d213dc76b177d03d66dd86d710b21d6c427908910ae1ca4428915f102a2a8c6ef827b0bce0364325870b248a34646f9845504760a8418f8df70d3e4f64500891f01ea052213dcaa30dae214436986c50b5e09ec50f876b177e3a2c5d6427b93b24f1c92d41438286026a116ce770b3d050e0778aa30dae216440688510fce1b4c2dc88d524e635046158bfb0f8e28d2077c0ef057a045c6dd924481df050c08b8dbb0dae213c84488570e5221448af881504f614dc37b822d0bce03643858d191be6115418f845d01de4b7213dc7150dae21448af8571045a179c9b08d190cd6076c2bf8425123108b64ba92c524b61dac4ec414385aa0c8c01d83e30e2a045c6dd86d710b21d6c42887e702de16e44ba8ddf045a0a1c4ba92c524e64fac51a8b692376050c0e4818302fa0dcc1968e54845b25d416a816f04aa24e486e86d710a21f9c0198d390532011444f822d045f140c0e9d26d11ce3dec602416f85224c0419a4145845e4cd2077c4db0d95026e191803b013603bc08b8c0916b21b5c427908917ee05140b79201173905be02d92c91801051608b89430dae21443628aa5028a045c6048bf70a36250c36b885122be1f9c6098dbb09de1aa40b7851f0cd903be04d86d710b22034427908910ae1ca401d8263022e250c077817903a6290c6dd8ddf04f64524a298b7684f72eec499892f0f524adc9b985b5057e0b1483d921283a7045c4a186d7109e422442b872910a2457c3f3831d05aa24e402d8a431b7609ec8a48d97184e074c290427b90a21f9c6188f7b188903be07786d7109e422408b867f04f6113453c9201158509ee08b8a1081df045c4a186d710ae1ca416a8dbb01de452456140ef94861b5c42c880d01de05bc198889f008a4d7c13d416f948605ba13dca430dae215c394885122be1f9c148824322924e144808c2681df31443e38a4c8137026c077821d8e2a045c0f08dbb26c105165ce8dbb0a7903be08b8d131a822fda04dc67f0e2a03bc04d405b85aa0bec02d908a8137045c689867f0dae21443f390e10dae21443f387151a262d1c31c9361039249ec6638fb480770c8c01d40758b0a37fa01dc03b0136051466d836517f61b5c4288815028a087434282070f2201d437b8459058609ea03ac6d710a20514214868510ae1ca44f78075267110a63698aa31196287c5579121153d0d9610386d710a2205410e8cdb073a4bec1b28685213e1aa469f43658da6148c79d4145828a2c0c58984cf0dad0516369926b11ce03f4583409b8dae21443f3803b022e290c04d8145184e44845fb4145807605120e9c1d317761bbc4a690dc828b1b5c42887e7022e250c9f5409b822e) (q (ReplayFast.packedGroup 6 0x3bd41788e408e7b072c39e4513815a2f2c3778e2d2396342c4a08c4a815b10dc3d2887b0d16144c568895d06720e0c5c280ad0cea318243dc6c9186d144e21b87a50d160e0c5c289b90066084c28980c7068618641d58c19126619fc28a47a5870631746308677170a196434883430e1640f48de887704621ca44cf8fc88e5b0bb4025889f106910de5998c610cf6294c21b8ad106760bec61b443796660e0c5c284370f4a0cdc5e5872d05aa30645298c610d220b0c966869b025648347678edf18960d6484547a5966610dc3968c19186e15ac36486870f4a237c97e47a5966610dc3968c19186e15ac343850308cd10de5998383170a31840068bcb0686339c3d2887b086e1c323fbc7f7220525762b4856318ae34e4625438386460c541c18c61129a2f2c4ae8b33048e1a447ea495d84261a444acc659206d0e0e4a681f19c1a0c5419181f1122e4c3c1c1494d869a35fc18a832321fa245c1c1494198ae495c60c472d80661cb42628c5d18c22ae4103857f21211cb638a92390d1234e45e58c6118960cdc33d8033098a30dc96686c90e5924ce25484b521aa315a289c0c70a25138628884e0925f0c5c3668033289e17821c8d03507223b7a492c6190dfa1b0a490d23d1e69247e3b991830202056448cc53b0b2d14be93c852f28e104461a683150221241e9388e7892031a0457d473d8a3a1cf2479c213022d239e101803a86270b6c1c7831291cb1a1457d48e199ce0d0c6cf48dd86861b8c7c5888c91af397c1788e70919750dc572488d8686283a443c13b23d121fe296803290b7072484b425d801a097209fce191c3e14fc6e1413d827a04fc6eb485996d615945be48539cee1682420ca13006520fe2f381948247048c9d7483d873a2372414d1a5233e21ca40ec56524ca4692403c6c923451fd64f58247141d1f7e3fa87df194d0a3e9d1828f217118b631690bc8947033405c80cb0826128a3fac4870896211a2a6c54d07dd1c4638890988f8f014c02c8e168b6b06d42da43618aea0d823d9c41308f5045635981148f533e842488fa882a719640a94295832e0a523d0c9a119ae45da04bd19d012d101653f84048f3b084c64347978d22056a3c7c0a32669189632a915888bf48a41b6845f06a618923c5c68b0be2083430c475f8b0634a23adc6ed0ae6243239ecd5d22363dea396c4db0b12157c8e390ab0726516a144c34505111c7691e84c528be1a241d58a8b21911b762f48d008d971a0489b8afa8cd316147e0466184061e3a32bc6911ff106ee1848cd706e1044608886cf0375191661c856518b1180643f889d0726109495f45e185a618042f0820b190d18e646e8d7b1dd118d68ca911b015d189604e80d088f311e4589856d14c5180616986170c010c36a118ca1227e439418680cb0265185e1698c87023a046c1e78ca08c0350b42f0c5e12612248465045e1861a0c2c7058c968baf28dc61681cb156d16e616d834d1a86449a22fc295053207c422f4191861245441b68e0d03220a522dac9a106c1045635e86c1022916ce363867d0a4d16be2b8859320ba51a22d2c9972349163625493dc8a831df466184808a4f1614466450f94de4d2c58944e189c63c82120c24113a2270223cc56528710a268be897884ef1bb449241d38112021414a40f58af2007c69a81e104f6074c66c828923ca066a06cd30f1c1a0c2a027c07501b200ec07a804f0a060bac4db404f80ea036401d827701ea09ec2fc8dbb04061b54470884f0bce1fc4027427b83c21c5469c828b1b65013e2fc804f04f6239c5ae9205180909ee5b49205184503d636988d501b200ec10186d510a2205432585f91b76278c47086a901ea46ec61585850c0109de06c803b00ea17e413b85790e5a078438a82eb13f509de06c847900ea003436985f9208e09ec93586e304ee0cdc97d8dde88f303642fc90470076080c47085e70daa214403a800d0bf2411c97d89d90a8227bc4738b0c81b31b4c03a80d909be235423c84df814a1a34019871521320784972903888f31a342bd803307b214cc26f945d0ebe1c1c23c8c8b06d209b40fb852688f31d7c052826302f211e434d8e1d1d0e262441f44df9b1611e481740d980ea00cc06c82f7898a0bdc55c4147898e44aa06cc97101b103f632684010c8903662fc920700ea003436b8851102a150406c8e81028e27bc07e89c4828f159485192171389036601983d908921b5c03a8851109e215c39488590eb642248af857b0a1e036407e8b2881b341141cf83951a7e491406c913909be33a438484e1058a0afc0e481b10d3e081424581470e35143e2b2855f0a1e2ca22a0c5411d02201c5b48c2b175a35f42d286dc8a832b6ca298aea8a7b2f2419b8b308a6f1c2c28a871d10e504de36a813710a2215c38087290e79036636a9139067e03620a3c147110d14863308659079a107228fc43908f513ce9048e132342227223cc68d0af631f41758eee81b3214440a80d90726215c394915f1bee1a7c350842509520af423c870106e50eb60688a91250509ee3698bf51e7509de36b88570e5221448af9344826f1b5442790890e16241c85241258c9626d45c1407580ea1b5c42b81250d1a22fc092807509e604dc13b827a85bb24e4019868d0a3e0b7213bc3ad0a4214dc6118277146914de36b8859101a4b240578a3e8a43) (ReplayFast.packedGroup 6 0x343448165052e00cc18d892f289e03649d788130fc6444c0c64215807a0334131800d09e508260668263007a00342a141dd807a0334131800d052e079c123871303e60cfc1b8836f03ba4c8c63c8fd483e71bdc6cf832683cf31442b28c30832331542b28c34831b2eac2b28bbc82cb00f40668263001a2eb42b28bbe81b32cec2b28b3e81670334131855b01b20c8c0b2818d2502013c05991ee831b0c6c6b986bb05d9059694a80cd007a1a2494491cf23de0ea409bc2c3040e09ca06cd295019a00f410180d90d124a248e791ef07520b0c13940d980664a54066803d0de603648f78131251e4a02098c7130caa219206cc55b01b24a04389831b1ae646cc05840d9819a336c8e740cd807a143c1048137016a1a3406692810c3e47ba066c55b1eba00f40c693c10dda143c09b80a50d1a02d42748315019a1af435f86b11c4a07cc06c826d058e09bc0f3816500963f5c82140cd8ab600f409b850f0d1a02940c683151eba4f041d880b50412064406780cd087204c429785410d9e49f20c8c55b007a04dc287818d062a08541588f5d0d1a064445b845f02c235820c8d3c10dda075c9a98c8b0b6a06441b042b18d1a13a4376854f116e4d4c1b48cd71c7508562ad8f5d031a00f410a86b30d82139c191850f026e00f465c86ed1cf508562a892df0b3d06360c6803d0a1e04dc05a82092502013c8f7418d8ab63d7410486f7031a013c42c82b10a860d0c18182150296367c8fc430384122352158c209007a059c46a8215841221642ad8f5d007a143c09b88b71af2075c3928215223e055e75381571139063601e850f026e02d4104855b0dee17849018a430daa2144427879f2112063414b8167116e00f409b816703ba1c9410a857f0e1a0cfc199882304aa3a9a14bc6651751085601e81d703ba1bb428781370d1a08242ad85530aaa42bc21c853319164d4c1b480d11d420ac4136418d8dda1a349d091f90486052c1368c8b116d04de104803d0a2600340c68137211a4d5a09bc3150412144c287855b0de600cc9358215026e07b48f6923d060508262c6864f0606143c389803d1f721bb423691ed0a7651640c682150636195c1ec8209052e4d5a104c5e70de61bc416789310446444c3d68821102e205441d864b0bfa1a7c10484eb0e69195e389865b223916362c6864f8636513c019458d8a1e1d6c01e855b121a02d48f780a50d1a244c0038425239e179c2ad858d1dd1143e287855b252a1bb401e864f0e2641ac4a192fb0de63d7418d80332652478ca2784e522be2fe476587428c9f3d7c3279295007a156c3798f5d11e60c8c96389430406082c08d918704ee2fe2327c04f11e6250a30fd21f239d1786619856518a5150e5d785651781144e58d8565165513ce279864f173513ce2b28b9688f34ef451743ef8386326a1d8c3b1055e13ca1d8ceef28a209b21d4cb8917490c0e5938565162d0856594856516310636575856515dd00f601e818d11ea01d49f0893b0dda2a8c2ad921d121a11e4091c12311c9083615e861e831b2a8c344855b031a4f8449d86ed1ae506362ad803d14ee1e241a18a87041a24ec7ae87090afe406410a80171296063210ac2150ab624ec551803d14ee1e241a18a870d120834384857f203225b47ae8d030c3223cc113c94b0876507210ac93b154600f453b878906862a1c19f83a90762380c6848478841b34ec43a403d8a264f842f0851327c21bcc01e88f50646080c84f85e7243900f6367851327c22a8c49d855b0d12368491e85ed0a860af41618479042a4bac1bb878b041a089c8cb830324f200f41f745e1958a07b490e45438de64912289d1590a2623d42a186530065150e49d86ed1546156c2a1890d08f1150e76a8ac48a27156c49d86ed15461a246b942978d9a0c5c2f0427f8d6e09fc109923484ff1bfc377868b052e09fc106860f05064e5c241876502b509fe37782970dda1aec35b86af0d721a2c49283ab007a1d3413f8299020e3d0c0ad427f8dde38343a7827f046a1d4a14bc6b7042a1bb405a868b04260a5c74d861f242a32c40834437a832219a0f3c57b113a079c2a8430f8dde3c3489940b5816a0c3a1c1c655006502d604580b5018625ec44e8cb907561352187c68b0426031c30c8233875600ca098ca91113902b60568bcb086e0e0c09887010d1631746308659046608c4187854314a508ce21b81310d16196462e8691015a2f2c1c18cef0f4a1d8c1408232861f1a4419f823106b246f4119cfc9046a195a098c2330cb20c3c0988c610d22144c1ae9036861f02b45e586ef0262342c62b8a530466317421b8383170a251c6308c4b117e1fda098c23318ba02b45e58383170a0c3c67787630cb21e94348903d04063f249da82f102623c0a187c383046208cc18780ad179610dc32c8a530a860d6417582990b3a173a2a1c2d521ba46cc1f192e906be09aa187cad118ba1c5432c8c57061e080c3d2835d06c6150c52947a5815a2f2c6778c6104861e1a187c71518ae02b45e590dd06d2294c0e586911ea108ce0568bcb006610dc166823306ba0d9c6df8fd90216064c3f7423394a631842898ad10466312c82f8d391832315c18781cb018908ce1c18437015a2f2c16a821318c2144ca16823315a21a4452983e3186e2e14377853b2012090c39e8c570cce3064989842d1f7a))) (q (ReplayFast.packedGroup 6 0x37642248208800705e46f681331f5200047d38fa5064e0f6406f81931e16067c24d87750ee647548c194110006056429d90e907b504ce0058f9f00023e9c7d2832707b2037c13985a7091604cc0bc817d1d6a094c6f680e1030a3cb42d487750ef213dc8ea87b71f424aa49a884bd07ee39c47aa8449008e4ba20c2c1dd02fb000409ac4f91f4d04ce0008fa700163e7c02690cb026504b606f889f03aa273a080c7770c5d002e0008fa71f4a037c139800b1f52169c24581011e5a13e475a82531bda47a48eb873902f21edc07f88468203002c7d480011f4e3e940998273036a094c080400b80163cb4911827300163cb40dc8fa5020337b421a81e480170e4c000832704e6002c75a81c304a61074250859e8017002c071c3111bd9002e0d08fa500023e9c072832707b200d407140019f4a09cc08082b500023e7c79680e5064e0f6406f91e90e721edc09a80ff00163ea42d589148017002c1e340ff84e6112422b80a91ce1002e0d08f9f0a060c9c005812d01fe39c2096c0df23d21ccc8e0850307b206140bd8fa11e1612840df859e81ff3b1c5c88f9f0a060c9c01e8273008a02a444f8a9708923c2c17683b102fa46dc233869d1f29002e06f91e90e661eec398800b231e00d4029832707b209cc68689cb110a273c6408e71008a02a408f889f089203fc785812d02b20b44782413581be00047cf80631e5a0c9c1ec8179190239c40c98f0b033e073a000cf2d064e103c20681a700023ad40848f7505d2329409a4001864e0fd47d08489081e1f1c6f6840d01ca0f6406f81a103661cdc954806b1ce200049748f750b360a6c6e541b382f21ddc8e641a7864e0fd47d08489081e1f1c206804d1e5a03941ec8273023e227c07f810f02123c2c0d38eb500fe13f47d485970a7606cc8b8815902f639c4665846919a106ce6f680df0e6e166c14d92a91ce24ba46e58f7482033e94193810102bb3e7c2068faa820304049118dec8203037c139805301c247a4398918f001610d421381e51f5206740da81b3036e122c75a8f0b049e3e7408087b5109a0d04503858102b910d606f8179032e10fa168c7b906f610d465383a307421c5c2f384dd1ef60b44356443f990239c20e7c0df039e37b2193c5310a1a3e9a086c10f021a0dfc687832687d33b1c02683e910b90fbe74e83d11f590fa61bf8a9712960bb21edcfa107a713dc27d8fa9078f323c75a43b1878e037c01a91e90e661eec35283b11f410f1e13983db07d23e846428dec876310047d543a984e6124c269432589ee0fbc7d441ad89f63ad2099c4f91d69037e0998f2d064a37b40d681331e5a037c7d285d104e60ea426a84991f590ea606f836b9f4a0da62098faa864b04cc125d2231e59037e192836901be04cc7968273049607942bb80a884970c9406f81331e5a06dc649824a864b037c0998f2d2322343c13981331e5a037c1b4832503b60dac38a8b9912220a34703436b81d2254c8b44325864a3e840998f2d04e60da40f281b51d6a06e427e8fa886d3037c09981971e590c9606f859d0066037c0998f2d008a065c86580df02663cb40cb8ded0fa6100497491b71ee9010e7cf8273008509f627d8fa081bf09cc06f8f9f008637b40998f2d1f5600cc20681ad99ae1f4a06fc27301be0f641f4819180ee37b206fce7108ae0e4c25481331e5a0c440c880df06be0c9206fc1331e5a0c0c6f6805308ae036c03e835f1f3a0da41318cad0e8a47043db88470b46037c3a3819d037206d491f8fa91d6a1f4c15284fd04fa3e847ba84010065037e0998f2d06d6098c656873b1f3a0c0c68780df054a0a046c040df9f3a036c03e87cd035a06a406f436984e60d8616582af1f590c967ce80870112022c9348f0b1f2211ec192892283230c446f68e711f2a079c3de83111bda3e54738819103cf115c39f87c9006e098c0f341919f2a37b422b803902663cb48d592e704760d847d08cd70fa610040c8436186f212241e386a507461794a2288210e950c9e86f83d2862300fc0e0430389163eb46a68fa8826709cc09982b580e237b20e0c273219904ce15a8063039205047d3943d026614940e081091a6a04d609a85330d9a0c2a099c063039204ca15ac063039250f4169869a856306942d5848b06220a7214bc45720fe319a139c5df1f59038e2d6814123b6504206cc14100a6068c07180d8842b121c7d142099e1610fc7d14185a5521ccc3dd803108ae320465686a50306061443841e784d23d547c882b51f59077666b8eb483ab05ec78541918c5a3eb20b2d14b006e098c1348f55056a3e42099cc972879037e78589a11d6903663b880df0b5a0752002c48901c212f43f091ab23aa0012066c5e7014a4f74254863881670c5430b403d807a3424066403d807a3d7c01980d9019a02cc056923d0bc204dc32240b3819a240441c915f1ed6191201ec0d9019a0594019831b289e2fe401e865525f611d41618660807b0c6c019944f17f200f405980cd04c6046c66081330de2250c49785e51bd62d5c4e18813059e088c3d384db119211e20b2c55b01661bb46b98689063624bc06c855b01661bb46b98689019a00cca27816503ce428c0c8818d8586081c3c241658ab602cc3768d730d12033409b9203059e156c05986ed1ae61a240ee40d981661bb401e80cd04c6156c1048d73042a) (q (ReplayFast.packedGroup 6 0xf647cf8fab021a0fa2021c27300020014687849507f6307412c403784e600040018d0f18ea02a4346803704b23e9201bc00104e6000c054857718ea01c46f68d0f006e3e7c005848b1f5216fc8614037806e000c022800506fe0fd41f49101021a106a01bc00104e6000c054857718ea1a340388ded01be343c8db828300c62e647ca8f9104b23ea42e98dd11f4a0ac4796400584e600040388ded0b46037c6878fa1006e010c7d286e5091203840058f9f008e112400284bd0c3a1f848ea8fab25524d447388f5508ee15dc3078d630cb9018e2db85bf1731011e0058f9f01c2000c00085a301be09cc665933b1ce20e049548fa30e72113ca074043806e010c7cf8003250a39c402680010b7a3ea42e88f2d0b92037c99e889f023e118478592cb1f4605ec29f89cc808700042e88f2d0b7a3ea40d2827300e237b406e8fa10b46037c1ef8035265d00e60808736806f3e841b5827300e237b4244800b02b9004e16682ca8017000c00085a301be03fc8f49259108d000e00085a301be05e40018e71008a065c0c98f2d1e16067c0058f9f00263e9407281d10eea47548f481c11bd9004e0058f9f000639c40cb8f2d03263c2c0cf800102f2168c06f82731a1e004c6f6803501ba07443ba91d500d60f641f5842b1f4e1254268847304b1004e0018e71008a09cc63b80031ce2011400082731f420e2c20a8fa7000639c402280011a1e004c43690b909ee3ea2009c2731a1e13dc7d4828f092e134420b8fe28017000c73881971e5a064c785819f008a05e40008273001611c403b8013081637b2009cfa10b46037c68780dd03a21dd43bb91d500263d549a8823b07ca3e547d3886d04b1004e42f84711a1e18ac141828f1f2a3e443d4829c8017000c73881971e5a064c785819f00fe05e400085a301be3e9407281d10eea1de48ea87b700263e8402c8489140a002c6f686e526a200dc15f8f55008e3e52005c0131f4209cc6bb800b1f4d004e139801300f237b2009c0031ce2065c79681931e16067c00085a301be05e47d280e503a21de43db877523aa15e41398d0f00c6004c9a88f5510aa358c01b804725d20fdc6414037889211a410a84bc80270dfc0018e71008a02141ec8fab10d204341f7802c800700040bc85a300063e7c0098ded006e3cb401c8f0b010e010c7d2808d07b21b941bf8c731cb5023606a80df2552056439b8fa90eee3a92021c0391e1600dc79680131bda000c7cf80011a1e010c7d3840704b211bc1d9860b0c223dd2021c08701aa05e42d180df04e6010c03b8fa107ca4aa4399873723821ddc0e885a903463ea47ce849707c20bf47c880911f2901de1f990b6808700c406a8d0f089211bc04990b90e823ea43bb85a8807300dc04680010af23eba01bc1e10001004e0018042801713ec1298eb48007000c06a80d7049637b2001c1790002168c13980031f4e004c75a800b082a321403b8fa51f420f642448296801700e41c981790b46037c1398ded19023e942e88f2d001650ca009c0031f4e00e41c9800102f2168c06f82730212491c7d482531bda32047d285d11e5a06940e8800b8eea1dcc8ea91c12552024c2158fab089212548ab40038002140c4db400181be09cc19383d90002000c7cf812d001605e4009844908ca39c401c80371bda10541ff825301b23e9a01bd2a901aa31fa009c001075204b2005c12d000209cc00584650151002e13982b51ce20004096849300063e7c19383d904e6002c1fe8fa106f2004c269804b04060c9c1ec80df25521ccc8e080d500063e7c01c803d1a1a11248a580930442098c19d85f90d0a369c7c88269047a1e043e0401381aa037c1398f5509a611248a582070441002e1938e71000204b4249800b006e042c7858013004e0c9c1ec80df25521ccc8e080d500063e7c01c8001025a124c13984d3022611242318f952296024c134826302f63e4410c8f2d13a6391a089c10b1e160c9c1ec80df25521ccc8e080d500063e7c01c8001025a124c13984d30892452c049826302f649c40f28f2c8017018c005403787b239c406f92a90e6647041398f5509a611248a5803704c6044c7ca927112cd002e005811e825b04b47d3800106d20c9a096cfab04e604b41298ded00063e7c7d1837b00020c9c1ec80df07fa3e8424681331ce24aa4229873109ee1ee47d48433092e070c2cc41339f460c9c00083fd1f4212340018f9f04e604b41298ded006a014c04183d9010a04cc0bc819703263cb478580dd2822475c0cf87311f521f3424b81c305360342099c045219604b600083271d6a3eac20983fd04fa3e9a005c04b1ee9000e0008327080e0fcc7d38fa1035a0c9c00083f31f42101c1928fa680033e940008fa7000616b47968cd71d6a00047d3827d1f4a000c0008fa70b5a3cb4099800b1f51000e0018cd71d6a04cc7d4800300023e9c27d8fa10017128496b400380163e7c0008fa7064e09cc00183f904a603660d68fa080073e9479681331f52002c7cf804d00023e9c19383d91bda000c06c812d1ce1036607280df04e60214054844908d23e8c0418487097a1f848ea93511eaa46dc7d68f95129e03647ce40039bda3e9479681331f52002c7cf80011f4e0c9c1ec80df02f2056473881931e16067c24d8003123e3ad20acc0e501be00c495487330e6e47043bb8093210a) (ReplayFast.packedGroup 6 0xb8ea1d820305621c4c1f386eb0066195489286e70d6626dc53c869b236627e44c482e30e1215fc2c48b6f04d2097a171c8730fce198c5b242b590de1f5444b400180023dcc11b8e1e85631c4c37587fb056200cca1d8655040630bc15a864b18690ad63fd82b10e2620540e18c3485631c4c3fd86eb0066195415082b5189e26dc1588aa718b6070c3f3910d14950ad63fd943b0406449426d867d056a0b445ad869b144e04ac2858ed885a30e7474681dc856b1feca1d820305420ac415a864b18a90ad601e881b0fda443452242b18e261bac01986550dce1ad435789b70e2241da150d1950fce20242b285050b0a22cc2d8833f10b50a761188de306dd011e96282a1168e179c33b86d311aa427c101804705390a869628e8111e64b4214ec6d7109e422442b87290da6235428187090d3e15fc2548d46847b19dc2f3823d213d0a5e611856315690a3e346921e84fb26340d142739dda38d409d8f4684d3042c657818f00c5096610982ec800b001433f84b517a500168d28569067216cc43c880d105202bc0028c310cea12cc293400584b20ce42b4868900660eac91e82650caa1a4467686bd04d209cc8d28879101a02bc4148a350ae616142d186751056001429342738ae6195467685e30d7a48f434883ab0d120ce42b485850b4646944398879101a02bc5288675124e1f54002c4251b2a38bc00242698b46165c12c8033247a1a4419c85690b0a46946ca887321121f3c3fe8675245a20a46114265905248dc8d28879101a02bc51b425b8396038a12cd1a510f2203441480af144107a60f4817b0b0a07a40bd870910e61f9c8ca8a0284a71b1c43541e983d200cc395852d14163c744f6822304a6195450488991339094e0f480330a5a0ee20f4c2591412094c427908910ae1ca4428915f102a283c4498a0d0bce1c243258df3279a1b7c2c7859104ca07a49a14259941e096412988570e52240212cc8f313b5094e36b8a0e8497192c11ec203064508861058298834719d436b8ef31bbe215c7b287891a320a842b7872903461a7a10ac31509e102de2b084e30b124c0c3848873102a1ff405b88b0841300cc312892e83ff158469840ffa62a03fa0f9c6ed061d079e06d908483bb15ac26741a58e2a06920eac55f191107462fa89fe839f45ac4a241c38cea478a0e0c0290a9106fe360825a837300fc28341b5a66629c20d9c2f9071d06be9fe8678835b15ac31841a98cea14520d3c939218d069605c836482c74c540b191fe8347039c24584368343363c98b40dd868603720cfc9990f46112c778418586864ae20bdc185178205ec5dd804f06461b5c1018851102a192c5df419183de04520bdc185178205ec71e41858066193c18d8bbd03222eec31281848323193c5de831b0bf224bc0c2cb3f02fb270c06a417b80661a2c47982131782195422a919728620512028c3ab00a10596507812b168903960728ae482bb1464881415990e6469209ac1f722860a4a099d067091e4162096c9f714a9044e197833305c64e92086c35106e5009e013909482031c248a0909a81ff31b419740e5840e2e02066c57b0d1a0332071c5110b0a349a06fc6c710863bc43f688a281bb091c0f981fe81b30714a1a40d784aa0d3c19940d58446000a048c67d0cea0a9c61886f30a46268a03ccc290c4501c603880791626024418b879d125d02465b18091262201e418d80959386000a049c38308e902463278078811b389c3038f4080f301e46138c2d00d6013a03ccc2d00e223cc589406b985a01ac61586f505de01c4589896f12e61b5c779885110ae34643c4915f0e5206c4150869f0916039c2cd925f06960c7c6f9807880d701c45898c2d00d619f403cc8f3184d01de18c86cd00660c8c169864f0c4a0c32038c077185a00f403886811bbd01de0388077063230ac01e8267184e511c3488d590d9501c6131807080ef2d8c01e864f06361a4498889c31a3a1b2a038c33b066e4ce4557406b807a377a023c5770075010e7548ddd02763c9201cc1a9235900de7fc8e5304763e3a018c701254e32d41b8400b865a4c3a002cb8f0b2d000e00180371f3e001475a810900163e9407f8dab1bda00c4038400b80863e8424a800b21c6000c5c8400b80863e841fe8faa800b0014021800b1f41001601b8f9f000a3e9c139803907b20fac0c8403980723c2c03580e31e5a00dc7cf80051f4e000c00085a301be011c39b87771bb201c63f78e7080d700dc7cf8003000209cc68780711f52171c2e28fa501fe488c6f6803100d639c2038c005026901ae63a9099015100e6001803900c632ba01cc06b1f5206bc0028fa700863e8401b8f9f0002168c06f82731e5a17640388ded0072011a038c03f18ed01ae0018da500c7047c02590dc808f00d4a084037806e3e84021c00507a63e9a01bcfad07a23eaa018c0df000a3e9c1f692a90e721edc39b87770e66470406a80030002168c25e848b090e3ea47d68fa30b86022c0b28f0b1f2a37641818f2c8017343c31b8fac800b00cc005827300e237b401b8e710062035400280df07b20fec1fa806b1f4a3e7c8ea81e706c23e52005c0371ce2001413980711bda037c13180431f4a002c1ec83f52296115c7cf400b80163e8c3be80048017010c7d2826304e6000400180711bda00dc7388031000a168c24380950016))))) (q (q (q (ReplayFast.packedGroup 6 0x11c8178097007319441eb8e21080e184481480392042127c490403981c21224328805907b218749c3837d0f8646ac6b691c103ce0b6c11781fd0602021c7e9900100723c620f3c6511aae17b436782f904920e14042853b1d1210cc454808f03cd0be66ab92d885af194416685ed0c82000c023902f07ea100c3098e210ce61b5442b872904721a82166c651206d0a862c2855d09c24a2c49b429f8d9e19247e1864282df12440b742759baa0be20f4c2d71489062e345827f09ad061638991b308e9025618d864f012905be833848b20c104b61428da6821b48d499f865e81bf01c425a8bf28107125c183408181960d440af810d0336442c867833280ff25ec0f0871500660a7c26584c318da366c1b9407d81960d54872830880f701ec515807f149e1b1c04089eb00fa081c0b7408180f628ac03f8a4f0d06048c0f4808113fa0c54191808301ea28dc4eb9073073a0ce406f4083810227f4191820300fe293c03d93c925762952040c12300fe293c03d8a2b03d223dc43980810bce2952040c815121628da03fc07b145601fc4f58687024628dc0408a5480ff00cc091808303d101ee019812303d201ec527923d015a01fc4f582130646279c4fe407f806601ec527923d015a048c0f489011072457c7b58a5480f7048c0f4812d0cfa1b1c03d89d7024607a4346807f04060c8c4fe888d21ee29042b9853714a901fe09181e900f6275c03f8005149101fe346812303d201ec4eb83391a7213247c38a5480f728dc364812303d201fc52086ed00f6017405a803d031501ee09181e9149e01ec096c9eb026e295203fc123146e157c03f4123946e048c515812d14aa293c16a93cf073a204c4bf8e38824704b45278a55024627ac377868d117e21dc33391a5149105be0b789d6825b04b418a879d09e104b601989fd14aa09d40c282d504c202b450989eb120220e441b915f21121c2c19f8cef048604b44a389d7114a28da130c261222509d60c282d514aa00cc91e80ad129a17a44fe90eb04c3208440f915f10ee365a0c2c67514a902be9f18601101233fa03fc30d14aa1b240c28a2b015e293c41e93c90af201fa0c2c1e9030a293c05a818b93d6061e19b86ca830b099c06689ea80ff0c3452a8a2b015e293c51b839d0ad620f49e784a92792206c3f681e10e2a01fa057c1e9146e02040198083859a284c05689e7062a27f2040c56b0d9207a44f587f505860cdc6f788070cde1ca494d407fa3e613d203ec9eb040e28ac343807d0af2078438a8a370ad60e741618f9b0c0612a440d91f3209501f64f58a2b146e0e741038a2b0d0e4f241618f9a80f7033452a400f8cea1f52005c0af0dae002c428807b015e013c4d680af11e6003a03dd15f19f5003e428915f0106020467b80af009e21443c889ad11d21a04057811704060982005c8510f22002c19182030541002e4288815031619f48af8ce911d2002c03d807f010601f4963831505a60c8c1058203136a17fc0c385e30d9e1b0c13a8f111d06064c007400b8016061213ac6cf25b2034c016418b90a21e44057827511e60c8c10182a1031623a2150c68104c109d60c589ac84c301f40408274831702bc041808119c61b5a0aed2cf202a139412f400b810601f404086ef0dda1d5c0058c990316328a005c75722ce1bb437780a502ba002c1308007019e110a0aec75722aa020c0408cb31a561dfc9298d2e815f02bc0ae81f390fe05f20c5cfb703e506160b9875682bb020c04089bd02ba26140c2883119ed057638286fd0ce626f40ae88cf015e020c03e8081031626c49ea88ed067633dc16187ae831719cc4de815d119e020c03e8ce9106620c43ca87db031623b4346896906560e744c2418b80fa020419d8ce4830b02bc38a807f0106200c2a3914d132105760ae833f0106020472089bc82bb02bc69a8315130a246c4de807f0106020467b8e4110620d0c401893f0a8e251c4c840af815e0c640ae88b9015e0c640ae89910a2232fc4c2415d82fa140c18d864f0412270c1508187031600f40c2815d01aa240a0aec08302ba32fc47f418580fe229c0c2888e8633269418d864f0412270c1928186815f0c6405742a18b720c6c32789c305410c9606a890886331c4c18d864f04120a74150c1870632228415088aa86330354484881d11fd062e06a88f0815f26940c580af119e020c0408985007a1b244de830d19ee20943e28319136202d4476800d066e24fa18cc267019a23b2057c9a50ad202bc476818b137a0c644d8808301023514461833907260b7449f43198066020c1668a13062a061c48d89311379062e041807d010225a422d87d7100a33dc4de40af867615a403f807d1172072c0c5876f102202ba18bc597187a40ca188c04f04c617e41918315258e080c9bd8da71afe0b4c01e86850dae377c84f918710a20cdc35487e70dc613bc4488baa831306243b38da2861f0d4c44142e186a623e2096ca55025a33da0a0c02d05c24eb209ec5d5027a0502186c8db266e02d49134303a44a0dd217ecc6d066100de9da8de3006d0be60fb8de3052505066e081411d450ba648586a903b905f618d817c80af015c9c442e38ec6337ca204231846219c2077c29901de0a42158c343104d05f617182b10ff644940be42e3a876080c158871307ce1bac0198655224a0b8c5bb82a116c9) (ReplayFast.packedGroup 6 0x1b5c42b872902c624040df82a700660c5402c419f8126058c03b800f033e00345db8e8115d9067e03b86d710ae1ca40b1800f0e2a078421489011641058e4798076812701dc00780930e2a07842148c44812730ec03b86d71efa307a03bc093188e01dc6038c25189a179c97f81ac82470c544a6834d0d9e2e2a049c993001e024c10980a11772210419180ad13ce2dd2050c213018e046c34582d521ba00cc509933f04ae49840d9827481270284591809317723134123833700ee3c8c60382c31002296c3378def10724a6a050c6c91849024e00790d90126003c006857916ea412438a812300fe4bfc8f9892d025615fc3fc409385aa003c19f800d001e0ca419782a90e2a264c1288c9d10a6077a03bc077188e08cc626800f00ee311c05080b516461a0434480930bc61adc35f85ef0be2058c6128bb90d920cdc1238d011a1600f2049c077188e1a2400780b501261bbc094cd0b0019024e5dc803300ee311c34486190406313400780b5164648f44be80ac80ef01dc5dc800f064e313203bc07722be003c6269421019a2c8a03bc00f01262c8c03b8bb9026e313203bc839001e01dc05284c080ef04a403b8701001e15ec9ee8c4c825319f47b840f983ae3e02049c0cd189901de00781292472311a02bd1471db5003e00780570066024c18d817d0e2614b401e867d0d8e0ad2007c057001e24bc5b7864f06a2310a03ac23b0d41015e02b8077099201d203bc057001e19f4623407580ae01d41e1809300ae003c62386c70f8a01dc603819f189901de34688bf189901d602b800f188e024c129895e801f01dc1098057012601d40198a13286219542648c25015a3134364800f0cea1b7441c8243041a1a8203ac033044a01d407c42258cea19fc60240f980ee084c02b8c250caa11d203ac07700ea015c04986c90faa1f0443987e901f21954560870905f623f207cc68b01f2186a03bc057012601dc59184c9184a1b2436540f9872622ea03bc0330126195403b871d24aa00f42cb80f90d924b8c6c840f98a4e1b2c58e40778066195418d864f0e2601dc23a80250ec2061410786af0d6a15f438386110c662e444fd90e701f2324203acaa117e615bc556405780ea024c02b92551bbd015e02b807504fa2d0c019923d044909f637980750dae214434a8cdb0655015e03a827d00ae4bb213ec27d0126377a13ec07501261bcc8ba8681160901d603a80931bbe09f436b8851102a0d0401d82030c9646d21a0c27d0dae2144346921f0657024c55f9393184509f6479809300ea2d0c6ef407583ca23cc13e8075176642345b743178cb20c5a13ec361012600cc1ec834113162aec13e8c44844b495494782a6837f2dcc7408adc8127024c1958225188e1b5c427908910ae1ca4428915f0fce1bd40df8c4502222dbc4c586f71de61c2c34f8709057e0b1419f8349091607f4677817704864e1467b86a9194e011c2768c1e86570d9411281bf02220b5437a8c4d2012090c0fb8df30f0e0cac71f43698c96203c1834365837e0d86088807486570cfc8af8dbf1072502c350920924324bba112c1bf0dde024c18d864f02fa018c79786db05b106fe0498225067206fc5dc892f012a193c50b8b3c837f089419c809317660cac03a8323037e2eda112c0931576089456080750dae0c8c4288203102a192c55f4225812624bc04a864f14ea088c55e4093844a0d84479821306ca0ce40498ac086cb024c5dc43618656298419c8aec86570cdc19d8a84844b08941958abe86a3088c04a432b8656089419d8b208657089416a88f304b20c6c626422586562104195834105aa1bd411280ad129a09845ba422585aa0892195c34105aa1bd41a8832b06c23844530436186762c8c03b809504462b721a8c3510676193c59143518c9e2b021a0c2d5022e23cc107863286572c7c19d8abc837f1b5c42888150406192c0df8111176506fe16988f3041e2bb437781bf1e362532153cb2103da2c7a0f2c3230426458c191820b258e07945c8802c83cb0c8c109892f062a4b1c3398029021e042c08491271b7607c4770877b0162199c15381e51b6209ae32c879a83cb44249988f6d06aa18a40f2826a864f0334260432594861c82057c51d015d0c662ba868d014a10ec1d28480861b0b546778335067e052c8df430b8686445a057c583015d067e2f3819e860f20b443a914f1be50c0619781a50a350be61a6813485af279433d8a4c859b0abc30a40c398da05ac19840bf817e030c2cf42ab8b0605ea112c31b04b107ae0f58224812f039c245809680f3179433e8079248a08d48c3429f8bd2065208cd12710961c5408c93a503b637e213fc57704fe4f5202bce812369002e00580568347002c0d1405580160152117c00b283108a6005871a83fb002c3a841e78016166a0e8c00b0f99025e00592128083306c5878247174500e6643865100820b3401c84990bda0a7a01cc5ed0ca2010432483d72036074416684210072107a020c651059a19041e680410806025a020c0410ca20fe41668641079a025e97482ab0d2d010632886e900b20b3491e900b2042025c814864107960f34367929d201e108c225804112d62a548f3830a812f1904328923d0bda0fec1ff83f30dd24a74631900f27463a2422992e912d649c47094059859a0b5c2f681170ca20744324901b0452)) (q (ReplayFast.packedGroup 6 0x48ec02d40678dfa015472486ef01064cd403380151fc1020e16380a50b3a03748fd86ed001e20bc8d0815a80cf1bfc37e86ef266a459c0cd405580aa071c37f86ed0df61bbc21883730b3a060202ac2eb0161007e0198715003a4d8c2bc93d50d16007ca3089130315007e109801d83c21c542bc801d0b3a066c0dc803f082a43bc8668ab90652007c05d80bd062a036200ec08300ce00742bf84df1b760ca419f870e803b020c1948067038a00cc0f080b3003e474426f897b00aa00ec03d801d0b7a252415b854c80ab020c175801e803b019c0468593001e121401980b30af207840418329003e007438a91f31ba210449ce857f09be474419f807b00624bfc139805518723b9c5fe4055873a0e541cf8c1b057e1fe402a82052121023601980b30af2078403380830652007c00e8715013243542088659038a4e7426f91d1067e25ec2d08c6d05c2034482082b704f603bc01d809f00f600c466280fd0d66269c6fe842504e61c2c439915f1bee0e6200ec0830652019c0e2803303c24e744bd81070132023400e8114820f019c019808303c20ca400f91d1020d04562d080d1056e09ec2e7401d865207140f0801f0e2a033c2c983cd1bb6191c8c08303003a03bc39187b0811b00cc03380830166023400f832909be0454250841f062a1f6436882d5244104560f0808301320ca403381c512f6168417080830652019c9ce827b006d041e2bf833f016616f409e887d00f5019e01980b30106007c1948ab903c212a48a9839723a20cfc26f82eb007601ec018806703520e62046ccf90651020e01980b309be0b1c04186af0d6e054c04680dd15720e5c1fd919d0c85037637684b1020d02360f082df25f9020e16382c912f607842bc8cd9051a066c04690d501064bf2046c03305920b1c2bc81e119b20a340cd80dd0516045418a808c822b07842bc8d3521ba0602046c57919b20a3401987a105920b1c0f0819b01ba052c8cd82810516137c6dd80b306b200ec1128cef00f609147b38ab90952454c25192ff001e019c2e0808d0bf606b487c8195133503764bd8161028625242a58ab881ab00c495d839881871cbc704403181aa030c5e383bd01ba2e0418a92c700f604545678031064a0d6a08ac00f02f2158c19c815102ea3c5c0c48345191e433474b813b1b8503760618bc7059e0d0c06a800f0e3201ea06ac1151702030c5e382cf068603546298727149d035669c8673149e030c5e380d5159e0ce406e411581aa1bb40618315064606fc0cf8715120a06ec13c811504be255c4ac4191a58e0c8c18a82d30dda15c4965827703223f5a0dfd2c706460c5416980d5159e1bb406189b3037e15c444881ef26f60c1413b84ab038106fe0618bc7000a314a061c1bf077a003c061807b03be00340188c331a422e020dfc0c301aa077a061c0c3037e067e06a819f149d06fe06181ff159e101403d81bf18a507fe061827d149d030e37780c309560ef40ff427d801e314c11dc1cb0a220a820efcb2f0d022b3c19d807b01bb0bec61940c3806601ec06a8acf1866236c0618b2f06760bea061c07b1a72035456780c3039203745c081af8cc6142c89d40dd9afe0a1419140c39a721c540618b81069a35fc1408372818715c438a89b301aa2b3c3318de105aa1f942bf90890bba1c2c26184cb067e030c18040d5835e00c45c081e10e2a0354619807b0256142c26d80dd178e059c1278d55128e01fc2d782b3157225442bf8c1509fe15ac8b687f281bb2ffc0188b81165e0b3c06e8c5e835f03540ef8c5281ab08ec1128c53182a159c03d81af01a908ee37689b3014a3d8c346803301da0c641b382218442006a076c03306324ca2018c2250e2a15e4018884b1a16258429a83150d7651e4692403181da4f0429a81e1062a0c8c96381f100620f3c06f94051fa903b60f08579062a13c400f80311a6a03b40c0422583c215e452782251a7209ec1918b8104762f1c129c2cf11ee21d43cc830a8477059c6aa8287033508961de84df03ff30cc0078c5f182a363c0ff41df949e077c56786351865077e0ef8bc721ea30cc2b28bff165e0cdc293420d89ba159422841df8b46003206ac0d5182906fe2d194590af626cc0df80a5001e03e40b380d71af222dc06883630872208a0dfc5a3007a30cc39e80af159d06ce1ec803280c7018c2b99019273a3cfa0d6cb8706862f320cfcc53159e231412d4169a40e49120b1c4bf0a3d04c616992c706460c541e7917a81bf0b4c18a8890812724a401d40598ae6003a02bcb6914e605a456d400f8066024c02c8625001e04c40be852d00b205f4281803d02c6015c40e80df0cd1015e02c817d0a0600f40b18b6d0c9e016418d805682c728e451180d5896a19a2049c059012602ce296817c8127024c02c892f0636193c05980590c9e27d41a88a3c8167015c5b6853916e1015e02c8713053a165c095805701aa30f2049c05902fa14b42cb8e3714760164497831b16de1a6c4604077859e037202cc059012601e403b409380ee016402785f9001e024c0b186cf0165058e02c867d00ee013c36b88510fce205400783150646048c07a82030c96427c354803d147e308c61f852909dd024e03b8059001e024c02785f9062a0c8c4a680f5062d024e03b8059163e336c62440598126067c03b86d7109e4224385834300ee) (q (ReplayFast.packedGroup 6 0x3a240bf889f1e31002e007801b0076019400480330046019c9078ddf0dae002c740927505aa1402005c00f003600ec03280090066008c033920f1bbe045c107800b1de601f2005cddf040600cc1ec87150dae213c84488570e521e0c428915f0ffa168c16282bf00fa1c2c384869f0b164d940d882e5001608fc029822f012e1f743c684bd085a01e4850866b0bd62122005c6d7109e42246ef807d0e121c2c0d8858b10ae1ca434f885122be1ff400587dd097a01ac03c814b23fd01f628b86d913d101e621690930d5219aa035cddf15061b6412040678e2a1a242bb905f075640e426280a72362177405c82888013045c10187150dae215c3c1845d0d12199c82f800925821a52032c8f3003500ee00d88f30076483c44d403b85ee00ca00ec01b003a045c69c860d0c221c5490785710dae213c84488570e5200cc68488bd14d23ab4214869f0e1210c4254857f28f6107a00ecd4b0037006c01d801d00660f640328ab1231230c44bb81a280cb007402386d510a21f9c0328acd1d022992032c01d0ada019419d8ddf0cc60b5a032c66313c900ee00d86d710a200ec00e8acd18621f9c00e89dc8077019c37780650dae213c84488570e5221448af801b003a1b4c33a81ed0d3e1c2c254833f127200cc38a842909564d940ed81e300764c6c1728093042233bc1808243050a33dc69c842f182205c46b280c10a41019e00d806500661b5c427908900d6019c36b884f2112007403c8a89126a1c240f687150afe2f0c214819103922ea450481af168101e62b88dbb07b21b5c4279089003a1c240f6857f11ee181403c8a7903222b2a03cc01d067211344ad81a280d71b5c42790890d1a34e4033d233001d019691b86d7109e422442b872910a2457c00d801d132a19d456187091de61a7c38581b1058a0afc245822f067e07f43ee817700ca00cc9b383d9034612f437b8cef048633dc8508ca726b601c2032c6d7109e42243848ef3057e00744ca870b0362215c394869f012e0f04162822f0fba122c177834b089a06cc25e404f8aea015434680a501da0c6463e822080371b5c42787f1009e007c00e801b00ce01945e28c5116fe0b540238a4d240a1c7c84e800e80cb013c00f801b0dae213c84488570e52007477986750d3e1c2438582bd095215fc19f8d2d0076084491b817b00ca38da033c6d7109e4224091806a80371b5c42b8729009e007c019801d0da6019c4d78c5100f20c8c105801b0122021c9db8c1280f31b5c4279089003a48045bf4067863a1b5c427908910ae1ca400f801d1de619d434f87090e160af4254908d0afe0cfc69680670df24d9a033c1f1062a0db48a88294809f007436b884f2112013c0b482c3234a2c92027c01d009e481c033807d010601e41a18ef316fd01e636b884f211201e203ec6d7109e422419f807981921c34281857f13e62ae2033c71503c2007421482c31659013e36b884f2112013c15e8067001a01fc78f832880cf00745e28e8115e1013e00e804f00ce0034578406ba34a05ea033c01d009e00347408bc4809f481c023871503c200742149069149a2f1461884a902462ae43498b7e8047085c08b401d809e007436b88510fce205417480670dae214440a807d004600ec101806b0c960a146bf8ba080d701f436b8851102a00742fc8dbb00ce1f9c01182030c9617fc4da8ba10bc61aa460b86ef05b635fc367806b0d860a0c48b811919fa3032035c55b19b200f2033c07d003a1b5c4288815047a0c8c10180670046082c18a92c705a617e46dd86d710a2205410185ff0bc60c743f386c512c601e460b86cf06ee003ca318e91181a03d4554401d8dae214440a807d003a2fec473864a803b027c01185f90da601ac32c85f9062a00743cd406b8046047436b8851102a17e4369801d0646046c03582030416192c4c08277096a0484007409f80fa19f436b8851102a1b1401d82030c96027c4ba87d4813f01f401d80a30dae214440a82030c961bdc04f40a380fa19f436b8851102a00ec10185ff0bc6008c108820b129a1b3c4e48110813b482c2ce829880fb013c03e80330da617e401183231722021e1d2868d0c4e32e40a38929062a02c4069826a80fb01f4147802280fb013c09180230d1a01f469c8023009e1b5c04380dd05a6036203ec023009e021c06e807d01de0c8a03ec023009e021c06e942d00fa028c0168023013a00cc34680b30dda15cc1918315236e4b2c18785bb24520eb203ec0230066013c04380dd285a1a3499a80ef207201f42b980b3801e00f436982d300461b5c42881f103ca02cc6ef8a1f06721b8a03ec68d207208440168fbb0906058c263831505c20424965812f00fa326a077c02304061b5c42888150726079430140dd862a4ca2043c0230d1a021c042808b03a631ec5eb8ec704de42b206cc04710a21f9c0078f7b052e140404f40b38fce14ec7bd9009013f2eb43b58ab48047013c36b8851102a092c011804f0dae214440a82ef0bf21b4c19192c7062a080c9bd8da7214e000c0f58fd30cb20266367813117de0d5464b40238622013c36b884f211217e40198323258e020ca118219067e0d541a9802312923524046c31515722222041c71506460c541b7937b28460c24938813880cf1a0c3ae405b8c7a1234099405580aa1bf403382990b3a015437e80670526) (ReplayFast.packedGroup 6 0x28649c80a08103075c04041538a0a054a0b8c01f0a1105a6376818a82cb02f40d241638aca0fc20b0c34d0625056e0de890682a715942d241478a0a19a20a1c589034104f601e855f027334e40074133a29e4e12098c841015904be17d807a8243210400440d9846e36d2064c0d90012048406440d9800a04bc10380d900da15b403340d9819200f406c86ed095504be06c86ed019200f4325881510722404097856d095601b2097c4ab00cd048601e8d4b01b104660358343009d045e04e82b100ad00c639e807a8013002401840418012010208ac00925ed044600487fe80f7002403d40e580120392084c00902c9041e00488ca815b002405640fd8012175a07ac00908b103be004847c81db002429540dd80120e2206cc0090991035600490f481a7002410040c9801241ca063c0092371030e00492268183002446d40b3801225aa057c0091239029e00488d0814700244c3409f80122ff204ec00916bd025e0048b0e81270024607409180122592043c009155501f60048ac880db0024535406b80122daa033c009163501960048b2a80c70024477406180122df202bc009174501560048af680a700245a2404f80122eba024c0091279011e0048ae480470024547401d801229f200bc009156d00160048c390012008c00e8c59009a011c5e68005001e005c56986c900910076004801d002f0024002800f0046007c02a8c590aba01ec00b8c1b096a30e49fb875e809b0024026827f11b501360049336808f0024002800f187213740278c590aba3aac16a804d0012011c0278c590046084c01886ef00a6306c00b807a80a71f94431404f8012008c02382130062080c3778005001e12ac99b8c1b18721374168404780120b54002802306460f8c5c3807b008e007c80481f7009e1a2c420809d015a1a444d48223067e37ec760833102764a94798404f801200140078c3909ba1bbc03d80171836158416a803103ba1f942c4804da2223452023c009000a003c377807b002e306c2b08323170e0c740118263137626fc62c8eab008e2b4c050847d18724fdc02980c30ebe1eac1a48347095a12dc0f3404780123164002823b001d005e0048005001e008c2558c59007a30e4057873d15a5001600480230dda001400b804d008e306c34685730066437402f88e2808f00240238ad30ade001402b804f0062005c61c889f023e0e744568dbf10e60cfc386857f09720f52026c009002e011c56980050dda008c019804d183612ac2b990c311c631641b1835d00f6072c031404d8012015c0278031040630e426d82d0802f002400b8c59008e2b4c0278031000a008c61c804d00f60b740e593f7144a306a00bc009000a01840b58017008e2b4c027803100ae1bb401184ab18364b1c02283bb1872474c03d8b87073a06bc09582fb03063982030c009002e011c56980050dda008c8938b8700c201942558571088230e42aa857f1bc201ea032c0090046018403282c9000a035c8938015008e2b4c62c803304224374115806d263601ec0e58dc480cb002400289bf18da36fa030c009000a449c5c3804715a6018438a85af187207240d7807a80c3002462c8047003b2b4c00e8c38809f0024011868b1a7231640278c1b096a015c1ea90f8809f008c027800480af00240028023266e236c027c23305b900160048bcd008e2b4c19c88d918721b243768023009e1f1442188190fda001438a84ab0ae2306c83582e90061013e00480330046236c0f28a13170e279c05640478012008c4df8047009e00ca023c0090046007c60d9041007a30e44df807b27ee00cc02384f5001231643f3880907aa37fa023c00907260e74018821314261e2c063810c8047002402388d90045011e023803d0047002461c86c9166a008c0c38bcc80a700243648c59001e3aac106404780a6002461c8715244e015c86a850309b6011c2b5855f1836417c0074057801230e43648033166a008c5e68337098a306c2b586ca80a700240198b35006243d410380530952131416180d51f35014e004803100f630e40118b35157243542bf850309b63b540568053191e04c2029c009170e06b409587f8808f002459a8023179a0cdc68340238012008c62c8715008e00c402990490af20b0403f88d280a70024023839b21ea30e456982fb00f5011e004802318b21bbc59a805d1872306c364856b008e0e6c36540478012008c62c8c39042a2e1c38a90490af201fc03d8ab923e604ac2bf84db1a421fe4030800e8077002426092390061009e1118d1c8047002461c80090b460034569801d8c6a01ea002c00915a6001462c401ba64a003a005c5771095002600d800b00121b4c01981170ca20bac3cd400b8016002401e801d0046019460586d71bbe213c29e90891d022bcc47b8ae080470074005801b11e634240f68ae3211a2bd200ec01b11e6007400580090036003401d81cf004e34240118b28804f073c00681ed00463a0459340238dde00cc08b802325920eac0078d05004e089a01dc6d710ae1ca401d8d09161a4524594403b8dae215c39481ed1d021da4593401d8016002401e86c500e21b5c4288857103e019400680571b6e1f5417f91130a2d002e019801b062a00e434880090da6011c29990308013006c08b8065001634e4306803b003a0024019802300ce483c6ef912905d6)))) (q (q (ReplayFast.packedGroup 6 0x1a3402c81b48153168c03d80c901fa038a02fc24300422e44a1680050dde0a1c022802d113e043c6df833f00be016405480bd08821efc0d040b9905a37ca055c243004250b411580050012179c060807b05aa032437780ab095604e41438307101e0294035809f01421a8434f8dd30f0e04ac11a84571cb102ae01080c900e237cc41680a58fd24432050c839106e457c84481328117005c1ce80868103030c00280ad05aa3842034c2d5285a47fc83a806880ff02b436e800480f307542a28151002d018e25a8070806300c40bd403b82f622d4027400d80424364040811d0042022c01d800d01421c0403181e100fe474c03d803f157201e405e8251094a05c405590cd06520cb46d982711b3a04ec6e282310ca23d42045c6ef004204a2040c0810115028605c81d902be23ea040c0a100760202050c6ef1a15023e2af8f3681030084678403b8e02008401d407985aa39dc64a40638042022c38a80050076025c03190d50a06008486c8047011601ec906803e80c70084031808b0af21c540408079069e252401940798952008404587150076025c00286ef1a1619cc0f08373057a03ec47d814b02ce1a8c41c87fd22be01e2045c00d0043007c010402b8e1645846fb40218042059c015868d014a516413781d3017500ae010818102ce00ac04781a3017e033a015c0d5067e00840b3818101ae35e489380a1001203d400284250116402c8d091f118da02b40ca849d0056006c35986bd0282398c32640d58142002407a8005004206040b383310d82068c007802b084a15fc41580ac8043008406a800501ca050c04940e5800a028400485e70d8e138c8d2887322be21148d7938481ab052c06a80a100120084049807109ba20fc00240d58aba160c0a591a52422368a067c189030e04740a0402b8302035c89381a3001e402c8d092a3093a00ac2f991e1045902ee2bd80a501f2059c45b80d71af2055c068819f011d02de0de901e811f059c0c081a48107001433a82d5011e33bc19a8083067e064c14882bd0b121c3a047c005048637cc41280b6811b008417582d505da096404182030012090c3c3800481074fcc19a806982164e3a026c255019e0b5405d80fe804324e416a868d014a047408d91fd261600cc25f84c7034e00840688955055a09b2010c15f27e624ac45b4015806e084c0198015099600dc3458139011a09fc00f8715169e00842e68005009a01a43c5863f0d7e1ac42718145015a31b417e83710296058414f8261013901a63458b4f075e10241d38ccb099a465c75f9335049201a47428d60802b005401b868b0106007c13f942d02890086835891302d1005601b868b0106023413f801f015a212c0bf800503621a4400a82c902ca0a6419f834d05f203a406a842d1bca3ef200ac08d006e1a2c0418b4f1096039413f801f18da073c010808f099a4fcc00a86bf0219023e01b868b01062d3c046884b01ca073c6368021015a00142f4817f04fe013412182570cda043441686bf0fd239dc2ec85031ef6023c04f40e583c6076c63680d104aa044a06ac9a90139023601b80d50426023206ac0ad000a17a401b827f0afe064427190830202088c04e831503f5023605680050bd200cc261803704fe1a2c38a8691011a1adc2f78cd902fe06b425383bf0c42207c05bc87724650236261868b246a18649dc83b5074e129c0d6817e8107084c01bc0370cb2020c25586911b31020e32c80ad000a1a4481b808305ce0bac7c780e501aa02344f3826100a902361038008806f03bc0048659006e02b42f280ad000a1a4481b831505ce02741308116806f002432c808d003e50b405b80890d2240dc18a85cb05d62e4401b85f70da24eaa05bc0b70159023e4a681bf00d5023632c8009015a020c0468ed5008d023605685e521d6208440a818d012e242c03340838646020c18a942306a640dc65d89570119006638a817f0bba176c20a808f007e006403d80331292104c16691d31ca63d4409d8f02811f05fc38a81db0316177401984c502b605740d2403f824600fc0bf884b0ce600cc047807f098a0444347408f85aa00cc01f817f109619cc04780050222078455c8167066215fc0cd8335106a0cfc235824303461acc1db80ad0bd238ac3364111800a0b54019801d04c202b4a16912d113e47fa047c009007e023c064806d04ce0012047c00902fe1c540f091f3058100fe0028123007e022402e800902f2032403d808f0afe099c0238de100cd023e01f803302f20b5439684c501120174004817f109619cc03d87150bba072498d814b011e0cec03381af008d023e363817901921db201fc179019205fc425867300f600fc0478111035e136c28581831a0d00fe0bc817f109600cc16a93a90e5a50b41ee91ff113e00fc347912d0d220b8c73e8dad047239d2047c047011e02720e7c0d10e2a0d3c94c81128383098400241bf815a2874002410982124cb20ded0270a7e3c4a0ddc3d9074506e61ec83a0836714ec2be41b18a76110a0d6c53b088906a629d9130801f154c00741a58aaa003a0d1c557001d06862ac800e833f10e4007416b82d6003a0cac43d001d06462c9800e83171654007416d82da003a0b3c167001d0626272800e830f139c00741818aea003a0bfc571001d0226376800e80d3022403441778ad2096a0bac68305a1) (q (ReplayFast.packedGroup 6 0x2404c8267020e031c06e401791aa14cc00580171fba091c0634019801612a47e7825d233a005e18e801f001614cc46a90311fba0c54123810701b90056006831d0066002c38a897b0af2078403d8017099613140b8815b134225241668005002a15fc2ed841528860c5400c81a9023a35c48cd4017957215fc002801580f6007c00a800d063a007c00580a700ce03b4470833700d6233418a81f11a450056675910c801b007c00580a7002e003402a82c3002a05ec010807b221a1fac3f2872921121a8c4458708804300340058017014e008c069812e802b005400b400d8066002c0068021004e09940364027804200cc006800b002e1b2400f80a70102009c004923d02b24f4404384b5028d009e002801f04cd0086019800d00160084034803e804300cc006801700fa01ec00580a705f618d419d8064802f013c002800b006600340338081003e099c004923d013e050c00b807b007e05dc038401f806603240068021009e002c01e801f00a200cc06481e10e2a00dc04c84c5157215fc2ad91f3001a0424010c00b007a007c0288033019200dc04c8005098a2ae42bf870910e621d43cc915f00f60024a1091eb008d007e01e871501920784019800d0de2002c0558005004204f42b5868f012e010403b801f01390086002803301920034055803d0e2a0784378800b00ce03b409b8077001201ac00fc323062a07c46d980391faa094485d4015903a01ea005c005002a0c8c10980090406048c00587872576007c01e805d1f0e0c7c8de401f802a0c8c10980090406192c40a83150e2a070a00ac0150406084c004801f000a1e1c8de8243067e33bc08c401f8042007c00a82130012080c1a191bd0009007e00a82130012080c005801f00ae0b541b48004803f00541018213003e0022010c01504260024101800b013a007e26d8174802b002c00a884100120084035809d004e014c002806b073a15ac41e81f5096a0ce4030801f0039009e057809d008a22bc0024021802a009c0158029003e210400480210016029c016800509b60872016c0c9010e4ecc02b402b8052007c064884100120b54002807b014a0c1a014c01f0192008400580a70146027c00b93b3009e01140a18004804f002c014809f00e2018c05180a70a2a43e40138118805300544208009001600ac059802901060112014c091012600f4053805700520d0c16788f70fce0bcc28a8875043e086c25784bb0f3201ec6b482f51a9e049c0818395073e08a2015c01511aa210400491a90bce0012014c8731072029c34f88f700b9005600a80ad00f600a4030881d00d500a603d803d0042002c13180a713ce26a4015805702f62374014402b814e0b540e0402993520d1c1a489e7229212d43e580c510761e8c87c86ab039607343cc858726ee074419e40278b060112010c00b0d921a9c5ff809f0426210405c8323015a01c43e5806a80171a3400586c917fe084c4208323015a09d4348802700d5002e005802b084a02d4a16802100b200c401d8085005a00a40c4809a805b00b40c380a080770084002800b0056109405a942d0d1a4cd40458203042612a495d800880631a34108878e804300ac21280b50d1a00cc01084ab098a05cc151882f0b3a434a010c0050042080c1098009001602d4064864b1f0e204c68b817b067201f2010c0050646002c05a868d00f600840188009118e23dc155870880632104056858904460402010c01d00a6018466e806a801700ac21280b5285a1a3401980a705aa048c0058005004200c4046808300f6002442080ad04c201d439e806a8063001416a893900b201141088213001200c46df8335034a0cfc12187be8063016449c816b02da00b41d28447009a2a42015c031005624e402282130012080c31d8004805702d406480a70056001401d83390f8a26644128009199a04c201dc68d006204e405a80c9014e0454466817b1a7a013a015c0b500460014015801d0646080c109863b001100ae1a189e7015a00ac0904031816a03243468033014e00ec01880170046012402884ab098a15dc00480050bce2664862863b01524f741908203057a08d42ce8749064604d43a7404980fa243c002403b8d1a0b54091800b011a020c0028009121e01d40984031816a0324053803100a2002400285e7133237dc19c882d1062457c0278049101e200c41c88c30c963ba435090c503aa0e541cf82050916039c15f814d029e08a2018c0c9014e00c4038804f0b060ce48548078806300ec19c80308077029c3e7808f2222054401d40b5800a02d4066800880bb05ec25a805680a300cc02e8051247a16743cb40b990820052055c04f0ad6015a054d26712bd029e33a800480a31314028409b9d86068a02fc1810e0d0086091802100fa001400e8033234a21cc40a915f013600246f980a700be005a053c021014e0114101864a8143042c0d1409ba34a21d440b868b222602b447580170726054a02fc24306190116022816b049d01160268021000a017c42080ad0136090c2f482d50cea02843aa882510ee1c2c19f8dbf113e01144408fd880eb018433a826080bf002416a82ed06460f8c00280330042026c12180ab00be01d405c408b8d1a016423f407581820024002807b01921d643f480a90a3a13d41c980bb0116072c0a48df322be20e403a87868177) (ReplayFast.packedGroup 5 0x441568609001207e400182bb01e5004600280070e260dbc1579002801f16145224009800a05f40788184800f0014006833f0e260dc41b780f7000e0024007858900220abc81a4011800a00343278713067e0dc4003836f01ee00240078589206a127c34c400f800a1c4c19f8371002a060400886c104d2003a008c005002a0224389805f0ce6060400d81790c9e001c1c38017002200cc0be9147001a00f419f836f06e203dc28182ed0032080c0e38e99031e065c1658db9066606ac007829b055e1364359838d004a252c20684130042007c27787eb10320494002801702fa140c389800d00390086002864f000e0e1c3898017228e0a7419f88d701d605bc04a815505e2036c76981d10e76319a00fc0050e262d941f38b66803b058c9b34015800a1c4c19f837106de0034873864f000e0e1c00b914721760e42009c58516f1001e0028713067e0dbc1b8800d002a274c75b93b10026001c0d086c1030e0bb483b8211023d001e0028713067e0dbc0038015006605f4006801f03661c1c1b889d301ee0074165828b18e200bc146828104c6100475b90e70c9e42ec209805b002e451c20c8db9081a1d1c0ce93b1053a0254152813f016e39fc0708105046e39b200fc005006605f4389833f06e20dbc649801d081a1eca00ec2d90009005600a801f030100560028713067e0dc4134800d003a00540d2801f800a003400e80150e260cfc1b782af0b1240d200ec0050e260cfc1b881d70c9e005c008803306de03dc068801d07924ca4165401d800a1c4c19f837106de03dc1658005067e001c3278017002200cc0be932900321ad4039840d004900660028713067e0dbc1b882ed051606646b94013800a1c4c19f836f06e203dc0098032802f0824002400d83e60012005c17d0009002600a8ea6800b00cc0058009062a006401c80050d923564033940518f20b0c69b400580120c54963800d063a002c00280d3003e029c3ea886f119a0ad441c833f0afe1c0c35082bd06da432c6578e3b002d006600482d3062a002c002907680130034004825300f50026005800d063a01ec00280d3014e007417d806a800b002400240178b12003a004c009002d0056065911e80130054006801f0066029c03d853311aa008419b82470032002491e86911b1a01fa010c00b00ca20740334019866e27c200bc015001a0c7400580190a6623540108023002e4c743c993231f1a3f1c11a8ff680472354299800d063a002c12682bb0d220abc15c80df0046031c12382c31f99008e18e8fdb2076091c0834021802a002c46a8533001a006418e801f0066097400b86910bbe1a5c1e68fef0ca2))) (q (ReplayFast.packedGroup 3 0x1b843ec869905b210041c84007800a1c4c8d980b1002200cc00588610012000c6f88007001a0b54025801506be245c19a889f02ce24642c4889503d10056002804b05aa1c4c8d9860925d209a432a86db066a04b47978d730332047a008c0050022001c006871302fa0dc428181c9007a263a008c00500220024003800d16f21c4c8a38ed1148900460028033000e194c8004009806600140be800d0a0600f4008869b002a002481b8419081a104c71183910afe246464f849d1dbe4074808902b20460f1401a87df0896329c3e891d50f7a221c0dc81bb101601ba00ac0072005004630e86908013100481b4003800a) (q (ReplayFast.packedGroup 1 0xc006800721ba0d5c389817d0c9e0a7404a84750d3607140db84190002004c007812b01b2010a003c0050c9e00140018011006600340058861000e) (ReplayFast.packedGroup 0 0x2831b002e001400880330012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37361 : (runProg 6 (evenMask 217) (s37361,get4 s37361 0) p37361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h43 h52 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37361 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R (R Z7739 u28 28) u52 52),(R u1 Z4 1)⟩,⟨Z859,(R Z4815 u76 76),Z859,Z859⟩,⟨Z1852,Z5726,Z1852,Z1852⟩,⟨Z2585,Z6822,Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3918,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,Z4968,Z1106,Z1106⟩,⟨Z1975,Z6004,Z1975,Z1975⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6994 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4332 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,Z5256,Z1378,Z1378⟩,⟨(R (R u43 Z2213 43) u59 59),Z6380,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨(R u126 Z3201 126),(R Z7290 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z661,(R (R Z4576 u106 106) u117 117),Z661,Z661⟩,⟨(R u65 Z1692 65),Z5497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u43 Z2402 43),(R Z6672 u55 55),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3510,Z7549,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,(R (R Z7757 u28 28) u52 52),(R u65 Z28 65)⟩,⟨(R u20 Z924 20),(R (R Z4849 u76 76) u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1869,(R Z5763 u106 106),Z1869,Z1869⟩,⟨(R (R (R Z2634 u52 52) u55 55) u59 59),(R (R Z6846 u28 28) u52 52),(R (R (R Z2634 u52 52) u55 55) u59 59),(R (R (R Z2634 u52 52) u55 55) u59 59)⟩⟩,⟨⟨Z291,(R (R Z4011 u76 76) u106 106),Z291,Z291⟩,⟨(R u7 Z1137 7),Z5004,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6076,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),Z7195,(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨Z493,Z4378,Z493,Z493⟩,⟨Z1450,(R Z5288 u117 117),Z1450,Z1450⟩,⟨Z2257,Z6452,Z2257,Z2257⟩,⟨Z3322,Z7398,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R Z4660 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R Z5538 u117 117),Z1734,Z1734⟩,⟨(R (R Z2453 u107 107) u127 127),Z6719,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3593,(R Z7590 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,Z7799,(R u65 Z64 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4881 u76 76),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R Z1920 u117 117),Z5821,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2658,Z6870,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),Z4064,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1194 20),Z5034,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2058,Z6216,Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R Z7226 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z564,Z4416,Z564,Z564⟩,⟨Z1564,Z5425,Z1564,Z1564⟩,⟨(R Z2316 u61 61),Z6516,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3376,(R Z7459 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),(R Z4734 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u43 Z1770 43),Z5570,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2487,(R Z6762 u52 52),Z2487,Z2487⟩,⟨Z3642,Z7624,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R Z7826 u55 55),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),Z4929,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1951,(R Z5864 u117 117),Z1951,Z1951⟩,⟨(R (R Z2718 u84 84) u120 120),Z6909,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4221,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z5217,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),Z6296,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3117,Z7262,Z3117,Z3117⟩⟩,⟨⟨Z629,Z4535,Z629,Z629⟩,⟨(R u96 Z1641 96),(R Z5465 u106 106),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u62 Z2356 62),Z6580,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R Z7511 u55 55),Z3443,Z3443⟩⟩,⟨⟨(R u96 Z800 96),(R (R Z4774 u76 76) u106 106),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1823,Z5680,Z1823,Z1823⟩,⟨Z2506,Z6798,Z2506,Z2506⟩,⟨Z3691,(R Z7693 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R Z7743 u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z880 20),(R Z4820 u76 76),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1856,Z5732,Z1856,Z1856⟩,⟨Z2590,Z6831,Z2590,Z2590⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3982 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z4973,Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6020,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),(R (R Z6999 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4343,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1388,Z5262,Z1388,Z1388⟩,⟨(R u43 Z2245 43),Z6404,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),Z7309,(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z675 u10 10),Z4624,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u65 Z1700 65),Z5521,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6692,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3521,Z7561,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R (R Z7761 u28 28) u52 52),(R u65 Z32 65)⟩,⟨Z961,(R (R Z4855 u76 76) u117 117),Z961,Z961⟩,⟨Z1874,(R Z5769 u106 106),Z1874,Z1874⟩,⟨Z2643,Z6856,Z2643,Z2643⟩⟩,⟨⟨Z295,(R Z4022 u76 76),Z295,Z295⟩,⟨(R u71 Z1158 71),(R Z5008 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z6100 u55 55),Z2030,Z2030⟩,⟨(R u57 Z2945 57),(R Z7205 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u43 Z500 43),Z4390,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R Z1470 u61 61),(R Z5294 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2261,Z6468,Z2261,Z2261⟩,⟨Z3335,(R Z7409 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),Z4674,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5545 u106 106),Z1744,Z1744⟩,⟨Z2461,Z6727,Z2461,Z2461⟩,⟨Z3601,(R Z7594 u28 28),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,Z7808,(R u65 Z68 65)⟩,⟨Z1034,(R Z4887 u76 76),Z1034,Z1034⟩,⟨Z1924,(R Z5828 u117 117),Z1924,Z1924⟩,⟨Z2663,(R Z6876 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z329 71),Z4102,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1222 96),Z5040,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2071,Z6240,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7238 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4486,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u63 Z1572 63),(R Z5444 u106 106),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2332,(R Z6536 u28 28),Z2332,Z2332⟩,⟨Z3384,Z7470,Z3384,Z3384⟩⟩,⟨⟨Z758,(R Z4740 u76 76),Z758,Z758⟩,⟨Z1792,(R Z5577 u117 117),Z1792,Z1792⟩,⟨Z2491,Z6782,Z2491,Z2491⟩,⟨Z3651,(R (R Z7632 u52 52) u55 55),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3877,(R (R Z7832 u52 52) u55 55),(R u20 Z161 20)⟩,⟨Z1079,(R Z4933 u117 117),Z1079,Z1079⟩,⟨Z1957,(R Z5950 u55 55),Z1957,Z1957⟩,⟨Z2738,Z6920,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z361 71),(R Z4239 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5224,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6316,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3121 u122 122),Z7268,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z637,Z4547,Z637,Z637⟩,⟨(R u96 Z1651 96),(R (R Z5469 u106 106) u117 117),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u62 Z2364 62),(R Z6596 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,Z7518,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4780 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R Z5689 u117 117),Z1831,Z1831⟩,⟨(R u57 Z2518 57),(R Z6804 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,Z7708,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R (R Z7747 u28 28) u55 55),(R u65 Z20 65)⟩,⟨(R u90 Z907 90),(R Z4838 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1860,Z5738,Z1860,Z1860⟩,⟨Z2605,Z6836,Z2605,Z2605⟩⟩,⟨⟨Z268,(R Z3992 u76 76),Z268,Z268⟩,⟨(R Z1123 u94 94),Z4991,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),Z6040,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7020 u52 52),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5269 u106 106),Z1392,Z1392⟩,⟨(R u43 Z2249 43),Z6416,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3302 126),(R Z7356 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z680,Z4643,Z680,Z680⟩,⟨Z1706,Z5526,Z1706,Z1706⟩,⟨(R u63 (R u43 Z2420 43) 63),(R Z6701 u52 52),(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z3528,(R Z7568 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,(R (R Z7765 u28 28) u55 55),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R (R Z4862 u76 76) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1888,(R (R Z5775 u106 106) u117 117),Z1888,Z1888⟩,⟨Z2647,Z6860,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z316 7),(R Z4030 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5015 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6184,Z2041,Z2041⟩,⟨(R u121 Z2955 121),(R Z7213 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4398,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1496 u94 94),(R Z5303 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6488 u52 52),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3351,(R Z7422 u55 55),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),Z4687,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z5559,Z1757,Z1757⟩,⟨(R Z2477 u64 64),Z6751,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3609,Z7607,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7815 u52 52),Z88⟩,⟨Z1047,(R (R Z4894 u76 76) u117 117),Z1047,Z1047⟩,⟨Z1930,(R Z5839 u117 117),Z1930,Z1930⟩,⟨Z2695,(R Z6881 u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z333 71),Z4116,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1250 57),Z5049,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2079 u120 120),(R Z6256 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7248 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z609,Z4506,Z609,Z609⟩,⟨(R u96 Z1582 96),(R Z5450 u117 117),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2342,(R Z6553 u28 28),Z2342,Z2342⟩,⟨Z3390,(R (R Z7488 u52 52) u55 55),Z3390,Z3390⟩⟩,⟨⟨Z780,(R Z4745 u76 76),Z780,Z780⟩,⟨Z1814,Z5656,Z1814,Z1814⟩,⟨Z2498,Z6788,Z2498,Z2498⟩,⟨Z3665,(R Z7646 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3881,(R Z7844 u52 52),(R Z189 u76 76)⟩,⟨Z1088,Z4955,Z1088,Z1088⟩,⟨Z1963,Z5972,Z1963,Z1963⟩,⟨(R Z2744 u61 61),(R Z6961 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4315,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,Z5229,Z1358,Z1358⟩,⟨(R Z2160 u10 10),Z6340,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u62 Z3189 62),Z7275,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z647,(R Z4562 u106 106),Z647,Z647⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5483,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u126 Z2377 126),(R Z6628 u55 55),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,(R Z7526 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z4802 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u52 52),(R Z5703 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2542 121),Z6811,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,Z7723,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R Z7751 u28 28),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R Z4843 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1864,Z5745,Z1864,Z1864⟩,⟨(R Z2611 u122 122),(R Z6842 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z287,(R Z4002 u76 76),Z287,Z287⟩,⟨(R Z1128 u94 94),Z4996,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),Z6056,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7179,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4362,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1427 96),(R (R Z5273 u106 106) u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2253,Z6432,Z2253,Z2253⟩,⟨Z3318,(R (R Z7360 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u74 Z691 74),Z4652,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1724,Z5534,Z1724,Z1724⟩,⟨(R Z2449 u107 107),(R (R Z6712 u52 52) u55 55),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3575,Z7584,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,Z7778,(R u1 Z42 1)⟩,⟨(R u20 Z976 20),(R Z4876 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1899,(R (R Z5784 u106 106) u117 117),Z1899,Z1899⟩,⟨Z2652,Z6864,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),(R Z4043 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5029,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2047 56),Z6200,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2959 121),Z7220,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4406 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 Z1510 62),Z5420,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6500,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3359,(R Z7449 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1762 u106 106),Z5564,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2482,Z6757,Z2482,Z2482⟩,⟨Z3620,Z7615,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R Z7822 u55 55),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z4923,Z1070,Z1070⟩,⟨Z1942,(R Z5848 u117 117),Z1942,Z1942⟩,⟨(R (R Z2714 u84 84) u120 120),Z6904,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4200,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5211,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2083,Z6276,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7253 u28 28),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z621,Z4528,Z621,Z621⟩,⟨(R u96 Z1637 96),Z5458,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2347,(R (R Z6565 u28 28) u55 55),Z2347,Z2347⟩,⟨Z3434,Z7497,Z3434,Z3434⟩⟩,⟨⟨Z788,(R Z4769 u76 76),Z788,Z788⟩,⟨Z1818,(R Z5665 u106 106),Z1818,Z1818⟩,⟨Z2502,Z6794,Z2502,Z2502⟩,⟨Z3675,Z7663,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3885,(R (R Z7851 u52 52) u55 55),(R (R Z193 u76 76) u84 84)⟩,⟨Z1101,Z4960,Z1101,Z1101⟩,⟨Z1971,Z5988,Z1971,Z1971⟩,⟨(R u62 Z2780 62),(R Z6982 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4323,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,(R Z5248 u106 106),Z1369,Z1369⟩,⟨(R u43 Z2196 43),Z6356,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7284,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z652,(R Z4566 u106 106),Z652,Z652⟩,⟨(R u1 Z1663 1),Z5489,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),(R Z6648 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,Z7539,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z851 65),(R Z4807 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R Z5712 u106 106),Z1848,Z1848⟩,⟨Z2560,(R Z6816 u52 52),Z2560,Z2560⟩,⟨Z3722,(R (R Z7732 u52 52) u55 55),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R (R Z7740 u28 28) u55 55),(R u1 Z5 1)⟩,⟨Z864,(R (R Z4816 u76 76) u106 106),Z864,Z864⟩,⟨Z1853,Z5727,Z1853,Z1853⟩,⟨(R Z2586 u52 52),Z6826,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z4969 u106 106),Z1108,Z1108⟩,⟨Z1976,Z6008,Z1976,Z1976⟩,⟨(R u62 Z2789 62),(R Z6995 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4339,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1381,(R Z5258 u106 106),Z1381,Z1381⟩,⟨Z2242,Z6384,Z2242,Z2242⟩,⟨(R u126 Z3202 126),(R (R Z7292 u52 52) u55 55),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z666,(R Z4582 u106 106),Z666,Z666⟩,⟨(R u65 Z1694 65),(R Z5499 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2404 63),Z6680,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3512,(R Z7550 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R (R Z7758 u28 28) u55 55),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),(R Z4851 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1870,(R (R Z5764 u106 106) u117 117),Z1870,Z1870⟩,⟨(R (R (R Z2635 u52 52) u55 55) u59 59),(R (R Z6847 u28 28) u55 55),(R (R (R Z2635 u52 52) u55 55) u59 59),(R (R (R Z2635 u52 52) u55 55) u59 59)⟩⟩,⟨⟨Z292,(R (R Z4012 u76 76) u106 106),Z292,Z292⟩,⟨(R u7 Z1141 7),Z5005,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z6080,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z7200 u52 52),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨Z496,Z4380,Z496,Z496⟩,⟨Z1458,Z5290,Z1458,Z1458⟩,⟨Z2258,(R Z6453 u28 28),Z2258,Z2258⟩,⟨Z3324,Z7400,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z713 7),Z4666,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z5540,Z1735,Z1735⟩,⟨Z2454,Z6720,Z2454,Z2454⟩,⟨Z3594,(R Z7591 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,Z7800,(R u65 Z65 65)⟩,⟨Z1023,(R Z4883 u76 76),Z1023,Z1023⟩,⟨(R Z1921 u117 117),Z5823,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2660,Z6871,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z326 71),Z4068,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5036,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2061,Z6224,Z2061,Z2061⟩,⟨(R (R u121 Z2964 121) u122 122),Z7227,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4469,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u63 Z1566 63),(R Z5427 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2318 u61 61),Z6524,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3378,Z7464,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),(R Z4736 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 Z1773 43),Z5572,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2488,(R Z6769 u28 28),Z2488,Z2488⟩,⟨Z3644,Z7627,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z7827,Z141⟩,⟨Z1076,Z4930,Z1076,Z1076⟩,⟨Z1953,Z5874,Z1953,Z1953⟩,⟨Z2725,Z6912,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z342 7),Z4224,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R Z5218 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6304,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R Z3118 u122 122),(R Z7263 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z631,(R Z4540 u117 117),Z631,Z631⟩,⟨(R u96 Z1642 96),(R Z5466 u106 106),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u62 Z2358 62),Z6584,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,(R Z7512 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u96 Z804 96),(R Z4777 u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1825,Z5681,Z1825,Z1825⟩,⟨Z2507,Z6799,Z2507,Z2507⟩,⟨Z3696,(R (R Z7695 u28 28) u52 52),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R Z7744 u28 28),(R u1 Z17 1)⟩,⟨(R u90 Z895 90),(R Z4821 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1857,Z5733,Z1857,Z1857⟩,⟨Z2598,Z6832,Z2598,Z2598⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3984 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,Z4974,Z1115,Z1115⟩,⟨(R u7 Z1986 7),(R Z6024 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),(R (R Z7000 u28 28) u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4344,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1389,Z5263,Z1389,Z1389⟩,⟨(R u43 Z2246 43),Z6408,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z676,Z4625,Z676,Z676⟩,⟨(R u65 Z1701 65),(R Z5522 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2415 63),(R Z6696 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3522,(R Z7562 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R (R Z7762 u28 28) u55 55),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z4857 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1877,(R (R Z5770 u106 106) u117 117),Z1877,Z1877⟩,⟨Z2644,Z6857,Z2644,Z2644⟩⟩,⟨⟨Z296,(R Z4023 u76 76),Z296,Z296⟩,⟨(R u71 Z1161 71),Z5010,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2031,Z6172,Z2031,Z2031⟩,⟨(R u57 Z2946 57),Z7207,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u43 Z503 43),Z4392,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1472 u61 61),Z5296,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2262,Z6472,Z2262,Z2262⟩,⟨Z3337,Z7412,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),Z4675,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R Z5546 u106 106),Z1750,Z1750⟩,⟨Z2463,Z6728,Z2463,Z2463⟩,⟨Z3602,(R (R Z7595 u28 28) u52 52),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3840,Z7809,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1038,(R Z4889 u76 76),Z1038,Z1038⟩,⟨Z1925,Z5830,Z1925,Z1925⟩,⟨Z2664,Z6878,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z330 71),Z4103,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5042,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2074,Z6244,Z2074,Z2074⟩,⟨(R u121 Z3046 121),Z7241,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨(R Z1574 u32 32),Z5446,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2334,(R Z6544 u28 28),Z2334,Z2334⟩,⟨Z3385,Z7471,Z3385,Z3385⟩⟩,⟨⟨Z771,(R (R Z4741 u76 76) u106 106),Z771,Z771⟩,⟨Z1794,Z5579,Z1794,Z1794⟩,⟨Z2493,(R Z6783 u28 28),Z2493,Z2493⟩,⟨Z3653,(R Z7633 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z163,Z3878,Z7834,Z163⟩,⟨Z1082,Z4935,Z1082,Z1082⟩,⟨Z1960,Z5956,Z1960,Z1960⟩,⟨(R (R Z2740 u55 55) u61 61),Z6942,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4240 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5225 u106 106),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2141,Z6324,Z2141,Z2141⟩,⟨(R Z3123 u122 122),(R Z7270 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z641,Z4548,Z641,Z641⟩,⟨(R u96 Z1652 96),(R Z5471 u106 106),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u62 Z2365 62),(R Z6600 u55 55),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3454,(R Z7520 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R Z4782 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5691,Z1833,Z1833⟩,⟨(R u57 Z2525 57),Z6806,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3712,Z7713,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R Z7748 u28 28),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),(R (R Z4839 u76 76) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1861,(R Z5739 u117 117),Z1861,Z1861⟩,⟨(R Z2607 u122 122),(R Z6837 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z269,(R Z3993 u76 76),Z269,Z269⟩,⟨(R Z1124 u94 94),(R Z4992 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),Z6044,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7032 u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4352,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5270 u106 106),Z1393,Z1393⟩,⟨(R u43 Z2250 43),Z6420,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7357 u28 28),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u74 Z683 74),Z4644,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1712,(R Z5528 u117 117),Z1712,Z1712⟩,⟨Z2429,(R Z6704 u52 52),Z2429,Z2429⟩,⟨Z3531,(R Z7577 u55 55),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3809,(R (R Z7766 u28 28) u52 52),(R u1 Z38 1)⟩,⟨Z969,(R (R Z4863 u76 76) u106 106),Z969,Z969⟩,⟨Z1893,(R Z5777 u106 106),Z1893,Z1893⟩,⟨Z2648,(R Z6861 u52 52),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z317 7),(R Z4031 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5016 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2042 56),Z6188,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2956 121),Z7216,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4399,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1497 u94 94),Z5305,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6489 u55 55),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3352,Z7440,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),Z4688,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1759 u106 106),Z5560,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2479 u64 64),Z6753,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3610,Z7608,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,Z7818,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z4896 u76 76),Z1049,Z1049⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨Z2700,(R (R Z6883 u52 52) u55 55),Z2700,Z2700⟩⟩,⟨⟨Z334,Z4194,Z334,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5052 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2080 u120 120),Z6260,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3071,(R Z7249 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z615,(R Z4514 u106 106),Z615,Z615⟩,⟨(R u96 Z1584 96),Z5452,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2344,(R Z6556 u28 28),Z2344,Z2344⟩,⟨Z3422,Z7489,Z3422,Z3422⟩⟩,⟨⟨(R Z782 u32 32),(R Z4746 u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1815 u107 107),(R Z5659 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2499,Z6789,Z2499,Z2499⟩,⟨Z3666,(R (R Z7650 u28 28) u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3882,(R Z7846 u52 52),(R Z190 u84 84)⟩,⟨Z1098,(R Z4956 u106 106),Z1098,Z1098⟩,⟨Z1966,Z5976,Z1966,Z1966⟩,⟨Z2772,Z6965,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z366 71),Z4316,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1363 u28 28) u59 59),Z5230,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R Z2161 u10 10),(R Z6344 u52 52),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u62 Z3191 62),Z7278,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z649,(R Z4563 u106 106),Z649,Z649⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5484 u117 117),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u126 Z2382 126),Z6632,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3470,(R Z7528 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4803 u76 76) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R Z5709 u106 106),Z1845,Z1845⟩,⟨(R u121 Z2547 121),Z6813,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3718,Z7727,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R (R Z7752 u28 28) u52 52),(R u65 Z25 65)⟩,⟨(R u20 Z919 20),(R Z4844 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1865,(R Z5748 u117 117),Z1865,Z1865⟩,⟨(R Z2612 u122 122),(R Z6843 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z288,(R Z4006 u76 76),Z288,Z288⟩,⟨Z1129,(R Z4998 u117 117),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6060,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7185,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4363,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5275 u106 106),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2254,Z6440,Z2254,Z2254⟩,⟨Z3319,Z7367,Z3319,Z3319⟩⟩,⟨⟨(R Z702 u94 94),Z4654,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1726,Z5535,Z1726,Z1726⟩,⟨(R (R Z2450 u107 107) u127 127),Z6716,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3579,(R Z7586 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,Z7787,(R u1 Z45 1)⟩,⟨(R u20 Z982 20),(R Z4877 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1902,Z5817,Z1902,Z1902⟩,⟨Z2655,Z6865,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),(R Z4044 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5030,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2050 56),Z6208,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2960 121),Z7223,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z551,(R Z4408 u117 117),Z551,Z551⟩,⟨(R u62 Z1520 62),(R Z5421 u106 106),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2295,Z6504,Z2295,Z2295⟩,⟨Z3372,(R Z7450 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),(R Z4713 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u106 106),Z5566,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2484,Z6759,Z2484,Z2484⟩,⟨Z3633,(R Z7616 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,Z7823,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),Z4925,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1948,(R Z5853 u117 117),Z1948,Z1948⟩,⟨(R (R Z2715 u84 84) u120 120),Z6905,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4206,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R Z5212 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6284,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3105,(R Z7254 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z623,Z4529,Z623,Z623⟩,⟨(R u96 Z1638 96),Z5459,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2348,(R (R Z6568 u28 28) u55 55),Z2348,Z2348⟩,⟨Z3437,(R Z7499 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R u96 Z794 96),(R Z4770 u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1819,(R Z5666 u106 106),Z1819,Z1819⟩,⟨Z2503,Z6795,Z2503,Z2503⟩,⟨Z3677,Z7678,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z194,Z3886,(R (R Z7852 u52 52) u55 55),Z194⟩,⟨Z1102,(R Z4962 u117 117),Z1102,Z1102⟩,⟨Z1972,(R Z5992 u28 28),Z1972,Z1972⟩,⟨(R u62 Z2781 62),Z6988,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4328,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z5250,Z1372,Z1372⟩,⟨(R u43 Z2198 43),Z6360,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3195 126),Z7287,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z654,(R Z4568 u106 106),Z654,Z654⟩,⟨(R u1 Z1666 1),(R Z5490 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R Z6652 u55 55),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z7541,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4809 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1849,(R (R Z5713 u106 106) u117 117),Z1849,Z1849⟩,⟨Z2570,(R Z6817 u55 55),Z2570,Z2570⟩,⟨Z3733,(R Z7736 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z7741 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z868 20),(R Z4818 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1854,(R Z5728 u117 117),Z1854,Z1854⟩,⟨Z2587,(R Z6828 u55 55),Z2587,Z2587⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3975 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,Z4971,Z1109,Z1109⟩,⟨Z1977,Z6012,Z1977,Z1977⟩,⟨(R u62 Z2790 62),(R Z6996 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4340,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,Z5260,Z1384,Z1384⟩,⟨(R u43 Z2243 43),Z6392,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3207 126),Z7294,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z667,(R Z4583 u106 106),Z667,Z667⟩,⟨(R u65 Z1695 65),Z5501,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z6684 u52 52),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3515,Z7557,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R Z7759 u28 28),(R u65 Z30 65)⟩,⟨Z943,(R Z4852 u76 76),Z943,Z943⟩,⟨Z1871,(R Z5766 u106 106),Z1871,Z1871⟩,⟨Z2640,Z6852,Z2640,Z2640⟩⟩,⟨⟨Z293,(R Z4018 u76 76),Z293,Z293⟩,⟨(R u7 Z1143 7),Z5006,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z6084,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7203,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u43 Z497 43),(R Z4382 u106 106),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1461,Z5292,Z1461,Z1461⟩,⟨Z2259,(R Z6456 u28 28),Z2259,Z2259⟩,⟨Z3328,(R Z7401 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),Z4667,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1739,(R Z5543 u106 106),Z1739,Z1739⟩,⟨Z2456,Z6723,Z2456,Z2456⟩,⟨Z3596,(R Z7592 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3835,(R Z7801 u52 52),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1027,(R Z4884 u76 76),Z1027,Z1027⟩,⟨(R Z1922 u117 117),(R Z5824 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2661,Z6874,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5037,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2067,(R Z6232 u55 55),Z2067,Z2067⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7228 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4470,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u63 Z1568 63),Z5429,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2319 u61 61),(R Z6528 u52 52),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3380,(R Z7466 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),(R Z4737 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u43 Z1779 43),(R Z5573 u117 117),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2489,Z6779,Z2489,Z2489⟩,⟨Z3645,(R Z7628 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3875,(R Z7828 u52 52),(R u20 Z155 20)⟩,⟨Z1077,Z4931,Z1077,Z1077⟩,⟨Z1954,Z5926,Z1954,Z1954⟩,⟨Z2726,Z6913,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z343 7),Z4228,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1316 90),Z5220,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2126 121),Z6308,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u122 122),Z7266,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z632,Z4545,Z632,Z632⟩,⟨(R u96 Z1649 96),(R Z5467 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2360 62),Z6588,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,Z7513,Z3446,Z3446⟩⟩,⟨⟨(R Z806 u76 76),(R Z4778 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1827,(R Z5683 u117 117),Z1827,Z1827⟩,⟨(R u57 Z2509 57),Z6800,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,(R (R Z7696 u28 28) u55 55),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7745 u28 28),(R u1 Z18 1)⟩,⟨Z897,(R (R Z4822 u76 76) u117 117),Z897,Z897⟩,⟨Z1858,(R Z5734 u117 117),Z1858,Z1858⟩,⟨Z2599,Z6833,Z2599,Z2599⟩⟩,⟨⟨Z247,(R Z3990 u76 76),Z247,Z247⟩,⟨Z1118,(R Z4975 u117 117),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z6028 u55 55),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z7012,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4346,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1390,(R Z5264 u117 117),Z1390,Z1390⟩,⟨(R u43 Z2247 43),(R Z6409 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7333 u28 28),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z678 u10 10),Z4627,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1703 65),Z5524,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2417 63),(R Z6697 u55 55),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3524,(R Z7563 u55 55),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R Z7763 u28 28),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z4860 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z5772 u106 106),Z1879,Z1879⟩,⟨Z2645,Z6858,Z2645,Z2645⟩⟩,⟨⟨Z297,(R Z4024 u76 76),Z297,Z297⟩,⟨(R u71 Z1163 71),(R Z5013 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2032,Z6176,Z2032,Z2032⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7210,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z514,Z4396,Z514,Z514⟩,⟨Z1487,(R Z5299 u117 117),Z1487,Z1487⟩,⟨Z2285,Z6476,Z2285,Z2285⟩,⟨Z3339,(R Z7413 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z722 7),(R Z4679 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1751,(R (R Z5547 u106 106) u117 117),Z1751,Z1751⟩,⟨Z2472,(R Z6730 u55 55),Z2472,Z2472⟩,⟨Z3603,(R (R Z7596 u28 28) u55 55),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3854,Z7812,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1044,(R (R Z4890 u76 76) u117 117),Z1044,Z1044⟩,⟨Z1926,(R Z5833 u117 117),Z1926,Z1926⟩,⟨Z2665,(R Z6879 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),(R Z4108 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5043 u117 117),Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z6248,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3048 121),Z7244,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z603,Z4494,Z603,Z603⟩,⟨(R u96 Z1580 96),Z5447,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2336,(R Z6548 u28 28),Z2336,Z2336⟩,⟨Z3386,Z7483,Z3386,Z3386⟩⟩,⟨⟨Z776,(R Z4743 u76 76),Z776,Z776⟩,⟨Z1797,(R Z5582 u117 117),Z1797,Z1797⟩,⟨Z2495,Z6785,Z2495,Z2495⟩,⟨Z3661,Z7639,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z180,Z3879,(R Z7838 u52 52),Z180⟩,⟨Z1084,Z4952,Z1084,Z1084⟩,⟨Z1961,Z5964,Z1961,Z1961⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6949 u28 28),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4247,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5227,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2157,Z6328,Z2157,Z2157⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7271 u55 55),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z644,(R Z4560 u106 106),Z644,Z644⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5481,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u62 Z2367 62),Z6604,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,(R Z7524 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z828 1),(R Z4799 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1836,(R Z5694 u117 117),Z1836,Z1836⟩,⟨(R u121 Z2535 121),(R Z6808 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,Z7714,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R Z7749 u28 28),(R u65 Z22 65)⟩,⟨Z909,(R Z4841 u76 76),Z909,Z909⟩,⟨Z1862,Z5741,Z1862,Z1862⟩,⟨(R Z2608 u122 122),(R Z6840 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z270,(R Z3994 u76 76),Z270,Z270⟩,⟨(R Z1126 u94 94),Z4994,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),Z6048,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7175,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4354 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5271 u106 106),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u43 Z2251 43),Z6424,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7358 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u74 Z685 74),Z4649,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1720,Z5530,Z1720,Z1720⟩,⟨Z2431,(R Z6705 u55 55),Z2431,Z2431⟩,⟨Z3534,(R Z7578 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z7767 u28 28) u55 55),(R u1 Z39 1)⟩,⟨(R u20 Z971 20),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1894,(R (R Z5779 u106 106) u117 117),Z1894,Z1894⟩,⟨Z2649,(R Z6862 u55 55),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),(R Z4032 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5017 u106 106) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2044 56),Z6192,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4400,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1498 u94 94),(R Z5308 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6492 u55 55),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3353,(R Z7445 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R Z4695 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1760 u106 106),Z5561,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2480 u64 64),(R Z6754 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3611,Z7613,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,Z7819,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R (R Z4899 u76 76) u117 117),Z1051,Z1051⟩,⟨Z1936,(R Z5843 u117 117),Z1936,Z1936⟩,⟨Z2706,Z6901,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z335 7),Z4196,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5208,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2081 u120 120),Z6268,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),(R Z7250 u28 28),(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩⟩,⟨⟨Z618,(R Z4516 u106 106),Z618,Z618⟩,⟨(R u96 Z1585 96),(R Z5454 u106 106),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2345,(R Z6560 u28 28),Z2345,Z2345⟩,⟨Z3425,(R Z7491 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4747 u76 76) u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1816 u107 107),Z5661,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2500,Z6790,Z2500,Z2500⟩,⟨Z3670,(R (R Z7651 u28 28) u55 55),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3883,(R Z7847 u55 55),(R (R Z191 u76 76) u84 84)⟩,⟨Z1099,Z4958,Z1099,Z1099⟩,⟨Z1968,Z5980,Z1968,Z1968⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6970 u55 55),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4321,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z5231 u117 117),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R Z2162 u10 10),(R Z6348 u55 55),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 Z3192 62),(R Z7282 u55 55),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z650,(R Z4564 u106 106),Z650,Z650⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5486,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u126 Z2384 126),Z6636,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,(R (R Z7529 u28 28) u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),(R Z4805 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,(R Z5710 u106 106),Z1846,Z1846⟩,⟨(R u121 Z2548 121),Z6814,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,(R Z7728 u52 52),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R (R Z7753 u28 28) u55 55),(R u65 Z26 65)⟩,⟨(R u20 Z921 20),(R (R Z4845 u76 76) u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1866,(R Z5761 u106 106),Z1866,Z1866⟩,⟨Z2613,(R Z6844 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z289,(R Z4008 u76 76),Z289,Z289⟩,⟨(R u7 Z1132 7),Z5000,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z6064 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2894 56),Z7189,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4364,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1447,Z5285,Z1447,Z1447⟩,⟨Z2255,(R Z6445 u55 55),Z2255,Z2255⟩,⟨Z3320,(R Z7381 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z705,Z4655,Z705,Z705⟩,⟨Z1729,Z5536,Z1729,Z1729⟩,⟨(R Z2451 u127 127),Z6717,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3589,(R Z7588 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R (R Z7796 u52 52) u55 55),(R u65 Z62 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4878 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1908,Z5818,Z1908,Z1908⟩,⟨Z2656,Z6866,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),Z4056,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5031,Z1182,Z1182⟩,⟨Z2052,Z6209,Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z7224,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z553,Z4413,Z553,Z553⟩,⟨(R (R Z1521 u26 26) u32 32),Z5423,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2306,Z6508,Z2306,Z2306⟩,⟨Z3373,(R (R Z7451 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),(R Z4715 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u106 106),Z5567,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2485,Z6760,Z2485,Z2485⟩,⟨Z3635,(R Z7622 u55 55),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,Z7824,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),Z4926,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1949,Z5855,Z1949,Z1949⟩,⟨(R Z2716 u84 84),Z6906,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z339 7),Z4212,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z5214,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z6288 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3114,(R (R Z7255 u28 28) u52 52),Z3114,Z3114⟩⟩,⟨⟨Z625,Z4530,Z625,Z625⟩,⟨(R u96 Z1639 96),(R Z5460 u117 117),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u62 Z2351 62),Z6572,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3439,Z7503,Z3439,Z3439⟩⟩,⟨⟨(R u96 Z798 96),(R Z4772 u76 76),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1820,(R (R Z5668 u106 106) u117 117),Z1820,Z1820⟩,⟨Z2504,(R Z6796 u28 28),Z2504,Z2504⟩,⟨Z3689,(R Z7684 u55 55),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3907,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z4964,Z1103,Z1103⟩,⟨Z1973,Z5996,Z1973,Z1973⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6991 u55 55),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z386,(R Z4330 u106 106),Z386,Z386⟩,⟨Z1373,Z5251,Z1373,Z1373⟩,⟨(R u43 Z2207 43),(R Z6364 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3197 126),(R Z7288 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z655,(R Z4570 u106 106),Z655,Z655⟩,⟨(R u1 Z1672 1),Z5492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2396 u106 106),Z6656,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3501,Z7547,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),(R Z4811 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,(R Z5715 u106 106),Z1850,Z1850⟩,⟨(R Z2581 u52 52),Z6818,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3735,(R Z7737 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R Z7742 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z877 20),(R Z4819 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1855,Z5730,Z1855,Z1855⟩,⟨Z2589,(R Z6829 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3981 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,Z4972,Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6016,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2792 62),(R Z6997 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4342,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1387,Z5261,Z1387,Z1387⟩,⟨(R u43 Z2244 43),(R Z6400 u55 55),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7308,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z674 u10 10),(R Z4584 u106 106),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨(R u65 Z1698 65),(R Z5504 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2409 63),(R Z6688 u55 55),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3519,Z7558,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,(R Z7760 u28 28),(R u65 Z31 65)⟩,⟨Z958,(R Z4854 u76 76),Z958,Z958⟩,⟨Z1873,(R Z5768 u106 106),Z1873,Z1873⟩,⟨Z2642,(R Z6854 u52 52),Z2642,Z2642⟩⟩,⟨⟨Z294,(R Z4019 u76 76),Z294,Z294⟩,⟨(R u7 Z1146 7),Z5007,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,Z6092,Z2024,Z2024⟩,⟨(R u57 Z2935 57),Z7204,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z499,(R Z4384 u106 106),Z499,Z499⟩,⟨(R Z1469 u61 61),Z5293,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2260,Z6460,Z2260,Z2260⟩,⟨Z3333,Z7407,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4668,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5544 u106 106),Z1741,Z1741⟩,⟨Z2459,Z6724,Z2459,Z2459⟩,⟨Z3598,(R Z7593 u28 28),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,Z7804,(R u65 Z67 65)⟩,⟨Z1032,(R (R Z4885 u76 76) u117 117),Z1032,Z1032⟩,⟨(R Z1923 u117 117),Z5826,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2662,Z6875,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z328 71),Z4078,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1210 96),(R Z5038 u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2069,Z6236,Z2069,Z2069⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7234,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4474 u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u63 Z1571 63),Z5443,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2320 u61 61),(R Z6532 u55 55),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3382,(R Z7467 u55 55),Z3382,Z3382⟩⟩,⟨⟨Z754,(R Z4739 u76 76),Z754,Z754⟩,⟨Z1788,Z5575,Z1788,Z1788⟩,⟨Z2490,Z6780,Z2490,Z2490⟩,⟨Z3647,(R Z7629 u55 55),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3876,(R Z7831 u55 55),(R u20 Z158 20)⟩,⟨Z1078,Z4932,Z1078,Z1078⟩,⟨Z1956,Z5934,Z1956,Z1956⟩,⟨Z2729,Z6918,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z344 7),Z4235,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5223,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 Z2128 121),(R Z6312 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u122 122),Z7267,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z635,Z4546,Z635,Z635⟩,⟨(R u96 Z1650 96),(R Z5468 u106 106),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u62 Z2362 62),Z6592,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,Z7516,Z3451,Z3451⟩⟩,⟨⟨Z811,(R Z4779 u76 76),Z811,Z811⟩,⟨Z1829,Z5685,Z1829,Z1829⟩,⟨(R u57 Z2512 57),Z6802,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z7705,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R (R Z7746 u28 28) u52 52),(R u65 Z19 65)⟩,⟨(R u90 Z899 90),(R Z4824 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1859,Z5736,Z1859,Z1859⟩,⟨Z2602,Z6835,Z2602,Z2602⟩⟩,⟨⟨Z267,(R Z3991 u76 76),Z267,Z267⟩,⟨Z1121,Z4977,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6036,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7018,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4348,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1391,Z5266,Z1391,Z1391⟩,⟨(R u43 Z2248 43),(R Z6412 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7341 u52 52),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u74 Z679 74),Z4631,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1704 65),Z5525,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z6700 u55 55),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3527,(R (R Z7566 u52 52) u55 55),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R (R Z7764 u28 28) u52 52),Z35⟩,⟨(R Z967 u84 84),(R (R Z4861 u76 76) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,(R Z5774 u106 106),Z1885,Z1885⟩,⟨Z2646,Z6859,Z2646,Z2646⟩⟩,⟨⟨Z298,(R Z4026 u76 76),Z298,Z298⟩,⟨(R u71 Z1165 71),(R Z5014 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2038 56),Z6180,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2954 121),Z7211,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z531,Z4397,Z531,Z531⟩,⟨(R Z1495 u94 94),Z5301,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6484,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3341,Z7419,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R Z4680 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,(R Z5549 u106 106),Z1754,Z1754⟩,⟨(R Z2475 u64 64),Z6750,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3608,Z7605,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R Z7813 u52 52),(R u65 Z71 65)⟩,⟨Z1046,(R Z4892 u76 76),Z1046,Z1046⟩,⟨Z1928,Z5838,Z1928,Z1928⟩,⟨Z2694,(R Z6880 u55 55),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z332 71),Z4115,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5045,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,Z6252,Z2078,Z2078⟩,⟨(R u121 Z3059 121),(R Z7247 u55 55),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z606,(R Z4498 u117 117),Z606,Z606⟩,⟨(R u96 Z1581 96),Z5448,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2339,(R Z6552 u28 28),Z2339,Z2339⟩,⟨Z3388,(R Z7484 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z779 u32 32),(R Z4744 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1813 u107 107),(R Z5653 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2497,Z6786,Z2497,Z2497⟩,⟨Z3663,(R Z7645 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3880,Z7843,(R (R Z188 u76 76) u84 84)⟩,⟨Z1087,Z4954,Z1087,Z1087⟩,⟨Z1962,Z5968,Z1962,Z1962⟩,⟨(R (R Z2743 u55 55) u61 61),Z6955,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4248,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,Z5228,Z1341,Z1341⟩,⟨(R Z2159 u10 10),Z6332,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7274,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z646,(R Z4561 u106 106),Z646,Z646⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5482,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u62 Z2368 62),Z6608,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,(R Z7525 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R Z4801 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u52 52),Z5696,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2541 121),Z6810,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,(R Z7716 u52 52),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R Z7750 u28 28),(R u65 Z23 65)⟩,⟨(R u90 Z910 90),(R Z4842 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1863,(R Z5743 u117 117),Z1863,Z1863⟩,⟨(R Z2610 u122 122),(R Z6841 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z271,(R Z3996 u76 76),Z271,Z271⟩,⟨(R Z1127 u94 94),Z4995,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),Z6052,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7178 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4356 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),(R Z5272 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u43 Z2252 43),Z6428,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3317,(R Z7359 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z689 74),Z4650,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1723,(R Z5532 u106 106),Z1723,Z1723⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6708 u55 55),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3572,Z7582,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R (R (R Z7768 u28 28) u52 52) u55 55),(R u1 Z41 1)⟩,⟨(R u20 Z973 20),(R (R Z4866 u76 76) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1898,(R Z5781 u106 106),Z1898,Z1898⟩,⟨Z2651,Z6863,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),(R Z4042 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5019 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2045,(R Z6196 u28 28),Z2045,Z2045⟩,⟨(R u121 Z2958 121),Z7219,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4403,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 Z1509 62),Z5419,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6493 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3355,(R Z7446 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),Z4703,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,(R Z5562 u117 117),Z1761,Z1761⟩,⟨Z2481,Z6756,Z2481,Z2481⟩,⟨Z3613,Z7614,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,Z7820,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z4922,Z1054,Z1054⟩,⟨Z1937,Z5845,Z1937,Z1937⟩,⟨(R Z2713 u120 120),Z6903,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4197,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5210,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2082 u120 120),Z6272,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R Z7252 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64)⟩⟩,⟨⟨Z620,Z4524,Z620,Z620⟩,⟨(R Z1605 u127 127),Z5457,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2346,(R (R Z6564 u28 28) u52 52),Z2346,Z2346⟩,⟨Z3427,Z7492,Z3427,Z3427⟩⟩,⟨⟨(R u96 Z787 96),(R Z4749 u76 76),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1817 u107 107),(R Z5664 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2501,(R Z6791 u52 52),Z2501,Z2501⟩,⟨Z3671,(R Z7659 u55 55),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3884,(R Z7850 u55 55),(R (R Z192 u76 76) u84 84)⟩,⟨Z1100,Z4959,Z1100,Z1100⟩,⟨Z1969,Z5984,Z1969,Z1969⟩,⟨(R u62 Z2777 62),Z6978,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4322,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1365 u28 28) u59 59),Z5233,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u43 Z2194 43),Z6352,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u62 Z3193 62),Z7283,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z651,(R Z4565 u106 106),Z651,Z651⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R u126 Z2388 126),Z6644,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,(R (R Z7530 u28 28) u55 55),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R Z4806 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1847,(R Z5711 u106 106),Z1847,Z1847⟩,⟨(R Z2556 u117 117),Z6815,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3721,(R Z7729 u55 55),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R Z7754 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z922 20),(R Z4847 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1867,(R Z5762 u106 106),Z1867,Z1867⟩,⟨Z2629,(R Z6845 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z290,(R (R Z4010 u76 76) u106 106),Z290,Z290⟩,⟨(R u7 Z1135 7),(R Z5002 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6068,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R Z7192 u28 28),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R (R (R u74 Z488 74) u76 76) u106 106),Z4377,(R (R (R u74 Z488 74) u76 76) u106 106),(R (R (R u74 Z488 74) u76 76) u106 106)⟩,⟨Z1449,Z5287,Z1449,Z1449⟩,⟨Z2256,(R Z6448 u55 55),Z2256,Z2256⟩,⟨Z3321,(R Z7393 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R Z4658 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,Z5537,Z1732,Z1732⟩,⟨(R (R Z2452 u107 107) u127 127),Z6718,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3591,(R Z7589 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3830,Z7798,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4879 u76 76) u117 117),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1919,(R Z5819 u117 117),Z1919,Z1919⟩,⟨Z2657,(R Z6867 u52 52),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z324 71),Z4062,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5032 u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2057,Z6212,Z2057,Z2057⟩,⟨(R u121 Z2962 121),(R Z7225 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z555,Z4415,Z555,Z555⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨Z2310,Z6512,Z2310,Z2310⟩,⟨Z3375,(R (R Z7452 u28 28) u55 55),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),(R Z4716 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z5568 u117 117),Z1765,Z1765⟩,⟨Z2486,Z6761,Z2486,Z2486⟩,⟨Z3637,Z7623,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R Z7825 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),(R Z4927 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1950,(R Z5858 u117 117),Z1950,Z1950⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6907 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4216 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5215,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2091 57),(R Z6292 u55 55),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3116,(R (R Z7256 u28 28) u55 55),Z3116,Z3116⟩⟩,⟨⟨Z628,Z4534,Z628,Z628⟩,⟨(R u96 Z1640 96),Z5462,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2354 62),Z6576,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,Z7508,Z3441,Z3441⟩⟩,⟨⟨Z799,(R Z4773 u76 76),Z799,Z799⟩,⟨Z1822,(R Z5670 u106 106),Z1822,Z1822⟩,⟨Z2505,Z6797,Z2505,Z2505⟩,⟨Z3690,(R Z7690 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3915,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z4967,Z1105,Z1105⟩,⟨Z1974,Z6000,Z1974,Z1974⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6993 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z387,(R Z4331 u106 106),Z387,Z387⟩,⟨Z1375,(R Z5254 u117 117),Z1375,Z1375⟩,⟨(R (R u43 Z2212 43) u59 59),Z6368,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨(R u126 Z3198 126),(R Z7289 u55 55),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z660,(R Z4571 u106 106),Z660,Z660⟩,⟨(R u65 Z1689 65),(R Z5495 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,⟨Z3503,Z7548,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z856 65),(R Z4814 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,Z5725,Z1851,Z1851⟩,⟨(R Z2582 u52 52),Z6821,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3737,(R Z7738 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37361 ok37361)
