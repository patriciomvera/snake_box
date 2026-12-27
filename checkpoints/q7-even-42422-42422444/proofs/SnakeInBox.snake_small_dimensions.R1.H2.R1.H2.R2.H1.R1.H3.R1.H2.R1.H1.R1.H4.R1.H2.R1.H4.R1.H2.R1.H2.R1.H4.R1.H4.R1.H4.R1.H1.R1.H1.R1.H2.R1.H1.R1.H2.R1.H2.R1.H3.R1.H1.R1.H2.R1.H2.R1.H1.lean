import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s37530 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 1044928583044513828) (lf 90117)) (node (lf 11476983971) (lf 116555346771992) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 8486484168583169130568) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526599) (lf 882787994900283400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 3539327) (lf 1071961176730878000) (lf 1400971)) (node (lf 130303739076749) (lf 9150539909450900865052) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 16845881461) (lf 13893198023) (lf 13893198023)) (node (lf 202317522141232) (lf 936856480001851400) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10134659219) (lf 109960491499578) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 1116987273641803820) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843413) (lf 1130493676758532122) (lf 1843413) (lf 1843413)) (node (lf 7986864223) (lf 1044943974596919308) (lf 7986864223) (lf 7986864223))) (node (node (lf 85837127663780156267462668) (lf 1117018060974129252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55530236715075) (lf 1026937269984591930) (lf 55530236715075) (lf 55530236715075)) (node (lf 1585320401457348688) (lf 1130517867491098672) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326241) (lf 7305793441184017317910) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204359) (lf 3539297) (lf 8191291207615796346916) (lf 1204359)) (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 9150539935839179931724) (lf 51132727140427) (lf 51132727140427)) (node (lf 1117020816129425608) (lf 891800691847462920) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046286980976582794) (lf 116557292929048) (lf 936856486981271620) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 7379517379178834346028) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 111058526748680) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056419) (lf 5534689831825006821388) (lf 2056419) (lf 2056419))) (node (node (lf 14295408787) (lf 119852807749643) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 7527172402059630149686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955625000986) (lf 1130500274231050272) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326211) (lf 7305649324896429572116) (lf 3326211) (lf 3326211))) (node (node (lf 2214846491) (lf 1026906483658555416) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 136347495776314) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248821409) (lf 138003609010270) (lf 17248821409) (lf 17248821409)) (node (lf 3408183) (lf 855777398023864346) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 7305793449980110340134) (lf 2483134469)) (node (lf 3288637449) (lf 1026906483658801180) (lf 3288637449) (lf 3288637449)) (node (lf 121509793849541) (lf 8412697198885266473044) (lf 121509793849541) (lf 121509793849541)) (node (lf 893029) (lf 999890383049900040) (lf 893029) (lf 893029))) (node (node (lf 1302667) (lf 1116978477548142603) (lf 127556503715908) (lf 1302667)) (node (lf 4362477585) (lf 981879282807078956) (lf 4362477585) (lf 4362477585)) (node (lf 1794259) (lf 138001058463756) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 5682272791614206427148) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 1035937874786959432) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575917) (lf 8486484158687564480566) (lf 4362575917) (lf 4362575917)) (node (lf 6241869853) (lf 1130512369127571492) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 7674728321559367811092) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104918) (lf 100062672109592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630151028807) (lf 1026937269984591936) (lf 56630151028807) (lf 56630151028807)) (node (lf 55531981545509) (lf 138004280361054) (lf 55531981545509) (lf 55531981545509)) (node (lf 3547567) (lf 7231871362397781671968) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3539321) (lf 999903582290165802) (lf 1237127)) (node (lf 26941055131685) (lf 8412616103305648078876) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 9150593986731289870426) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960551) (lf 12752191496) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473609) (lf 1116987274648551468) (lf 8191291228506517274698) (lf 3288473609)) (node (lf 12282388643) (lf 8265096202707324796972) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 1130534358286712852) (lf 14832803989) (lf 14832803989)) (node (lf 141303956185273) (lf 7674593209172499939340) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 711654513434574986) (lf 1035944471588290644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 136347495432250) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 138001461362730) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 7231871356900223533078) (lf 3490073) (lf 3490073))) (node (node (lf 1008894837821505680) (lf 7114063896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1477224663142137864) (lf 1117019159478976576) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1044961022799544484) (lf 738671705165299720) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3260747) (lf 891817190561988640) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 7674638258362913259556) (lf 155659)) (node (lf 15235113123) (lf 119853881704472) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8486511190180933402696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 127553415331848) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 123154362793995) (lf 1044942877501194288) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 981870487788011548) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 82471224000520) (lf 16040714439) (lf 16040714439)) (node (lf 958515) (lf 909835981346619400) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 126452897726522) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 981884780365168694) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040033) (lf 138001058578458) (lf 2040033) (lf 2040033)) (node (lf 25636487262) (lf 7231799298206673846292) (lf 25636487262) (lf 25636487262))) (node (node (lf 121506840682651) (lf 1117019160485757030) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042054213) (lf 1026940568519524410) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 1130534360165761072) (lf 15101321437) (lf 15101321437)) (node (lf 3424553) (lf 7674737329858134196246) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335435) (lf 3457381) (lf 7305703377987562766374) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 819740898383806492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710789) (lf 981896876067078220) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355080093896) (lf 127554086502408) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647185) (lf 126452897726488) (lf 909835988728627270) (lf 647185)) (node (lf 12819226791) (lf 94562295431212) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 138003608223752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 6124985642184786214924) (lf 1859763) (lf 1859763))) (node (node (lf 954848892909928580) (lf 126450682822667) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 8412616117599299239990) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 1130511269347491872) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 94561892663320) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 1026930672914726976) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 1130517868833275972) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 8781415875692177211418) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 7674737338654227218470) (lf 4630814725)) (node (lf 1400875) (lf 918820090991345692) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 8412724220483030745172) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 882798990016725000) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433735) (lf 900814492534374444) (lf 127558248546398) (lf 1433735)) (node (lf 11879694508) (lf 1116987273641459756) (lf 11879694508) (lf 11879694508)) (node (lf 14698569875) (lf 1130514566540247052) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 828747003226963980) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 1117002668079775816) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819284142) (lf 1008906379203444790) (lf 12819284142) (lf 12819284142)) (node (lf 6241820749) (lf 1130496976098770982) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 1044943975133790228) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777241) (lf 112155286781976) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 1008926169741606976) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604257418382180388) (lf 675616911396012040) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260741) (lf 855780696961450016) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1677860873) (lf 3391869) (lf 1044943976610185258) (lf 1677860873)) (node (lf 26941055082509) (lf 7822338307344378200092) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1035947768177016922) (lf 6376005711) (lf 6376005711)) (node (lf 16040902862) (lf 114361557975048) (lf 16040902862) (lf 16040902862))) (node (node (lf 5436219409) (lf 100064618348598) (lf 5436219409) (lf 5436219409)) (node (lf 12013838485) (lf 8265123224305089069100) (lf 12013838485) (lf 12013838485)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (node (lf 2056411) (lf 8191120057635816423436) (lf 2056411) (lf 2056411))) (node (node (lf 981871590588432522) (lf 1008926172627337306) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5570650179) (lf 1008916274136809530) (lf 5570650179) (lf 5570650179)) (node (lf 6510338127) (lf 1130517867088445482) (lf 6510338127) (lf 6510338127)) (node (lf 3244315) (lf 828759098526138390) (lf 3244315) (lf 3244315))) (node (node (lf 123156108116112) (lf 981894675969933336) (lf 123156108116112) (lf 123156108116112)) (node (lf 14027399367) (lf 8265060189303468556360) (lf 14027399367) (lf 14027399367)) (node (lf 61029808136231) (lf 882786895388639240) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 8191237162221244547104) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 936849888569327652) (lf 548883)) (node (lf 11611185315) (lf 1117015860944044056) (lf 11611185315) (lf 11611185315)) (node (lf 981897982156300482) (lf 9150611991234194735176) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8781695141208057757862) (lf 891797393312530440) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95118293082253) (lf 85770966892568) (lf 1071984266475061296) (lf 95118293082253)) (node (lf 3288719399) (lf 1008892085552283676) (lf 3288719399) (lf 3288719399)) (node (lf 6510223439) (lf 137999715434504) (lf 6510223439) (lf 6510223439)) (node (lf 811091) (lf 1071965570347876360) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 136348502523962) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 900819985864589366) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950537) (lf 1130514567479771162) (lf 16711950537) (lf 16711950537)) (node (lf 3187075) (lf 855768601528057876) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 136347495776267) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 1026943867054456890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321377) (lf 138002266783818) (lf 15101321377) (lf 15101321377)) (node (lf 3244331) (lf 6272613645666841002010) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3424615) (lf 882806693175001126) (lf 1597603)) (node (lf 819750800901554310) (lf 8264961085922410414108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947140) (lf 1008918473831350348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164705535475754) (lf 891802890870751240) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647199) (lf 136348502523928) (lf 1071965575314260038) (lf 647199)) (node (lf 3288719405) (lf 981879282807029804) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229187940496) (lf 1130484879725854732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958565) (lf 855765302456254476) (lf 958565) (lf 958565))) (node (node (lf 10256524826167014998022) (lf 136348502523968) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1414163272303001642) (lf 7822338321638029361206) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 9224371956933029675162) (lf 1130525562998865952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 1044926382947483668) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 1008900880973791256) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167502018) (lf 954875276826345536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 1130525565549002822) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 1044942876024799258) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 1044949473899970598) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1026906483658850332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 1026937270387376212) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 1071950177184858120) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695919) (lf 981879282806915083) (lf 1044946177378304068) (lf 1695919)) (node (lf 11879678096) (lf 8486403088396713525292) (lf 11879678096) (lf 11879678096)) (node (lf 12544308438262509879316) (lf 1130488178797658132) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307161204) (lf 7674539165976971395084) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738724379) (lf 1008918475777507404) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015575691422) (lf 109955995140154) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853205) (lf 1130511269750145062) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 828750302432985110) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293657) (lf 126450682773528) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486430125394151096454) (lf 1117012562409111616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681061) (lf 101164465094664) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227975) (lf 104465953980448) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 882806693846089776) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 8486421093999130017820) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 107764890763272) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879587985) (lf 900819990092513334) (lf 11879587985) (lf 11879587985)) (node (lf 101167016476820) (lf 9150566939844758159404) (lf 101167016476820) (lf 101167016476820)) (node (lf 2023647) (lf 138001461198870) (lf 2023647) (lf 2023647)) (node (lf 1711431637323710524) (lf 1044931879968833548) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 51129505521691) (lf 1026943869403299936) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161584323) (lf 1117002666804314170) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756454942) (lf 101166881873968) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391773) (lf 1044931880639922198) (lf 3391773) (lf 3391773))) (node (node (lf 2886000675) (lf 109958276907032) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035269) (lf 9150503904843137646664) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608643271) (lf 127553281097736) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244369) (lf 1044943975939096608) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 7674728330355460833316) (lf 1138821)) (node (lf 15369347237) (lf 136347495776280) (lf 15369347237) (lf 15369347237)) (node (lf 981896882577490058) (lf 8265096220299510841420) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835916005) (lf 792721498568917000) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552966797) (lf 9328607256) (lf 122058542874718) (lf 112711552966797)) (node (lf 7449468967) (lf 1035913683316555804) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 16845832200) (lf 6510223433) (lf 6510223433)) (node (lf 2056439) (lf 127557308121096) (lf 2056439) (lf 2056439))) (node (node (lf 10182728842672787832836) (lf 109960491499584) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802505322647) (lf 1008906378532094006) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909905995) (lf 1130493677161185312) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 7305631310497920057364) (lf 3252619) (lf 3252619))) (node (node (lf 990879889489084556) (lf 85766202163224) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571876035) (lf 125351439925306) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101304993) (lf 138001864179780) (lf 15101304993) (lf 15101304993)) (node (lf 3457325) (lf 828753601236353050) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 999900283486847014) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 918820090991296540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 9150611993433217990732) (lf 114912724082885) (lf 114912724082885)) (node (lf 893035) (lf 101166210138120) (lf 893035) (lf 893035))) (node (node (lf 1187975) (lf 85766202163211) (lf 130857454469230) (lf 1187975)) (node (lf 4362477613) (lf 1116987273641410604) (lf 4362477613) (lf 4362477613)) (node (lf 1745107) (lf 1130494775330652172) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495))) (node (node (lf 819742003734659206) (lf 918844280247222283) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414162721943142426) (lf 8412670160794827784246) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810525) (lf 1130500274499485732) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 891813891221798932) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 100059450884120) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 112157300195392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 1130525565817438282) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7305649331493499338784) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 3424633) (lf 1044931881982099498) (lf 73735)) (node (lf 95669055742090) (lf 7527172387765978988572) (lf 95669055742090) (lf 95669055742090)) (node (lf 8117504253868195217548) (lf 1117009263874359380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909419) (lf 891809487940616200) (lf 909419) (lf 909419))) (node (node (lf 2214731789) (lf 1035922481355735084) (lf 1071984267817238596) (lf 2214731789)) (node (lf 3959840787) (lf 8412634126500250615852) (lf 3959840787) (lf 3959840787)) (node (lf 14295916741) (lf 1130500273425743892) (lf 14295916741) (lf 14295916741)) (node (lf 141303956299961) (lf 7674584201973245181964) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85232590831888008332066826) (lf 1117004865827602443) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 123151745286202) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101305037) (lf 1130525563401519142) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 7231862349700968775702) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919787536) (lf 119852807749656) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453641) (lf 1117015860944044096) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474179749) (lf 999876089398525960) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 936849888300892192) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352267) (lf 3408255) (lf 127555698294832) (lf 352267)) (node (lf 130303739125901) (lf 8265096193911231774748) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 1117018059967381604) (lf 14027448523) (lf 14027448523)) (node (lf 7315529777) (lf 15570812936) (lf 7315529777) (lf 7315529777))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1026915280154820652) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023575) (lf 1130517865746268182) (lf 2023575) (lf 2023575)) (node (lf 2105581) (lf 909828289194442764) (lf 2105581) (lf 2105581))) (node (node (lf 51129505521685) (lf 123154631311456) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235342531) (lf 112157300195386) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 1130511270421233712) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 936849887629803542) (lf 3178785) (lf 3178785))) (node (node (lf 11208532131) (lf 1117004865827602456) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 8486457146985404858440) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 747680004065902600) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473749) (lf 828753601907441700) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 828759099465662500) (lf 155653)) (node (lf 12013854883) (lf 1117009263874179096) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 981894677043822664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 891795194289242120) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 9059893259) (lf 7305793455477668479024) (lf 1663115)) (node (lf 792728653582860428) (lf 8265123215508996046876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 137998104625160) (lf 14966972619) (lf 14966972619)) (node (lf 202317387923504) (lf 999906875724562440) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10403094675) (lf 112155286781963) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 100059853570102) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745097) (lf 1130494776270176282) (lf 1745097) (lf 1745097)) (node (lf 210014640652382) (lf 8781559983183671934988) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85837127663781805736230924) (lf 1117018059967332363) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 55531042021443) (lf 116555346772026) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457348640) (lf 1130525564072607792) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227943) (lf 7674728322658879438870) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3375461) (lf 1071984265669754916) (lf 1335431)) (node (lf 3691307043) (lf 8043555121041219354652) (lf 3691307043) (lf 3691307043)) (node (lf 59928820162635) (lf 8265123241897275113548) (lf 59928820162635) (lf 59928820162635)) (node (lf 136355080093924) (lf 909815090625380360) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7527046286980775231620) (lf 119855827861528) (lf 999906881764573252) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 7822239236948668891180) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 138002265882632) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056403) (lf 5682263784414951669772) (lf 2056403) (lf 2056403))) (node (node (lf 10537312389) (lf 119856096297024) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 7822320307239519846454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955624935450) (lf 101165808132128) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3350935) (lf 7674584206371291693076) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 1035913683047514136) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 954873077803057216) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345375905) (lf 16846225598) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424567) (lf 7674611231267590848538) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 7674728331454972461094) (lf 4630618117)) (node (lf 162730942447652) (lf 85769020981276) (lf 162730942447652) (lf 162730942447652)) (node (lf 130305886871749) (lf 8486484175180238897236) (lf 130305886871749) (lf 130305886871749)) (node (lf 893005) (lf 127554489204744) (lf 893005) (lf 893005))) (node (node (lf 1433739) (lf 819749693805658123) (lf 936857586895552582) (lf 1433739)) (node (lf 532529) (lf 1008900880973955116) (lf 532529) (lf 532529)) (node (lf 1728707) (lf 138001461116940) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 7231799293808627335180) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261021641035644936) (lf 109958276907019) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575901) (lf 981884781439172662) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 1130514568150859812) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 8191237155624174780436) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1116992771199516696) (lf 1318945) (lf 1318945)) (node (lf 12027628456416746422278) (lf 1035944469373550656) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604257418382426180) (lf 1130534363252768862) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178821) (lf 7305658338692754096160) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3187075) (lf 127556100898858) (lf 1368199)) (node (lf 26941055131661) (lf 8486403079600620503068) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 8486529214475047567450) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 107764488110088) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957257) (lf 1116987273641295883) (lf 1044949476315889738) (lf 5435957257)) (node (lf 12282388627) (lf 8486457131592242069548) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 1130488178931875862) (lf 14295802005) (lf 14295802005)) (node (lf 17249018041) (lf 1044926382410612748) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043492070650799079562) (lf 116557293109332) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 918844280247222330) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 1130511270018580522) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 7305658333195195957270) (lf 3522841) (lf 3522841))) (node (node (lf 123156108132508) (lf 136347495432216) (lf 123156108132508) (lf 123156108132508)) (node (lf 114912455614661) (lf 136347495776320) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062975421309026468) (lf 747678904554258440) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342667) (lf 127556100816928) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 1044931881579446308) (lf 286731)) (node (lf 8338730055520019054755) (lf 1026943867054456856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 1008916274808094792) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805189808295) (lf 720660604922314760) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000833945388945089052676) (lf 126452897726475) (lf 7674737344151785357360) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 9150566931048665137180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 137998775795720) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 936857579513495560) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 126450682773515) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 1008906378532044854) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040009) (lf 138001461231642) (lf 2040009) (lf 2040009)) (node (lf 17249018081) (lf 7305586274501646270484) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 1117019160754192486) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 1035947767908483130) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 12752191605) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457321) (lf 8191246163922941165590) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597579) (lf 3506533) (lf 7674638259462424887334) (lf 1597579)) (node (lf 100617059360931) (lf 7379517370382741323804) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 9150566957436944203852) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080077512) (lf 1071944679626637320) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 253963) (lf 9060565016) (lf 936857586492899398) (lf 253963)) (node (lf 16040452263) (lf 900814488306401324) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 15570214920) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 6272559594774731063308) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 9060565056) (lf 1237015) (lf 1237015)) (node (lf 16644513974) (lf 8486403093894271664182) (lf 16644513974) (lf 16644513974)) (node (lf 122610245001371) (lf 1130512368859136032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 7305658332095684329492) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 94562295316504) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 1035937872303685696) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 1130534361507938372) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 855780696558796826) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 8191246172719034187814) (lf 10000375941)) (node (lf 58827831877675) (lf 954848888547180572) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 8486511196778003169364) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 891806189405683720) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695879) (lf 900814492802809900) (lf 130857454518382) (lf 1695879)) (node (lf 97318457409680) (lf 7822320301741961707564) (lf 97318457409680) (lf 97318457409680)) (node (lf 1744981) (lf 1130517865075179532) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 855768600991186956) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029859676187) (lf 954875280248963148) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819284126) (lf 9150593966940080570422) (lf 12819284126) (lf 12819284126)) (node (lf 6241820701) (lf 1130500274633703462) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 7674755343157132083220) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 119852807700504) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503794375) (lf 1026940568519524416) (lf 15503794375) (lf 15503794375)) (node (lf 130307766132963) (lf 693631310173929480) (lf 130307766132963) (lf 130307766132963)) (node (lf 3342661) (lf 7231916398394055458848) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 1044949474168406058) (lf 40133852274697)) (node (lf 90673421238059478307651620) (lf 8043699236229295472668) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449747535) (lf 9150621008329054142554) (lf 7449747535) (lf 7449747535)) (node (lf 16040902830) (lf 122058139484168) (lf 16040902830) (lf 16040902830))) (node (node (lf 10805715085) (lf 100059853537291) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 8412697176895033917484) (lf 12416491669) (lf 12416491669)) (node (lf 1728711) (lf 1130496975025029142) (lf 1728711) (lf 1728711)) (node (lf 893021) (lf 1044928581433901068) (lf 893021) (lf 893021))) (node (node (lf 1286173) (lf 1035947770123173978) (lf 1286173) (lf 1286173)) (node (lf 6644392003) (lf 1026930672914726970) (lf 6644392003) (lf 6644392003)) (node (lf 6510338079) (lf 1130525563669954602) (lf 6510338079) (lf 6510338079)) (node (lf 3277083) (lf 855780696290361366) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 1008916274136809496) (lf 1335331) (lf 1335331)) (node (lf 128107132035271) (lf 8412634141893413404744) (lf 128107132035271) (lf 128107132035271)) (node (lf 13208400242012121219142) (lf 891794094777597960) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490125) (lf 1044942876427452448) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 127555698196516) (lf 548899)) (node (lf 125905692565667) (lf 1035953265466703896) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 1035937872572366920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076843046387410583718) (lf 127553683800072) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552868493) (lf 94560952975371) (lf 107764891713604) (lf 112711552868493)) (node (lf 7449485359) (lf 9150593952646429409308) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 137999849668616) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 999910174259494920) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 136347495383051) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 918834384642506806) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354475966664) (lf 1130517866014703642) (lf 136354475966664) (lf 136354475966664)) (node (lf 3195139) (lf 828750302298767380) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 136348770959466) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 1035951066443415610) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490641) (lf 138002669437008) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 828750302701420570) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 891813892429758502) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 9150404801462079504412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 9150593979034708475980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164705535279146) (lf 936838887815544840) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 647215) (lf 136347495104523) (lf 127556906319946) (lf 647215)) (node (lf 4362477615) (lf 1008900880973905964) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 1130485979237498892) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 7231790286609372577804) (lf 958549) (lf 958549))) (node (node (lf 10256632915856673923078) (lf 136347495432203) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1414163272303001626) (lf 8265060179407863906358) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 9224371956933029609626) (lf 1130534359092019232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 7674638249566820237332) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 1035922479140667416) (lf 14966595743) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 981896874993221696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789635) (lf 138004280164422) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 1044949473094664218) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 1071984265803972646) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1035913683047809052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 9150611997831264501844) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307430383788) (lf 101166881308680) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7600842271574581133446) (lf 981879286095626284) (lf 8191291225207982391364) (lf 7600842271574581133446)) (node (lf 1466419) (lf 900814490588217388) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1130491477332590612) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716307161204) (lf 828750301761896460) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738740763) (lf 1008918476045942860) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223011888) (lf 112155286831162) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832853197) (lf 1130512369261789222) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 7231844335302459260950) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293649) (lf 7114014744) (lf 53330676293649) (lf 53330676293649)) (node (lf 1646665) (lf 1026943867054456896) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 882782497342062600) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 882806692772347936) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 3539325) (lf 891813893100847152) (lf 1138699)) (node (lf 97318390292621) (lf 918820093004709916) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1035951066711900256) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 108864402407432) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14027071633) (lf 900819990360948790) (lf 14027071633) (lf 14027071633)) (node (lf 11946721428) (lf 8486511174787770613804) (lf 11946721428) (lf 11946721428)) (node (lf 1826967) (lf 1130511268676403222) (lf 1826967) (lf 1826967)) (node (lf 2105595) (lf 104465953816588) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 1035951068658057312) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 954875276826345530) (lf 15235326147) (lf 15235326147)) (node (lf 15101321435) (lf 138001058758704) (lf 15101321435) (lf 15101321435)) (node (lf 3473693) (lf 104465953898518) (lf 3473693) (lf 3473693))) (node (node (lf 3422871587) (lf 1117002666804314136) (lf 3422871587) (lf 3422871587)) (node (lf 15638012101) (lf 8043735289215570313288) (lf 15638012101) (lf 15638012101)) (node (lf 128108608643239) (lf 1071938082556772360) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342673) (lf 1044946174962384928) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 7674737337554715590692) (lf 1204357)) (node (lf 125905692565637) (lf 774704901707366428) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 8412670172889455689804) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 128108608659657) (lf 101165807435784) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 6346382602072256233604) (lf 9060220952) (lf 15570813112) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 9150620974244193681436) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 16845881352) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023651) (lf 1071971067906097160) (lf 2023651) (lf 2023651))) (node (node (lf 83418980732527781374738436) (lf 112159246352448) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 1026920777310011446) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905947) (lf 1130494776672829472) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260675) (lf 1044923084412551188) (lf 3260675) (lf 3260675))) (node (node (lf 990878240020267148) (lf 900805692213133336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 1117018059967332410) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890896033) (lf 138001998397510) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506477) (lf 7305658335394219212826) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 127555698212902) (lf 2483101701)) (node (lf 3288653861) (lf 954848888547131420) (lf 3288653861) (lf 3288653861)) (node (lf 121510062301387) (lf 9150621000632472748108) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742821) (lf 882796790993436680) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302673) (lf 900805696441352220) (lf 891820491110137924) (lf 1302673)) (node (lf 3288702993) (lf 900814488306450476) (lf 3288702993) (lf 3288702993)) (node (lf 14698586323) (lf 1130496974353940492) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 8191020978444014092300) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 954873081225707592) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575931) (lf 954863183674900534) (lf 4362575931) (lf 4362575931)) (node (lf 6510321755) (lf 138001058660388) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 936849887495585812) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 100059853537304) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167501956) (lf 1117004865827602496) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1035953273856082082) (lf 1130534361910591562) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473729) (lf 1044925284241145888) (lf 3473729) (lf 3473729)))) (node (node (node (lf 188423) (lf 3449251) (lf 891813892698193962) (lf 188423)) (node (lf 94569476931722) (lf 7822320292945868685340) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707800064226900869260) (lf 8412724223781565628506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909415) (lf 936845484885409800) (lf 909415) (lf 909415))) (node (node (lf 3288473613) (lf 94567060553772) (lf 1044946177512521798) (lf 3288473613)) (node (lf 1499315) (lf 8486421102795223040044) (lf 1499315) (lf 1499315)) (node (lf 14295916693) (lf 138001461182484) (lf 14295916693) (lf 14295916693)) (node (lf 136905775456441) (lf 1044925282898968588) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590957989897410068490) (lf 981901276059746388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187618913386528) (lf 125351036977210) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101304989) (lf 1130534359494672422) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 7674584207470803320854) (lf 3277079) (lf 3277079))) (node (node (lf 123705863954589) (lf 123151745286168) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120437257) (lf 125351439925312) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497435301) (lf 127552744161288) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490121) (lf 999900283084193824) (lf 3490121) (lf 3490121)))) (node (node (node (lf 614411) (lf 3441023) (lf 1071957878195994672) (lf 614411)) (node (lf 97318390243469) (lf 8412670146501176623132) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1117019159479009382) (lf 14027448519) (lf 14027448519)) (node (lf 202317522370640) (lf 130854635290632) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1812111379) (lf 9060220986) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 9150611975841031946284) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161600663) (lf 1130525562327777302) (lf 14161600663) (lf 14161600663)) (node (lf 2105565) (lf 909831587729326092) (lf 2105565) (lf 2105565))) (node (node (lf 51129505521677) (lf 1117015861950873696) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 1117004865827602490) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051153) (lf 1130512369932877872) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211553) (lf 999900282413105174) (lf 3211553) (lf 3211553))) (node (node (lf 11476967587) (lf 981901273039798296) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 954873079279550536) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805324288199) (lf 792716001010696200) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490133) (lf 7305658340891777351716) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 7231916400593078714404) (lf 548869)) (node (lf 15235080355) (lf 1026940568519524376) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 9150566955237920948296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008828350631) (lf 936831191234035720) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 109960223064075) (lf 7674728336952530599984) (lf 1155085)) (node (lf 1062946280693907620) (lf 8412697168098940895260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 81371712356360) (lf 16040714443) (lf 16040714443)) (node (lf 974965) (lf 127556502716424) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 119856096297018) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 900819985864540214) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040021) (lf 1130496975293464602) (lf 2040021) (lf 2040021)) (node (lf 25636552814) (lf 1044949472155140108) (lf 25636552814) (lf 25636552814))) (node (node (lf 88521223397525) (lf 126452897759334) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 1117009263874179130) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457250336) (lf 127555160940592) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 8191237156723686408214) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3391845) (lf 828755801064947750) (lf 1597575)) (node (lf 3691372583) (lf 8264916049926136627228) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921869) (lf 8412697194487219961932) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108541542600) (lf 936836688792256520) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 253969) (lf 123154362794008) (lf 127556503666756) (lf 253969)) (node (lf 12819226795) (lf 8043600165833586163756) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 114357061681160) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056371) (lf 5903624713299868942348) (lf 2056371) (lf 2056371))) (node (node (lf 14295474325) (lf 123151745286155) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 8043681236124437119030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765561280206010400794) (lf 138001058627616) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3449251) (lf 8191093040436098662420) (lf 3449251) (lf 3449251))) (node (node (lf 6375612447) (lf 85769020735512) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 981894675969933376) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005126304) (lf 138004682752110) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522871) (lf 8191120065332397817882) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 8191237165519779430438) (lf 2483200005)) (node (lf 162730942447624) (lf 1116978477548388380) (lf 162730942447624) (lf 162730942447624)) (node (lf 112713566560397) (lf 981901274113589332) (lf 112713566560397) (lf 112713566560397)) (node (lf 892973) (lf 1071947978161569800) (lf 892973) (lf 892973))) (node (node (lf 1695883) (lf 94561892663307) (lf 999913479236993104) (lf 1695883)) (node (lf 401425) (lf 1035922479140831276) (lf 401425) (lf 401425)) (node (lf 1728659) (lf 1130511268005314572) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 5903651734897633214476) (lf 2040055) (lf 2040055))) (node (node (lf 1261025489527668744) (lf 109960491778120) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4094009373) (lf 9150566945342316298294) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 1130525563267301412) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 7674737328758622568468) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293663) (lf 4295442456) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 116555346772032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382426148) (lf 138004683096174) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195205) (lf 7674593220167616217120) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1071961176328224810) (lf 1630343)) (node (lf 59926672416811) (lf 900805694495195164) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465227) (lf 1026940568922259546) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 108863999754248) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 1044957173300052048) (lf 3288604689)) (node (lf 12416606373) (lf 954857686116761644) (lf 12416606373) (lf 12416606373)) (node (lf 121510330671253) (lf 1130491477466808342) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712016057) (lf 855777397084340236) (lf 16712016057) (lf 16712016057))) (node (node (lf 981871590655615114) (lf 1117009264881107028) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5570617411) (lf 954873077803057210) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034767) (lf 1130512369530224682) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 7674593214670058078230) (lf 3162395) (lf 3162395))) (node (node (lf 1008894837821505680) (lf 918844280247222296) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490512069) (lf 7822338331533634011208) (lf 13490512069) (lf 13490512069)) (node (lf 1062977070777794724) (lf 792714901499052040) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3375437) (lf 7305793446681575456800) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3211615) (lf 104465954013220) (lf 548875)) (node (lf 1351717) (lf 1035951066443415576) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 9150593976835685220424) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266394310) (lf 792718200033984520) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 9060565003) (lf 1044943977012838448) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 8412724189696705167388) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 137999044263944) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 999907975236206600) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 7114014731) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 100062672142390) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101239497) (lf 1130511268944838682) (lf 15101239497) (lf 15101239497)) (node (lf 17249009888) (lf 1044917586854330388) (lf 17249009888) (lf 17249009888))) (node (node (lf 88521223348365) (lf 136347495776263) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021381) (lf 119853881704506) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321425) (lf 16845881528) (lf 15101321425) (lf 15101321425)) (node (lf 3522857) (lf 1044943975268007958) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335443) (lf 3539301) (lf 1044931881713664038) (lf 1335443)) (node (lf 127005875298467) (lf 7822239228152575868956) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162629) (lf 8412724216084984234060) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076604459) (lf 101166075904008) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 7113736203) (lf 999907981276201030) (lf 647179)) (node (lf 16040583343) (lf 918828887084318764) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 16846225416) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1126035161941164210) (lf 6493920523659648335884) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 30238650343447) (lf 7114063883) (lf 30238650343447) (lf 30238650343447)) (node (lf 33539064422427) (lf 900819988146356278) (lf 33539064422427) (lf 33539064422427)) (node (lf 120410684874907) (lf 1130514567882424352) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 7674593213570546450452) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 900814488306286616) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 109958276907072) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806339) (lf 1130514570432561222) (lf 6778806339) (lf 6778806339)) (node (lf 3473723) (lf 7305703371390492999706) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3539313) (lf 1044943976341749798) (lf 11074117765)) (node (lf 58827831894059) (lf 981870486714056732) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 1008922871877861460) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 999892582073188360) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433759) (lf 918828891043889196) (lf 7674737355146901635140) (lf 1433759)) (node (lf 97318457409680) (lf 8265042159511796252716) (lf 97318457409680) (lf 97318457409680)) (node (lf 46734814781461) (lf 1130534357749841932) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023607) (lf 7305604284502109274124) (lf 2023607) (lf 2023607))) (node (node (lf 32437539397651) (lf 954875280517398604) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819218590) (lf 9150611981338590085174) (lf 12819218590) (lf 12819218590)) (node (lf 6241755165) (lf 138001058676774) (lf 6241755165) (lf 6241755165)) (node (lf 3326223) (lf 1044949472692011028) (lf 3326223) (lf 3326223))) (node (node (lf 35736342700049) (lf 123151745237016) (lf 35736342700049) (lf 35736342700049)) (node (lf 15503777987) (lf 1035947767908483136) (lf 15503777987) (lf 15503777987)) (node (lf 128108474425541) (lf 720652908340805640) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162439) (lf 7305703374689027883040) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899086345) (lf 3441021) (lf 1071984266072408106) (lf 4899086345)) (node (lf 90673421238059478307651596) (lf 8265060165114212745244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214727) (lf 1117012562409242714) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 15570763784) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 100064886784054) (lf 11879456909) (lf 11879456909)) (node (lf 12349489316) (lf 8486484153190006341676) (lf 12349489316) (lf 12349489316)) (node (lf 1728663) (lf 1130500273559961622) (lf 1728663) (lf 1728663)) (node (lf 892989) (lf 855780695619272716) (lf 892989) (lf 892989))) (node (node (lf 18143888236565) (lf 119856096428122) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1035937872303685690) (lf 13356277955) (lf 13356277955)) (node (lf 6376087631) (lf 138004279935018) (lf 6376087631) (lf 6376087631)) (node (lf 3326235) (lf 7305703369191469744150) (lf 3326235) (lf 3326235))) (node (node (lf 2617548835) (lf 1026930672914726936) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 8486421118188385828936) (lf 15638012103) (lf 15638012103)) (node (lf 13208400242012121219110) (lf 936830091722391560) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 7674737335355692335136) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 127556100849700) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 125351439925272) (lf 15369281699) (lf 15369281699)) (node (lf 927853687049044106) (lf 1117002666804592712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266164902) (lf 738678302235164680) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 100064618266648) (lf 108864403341382) (lf 95118293049477)) (node (lf 3154468903) (lf 1026906484061798428) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 138000118136840) (lf 5436448841) (lf 5436448841)) (node (lf 679987) (lf 127556905418760) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 136348770959418) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 954863182198341686) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1130525562596212762) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 855771900062990356) (lf 3219847) (lf 3219847))) (node (node (lf 720662262378037388) (lf 774704900767711256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342723) (lf 123152416636986) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025113761) (lf 138003608961118) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375405) (lf 855771900465643546) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3359083) (lf 909828290939273254) (lf 1089541)) (node (lf 1035927981061849222) (lf 85766202408988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 8486529206778466173004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355929156955920744490) (lf 999889283538255880) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81605370723245044590002182) (lf 774704900767711243) (lf 127557308973136) (lf 81605370723245044590002182)) (node (lf 401455) (lf 1035922479140782124) (lf 401455) (lf 401455)) (node (lf 6107603027) (lf 1130491476795719692) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 136348770959424) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414163272302936090) (lf 8043735279319965663286) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9224362949183415074970) (lf 1130494776941264932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 1044931880505704468) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 94565113888792) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 1008918473160097856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 1130534361642156102) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 6125057710773940551712) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 828759099868315690) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 85769021030428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 1035944469642133588) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 104465416192008) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1008900883591462956) (lf 1044949475913236548) (lf 1187857)) (node (lf 3959873587) (lf 9150485875051465343020) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 1130494775867523092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 855771899526119436) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738707987) (lf 1026932874287022156) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223011872) (lf 116553870213178) (lf 175926223011872) (lf 175926223011872)) (node (lf 14832853149) (lf 1130514568285077542) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 7305631311597431685142) (lf 3162391) (lf 3162391))) (node (node (lf 87045020344130017658339344) (lf 136347495383064) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120453701) (lf 1035951066443415616) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132933) (lf 891789696731021320) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293511) (lf 891813892027105312) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106507) (lf 3359103) (lf 936849889374634032) (lf 106507)) (node (lf 95119232770189) (lf 9150503880653881835548) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1117015860944126048) (lf 7449731143) (lf 7449731143)) (node (lf 7449976881) (lf 114361960628232) (lf 7449976881) (lf 7449976881))) (node (node (lf 14027202705) (lf 1008906381149601846) (lf 14027202705) (lf 14027202705)) (node (lf 12349374612) (lf 1008900881645305900) (lf 12349374612) (lf 12349374612)) (node (lf 2023623) (lf 1130512368188047382) (lf 2023623) (lf 2023623)) (node (lf 2056429) (lf 882806691430170636) (lf 2056429) (lf 2056429))) (node (node (lf 18143888187405) (lf 123154362876000) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 1008918473160097850) (lf 13624729795) (lf 13624729795)) (node (lf 14967070879) (lf 104465416757296) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 882806692101259286) (lf 3490077) (lf 3490077))) (node (node (lf 6644097059) (lf 1008918473160097816) (lf 6644097059) (lf 6644097059)) (node (lf 15638077641) (lf 8265096218100487585864) (lf 15638077641) (lf 15638077641)) (node (lf 135805726957799) (lf 720658405899026440) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391829) (lf 1044949473497317408) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8191246171619522560036) (lf 1335429)) (node (lf 15369281669) (lf 774704902110019612) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 8486457149184428113996) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 104464342319112) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7526974222789667537028) (lf 109960223064088) (lf 130854635896942) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1116978477548781596) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 138001863180296) (lf 5436416017) (lf 5436416017)) (node (lf 2023635) (lf 127558247759880) (lf 2023635) (lf 2023635))) (node (node (lf 10182981044251920580612) (lf 112155286831115) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 100062672191542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1130496975696117792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 6125057704176870785044) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489035404) (lf 954848888546885656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311491) (lf 126450951569466) (lf 125907840311491) (lf 125907840311491)) (node (lf 17248821457) (lf 138002266832970) (lf 17248821457) (lf 17248821457)) (node (lf 3522861) (lf 6494019610548032061466) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3506539) (lf 1071957877524906022) (lf 4630585349)) (node (lf 2617548809) (lf 981870486714007580) (lf 2617548809) (lf 2617548809)) (node (lf 130306155323595) (lf 1117004865827848268) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742797) (lf 891803990382395400) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433745) (lf 1008892087498440732) (lf 936856487383924804) (lf 1433745)) (node (lf 401453) (lf 918828887084367916) (lf 401453) (lf 401453)) (node (lf 14295916739) (lf 792710508083281932) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 1044916486805815308) (lf 974951) (lf 974951))) (node (node (lf 13745439023113) (lf 1008916276754251848) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124077) (lf 8265123229802647207990) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 138001461313572) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 127556100718612) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 900819985864507416) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 981901273039798336) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1130525566220091472) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 828753601639006240) (lf 3506497) (lf 3506497)))) (node (node (node (lf 319495) (lf 3473785) (lf 127555698245674) (lf 319495)) (node (lf 95668988559498) (lf 8043681221830785957916) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854109071898132620) (lf 8486511200076538052698) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909391) (lf 999895880608120840) (lf 909391) (lf 909391))) (node (node (lf 5435957261) (lf 94565113888779) (lf 1044949476047454278) (lf 5435957261)) (node (lf 1466531) (lf 918828889097732140) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 1130514567077117972) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 828753600296828940) (lf 16712130745) (lf 16712130745))) (node (node (lf 120407194837147) (lf 981901276328181844) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 126450682822714) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 1130500274902138922) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 1044925283570057238) (lf 3326231) (lf 3326231))) (node (node (lf 123705863938193) (lf 125351036977176) (lf 123705863938193) (lf 123705863938193)) (node (lf 1477224663142154308) (lf 1117018059967332416) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1062977070778040516) (lf 675621309442588680) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162443) (lf 127555698163744) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155211) (lf 3473791) (lf 909831590145245232) (lf 1155211)) (node (lf 130304007577765) (lf 8486457122796149047324) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 137998776573974) (lf 14966989007) (lf 14966989007)) (node (lf 202317522370608) (lf 891820483057057800) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1812127763) (lf 4295442443) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759362289702) (lf 1035922479409578028) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14966907031) (lf 1130534358420930582) (lf 14966907031) (lf 14966907031)) (node (lf 1941725) (lf 127556100653068) (lf 1941725) (lf 1941725))) (node (node (lf 51129237020685) (lf 1117015860944044043) (lf 51129237020685) (lf 51129237020685)) (node (lf 8338874188302428700867) (lf 981901273039798330) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051105) (lf 1130514568956166192) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244321) (lf 127555698081814) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 1026937269984591896) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 9150539933640156676168) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805324288167) (lf 101165136265224) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539285) (lf 7674593222366639472676) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548871) (lf 3490139) (lf 7305703376888051138596) (lf 548871)) (node (lf 12013887651) (lf 1035947767908483096) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 8412724213885960978504) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941383) (lf 999881586956746760) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 112159246352395) (lf 8191237171017337569328) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 8486484144393913319452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 137998641561608) (lf 14966972615) (lf 14966972615)) (node (lf 958563) (lf 1071964470836232200) (lf 958563) (lf 958563))) (node (node (lf 14161191059) (lf 123154631229498) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 954863182198292534) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843401) (lf 1130500273828397082) (lf 1843401) (lf 1843401)) (node (lf 25636552798) (lf 828744804740546580) (lf 25636552798) (lf 25636552798))) (node (node (lf 88521223397517) (lf 126450951569419) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 1008926169741606970) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401323032608) (lf 138004279984176) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309863) (lf 1044942875756363798) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3424613) (lf 828759099599880230) (lf 1204363)) (node (lf 6912663591) (lf 774704904928591900) (lf 6912663591) (lf 6912663591)) (node (lf 51132458688581) (lf 8486484170782192386124) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117020816129425608) (lf 999887084514967560) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 385041) (lf 125353386082328) (lf 1071964475802632260) (lf 385041)) (node (lf 16040452267) (lf 8264961094718503436332) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 138002668584968) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 126452897726528) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 8265042165009354391606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 138001461280800) (lf 122610379350171) (lf 122610379350171)) (node (lf 3482023) (lf 6494001592850987663380) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 1116978477548142616) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 1008916274136809536) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 1130512371275055172) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 1044928582373425178) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 1044942876830105638) (lf 4630683653)) (node (lf 162730942431240) (lf 900805692213428252) (lf 162730942431240) (lf 162730942431240)) (node (lf 130305886871693) (lf 9150566961834990714964) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693645) (lf 792726996127137800) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302663) (lf 94562295316491) (lf 127557309022288) (lf 1302663)) (node (lf 97318457409680) (lf 94565114052652) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569923) (lf 1130512367516958732) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1117002667811340360) (lf 1269787) (lf 1269787)) (node (lf 105015575691422) (lf 8412724203990356328502) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321693) (lf 1130534359360454692) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 8191246162823429537812) (lf 3211535) (lf 3211535))) (node (node (lf 35736342732825) (lf 109955995090968) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106405347334) (lf 1117009263874179136) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076771388835266596) (lf 666609712007053320) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 1044926383752790048) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899020805) (lf 3375485) (lf 1044942877098541098) (lf 4899020805)) (node (lf 24741897609229) (lf 9150485866255372320796) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 9150612001129799385178) (lf 5436465223) (lf 5436465223)) (node (lf 7449960527) (lf 111063023042568) (lf 7449960527) (lf 7449960527))) (node (node (lf 5436088337) (lf 100059450884107) (lf 1071984268622544976) (lf 5436088337)) (node (lf 12416606357) (lf 9150539918246993887276) (lf 12416606357) (lf 12416606357)) (node (lf 990909030104334484) (lf 1130493676490096662) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315186360) (lf 7453250294686092181516) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 981870491076804746) (lf 1117009263874179083) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6644359235) (lf 981894675969933370) (lf 6644359235) (lf 6644359235)) (node (lf 6510338139) (lf 1130514568553513002) (lf 6510338139) (lf 6510338139)) (node (lf 3195163) (lf 1044926383081701398) (lf 3195163) (lf 3195163))) (node (node (lf 123156108132496) (lf 954873077803057176) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595147973) (lf 8043699260418551283784) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 101165002031112) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 7674728328156437577760) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 891813892295540772) (lf 286739)) (node (lf 6778363941) (lf 123152416636952) (lf 6778363941) (lf 6778363941)) (node (lf 120410282221763) (lf 1026930673317609544) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266394278) (lf 101165404733448) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017453136196747268) (lf 136348502523915) (lf 1044949474571059248) (lf 81000834017453136196747268)) (node (lf 3288719403) (lf 8486511165991677591580) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 137999446966280) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 127556636950536) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 9329000506) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 1116992771199549494) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950549) (lf 1130512368456482842) (lf 16711950549) (lf 16711950549)) (node (lf 3162371) (lf 828747003763834900) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 136348502524010) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926090784102505085681668) (lf 1117012562409111610) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821471) (lf 138001998348358) (lf 17248821471) (lf 17248821471)) (node (lf 3195179) (lf 1044949472826228758) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3359079) (lf 104465954029606) (lf 1597587)) (node (lf 127005875364007) (lf 8043600157037493141532) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 8486511192379956658252) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475786) (lf 882795691481792520) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 385055) (lf 9329000472) (lf 127556637884486) (lf 385055)) (node (lf 1450033) (lf 954857684640153644) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 138004682096648) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991349) (lf 828743704692031500) (lf 991349) (lf 991349))) (node (node (lf 84022336846697872777953286) (lf 9329000512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 9150485880549023481910) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 1130517866417356832) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 8191102047635353419796) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 981879282806915096) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 1117002666804314176) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 1130517868967493702) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 909828290133966874) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 8191291208715307974694) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1008892084880932892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 9150593983432754987092) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676909) (lf 127554757672968) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 981879282806915079) (lf 1044943978355015748) (lf 1695903)) (node (lf 11879694480) (lf 8412616112101741101100) (lf 11879694480) (lf 11879694480)) (node (lf 12544308438262509879364) (lf 1130485979774369812) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 7453178237092054122508) (lf 2039929) (lf 2039929))) (node (node (lf 50029725442067) (lf 981896878281670732) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015575691422) (lf 1116992771199942710) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305051) (lf 138001461329958) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 1044957169273520148) (lf 3195157) (lf 3195157))) (node (node (lf 53328528744465) (lf 125351036928024) (lf 53328528744465) (lf 53328528744465)) (node (lf 15503843527) (lf 119853881704512) (lf 15503843527) (lf 15503843527)) (node (lf 128108474425509) (lf 792710503452475400) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211591) (lf 7674638256163890004000) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899151881) (lf 3473789) (lf 104465954111536) (lf 4899151881)) (node (lf 90673421238059478307602444) (lf 8412634117704157593628) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989323) (lf 1026943867457142880) (lf 6375989323) (lf 6375989323)) (node (lf 16040706222) (lf 130854232637448) (lf 16040706222) (lf 16040706222))) (node (node (lf 14026940557) (lf 900819985864507399) (lf 14026940557) (lf 14026940557)) (node (lf 12349489300) (lf 981879283881033772) (lf 12349489300) (lf 12349489300)) (node (lf 1827015) (lf 138001058545686) (lf 1827015) (lf 1827015)) (node (lf 761917) (lf 7231916387398939181068) (lf 761917) (lf 761917))) (node (node (lf 18143888236557) (lf 1117012563415990362) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 109958276907066) (lf 13624713411) (lf 13624713411)) (node (lf 6376087583) (lf 1130534359763107882) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 7674638250666331865110) (lf 3375389) (lf 3375389))) (node (node (lf 2885984291) (lf 1035937872303685656) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 918844282260521032) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777123) (lf 999880487445102600) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211601) (lf 8191246169420499304480) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 7305793448880598712356) (lf 1106053)) (node (lf 11611185285) (lf 1117018059967332376) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300426) (lf 8043735291414593568844) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9076870067985174806694) (lf 747685501624123400) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 9060171800) (lf 114361961480272) (lf 112711552835717)) (node (lf 7449468971) (lf 9150611967044938924060) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 138000520839176) (lf 6510223437) (lf 6510223437)) (node (lf 13651122103079349665842) (lf 999913472794427400) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46731190542357) (lf 109960223064128) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 981884780365217846) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 1130534358689366042) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 7231844334202947633172) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084564) (lf 85765799510040) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111478853827) (lf 1117015860944044090) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101305041) (lf 138004682702958) (lf 15101305041) (lf 15101305041)) (node (lf 3391789) (lf 7305631313796454940698) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3391851) (lf 936849888703545382) (lf 872488965)) (node (lf 1035927981531652230) (lf 900805692213379100) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114897932) (lf 1026932872340865100) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 127554354970632) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 85765799510027) (lf 1071971072872398928) (lf 1187979)) (node (lf 4362477615) (lf 94565114003500) (lf 4362477615) (lf 4362477615)) (node (lf 5704933395) (lf 1130493675819008012) (lf 5704933395) (lf 5704933395)) (node (lf 991351) (lf 7453151215494289850380) (lf 991351) (lf 991351))) (node (node (lf 12282159251) (lf 918844284206678088) (lf 12282159251) (lf 12282159251)) (node (lf 11584825526706189451290) (lf 8265096208204882935862) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956382669815962) (lf 1130496975964553252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 104465953882132) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 1116987273641295896) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 1026932871938015296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 1130517869235929162) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 855774099891585056) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3408249) (lf 855780697632538666) (lf 1105927)) (node (lf 783720904639398026) (lf 1116978477548437532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898132676) (lf 9150621005030519259220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960551) (lf 882802288551657480) (lf 7449960551) (lf 7449960551))) (node (node (lf 1140957193) (lf 1008900880973791243) (lf 1044957172494745668) (lf 1140957193)) (node (lf 3959840803) (lf 8043699245025388494892) (lf 3959840803) (lf 3959840803)) (node (lf 12544308438262509764628) (lf 1130496974890811412) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303956300009) (lf 7305631306099873546252) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85231410240267290920763402) (lf 112157300195339) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187618913386528) (lf 119852807749690) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305045) (lf 1130517866820010022) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 1044923084546768918) (lf 3211543) (lf 3211543))) (node (node (lf 87046200935750735069642768) (lf 109955995140120) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 40136939708425) (lf 123152416636992) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132901) (lf 936825693675814920) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 909828290536620064) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 3383707) (lf 999900284157935664) (lf 221195)) (node (lf 130303739125925) (lf 8043735265026314502172) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 7449747505) (lf 122058542137352) (lf 7449747505) (lf 7449747505))) (node (node (lf 1204243) (lf 1035927978913873974) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 1130514567211335702) (lf 1630359) (lf 1630359)) (node (lf 2056413) (lf 891813890684928012) (lf 2056413) (lf 2056413))) (node (node (lf 33537319477269) (lf 123152416636939) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161600707) (lf 1035940071326974010) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708908190) (lf 138001461411888) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 891813891356016662) (lf 3522845) (lf 3522845))) (node (node (lf 3422904355) (lf 1026932871938015256) (lf 3422904355) (lf 3422904355)) (node (lf 1044949476249747652) (lf 8412670170690432434248) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407277777095) (lf 738672804676943880) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424597) (lf 1044957170078826528) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1044943976207532068) (lf 1597573)) (node (lf 1026915284114751620) (lf 7527046286976412385308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 954875278302806092) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 882793492458504200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7527046280383705464964) (lf 112159246352408) (lf 891820490707484740) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 819749694476828716) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 138001997414408) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 130857453862920) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 119855827861568) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1116992771199598646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625001034) (lf 792721503199559712) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 981870486713761816) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1117019159478976570) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101206689) (lf 138002669486160) (lf 15101206689) (lf 15101206689)) (node (lf 3359031) (lf 828755800259641370) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3539307) (lf 127556100866086) (lf 1409392645)) (node (lf 3288653833) (lf 1008892084880883740) (lf 3288653833) (lf 3288653833)) (node (lf 114912724082829) (lf 8265123246295321624660) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742765) (lf 936839987327189000) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695889) (lf 85769020735499) (lf 999906882167226436) (lf 1695889)) (node (lf 4362477613) (lf 954857684640202796) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 1130500272888872972) (lf 14295916691) (lf 14295916691)) (node (lf 974903) (lf 8781316788803793485836) (lf 974903) (lf 974903))) (node (node (lf 18143619768329) (lf 1026930675263766600) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094124061) (lf 8412697182392592056374) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 1130511269615927332) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 7305793440084505690132) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 981884780365135896) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 1008922871206674496) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930162520133) (lf 1130534362313244752) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522881) (lf 855775199403229216) (lf 3522881) (lf 3522881)))) (node (node (node (lf 581639) (lf 3506553) (lf 909831589742592042) (lf 581639)) (node (lf 1417261) (lf 8265042150715703230492) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1008926170412744794) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909359) (lf 127555160375304) (lf 909359) (lf 909359))) (node (node (lf 2214731785) (lf 94567328989228) (lf 1071984267951456326) (lf 2214731785)) (node (lf 1466515) (lf 8043735273822407524396) (lf 1466515) (lf 1466515)) (node (lf 14832804037) (lf 1130517865612050452) (lf 14832804037) (lf 14832804037)) (node (lf 17249018089) (lf 7453232280287582666764) (lf 17249018089) (lf 17249018089))) (node (node (lf 120407060603027) (lf 1026937272333533268) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 7114063930) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 138001058709546) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 828753600967917590) (lf 3424537) (lf 3424537))) (node (node (lf 88521290514576) (lf 126450682822680) (lf 88521290514576) (lf 88521290514576)) (node (lf 1477220814650114056) (lf 126450951569472) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1062977070778040484) (lf 720657306387382280) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195211) (lf 1071957877122252832) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1269899) (lf 3506559) (lf 127556100948016) (lf 1269899)) (node (lf 130304007577741) (lf 954848890023739420) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 137999045009434) (lf 16040730831) (lf 16040730831)) (node (lf 1657385143260282928) (lf 909834881834975240) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5570224147) (lf 109960223064122) (lf 5570224147) (lf 5570224147)) (node (lf 1396180759362289686) (lf 9150620983040286703660) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1108007568218308758) (lf 1130491477735243802) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140754267504860) (lf 7453376395475658784780) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85837127663781805736280076) (lf 125351439925259) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 1008922871206674490) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 936845487368699952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 127556100734998) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 1035944469373550616) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 8412697192288196706376) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608413863) (lf 104463671148552) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 1044926384021225508) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p37530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c8d44ab195621cba8d9ccef1b2a016c23b80b4a2eb0aa40318d3b860e08c2003c6f5055201f46d582851b2e1ba400e802d006245c469d80bb019e067c0df81b1013e026c20d841d02d6001c0dd9174800f00b48b881eb0dea0aa46d5828500f20a5c8e5805b000e473c6838d831afa03f423b851d0c5a101c8d981588ed721043b551cf8482098465191cd852e01e437484710c5a2bbc128878f0e2a1d1c05a80e519fe147469840079a72340468c8d451a8603f407280069a770aa41a883071a7635cc1208c98a3971bd41548dab050a47241a88307062e33ba8e4c02d22e200c437480cf037e06ec20d8ced19ce338c67b8cfb04c218b428e8aeea2eb45d467551c5860e0bb28d2c0bb069934fe69f8c9107ae35028bacd1d1aba34146b58d6701ca0a4c03b80fd000f11dc28e80069b57080412e4d97849a1f846cb404983de01e4226843f1b5636ec0248361002932be2f383c88fc30c1c1a4424d849a351c6ad823d195d0d2e17b8348849b1f84126827b1b120d2c03182a903f245d41185197830e46ba3f0c7e1018247223f0cccd049a470c8db8d3301b20a7c03a91c51ade1f848e480c7037e06ec0db8dc319fa345c0b79197027e32ba8cbc0fd00b646348cb91a5016a0a546ad823105ee04bc3aa87570e221c543bc876703ae159c0ac51c9849a46d48e147e1849a470c14f834d199a09348e191b71a6600b48b88d1702de47146b786f5051207e46ad829500ba00c406c919700ea1ba406781bf0376106c6e18cfd1b76463407e851d0fc1471e4328766a38b333412691c3236e34cc06c9197053e01d412f86e904e209746a3802d006201048b88d1702de022439c87110eca0d3406781bf0376106c6e18cfd1b7603f428e8158a3871bd4143828b01020a948df51c1851646fe0fd825ca37b218c3e651bb88ce017c0d491b9816a1d2438c87d107851f860ac80b50ece1c764328746800f05643b3876b0e2a1c743a387e1016a001c20151b7836246d614f834c849b09346cb51b38ed621043f051b18ef2075a8d2c0fd00b646928d7c6e9235b01fc0b25191a32205bc03e8ccca35706c41a651a981fa469e05a91a58e9245ce38c8759026145c60db917899c3040409c48d38eb621043c2424d91a609348cd8d6f0dee0d3405d80c1036e06c41638d8904c2098c6a38ccd05d601340cb809a91a70d241839170919f075408c877b0e9f21943a7424d849a45cc1a6424da34e1ba446988cf19c2466c6b786a30d3202ec0df81bb036e06c46e18cfd1a2e03f412691a4a33702048cd512f887e105a3c3c083225d1c7e38f8786a34f1ba43518699037e06ec0db8dc31a2e14748d2cdbb2347451c27f51a190f2467e4358836a33b0c2409c51938dd2464a8cdc2a504b133866708d17034e33f46cb919986120d22670d1971a66067c05580a50dd201fc0b28169030a05ac0c380f7021233846668cfd007e022439e87190ea2046409e8caea32f067c37481a10346345c67e919580fe464e08481689563218c3a2424d9a2e34cc8c8918d00ee1bdc374851d15de2ac41268a2302b206640cb87670ed6012c04f87150e3a10743a387e1080602d41b080e71b5611346df519182d605b40b78ce1199a463e025809aa31b1ba4239846f231736d48a38dbaa313031c0648350a30f02ec05e8350a30b018c154918383f208c28c0c063055207e4119517f90fa212633e87278e4e21228bec6b70e0a43dc368517b891a115a8bcc6e922ef01fc0b450f98d6e43e28bac3071b2d45ce1549171853e36241a5cd5b047e32ba1a4c34b019a0d223d2c0cf06991cae39587a4a2df080c10286ac8e5313443fd86d50e52217a8b6c7b506a91cb642a872d10ea45ae35b8706a2ab45543d3472590b21c943dc8352a2d30b6c17747bd903a1ca43de8354a2cf07f401951658e5a1ed28b1c7b522c31cb443a915ca2bf07ec026821ea2bb1afc383515b86aa0bfc3da879f90ee1e7a8acc7f510d620628abc5530dfd1fde42d87f68ec31ca43b0515590ee21528a9c02d005e16ea8a8c2a304ad453e2ae864d0752115a8a6c7030cf6206e43a8877108512c642c885b1035129e25380bf0961452e35f82fca293006c01783b28b470dd42d15147810612041ba841aa28b1c2c3155143817602fc2bb514180ca1b241e8513f8fa644f6420875aa2770194240913987a217ee2f885fb0d5944de06280cb006544d635885c922671bc4413885b10d907f60fe81ff0d5944c60418ca9225f120c20d512d8dca144a895c48b01a544a62ac845ca237145488c911a9017218c4055127820204a20f4c55908c1078e0f480bb03c5449632886fea2471654890c47d095d447e07882cea23b0a8433845a38106120420945938b46166c37f458b8b26162c37f511b99461474654511781060dbc88b51198366165423e8576a22f10e423c8412a22b1bc41a9886910d61eda889c21d042a00ca888c5610dfd1ffe29f83ff0c7a147c37887ff221f21dc433510d854e0962885c63d07fe18ca884c6af0da61714883c857104b21ac41251058de21e64425886ea2071944880c5590dfd43fe355812305dd43f629d8520a1f71abc35b86170caa43e6369870521ef215487ac87710e943ce35786bb0da943c625e84bf006543be32282bf0d0543b616a90eb86760cc2368c6af0da143a624a84991865) (ReplayFast.packedGroup 6 0x9746b0523f867648bc8b2c35322ca1e9a91ecd9d08e2369291dc07f04b6096401680cd22f148e60d691969a6f06d469b523180fe1ba4918523580fe1ba401b80391986336c918c1030316059a917c2d50665472e07591caa45b0ab48eac47f0cdd46ce682862d1a2102ae15791b3000e02ac8ea51b3815646cc8eacd4d047e32628d9c2ad23660d4418b866b0c124754908c6a30d3213fa8eac48b0cdd46ce15680ab0d321a8c06781bb037e19cc90891ee99ab11fc069471180b635ac8d981ab026902ae15780ab2452475466a8711060e324c12082eb1a691c4605582af24520ab43888350a44311cc237922099ab0ab490291ab0d321a8c66a8063060e0d4411b81bf2423182427f4cd58dee065c6748d1b1a06335409d816d132948160dd91dd86120d428eac2af2452467615681b7069946661208d34a31f0ab43375131820645c238ec0bb0182463a160c06103764672055c0ab055a0b04388c0cf0cdd0b0605582ad069902ae05480ab033e0a4402e919b0dd20b045778ab7047e48dc0a9856f192a32b464681f122f20944016801b005e03dc0818791043e44c464388530bb2328c38b8c9d06c2011c00a42c18152067c6cb919b0e221c5438e911b00fe0b04068834ca237484467181a119c91c760548711033e34dc91881a1245d1c560cf8d1d0342068c6828d3719d51c460548d97233646648d580c301a248d4160c62d047e067c3748c8b1946069c20d8c8d005e45e2054c2af01510aee12880b50e3a1e3a054cd97245208fc054847108ea48aa054cd97245202a411f80e500ba0a4c00382bb192a01e405a87470e2a1e3c1608293057a07c403c86e90d421a64128862d194648ac8a385e90c2e4812160c1f100f20a4c12f91c304a218b4651912f23b90aee04082a504b2470c13a9236815b1ba46b391471ac902a69148d97245e466414986e9036246ac05e80c301a20a941a481df05ee05ac05482bb238602648cb8417015a1c4407091d5192a323488d862d05822f3a388d1d7247102b68eb8d1119ee328c07e80e123bd02a637480a9015a11ac238847708ea48ac91687110e72486c6db91191b71486e3748417242e107438cc03701150aee1a482f723560a9406880c300ba0a4c37482bb07f2106c90d802f22e2475c05a87490e321e0c11f8c95245647460f885e904510aee15d823f1945335e429878285770d2417b91ab054a06c48cc805d052601ec66b919723a218b415d9239847e322c646921381fa477a15dc6e901c24754646911b05762bba8e8cceb2366484c8e84cd780f601741499239016a1d1c3a487150e321e3c3ac923b19d646cc8e8818519ad48ee03d829303e218b411f825104c6320a66bcceb19ae325409e812ea473038406d8c82a46f08ec11f8c90a46b08fc64a52338efa1cce4298732a46308fc646522f847e323a916c05d05261d1405a847108ea08fc915c6e91946451c64f5229a332001c8f4922b1b2e1ba46749229034606ac68d8d59223219dc6ab51e980e601dc03c8d031a9206dc8f4522b81c2324a914c00719d248646cb922305260d24913c2f723bd489602d8130a4471ba42388475244335548a38d52a3bf016c8ef521981ee03f490c521f90ee1e9a90ec0f30b3e079a90dc0e101b647548978c82a43345c468152178dd2020c8a38417198e10fc6d7521581ca038464751d180f647448ef5213a336038464a52118346069c67f520f9aaa17a46d6473b90ca1cea906c6e91a0634442f491471a1d443e34b86f1221e213a905c70710eb1bc48878874a41343d4411511ba236323a903c04d0135481632c8afca40706840b780b5011648063a288630e7147fe32c8b9ca25f11e489751fd88e211d46d647238fae02d4391874ca3f71c648fcc749016947de42987d0a3eb017402f8d52a3e717a48f6512f80fa1ba489751f1831a077a8f7c6a50d320c8c1a451ed86c60f228f5c5e9078947a68bc82a523cb00b412e51cfa32e34828e6c6e908e211d48e4cd7d228e35ea8c9c62d06c614742044d3780fe464a660d1471b61001e00391c32336365c69b8cc11abd46ce07b80fd22e23412660cd97000e34dc1548079239233041a4834d05ee0c5c0cf81bf036e46ca660d1c91b2e001c69b91c3055206c41a882f7062e33046778063239a069c07e805b01b6098c14b8079239e4794069846323bd479607986771b25473e04188df0c5a36428e6c6a51a1246bc0c282eea393365c0038d371ae534ee041847901a534de8e1919b0552018c37b86e9060e46ac1a882310182033c0cf81bf036e00c40f581f90332106c69d8d371a42341c65f8d391aba360c6be816f0a3a099c5114d3780b634dc8e491cd04c2098c65b51c980b6473c6a14d378dee06643748cbb1a6e341468e8d671ad609a40b7851d144534ee0dd80c12336472467540078552018c00381f91a760aa46cb91e1033e06fc0dd81b703620d2417b91e4a3c7478c05a51e790a61d628f2c07d1b5635cc8eb91b399de326402d829301c2349468491b3027e03f48f1c74b227a04ba8f0c2a90699477e05a87490e321d6409a51dd8cee329a68ad1db1a2a06ac67151db834e06a467d51d98c5a33da8ebc07700f234128eac0e901c2329a8e9cd07034e33b28e8cd05034e33aa8e5c07d031a463a8e2c8630ea9001e00382a900c61a948e28230a353)) (q (ReplayFast.packedGroup 6 0x30402c86e902ca059c016802f01ee106c097875b10821d2c3e980b5052e08cc6ce8da50bce18248f68d9a9b8b035c6e24165835a059493d81b702ca4a2c0cf805924fa02d2945c28f1aed05960db819f019e033402c81651b8a49f405a82970cde369293eccaf24ee067c02c927d0e9137160a382d7035a033c06680df01c634bc65a912f1b8a34b20b2c16b035a4a2c12f8164a517035c6579277033e0164044873d24fb214c3ac8132a46306e40db8da09b87033c066846d08e236c46e18dc18c1219ca657ccaf03720bdc3318d59248e35ac0a382d7019e033406380c10dd208c46e080312502106c6e1862d1b7132be33181b7195e353a6adc66f1ab548863749220995f033c0668caf231b11dc337918c995f491c93b81b7195e1f343e887d310c6214c42087390e921d6c6b09231052e36949408da29b8b18b493e4caf9b8a4a2a11cc0cf019a031c06086e91b3a451c20d8d9b00620d746578238a5170bdc0db80cf019a031c06086e9046200c49214dc5a48e0bdc0a382d7019a031c02c8dc50c5a08dc6b685e70bfe47b46b25183819a031c8c14dc585ee03340638059046e179c8f68db31b6a17fc6e24db38c124a046d9528987ae0f12943c5e704654a0606780cd0bf219ca331d277035a49e4331927b81be48546904663a4f249ec0a382d7035a06e40cf80cf019a016411f823d1a4234e4331884125014a1623b918ca50734b48a38d2aa5031d6c0cf8059027e04ca93fc0bb059d49f63378d32a4f7051c16b81ad037206dc0cf80cf019a030402c86e91a4e368411f823d044a089c06f8d771a7a43e46b080790cde369423b862d016a36743a491470836214c6cd835d0fa20f2293cc0bb019a0b3a93bcd37036e33c293ac25f058d49ce374846f08e633dc8a38cf4a46306dc0d68d27027e067c02c923119b603e40985231836e06b469380df037236840cf80cf0182016437492310206330c0b3807502d602d4237846908e6486c6ce4663852a07c403c874b0f0a02d411485e70cc619cc8c68dc2a4e3479c3b44d399a7235748dfc081237d43e60fd90f8a4df034425747c790a61f1a936c3f307651f5e3d987d6a4d70a3492dc0ed059d494e03e827304b14946150866ea403480405a52498e8e02d2923c08124c148fe933835aa2eb03b416350f9810209c412d4dab83f245d2676c05901ae02240388cd98e661cf24e0c0fd025d1e9e03189c08f2706dc8da478b836e0c9a16bc7a70f261e2c16b8d3700fe1a9434c86f5035a465c924832724c20a1c078926899a71abc91f416580fe1bdc374829d058e02ec076816522f2040c0ce478b99a61e4c69b807f0f4e1ba4352878b05ae070c0d68165030a0bbc1948a1917c62c0442c87b910b61e2466c485986820ae41ad478b8d5e334c3c98d3700fe1e9c37482d7038606b40b28185247e217442c884b10b61e2c3dc8dab19b2274c4f0833d06a933663528699057a090c1108327236e336409e8cec9b572adc5638d1986760d52684c33b06a5334e106879300fe1ba435282d7035a05940c282f298ff0a6c12e48ad90f21ea643587a88dab016406f81a303aa04bc16cd1e70ef90b5e3c98d370f4e1a9434c82d706420c8c0db91e085af1e4c3d382f718fe274c45689e106761b541a982af047e0ca450c86af21f248fc32a8857245221ac92587a906660cd416b82d924a11b564e987b70f721efc435885b0f821ea442c888106661a24347870724a61b5450c4c7f9a6e01fc37486a50d321bd463f8cd3028204fc66792471a1233b2669cd3700fe1ba435286990dea3484672813d19a644c4684d23102060c9c0b4829d017636ac1638cd185d60a2263fc24118fe339468c813d05d6334a63fc141027e333c1758ce68f271e4c64648138fe61ecc3a1479398fe33443d38d0b1a120c1c681823d24b51d063c988130e8149a614e82cea4cb3404903c0ed04f60b1a67fc07d01da09ec9034c7f9a1232349328d0118fe1e9c1948cff13a6278450c833b1a160c1c681823f06a648fc933d24d0f7133fe08a86f7027a05046718cff035e0c34681823f1a0e03c40ef819b04f60b42932c1150d4a498e10682f2a4c30804151825ca4bf0a7411846d38da61bc442b886b10d14976425878a956302d45588070a4b70bac68052578542475292ac66f19f91ca635784b50a7a1ca24e0c29d23051e9e4e087a705d60d2492b47a78f4e0d249258cdb24aa274a91fc6b70da51e9e3d3923f0692363492582eb19b649544f05259a452352a91fc7a70d4a48fc17952578d4a0bcc34c86a32496342c69e812b020645e406380cd0372326c11e8da31a9e13fc2ff8236a47f0d2449789e1247e342a400c86b100149161f584aaa47f1ba4081913102ce492c0c28d27027e326a4e0c6a5248a36323d5c2c306a51e9e19d89c105aa0ccc3d887c111020d246c6832b22ba494c19d82d506661eac42d87a30f4e21dc3da8d8d249648fc8a58355047604ec69e82eb19b5494e3748a090ace142450749c186923634685807f24961ba44e0832b24a636840dc81690206336c92ac13d1935494e3748b430ace14245a4525180b60d4c1aa82b90566068c128812f23ce1e42927d22f22db1e9c43b916ca49b216c42c524b9a1634dc6785249a36e470a923cce32262333a3fac86b0fe9491617791311a11490e20d8d9ca483) (q (ReplayFast.packedGroup 6 0xec0f7801504a20d7431692429a8b019c06780cd0cde001c9238d2902ca019c92391d7033e01646858da50cba02d412087491a7a3514429918319e21d6417b91ef827e27028f5d1fd1b6a11b46dd51e9a3d236828c6c745016937168978d9c9a8b34f46c6830d230534a69458d6080cf033c066866f00cd341e6c385f71af53406374846f08e636740b3d1471b35019e0b381bb00ce33966d282991a9d019e0b381bb1b4a059c0dd91ef00ce3682660ccc11b7105c60fd823d1a89019e0b381bb02e2019c6a780cd047e338e11e8d3880cf05c40b28067198b340c11f8d0682e311dc6718165033e033c06080590dd205c416b8d03198a475c68291b3016a18b48a3841b0e924834687835d06de214c68687d1251133160b290f9047a34020b8c167035e06ec693847719c6067c02c8077016a019c3a288630e72059c0dd8077019a03046b0825924a6097c6e28cc280cf11dc671819f00b201dc05a874910a61f443a388650fbe1e3c3b3874510c61ce40b381af0376033c06086e902e2451c20b841b083a0d74672836f091a44bc6948cc500ce331c0b7921a998b01dc6a88cb9007a05bc045406780ee01642f483c500ce0f5c9018cc49a53016468d8d2b1a5234d62f4928899cb030406786e902ce06ec0d78477033e016403b80b50e8e21943b3878f0fbe05c420d835d228e1d2442987d119ca346c6978d2b07b247aa672c167035e030437480cf037611dc0cf805900ee02d43a388650ece1e3c3ef8171082e10748a3874510c61fb46cf8d9b0afe0f6424f417180ee11dc0cf86e91a4e353c8c68c811b3a14743168b8d04a2101c204832d065e1c040b84ce382ce06bc0dd8c7d81be349a0b3c167019a03046748c7d19d609740fd823d19cd31f60b380cf019a49540b38ce9052a47bc67d92731a6a0594671807718fa067c06680590dd2486467b851d0c5a2e34380832d065e33c48d58ce501be02d43a388650ece1e3c3ef8251080e10240b8c64b00220da41b5910f02e2056290ccd3502ca338c03b819f019e030402c86e9228e105c20d8cf5083a00bc00f835d06de17a4679803d07ae0f143e687cf0fa2218c43288530f861c4c3a4838f002a02d426580fb01be035c6678ce51966063409451ef82ce06fc8f4c1bd19e134d606680c103d607c412e8cea8c131ba423884752505059e3048167047e34d26adc62d1ac1059e06681670c1246ac05d80cd047e0b3c6904d3f836606fc6934d35817603341678d7690a3049427346d590d6214434b466384be093a304c1671a3603348d58d4e82cf18241a58d3502ce182433181bf1ab2488490c91e902ca340c09f80df033e033c066805913821b543ad816f108232e43a59253016a352414b8d5a9a6b1824331812b019e03346a591ef0cde48a2331c34b0cc518260b386091a9d32be06780cd0cdd1d5607e8077195e055a304c165027e037c0cf80591a1603f43aa816b1a7e07520b3c16705ee0d243048d350eab1c643aa80370076330c69e8cff234708fc6bb475582ca342c07e813f01be067c02c80710e5e218c3aa8130a31b033406081eb03e2490238cc1c3025605940e083d3231a367c38c8d9907ae45ca8c6c3d922e713bc6cd471982ca342c07e8077027e037c0cf80cf01760164098875510c61ce43bc917303ae15e4254841d089a1c646615173817603040b6816f19b6330c025844d013934d60b282f70692342c07e813f01be067c02c816b1a6a075c69fd1730ef934d637b81c302ca066417b83491a1603f409581c1027e067c06780bb00b215e4098875510c61cbc69a83d309de366c1eb83d91b32367c22684a89a6b1bdc0e1816503320bdc1a4812b0382158c09f80df00b201c401d823f1a7e35da657d1730ed118260b382f70692353a0b3c13f01be05940cf80bb019a016430486631a0601dc4e087550eb6218c42087390e96059c05a918d1a6a00ec1208d4b058e49ac12f8caf197146360b28d0300ee037c05d80cd0566352c67f82c71972097c6e2c037195d059e91081668cc7059405d80cd047e198c1678d068cc7067c11f813f01be016403b89c10eb621043a5878524f208f43314da78bce19ca657c16f0111198e0cf80cf019a34e40f88295016a08a48e685e70ce63622304c1c302ca1bdc0cc8609195e01dc37b81c302ca066402c813f033e32bc4e0823d047e1d64429876901fa05ac33181590a3a34fc6c181bf1aed34fe06692071a8a06fc69e4caf82ca033411f823d1a7d198e09f819f00b2198c420875b0265198e0e1813f01be04ac39a8caf0cc534fe9328d06995f1d2c37b81c302ca066406f819f019e033406080590dd200f46579147082e44bc22280991b4e36a412c84671ac60a5405a4caf807603346a1823f195d198e37b81650332065c066805900e208fc11e86631a8632be9038d7c8cc7033c06680c10dd2451c20b84451a7e481c17591ef1aed182637b81c302ca06640b5813f01be067c06780c100b21ba4681807701fa27043aa875910c6214c397876902b218246aa9147082e44bc2228d531aae35441ec803d00e1182628e81679ab206fc6a74165836e198c6a781b91a6e033c06692472462059c8c6816482cf1ba434c86a300f201ec8d18d6682cb491c0db8d6124ee06b40db8165027e349a0b2c1b7246a37146579277036e067c06780cd018e) (ReplayFast.packedGroup 6 0x1c049218250815b003c0a6816500ce491c8eb819f019e033402c86e9049e06fc0de8049195e02b40aa914707f61d9c4328747247a02d21fdc15901fa33c2056ccaf049e06fc0a680cf0dd202b41fd914724790fee6da8d2b23d611ac0b79216815b05ac0568caf019a033c033814d049e06fc02481bd001e059492391d7033e016437480b50e8a1d1c43188650e5e1f7c6d28d9b228e33c46938d9d0e3204fc920800500e102b665780cd019e019c0a6824f037e01240de9247015a358a127c067248e093c65780cd019e05340248d97052e09563f08d5e849f32bc033814d1a02003c0b2924723ae067c02c80b5049e1f840dd8d9702ca019c92391d7033e016405a874710ca1f7c00786e904aa0fec8a38401002203f49208cf6880334940b28067248e475c0cf8059016a1d24429875924e50fee0a68d8e84ab019c9238d5e849f1d1c43287df0ece475c0cf86e9049e05640088d611b3636948a392411b39093e05d80c10dd205ac6b08da51b36349c8a3816d02de367466d8cc30c5a012c203841d013907063a680b4801f053400781b1036633ca0abccfb0a3a33da007c14d00ce033c06686e9038206fc024800f02aa451c6e0923c82ab06fc0a68d9a809308e414b8d9b1b823692007c049038206f40df814d02ca019c92391d7033e033c06680590dd202d43a388650ece1e3c6cd91471b82093c0aa8157001e03f412a91d919f905560e0874910a61d640df8563033e05548f48d26849f06fc0338239a48e3582024c1c1037a198c65780490c1234ca024c067248e053405680b3029e05440b5823902ca475c0cf80cf017601640b6816f009211ac238921719ee33746648cff0e3a350c12f81ef049e1e44429875924a901260b780b3029e05446869191199a119420083fb04be09ec6df8b7904a6351c024879110a61c5a056c0ad08e235ba331c1c1037e019c9238755250e07040b28067248e475c0cf8059016a1d1c3a4886510a61e3c3ac8d3f029e05440b581bd04720594033924723ae067c0b6816f24aa333c6598cff0cc5358e0b28067248e475c0cf8059016a1d244298759029a03340638d651a3a33ac09f89c105ee08dc2ff8d6c8eab053403380cf019a36cc33941c1829a0594033924723ae067c02c87551a02358c0e08dc31b2e0a5c05a874910a61d648c58cfb246234c28c5c067248e05343aa81651ac607046e18d97052e34048eb819f0dd214748c991471a5a462c67b5193829a0594033924723ae067c6958cf5231704fc8d44dc380ce05940e087e1029a033c0668dc11b1d358e0a681bb19e5340606780cd0dd219bc9428db11b863402686c6e9231533ce3748d9b1b42451c28e8d9c8eab02b428e8d6a829b0594033924723ae067c02c8caf2442053468b8d051a1a0a5c05a414d995e019c92386e9240605343aa8b8d19e606fc6b08da5250218b46ce4cf38dd2480c0a68755171a464c6578165038219646cb4755a40605348c9819f00b247f467981bf1a7e1d546784cf3a406464c9108caf02ca019c92391d7033e01640e08d9719e602d414b8d6301fa33aa679d20319e547f69019193244232bc0a791fd037e358c93b5203a3260ef4935414d829a464c9108caf02ca019c92391d7033e01649419203016a4a2493d5203a3260594033924723ae067c3a388650ece056407e920319e14a0e8c99221195e0594033924723ae067c02c8155250602d46b19289837e4a1e6b082971b49358e033924702ca067c06780c100b21ba40e08d97052e34746758d6b0a3a49546b3875b083621041ae836f0fa60f0c1eb8d62a507067c3a488530eb233cc2b181bf1a7e47a692a91e899e71d2442987592326019c0b2819f00b207043f08d2519e648c609f834b138133ce8c9922100ce033c06680c701821ba467d851d19ee106c918836f19e5464e9108caf02ca019c92391d7033e016409581bb23d235846d28297016a1d1c43287df2502464c6ce528182ca019c92391d72442067c02c8caf1b4a358414b80b5019e033406380c10dd249f620d923106de36620a6c3bd0d321a8c0a6927d035e06cc27f527da3fa06fc8fe81bb24f70ef49085277a3fa06ec03387e12442059492391d7033e016405a874910a61d646929273a4aa33ba8fec16b244232bc11c816500ce491c8eb819f00b235846d28d27052e05b40b780b519b6330c3a38cff0e3a219469e825f0e261e3c8fe526b83664842686d221195e019c0b280cf019a031c06086e92366106c918836f1a194996271851299cf107420b4131827a04c2331cceb1966339c38e81ef0cc5495602c813f0261490e325910ea367019c923816505ae46cc68b52418c5a1022918c74910a61f441ae803100b20f5c94383c4a4530bdc1185221995e11d490dcd971b491d5609f8754a4331f846ca52038fc233ba6a2c7330fe108e603382391aee001c9408d868473033c066866f0471099639183c6847335140b28067248e475c0cf8059000e34a469f8d271a1632046d28d611b4206bc3048cf1016a03f43a3823910ca18b428e87670f1e1f7c0ad8159080e1024197832d0a9a1c04009836b06d20994128460988e21ba43048477240548361ce85e2a40711d40d98cc09a03451c6dc426584ca443a11cc19f1a0202d43a488530fa2489c11c51fd80ce491c6b0816523ae033c06080590dd2)))) (q (q (ReplayFast.packedGroup 6 0x1dc02c86a10d32185c65c8d3f1aaa02b43ad8d611a9246dc14c8d590e2a1c8a056ccc3015a46dc0d08cb49aab1bdc37a8085084a11745bbcb790cc22dda65cc46301a201dc007815302a2355465980ad0eb60d346b040ad80ce122c90d848308c632ec0568cb89aab019c245921b0906118c6b38d55015b0a640564cb3806e0d8c212808b0e7a214c3e88cb29a67018c14e80d299f70ef437486a10d32494430b8db9223234b46998d1b0c5a33ea6dccdb71b7e18b46954db58dd2348488c8d809a3b1ba46da91191a3a1d6c65a4db599961d6c6b44d2b877a1a8434c8d2b1aad36ce2358d351a1936c61ed849e9b4b020c374841b06de009420b86f5053a1c7406980ed03d136561558dc09b270a743374d078cd208fc6834d4387b235062c68db69a7f483c8ff4cb7891634d241bc83710d621e43814cb380b20f641e14c7d98fa13bc6a94c7d89de32ca0a6cc7d00ee016405a874910a61f4400786e906c605346a58cb701a215dc1e183d9198f16346ab4cb7810209740fd9198829b0d8c02c80b50e92214c3e88d3e815b020403b8059016a019c14d90f90eb6096412e825f03d602b42778dad0e8e2194389874510c61ce403b80591a82331c01d814c815b01dc02c80b50e8e2194389874510c61ce465b803b047a355465c8363015932de3a388650e261d14431873900ee01646a18cb706c600dc056c0ad0111356602c91f29a7f17a41e44d35855619ba679c58d1ad1053e0a78cf29a57185c67dc5e917391d6e14d925280cf019c6d0875b19e748646ac475b80ce053e0a783fd801e46d20a7c23f1b050536680808907fa02b60a7801480cf019c007875b19f602b406f80d701c605341548d6d000d02b605680670eb633ec90d829701064a140d4807700b21ba405a87450e92218c42987390fda1f4469a80071aee33cc69f8d9f1a560532673c26319cd34d6033928500ee06a4056875b19f6486c14b8059016a1d2442987d10e8a218c3f6800f053a1c746ca8d9f0fc2364a695c26308f2339e6738d0099fb02fc1674cfb8eb633ec67e80e101ae038c0a6829f1a5533f6033875b19f6486c04186e901a2106c1b7835d051a451c94281a900ee016405a874910a61f4469a829f199a33f42f48d469a6b019c90d805919e6353c69a8d9899f71d6c0078cfb01be038406b80e3029a34ac6b6c71d236e34ba67dc0ad00ce486c14b86e90eb6451c94281a900ee016405a87450e92218c42987ed1ada33ec6664d47a4b2353267dc7830fa2020c3748d3f1a8e445c23c841b06ba196c67d4d6d80ce4a1403b81a9015a486c14b8059016a1d2442987830fa21d1443187ed0dd21d6c8a3800f0e3a35b46cac6e9228e003c69f8d6f869a366a6b6cd471b5d35ae0078d63869a353a6a8c2f706a11c7604186e90e39351e14b800f00b2355c6cf81f10bd20d4417b82288e3b11e407a871d083534fe02c83d901061ba42b383c3093e0d7420e8418815b1ba43ad9147001e1a6435180ad248e3584154871186a20c5c27f40ad8e2202b4152829b199f468c6a740ad8e22019c90d875b001e02b46678d31869a3392667c6e9010609740188419083a07ec12c825f0d32451c3508617250a06a403b8059016a1d1443187391a02333c04c86590cb647fc0a88a988e231d6c0339285035201dc02c8d6f1a92358414c8d31015a47ec3884d319ac20a7c66e47118eb2003c1a882f70e2233ac9028d5e9a5732fc8978d80815b020c00780d501c2035c07180ad04ba008c06984791b02494c6654d01806e0232667ccb9047a32da3adc51d0eb63674154829f18f91d3606f80e10e9a34b23adc51d001e055e1a68d9c80cf019c0ab875b0c11055e033875b23aa019c0ab875b85420aac6c1823f1ab1055e0ab866e82e3119402c836302e1198e02c817187b20f120abc0671b7a03142448db11b4205c46b581570cc6476a0abc00f06a20f640338db906c6119402c8ccf05ee36e423280e300ee01643e887d310a621043a4875b016a0a3c14a8d831ab246dc18b8d3123de055a667c3c50803179c3354171a4c205c2033c06708020aac150828d01a2030c28e81a900ee1ba46679147082e44bc21c841b06ba32fc33485e7199a33f602c847323f633ea65fc0e101ae32fa67dc0590fa20f141eb8d51047e35e266ecd5d047e3522667c2ab054231f2033c40105560a8414680d1018614743748c7d228e106c1ae80671aae08fc6c0406780ce33366a98cb3847e35ea63ecd7d0eab08fc6aa44018cde147434c86a30912121420084fe8e9b46dc6be43fb8102097401186f50102096412e80d303f60fea38ec02501a51c6613080aa8cc748146ca417184ba05c46ac4609890a19ba200cd9d055a48146c843fb81de0a2a127c081054e097401886e9090a106a0aac2a70cdd019e03b80e307b246ea007c0670362033c00780e302aa367c6cd80bb07d205962cf84ae82ab019c0d981af24f505366d08d9f198614746e240ad9ad632ec6b4851d225e359a033c00f01be019c05687e11a4902b663e800f80ce059406780cd0dd205340078d0f228e37048d9400f829a0594033924723ae067c06780cd00b2003c05681af036206cc0248d01016a1d1c43287670f1e1f7c6cd8dc107f61ba46cd91471ac2369467880fd02b60cfc1978c811b4236743169241080e004c1b4836b0a9a) (ReplayFast.packedGroup 6 0x46d40a541678cde486a0a5c0670dd2052c2319251247a346c0b3414b8296367c033807700b233fc6d0841108fa06849288ce51a3602d46cd874909fa214c67887590e2933fe0a58d9f01ea32046a7806700ee003c02c86e9035233fc9288ce5243602d43a388650ece1e3c3ef8d1b1b3601948a38d9d1a4e034c14d8d6103e218b49208b8d04a2101c008836906d60cbc19687010c9605642a6910e9a4f1ba40408d5b12d9346e90d8d1b1a9d33fe0a58d9f1a9e019c37486a10d3211ec23f8d9b0c2e105c90d4cf58dd2118c00785770b1a36ba20bc5e919fd052e20b8d4f0296019c67a9251243645cc68dc6e90d421a641de85e90c2e33fe32c8c6899eb019c03b84870916120c6cd921b1b3a17a41b1817118fa33ce3e78cc190ca1f7a20bc46308ce11ac23292511a190996040829b01a5056e041841682971234033807700b21ba40a5815b196a36846a78d9b0352451c6ce925119ca486c05a874710ca1d9c3ef826518f932d6374846908ca33020adc14b00ce01dc02c86e9018a03442318da11902366c0d4914709123674672921b016a1d143a3886310ca1ce43b3878f0fbe31f4002801100260da41b5815b02b20cfc65a8d61065e18b412884070e02192c210910e996b1d6c12c8cc304be10940464c7da482100c6b084250eb6330a132c6e9228e367403380770dee1bd41ae801106c205646cc823d02d6368c69e83e70bb2015467f845d0769052e03b805908ce0f640a5925119ca36840d480b50e92214c3e883bd07860f1c1ae83631a62483c6dd414b87b2119c03b80591b42353c0d4814b243633940a9c5e904c9052e068846700ce01dc02c84851b3a0d8c0a5840102e1052e3e787d110ca214c3ef8749080602d42128295015b330c3ad8d6080cf003c03380ad01be03840718411236a36d2056c15302961ba4033800f015a15dc2c684ef1b5d1c5607e925482af463c90d4153815a055c69a8715000e054a38ac0ad00ce003c0a581571a6a486c235924700ee0a740a98351236e0bdc18b8d2b09de359467a82972425055e0a58067001e054c8da8c7c82a7052c8b980668297019c374800f015a15dc0a5815702a634d400387148f9b02d43a2874910c6214c39787d100e200141e1415382ae052c056806700ee016437487cd243611d465a82550fa2214c3a480b50342054c6da8cf3223208fc68d4cf38d320ef435086171aae17a48ff44118dd210423e6c15700ce1ba400780ad0aee463c38ac58d1b3d10466cf91191a4d055e0a580ad02ae34d4129c2532435055e1ec846702961ba4033800f015a15dc2bc807700b21f3490d82550e2a054c05a815708211c5634c83bd0d42185c38a47cd8cde0ab4667414b877a1ba4033800f015a15dc03b80590296369414e87cd19f6364c90d91eb19720a5c69580b51a8218b46794d2b828e068488d8d271a3b0c5c1a84cf386c60a74031800f00b21d1c3a4886510a61f7c3e8840507860f2420e83d307ae179c119801d005200c469980f51b5214041d94cb9a48e1ba467985768f9b052c14e800f0dd2019c05685771b4a491c03b84670cde486c3e68d9d1ace46dc1a882971a5a0bdc18b81a1242633da3e6c059015a019c374800f0aee15e40a5829d07b219bc90d846700ee0d8c1e187cd0fa2218c42987ed0e92127c1ff865f016a054c2838b6e973b03b4699414b815a019c03b800f00b2494490d8475173a32e465a87d110a61d2405a81a1029633ec6968d27053e35b267dc6e9223246dc6cf414b815a494490d847500ee003c5ce8cb900b2019c65a87d110a61d2405a814b02a606843e688630e72051c37b86e907f233ec68e8085006e022c1ff8d2b148644640cc4cb588ea0ef4374800f0aee016465a835d06c634c49078d43078d34c63748cc78106106a65cc28d1a6132d623a86e9001e15dc02c83c90bd2331a5cec0ad24a2486c23a86e900ce003c2bb857900ee01641ec8b9d082232d42f48cb91a9e0a5c8db80b50342346a65ac059015a019c374800f0aee15e41de925124360f645ce841108ea1a64350861700ee32d48ff4cb9877a1ba490785e90106106c6a4803118fd104623a83bd0dd21d143a4886310a61fb43e8849f07860f1c20e835d0822483a5cec3d9077a02b4928921b08ea1a64350861700ee01641b183c30fa2214c3a48b9d196b054c05a828d053235aa5cec65b23fd1e0e11f8d52815b003c0688067090e02b46b7414d847e355a056c00f01a2019c23e80ad069a367a056c0670916486c056814d04a7001c33b8d7682af1d2442987d107b201643c140ad80ce120c0a680ad1b3a1f846c840ad82ae019c245921b015a0a5c05f80d100ee18b4129865b1739094e2f381710f9e0b2c432825f0f1e094a0abc06709060344007815708c601dc033848b243602b414b805902a602d43a488530fa20f643c1c3630785053603380ad09060344007814d02ae019c2458699090e1a8430b921b01a2003c3168b9d0bd2358a0a6c0670916486c05682970906118c0688077001e01640a980b50e92214c3e887831ad607c42f48171045235446ce40ad80ce122c056814d248e001c6b0414d80ce122c056921b0906121c23186a10d32185c66e814d02a61c568ff85e90cee352a0a6c14d04ab0a4c14c8d4a815b02b492382551ac102b6033848b2436120c243847d08c6)) (q (ReplayFast.packedGroup 6 0x94c6ce841b01a2118c2428479090602b412e92872436368403c81ab026202d2129c0492496342c374807f001e05a40818cdb027a03dc010802d0296059c16b807b04a6353c9238d611a5218b490d82ab065a09540d58cb71b41095602c825501690cb6231846d1b2a366a12ac0590e92214c3ac9229025d094e0a591a2826301643a488530eb219dc0988cf8847335f46ae862d1b11059e00780df01c2473c65f414d809233120a5c04905ae003c02c86e90296342c925921b00fe05a491a802f0206336c09e814d00f20a5c3168d9d228e106c6cd846308f2120c0b38d9f1b420f640d58ab0829b02b414d8d608297012400786f70dd20a8492b81671a16367c03f91af02d20084081814d0092492c68586e900fe003c0b4810319b604f491a805908c612142448d9d1b360d8c0a5414d829a034a0b3c049001e037c06b80e31a5e332c8cb8d12826304c466f414d81da03c40ce414b87b201c41e18149a37a1cba056c049001e1ba46858d6100d301fc8f2816880cf016403d872302e1012600786e900ce012406f80e101c601a40568cbf1a423604897874d0292365c1298d7b08f609546ae862d00da052c6014149855a46aa056c3fd00d301240708d7700ce012405681492436038c007814d053a367c38e8d9d0c5a1ba40348a08829b02b4033804901ae038c0a48d9f1986486c8978d9d0c5a053405681492436019c02480d701c6367c661912f1b3a18b4374806d18060fac6d1414d9a9e486c37486a10d32185c6cd85e918d102b602480e11aee012406b80ac82970fac6c34149829211fc928804901c235da0a4c04901c6367a024c049029605240b38d97000e053411f922282cf05240a58463231d05260a5832f250a0524374923d243636848a3847519e9053e0b581de829b47346c4414b8092053c0a5814d000e059a0a6c14b055a05240078351029e0534147832d23aa0bdc03b8d57062e33e407e81a723bd05360a78149029648b46b4808124c205320a5c14f02920124033807700b21ba4126814b248e34a405a874710ca1d9c3c787df065e08e41b48d9f2436366c8a38d9d1a4e18b492084070022004c20e815904a205ac12f8263198603bc050436984720cbc0a4824d00ee01640a780490296491c69480b50e8e21943ef874510c61ce403386e91b3e486c1b48d9d010644bc23c8ce7198508e611c814a865f05240a582ab1b3e11fc33985f91b450cb611f814e849b068420887d082af1074255414f82920124033800f0dd236040a781571b12094c6bd824d08f609546ae862d1b0e0fac601806f1411095615283fa84a7001c6a58d890dd21a8434c86f5077a17a430b8c69171608f412982490c5a092c6be8aed225e0a1a129cd5d054a34e20abc14f029201246c0865508fe055a0a4c0490dd20524231846708d611946868db3231e093412991471b39094e2338782849b1ba48e441498092094c12a80070292059e11f8d4682930524024825304aa001c1268ccd02ce01dc0a380591a960cb405a81a923a613f46c1432d8e8e21943ef832d1aba0a94671432d8dd2451c6be806700ee18b4920840706c212546bc8d8707ce300a12ac25504a705240078253055a0d441968d35060e0daa196c049065e0cb48c7432f9af612248c742538292094c69a84891b35094e0a48253065a01246838d4e865b12243c14253809235ec2448d951a0e352a0a4c04900ce1ba43508699077a05241298007049a185c33b84171a950956024825484a7012412a81498292463c0a48d350295053e0248d76829301240a7814904a509566bb8677243505260a780d1001e122c0a487d11a3a476a0a4c48b029e03441de800f0d321a8c388848501a2012403b8059029208e40a7416799ca0954126414f801e03441a6814b8092333a0a4d28b080202d2024c067001e1ba40a58063053a012423181490cde4a1490d8471029e03d4069866712d9053e3748dbd1b6e36942bb414988c61ba4233846b08ca32d468685771b2a36946d6404982960a740078049029234ac8db8cfb0fa105260a5829d001e0d340a4804902960a740318067001e053c3378d9f243603d438e832d01a5053e6cf847b1b350526024814b053a01dc007870106a20bdc18b814924a2365c19780fd19fe053c65c829723bd0526380814b001e0a741a883170092491c033807700b205246cb8cff029e11f42418d691b6e0a5c0b3432f8e02052c007829d06a20c5c024924700ce01dc02c8cf919d61c7414b8cf702cf02d41b48cc10e8d05261de86990d460cba024c14b053a018c0338077001e1ba438a8049034e34ac8db80f10fa233c406984fd00fa020c4828d9b198636740a48cb2809301240a5800f053a0d4418b82f70fc246dc38a92470842059a024c701009245cc6d0432d9a4e3672024c07700b21c540a5829d0e02012405a874710ca1f7c92380670dd2108c6408d612436366c8a3832d1b391c0638a814b053a491c031806700ee01643748423250e02d43a388650fbe358490d83691b3a020c93e44238e2a364c0a5442180ee01646af8297016a1d24429875919de270409f8d2486d712246c7436986c64902197c48b09fd0cb63168c7d171a101c1b4836b065e0cb438084210846443a67fc56324f51f460d48da08e2b02fc934814a880310043a488530fa205c46ce414b801e) (q (ReplayFast.packedGroup 6 0x10ca6d9c5b50b6600ca6cec5471b3936c641788669b5f12342c04dad89a2133c08a837f033a11840e1848d0b0d36a625d852e83bb499c1aa41db83ba076c0694da5824a0bca6d1c2bf04d936860fd82569b3301ec03c8d989b3f493441c4d9d80ee01d41a181cb02fd366e92686d09b3316ac31a4d9780fa03ac0694d958aa614d26c9c04f013936460ad8cc706de07a26c7c73b0f9d35f66be8e549b0f37fc0d58e7690a7016c429913f0269360e8e287389b0305d40444d7d852639ea6bdc55b033935e60a480709adf3c0c2f48efe9adb153c2ac8163003602726b5c1b5021205826b4c65108bd359e05f80bd0cdd359608781609ac706d409c4d618982153c2b9852e9abf087c16e82ee8e830a540f887409abb0374021842f0119356e0b091ad022214ba6acc59d0dfd355e0d881e68c0f180430386ac9aab16ec3564d538abe1bfa6a7c29f0599352e1bc83770d5935268e5818d04fe164c0f14d478b3e129a6a1c29f1a59350663e83b29a7f11ec1e84d3d836247c264ec27f193934e614f8d3581e20b1a699cce30e7934be16d82ec9a5b03d41674d2b87ce0f42694c4690fb9349e03081bb01a534862ec862a9a3b00dc1ed842f00e2336666c808a9a3706f409c4d138dbe18aa686d1c52361342e0dd829f23b9341e06681de9a030a5c8fc4cff81a212a267dc55d0dfd33e614f82ce99d306fc6744cf7825204141764cf586be0f0a678c1d701161cec3bd4cef98fa0eda676c5490de133ae2458ca886330c6418a86ac99d30ab48954ce78e9e046a671d1e724493386217808a99bf47149124cdda44a44f438d4cdb88f612a2667c5d9199b1b943154ccb817a4692662c2810dfd064e0778193089e0272661d21f10cd32fe2f3862899730db41d94cb580620ed2659c1fd043d0b6616c9224995b1f748d84ca9855a19c2653d22524e20562651c4fb10d1327e244836d07a13276228809e993706ec3a54c998f7e1bc264bc1b103bd3256320881e9927027c2b0819699230db41f383b6991f1fb424f4c8d8bb20eda645c73d0ea20462643c0ef089a027a641c36d076d1d06044874104a132063788c7f8f7e0d5263ec37306e21ab25c5c04d0502115404f4877855a0d3a439c86d103a1602438c0f3095121be07e813490d71b943144723831a1c8a192c6cd063d0c7618e869f0649052e03a814a90d3019489c406788da019a432c3752275218e0718db090b7017c8e8485388de47b2425c07519d9105e0d1841682cf01940b3484183464952331c4670cc520ee03a8d0080e3016403845c78d62171a046c0750119023e03a808e84a301e4128415980ee05621e2c05f0789022603a8088880b01ec20243c380be0f0a1e4c05f07910f1e02f83c684530174114413580b604d2099c05b026504be02d812e880701ec201440780f6101a045c0750115134e35984d289af1acc26b44d58d661352268c6b309a1102603d8408899f1acc26745c98d6217222e1c6b10b85171635885c49063216c41847a390b61e8a3c4c85b0f111d7e42d875e904f216c413481f90d621a23f3c86b0fcd1e5e43587968ee321ac3b8471790a61c5a3a8c8530ea11f76431918c8e1f218c38747c190c61f723dfc7c10f7d1ec63e087b08f3b1f043ce478d8f821e323bbc7c10eed1d8e3e08762903b207c40e4807903e201a3fdc81f0ff51fae40f87ea8fb7207c3ed4775903e1dd241ac84b107520ce42588328fd3212c3f447d990961f62414c84b10511a5e43b8696905f21dc41a481590ee20ba3d9c7b310291fce3d987f28f971ecc3e54811908220423bfc8410efd1c4e43287128f8b21943e246f190e61bc2436c8710de121a643486f090cf219c378484f90de1bc2390c86d0de11a5e4278696802b1c8400a471b8e36005238bc71700291c4e38980148e1f1c3c00a4ab180c6497a4e0c08122a125b607991228827020c20940a380fa028a04fc07d013d08c60318230882b020c20a44198106106211ac063046908ce0318232846f018c11b425d8102097212bc08104ad0966040825884b7020412d45318dd214c2299c6e90a6514d637485348a5f1ba429743d180ca0f4209cc0610271027603e809c813701f404d40a180fa02820b1c07f02c5058603f81608a6f1ba429b4905810231fa3f1c00f24551f7e0078ca88fa3003c6534799801e327a3c7c00f19391e0e0078c928ecf003c6484765801e322a3acc00f190d1d560078c828ea7193437f474d835e1d2e0308ce08e931134255474790961e623a2c4510b251c8e07581de8e3b194414247158b321c462d086fe8e031ecc3f1466782d20a7c211d27f069910864318764883701d406d82690082022220bc0f9027604ba208c07f03720532200c00f19310ff602d805d19d10fee0fc821e86d7003c656436981024432197c2a70ce50cb6193832a85af003c647425581021bd48e0825884a7003c64b40b58e9602d211cc00f191905a60078c9a82cf03d423d80d2829b03d423e80d2829748040464131801e328a056c00f192901264208752801f02b4024800f23c101260248083001e1ba40a58169005e106c068814c809302b400791e100920b5c09880ad029a0a9415682391b2e33743168754829b003c1a680ac82970534098c3fd015b012400780590dd2052c6858d77249601fc69b816902ce00b401780f70206) (ReplayFast.packedGroup 6 0x23a47c68e288b07150c2c1533f80c238227c6c06500c20f647c6813f1fe14aa632492a8a67b0f6c7c0533ba612142c815889c9e7f019499d83d907b63cfa99dc065267337ac1ea8de8a65f018499753378a76482a99ac3d907b6427a6c7cd8f01154cce01280170baa0eda98ec64f0dfd40ae24c88a4a0531b1c194930a9ff701940318e3d1ff609048144ffd80c638fc7fe824120554c6698e8894a6134c642859308a65f3c1c9978de700c24cc609d8dfca65f018470d8f07a65e04fc0a08f06a65f3c4c09e8f50a65b08a44698134a6134c9c98486e525fe3a647fa8061027e3e3a995c13d1ef14ca609f8fdaa613032c05c84af26114c9e06380b903cd4c9632d8702a6334c9418e8895114a457443f8505103a4c64450431d8192031c0318061069a0c72992c8a5264a0ca444a53259136457443f881d0b020b0c377889b26474574990c35311eb1efc44048e991ea0744474531f927a22740e88916a63b089c454531b819202e416753198a86160298bc5550dfd4c5603280611eee399409f8fd4a62738b411d8e52a623018c71c902704823fe2987c23f047a400a986c64f0432462c176530b80c6018416d8322a61301847bc8e69027e3f62983c23d1d314c160328063260716c4309500f80ca399411e900ea6030194732823f20e54bfe06580b9095d4bf639a87d307b20f0c0028070a2b7069c8ad52fb8d4e1aac10552f98aaa067297bd13707a14bd624483d0a5e717fc92952f19f860f647e252ef819e02fc0f34673817e02f433952ed86de104a975c29301b647e2294c52922ed4ba68b7823090df069c43752e789860dec35652e58a56168a971c29504514b860c58986994f069c07e816d0276329a96fc1d125bb077466952db833235ec0819176a5b3121496bc37b08294b5642788350c5d4b4e03182330052034a968c4b9259f1b3435652cd87124b2e2d585c2a593156c2d24837898214bc41c84fe900b18e42b388050d221a3441b862e900b159c31c880525814b1e1c49138a55b16c495652c5909e1fa421b43bb8c8219642d583bb0c5d4b0e16f812105e54b0629d85670a3d4afe32b85af0c5d4af63288099050d4aee1cc83a700654ae63248341041e0ae413752b7809e028a95ac11505e942c68538e6f07ae42c2959ce3920620f5c81952b1a04a40d4316903ca55f209c42352ad8c361772951c5430d664a8a955c5df0d520bb2954c20f0b914a9e06280b7095d4a9635582eea5470b5478852a1a1ea1c1294fc7fb099d4a762b0845c9e1f3c4c787816f1d5d4a6e37887b1245d4a6635b86d2a52f01f40408f958c9e3e5294ac07d00fe157c092819aa51b020c03f855125194a4e34684d0a523009c00c8128a51f12d4268528d897614d2095c12b05fd4a2e2f786aca513213c393867aa50f20d43d648499092213a942c84f1052170a941c28724af030c92b52698b56171292bc0b7059d3e5610c82889b6336c43184f1590ea1c12788c33d24ad237e31c864511bd3b5676a8f108e571aec3954ed5a4d23c540b98ed49e233c447ca528184fa0b2a395c2ff0da21cac430527f82a2330c199527d895e1172290c5670a4149ee041807f24ef130429a5273804e030409c5271818602dc165526b8e4e213a6decdbd0e4145ce8b984ce8da71abc3694f119e2205d4765526982da05bc758526185460804119525f853a494a92cc04f013d495e31f824b10ce487c1985255840e0824356525383f208ca387c05d03da1c3a695c36d1a55494623883630bd20f22925c5e9078d490e20a8cc72483154c8d7523d80f611bc3ee4315862a04e291ac1b702c148c635e8704a45b06c4069522b8ab2110c37f522981e2488e0d980d2a4430a6c165521988f612aa8e0c02f23d243c409451078c8247024aad1070da1171e2d585c6927f01546774937927e24dc1c48954927f0e2c1c2893ea42f0d0415f9114a42719f4907c72710b935e66bc83c2a40b08fc7545203806e1094045520187b20f1a8ffc51d080547f640e886ca3f7038c23291a6a3e7020415280d2a3e30aa411851ef88a246428f6c10f22ed469e02d91a6a3d7015401951e98b6e479636586ac9073120441c51dd836e0a941a34805900e21fc40288350cb218bc8edc68b0e0547662808507076509fe13f82d181da027a164c2d1017a0b22832c24b0cb241928eac281031a0bca8e9d0f323a343dc38351cf8ac202640ce51cda2fe1c128e4ca3b06862d528e0c5a90b8946ee2c191b3903a21fa8d8c6b70e5146be2608530930f040c0b049298cb21c12485c929121601dc03d8079066a1eb44c388351b8924a6494833b121545b619d916d066946963db835785860d5a8d1c33b0669466607784ac90730dd41e843bb8b86209c41c43b18762007c1dd5197909e464e3938682a32303bc04f518d809e11141b783b2a3171aa42f151738ff621b28a8c70b0dfd44ee2b3853b0b05366631d8d98a2731fd441285c30d22133a6e2c6391b8944be25d84e6a257086417951238752139a88dc63f10ce20bc31951198d9a13fa887c6cd0641443642788350c690bc616d82f09e07215c6694eff8752178a73bc721249a334a6ffcd9b1071371632c86329b8720bc3f24dc18b6a00ca291c5670a4536fe3fd885f0da136f63fb84d09b770a941a64db990ae1b426dbc2c30d0536d624b84338c86))))) (q (q (q (ReplayFast.packedGroup 6 0x39fe05c8017201e3a14372862b0c9a193c2eb809f1c5e01046e9495f80c2257c8078e851c02387c0d180e70dca39262338057202e392403c82950fba1ce431580cb0172009400b864d0c9e175c04f84151c5e374c73f8267084a023280bc0c90046095c327862aa01f138c7a7495f8dfe0dac4af894b0cce1bfa4afc6ff0f1e138c64692369297094c37f45cb86ce07d41698e691d321b943e8858f0b120f4c37f82e709e213a42e54937926e252c1c3895e9f170d9c0328e8d09d20d9c0328e8f05a63a340fa83d31f153fbe29e928e9f17019473286e50b1e16243cc84f10dfe0b9c2e5c6ad0b9618aa1b3c2d303ea0d9c2808f8a9fd3032c05c843d09553e2e1eb83db06fe003c1e980cb017201940308fe90b1a167c2cb859d1f163fbc09f88a10dfe0e24255864d114d3fa60328063263e4124175823d20353f9e1e9806500c60f648579033191a403a1b3c2d303ea0d9c2c7858d001e0f4c0328025002e3f9c797933521413f9e0fa82d306ce16342c785890a02003c1e9806500c60bac37f8f4f1fce0f64820823d202d3f9e0319043047a40627a7c025002e0edc32683b29e8f3f641ec8fd49e873f941ec8fe69e5f138c3a9c3b70ea60eca790d0d30b3e3fa23a9c64d26990d9e032806306ce42b482582eb047a40721b3c3d307b20d9c2cb859d0a021d4a6f9d0bf1a86421a3a9c00f019602e43a990d721461b9437f8ddd89562546326862a8ea7003c30ac025002e0edc3a983b286cf018c869904f21ca138c646823d20410b4e30a83671bba054c0fa83d3019602e4169895102a6377e1e9862892a3054c0fa83d324ca18546ee836707a6032c05c89511cc60f549a949518c2a07d46ee8ddf06ce054c1e98f2125fe3a0424a89511be618aa790c15307a607d403286c90c2a37746ef836712f6032c05c806307aa12bc71f8cd310ba1c9c79285b10c2e19549ac823b0d01377e1b3815307a6032c05c82d385a63a141ea84af1d3137766ee81f51bbe18540a98f2100ca3a3c792c3d30c553c8603283d31cca3a3c06580b9095e3a2c24a89511be719346f7c2eb2689377e0fa815305a70f4c93241f585a607d40328deb1bbb18541b342d383ea01946f582d31e8a0f6c0328deb00c23c2c7a385911e3204fc7a48f390dca22c428088a10ae632fe4518cd30a7a215c3fa84d6990b176411e8f2085a701940fa8f470b1a4d520fac3d3019602e40fa83d905a63d347a788898b1a12ba169c1f50c2a0b4c1b3c06f11490b4e1e981f507ae0f641694365819602e425542d380c614041698f2f1e86323411e8f2485a71404031858d1e5a4d047a041f583ea14240a941f59bde18543ac83d309d213c40fa85010b1216342c7933283eb0f4c4bd93551bda37c4233836505a632fc44481f512e50b4e06380b901ce0b4a1b2c0611bba031c05c81a305a7079c6ef41f583ea018c6f180611bba32143ac805726b60bec6f982d3251507d60318de3019202e414882cf1bc907ce0fa81f30d2d0bee8fc91f7079200441b3836523be0bec99d535b8bd20a648fc91f7079200441b3836523be0bec17c933b8da21a5c42a53339bda3cfc6f893330dfd18562bc84990c2a4cec6f6935587a64bfa99dc57926aa126430a933b26b30f4c06580b9095e0bac71953578b5618ec2e25355819602e41e9861509324d4e2578e68a6a3334c458533b8c2a0f4c06580b9095e4cea9a7c5b10bbd4d36010801726974444094534999a60f843ed885ea68f17a43388e9aa677126410683d302a6499474c933b1cb64d0c9a2c62b0c5216c42f15343819202e4315864f05954cee031823b1c7d185624c83d30c2a4cec9a183d702a6499406580b900c612bc11e9042a687032c05c806500c612bc11e9048a67718541e9933b09324d0c1eb82eb019602e403284af20354d0e30a83d302a6499424c93430c2a0bac99d5343819602e425790189e4716a42e1461589320f4c06580b91e4612bc7a646118c2a1a6c3084f2389320f4c06580b900ca3c8c2578f449e4712641e9815307ae4bfc7a0862b00c63cb42ec8f22a6833234791c23d1e454cee24c83d3019602e499d84af1e754cee24c83d302a6019428984e325fe4c7e855931987ae4282646c025002e3232988d30f26214c562ec827b043d3e5e98a8f9702e63b5a98ac17502da3b32989c5d50dfd4c2603280611eaa04f478c51238972157489147038d6e1c0a8d4c52b0aed4586328809908c140ae1b184029fbf069c8d44f8d818e008488881629c6b154437f4e0b80c6390471a823b1cb924ee49d8dcd02e6382a49dc17502da372a474c0c70172079c997488780ea01ec4438dd1088a399a442c883234d054e06380b9261223a43728153110a079c49d83d907aa398c271932f205524ee37293152055221606480b900ca018c4429033059e4c02442c3d3019202e40318025002e0f641ea8e391cc60edc2ec82cf262521de99a8e6482a7054c81488e9113a1b9406480b900c6187444d82cf26320b0c8134153a052142c06380b903ce23a4372930900ca018c0308057110a4c7c4788fd51f7a386c7a8846701c604b47e888771fbe0a640a948e9a6124cec2858505205223a47c6893d263e24ec2c19161102d3e3606380b903ce3e34714933f027637c473680c90172018c1758e431c6e08ec1678e5e91d3031c05c81e711e2) (ReplayFast.packedGroup 6 0x427c19690cf0dca0f7425b8fe50b32168437f806500c641049a1823f210512de03290cd08d201847c0813f096d0f7603290cd00c23e049938f430afe04fc452432d87a6032c05c832d095d0d9e2d885dc865b004c09a806500c23e042cf8fe5027e123484f90cf07ba1b943ec88b110ba334a09ac06f07b20f5c0fa801307a6032c05c806506ce04d498f84af08e612da09ac1f507a6004c1eb83d906ce11cc06580b9096e12bc7a0801307ae0f6406580b907a607d42398367096e12bc86a8563001e0cb409a44b7835615e428485011162228466988570fea134c25b84b5093b48941efc5710f661d72196d01d00ca018c03086c909fe184c26d86e5065a4064458436780c601847ba8f091ec20bac11e8f58865b2284173901d0d92134c25986ac826b1b946ef401387a6032c05c8025002e0f7c00983b309c604d419683d9039a3d32196c3d3004a005c1d984e31be107368ec84a8826b07d42b1806500c20f4c012801700260ecc26c84ff0d3e138c1da85d905e5004e0fa856300ca018490883d30ea617ac2718021002e0bac01283b7201e07d42b1901d0bbe1b9493281290ac20f7c239837f1fce3e2c98d888d11c20d9c0a18cbf026a004a0a1c061034a06ac6fa4135828617ac27187530042005c175802507a60edc80781f50ac640742ef86e524ca238409485611f163f9c1ef806500c604d436486170caa45f4498849d039a389209ac32d0196032433887f90bd204d23fcce9b01ce38aa196c0631c7e039c70b401388e6015c19691f923ee479c66b80130c5104d64c491b112c1004e03180610bce0f24195801100260bdc09a82291bf10cb6173806500c60cb48c486cd0d5a18a425986170caa43ec4988965056e134c3fc87fd0b971c9c3df867d0dda0d4a196d31b0196032403180611afa19c4364832c828707d41ef84730bd60f4c80784e30042005c3a9812905d600941db8563203a177c37292650ac23e2c98d888d11c20d9c2bc837f01960324032806100ae256c4b78cd310ae217442f87f50fb21d8426983e1028612cc24e81ab09fe15c436486cd102219c48c48d7d01690d9e2bc85610ac6032c06480c700c2015c0118515235e0d3412e92e10cde361c1428d7d0ae2172c4088367016a396c06e8dce911b01e403d888f19a6215c8cf8dc5111923861ef87530bd60084271801705d600941e983b7201e07d42b1901d0bbe1b9493281290af205ac239837f11c2037c03781a5197e075c28a8779101615c2470c1f507be17ac2718021002e1d4c09482eb07a600941db900f0ac640742ef86e524ca3f9c2b08f8b11b34c6c1ec806500c64bc411f8fce8bd70f4c3ac85eb11c2156446c8f8b1e99236647083d311ee23642808c8d1bc123de47b875292233aa4484c23f1d5923de372931b07a618ac2ec88f700c608fc1208f1c91ef018c793823d1e3d23862f583d311c20f4c97f88f726363cca47bc063047e3cb2470c0cb017212bc6f645eb87be0f646f885eb0bb2378446cc0631bc608ec98d8de48bd70f7c1ec87531be21b9479243df8ea60f7c0328deb1e921b940318f2b07a6321431543df80ca1e643a9837f03ea158c1e980cb0192031c0308025002e138c80783b312963cbc37d86e305d64c6c1ef8d61235e14b4222834d0cde13fc14586b50d921b3401180c904ba17ac6698911131e419447045eb90ae21743d487f5106623642f586910b5e134c4b148d991b2249c484898511ee25ae12590ec87bf1d4c2718017004a0f4c0fa8563076601943cc894b0dc60dfc0308cbf07be25bc4ad86b70da2215c42e87f51066134c259869109fe1b244b585eb8cb617aa80ec06500c21a9c34d84fe87bf0f4c3a980650f32009400b84e30766252c371837f203a259429e84d707be1fe280ec37f0d6e1b4442e83df8fb201bc1ef501b8cb648c265fc8a1197e22c280cc6b71b7d405e37f86e30a253cbe93286e312951d4e79783d30ea6100406580b9095e3e2e1698d589e73167c97f4f2f80ca3cbc2718de71e720f6479d4f2f87a6018c7978e69206e42d4646823d20213cbe0fa8f8b07a6158c032806107b23cbc7364f8b80ca3e2c8554fe7804a005c1d9894b0b421b7c2894f8b80ca3f9c732475388020f4c03286fb09be405c7c587531e71405e20084df0df61d4c6f34f8b87a6009400b84df076611240fa856300ca01841ec90b51e5f32341768e938d561a7c27f4e7f847e422a73dc23f1ed9397698090329ca30324726d1ab02d139069078cd285a7032c05c82d29c170abc11f8ffa9c0f003c37f4dd98476396a396c72d19a51d4e01280170ea5257e2ac83b291f708ec72c48db8cce094a2e5c0c9018e0d3446d86591cf50d9e15f88fb1256092c32c8e5085a7112c25541f585a607d41e983670b9616342cf85970b3a39ac7138e9d0fbe1b944af8e5d26861bfa4afc0611c0e068c07280cb017212ac3ef894b1d061bfc20e80631c820a440328e8d0192015c0118fe90ca2114474982571bb211b4726804304c6052a4a5c4e312bd172e1b381f50b9639ac175931b1c15172e0fa82d306ce3e2c1e985910b12163c2e583d5004a005c73f894b08023cbc7314e7f80c6009400b87831e5e38ea4afd00f2699252e0648025002e008c4af8e7f202e138c1d9934d05d6199c3b3825d02d20a144a587198e3202b280bc78f0dfd)) (q (ReplayFast.packedGroup 6 0x123e1a5806500c601842478cf1263635640d18e7b1ec535661a5806500c635641a580130282037c01c83d300ca018c03083db0932075c3be8751111a375411f8f632082374c8264dd580ca0184841908d1eda374e64680f91b9f132c08d4d8780ca018c72e4d599cfe4122678c01302d60d2c6ac8cf09afb137c1d94d6d8aa611726acc0c700420582678c16d00ca018c7cd931b047e3eb2652c4991179257e39d8088891f0f4c06580b9091e12ba47dd1e701f2105c1118716911b382c0328ffb047a401a247c48f00ca1e641e985eb8b2e2232247c34b0026050408a8d7b1122031c0b5802100ca004c2478f9702c6153c0ba8ef707a623ec780858d0dca17aa47dc0650f323562247c16b0172005c04e855900ca1e641e9888c869701943cc801307a6018470180f90696388409d81a3244a479c3be848f11f63a2c2cb8ca501b2257a652c5970af201940308e03034604ec3cc81d702ea257e4468dd491f715e403280611c06068c07c813b244a479c3be875d0f661e6406380b90042005c07381d702d605d40b68dd51c22027404d81631ada194428a86ff0b1e3a342348570891f01940308e0300260d2c71081a301f204ec91291e70efa0f4c97f8e8b01ce12640eb816b02ea3754032848f11f6392a247c0e700ca018470181a301f204ec91291e70efa018c71e80c7004201e414a91a7091e075c0b0816d1c2123ee05c80170136018c0328e3d12be09cc47d8e30911705d4445495f8172005c13a809a929701e40f8871291170364045434ba64e01942cf80611c06164474681ab1d1611a42d080f91116156c06485011296384403b895f223e396407491df069639ca4afc06500c638f40648291223e39624a5c0651d1605ac0318e3d0f320f4c0648057030e375437f8075007e03747a78e7d19c2447c39c8e5905221f72445c0c70172077a3fcc025002e155c4af4671892a227a196c17519e107d62ee81cf8d4e139a009c3d3019602e419684af0025050e289855d026b12e42734013826a004c03281431cca398c1ea8e688287004c09a896f0ff20cb40fa856307a6019403086e51296144c26d8cbf09fe1b2433881431d223a2c2bf865b12e5050e00981350ff225bc37283d303ea158c0328061065a144c26d84ff0d9219c44a58cbf0286018c23988f7039e0f542bf8e3b1d0e17a44b941cf80c6015c71f8ca51d3617a44b988a91312222c0e7935a8ce3032c0648670997f0194642ce1f1c4a0f54710496f80ca3a3c4b0ce8507aa3a624a5c13500261fe4063832d017207841e98125225924de1ea8e3e8e47375c1ea8dd286cb395c1ea8e5a865b04d400981f50192031c032806100ae008c1968365129624dc73e8e211c0637ac2cf81ab1d161c8c2348dd500860374217911f1cb20a440a5825f04c6095c7254937926e0f4c06380610ea625846f48e011c3e06ac2cf87111d021c8c2848e851ba6037472480411c5e175c315496192c2167c71486e50b3a1d4c49b83d312c71bfc2b185ea92c30d7c1ea84730196032406380570ff223dc71281ab0e46375c88f8e5b12b61f5c1e485e7268d256e03a829101b607024a5c365026a004c0328e651cc6386c1ea859f1cd10d961968135002607d41e9806506ca10047328e6307aa0d7c73485970b4a252c4468dd092971d0c06580b90042036402184ab1cc21074045816b02de246e91a8e0e8b4b01947328473019603243eb83c90bce17a43388e6e86cb0cb409a801303ea0f4c032893706ca37ac74780651cfa256c6ea804301b21e640d281c30ac616942ce894a8b4b01946ea8e7d0b4a3a2c37c842f05d6118498d891b0516396415f88cc92b71b9403287990386158c44685a50df237ba446c59d111a1bfa4a5c6ff0196032405c806500ae008c255841d0ca210f412b8e891c9611bc14a814b04c60b2c72c43658a020d92446c0cb01721144255436583ea158c0e18013026a24dc44683d306ca37c428485ea86cb004c09a81f50042005c0948563038624dc44686f90b4a031c1b28451087a06646b0917689c30a44270436587a60d9249bc021002e165c2ab855b02521fe247bc0611c0223861ea8e04911b07d42b1901d002604d43a986ff0b3a1fe428082eb0bc61b8c470888d111d23861e993451d09223e1e98936911b07d42b1901d002604d43a9832d0dfe16743fc8021002e140417585e302521b8c06480b922c20b344468dd91c6522361e983d50c563a123fccf3f1bd91d4e2b1806500c248422f5c6f90dfa17ac2d244e1852a391a25bc3d300c21d9470083d51c0a38242cb859d0dca1d4a196c13500260f4c03280631c7a38e471d83d51c7e390c2cb859d0dca018c3c18752826b0f4c0328063001e04d419683db096e40cc7959049209a1b9497f84e10b3a1d4e2f586fe896f12dc3a987f90b3a165c70347f9a6aa1d4e25b832d07b604d400983d300ca42ac7a290dd05d61d4a270c021002e1384094855b0a251d4e3729344896f12dc196803d07b604d400981f507a6032c06480b900ca018402b8023263e3ddc7f48f39035612ac8548fd5083a1944228846f01be095c77b905b052a052c13182cb20e512de09a84b7019202e4032823f047a4234940901e896f0cb41ed813507a61b949a184b70bd7032c05c8ddc896f019473f43dd84d20232196c135001e004c0fa83d300ca) (q (ReplayFast.packedGroup 6 0x7b438780150ef21c040eb840502ee05e431c91148e2b00fc19644438026110409d88830932039c0d1813508ce0f6407c8115018e110c2ec9225234e479c3be81d703b205ac0b682b7263638346b282f28887004c220813b07a612644528025002e14041db4441826a0f641e980130236045422093271c521b9498d85131c32110c891862a8887018c70b8025002e2332220c441026a0f641e9811b00261fe42218e510b4235f46d38ddb08aa1c526d3c6e51b4e37362ea862a9b4f394437f4d7d8b420f4c3fc813507b2009400b83b51b4e35f46ed4da79ca202e400b809f0c9e1c526bec3d3004a005c1da8e512625110e1e983d900c6009400b8e171c524c6c70c8443119b0ed42ec823b1c29110e1ec8dcd088a018c70b83d31c521b94246862b229e35f2220c135023611042218501264e2332698ce431cbe08ec71b48cd87b20f4c01280171c521b9469883b50baa2332698c48d229e3752221c1350236110426f80cb004a34c46d384431b9e0ea437f86e3264e37561ec8f251c51373e2218da7026a0f6499388cd802e0f4c01283b5010a38a42ec931b1c2a0a2c70c826911aa124c46644438196009422184149b4f04d408d8501088302141ec83d30196018c012801707663d3c6d38d310882373c6eb8c8d1baa385c70a931b047638626eac025019634c46ea4dd787a60f647a78025019602146d38d31002e0ecc2208dcf1c5237562d0922a9b9f0f4c80b4da787a63d3c01280170766123406380b91b4e44a42b0851303c21b947144da7804a005c1d98f4f08b90b6607381a301f20b646c3c2c303b11c963928cd29afb0f4c23380f90196032402b8e231c5201ec1b18c8d1c2a01140f680150fae49441e48da71c5535468fe8586839b068c0e64d339d360f54743493780c624dc71d4ce7834603e467391e70efa075c0ba8d2d1ddd1d262bc81a301be003c06480b9002e1d2467391e70efa075c11e816b01360b3c662900499cf22346f948fb826a0f6400980f907a623ec26f8d131082009400b83b3083a00e403187570e76222c7708f05047a323476c491b8fea133a47dc13507ae0f640319043047e4c6c84248e9847a4022443c2af00c608fc8288ffd191a410a442c58f0dfd16962a38ce70ead105e719911f1bb10d2e08a893b032a22420e6c0e5234d053e32691108237004c08a811b265e04d41e98061029e37f41ec8f392655053e009811b027a053c009811502364cbc09a83d31cc60f5479c8e68829f004c95a811b002604f408a83d31cda323428088e8823704d40098061002e008c47d8dfd01f2073473483d508ce39b473185a503562214729811b007e01146e893151c59046e0a7841d069623ec1e9801300c237f407c81cd1cd204d423383d51cc616940d588851ca6246c3ab874f0e76105c73680631c72032405c80570236323471681ed0e260d8c73384451ba2037493a808c823701846fe80f9018e02e4265811b02d614040f0414f91f60f4c00980611bfa03e40e68e69026a0f54731891b0eae1d3c20b8e6d018e02e4012801707660ed426585d91c5a01140a7811a8697246c3ab874f11f604d40e68e6907aa398c00980611bfa03e41e980750002221c6e8841d069522160308dfd00c638e414880e91109169620b88fb039a1694734491b882e23ec0e68e69002601846fe80f9111a169673585910932054c396897a882f23ec0e68e69002601846fe80c9018e015c70d80e7093216948f384171aa239822d2c0611bfa068c010877d03ae05ac0b6891b1cc1073647d80631c7204d40e68e6306be34cc3ae93550b1a16947354d3387a63ce447d801300c237f407c8e1b034648920e6c3d3019602e425781cd083a004c47d83d30e92374401f80611bfa03e42cf8e1b034634cc44541cd87a6032c05c8025002e07323a4c0cb01721d2247dc06d11f5344e012801708a635f247dc13507b210041e9806500c6005c01188fb263e40dc85a823d047e404483a8c8d0bb2137c10f827d1a261bfa47dc13507ae032403188fb206208fc696907091f710041e980cb0172009400b82d311f633c498885d9076a112437f9145095d33c60648d2c91f70f4c06580b911f642cc4a5c439095523ee09a801300c640ec11f9079047a404c0308f7d01f200e41e9805700f611b41b1894b0eae3ce47ee8417034623ec11291f89297018c81d80c90172015c4a5905d04e20b1a455c59d0b2e1bfa446c1ab244904d609a931b1b0d123e9338cd2869702e40128017013a0ecc0b58dce826b0f4c09a834b091e33c44558ccf1119374e1348088915733c40328063209a08fc8464135891e0d2c03283d3026a3ce46ac4135891e004c08a83d3018e02e4455912d03c2157c09a48ab80ca123c3cc85990b421bfc1a58013091e374c3728dd5027a22c46788017004614044508cd3111a215c2eb8825043e18dc32788a7259a22aa6eac06500c24cf47c44dd387a63ce26acd0cf07b64372678c0c9223d164e2c984ae8e2b1c54993448f8696004c0328063091e3f0c6788fcd1ab2375413d823d1f71356603280391dae035c6ac8dd30e7a022412f8dd5819202e41634dd39ab201940308f5501f2018c7e18115261200e41e98751047a046c7dc84cb1fc23fc46468d431fca0f6c7f64d5980ca031c010816b02c23e5a678c34b091e0194031823f1f85) (ReplayFast.packedGroup 6 0x2e40bc8ca5095e38120bcc561033905de00a80611912015c08d813500264d540228e05267e1264372931b12f637ec17c82d3117a05dc0bc8cd310ae19e440f42f9a67e01840318df907a6009400b83b50bb208ec6fb42d3802a018402b93551c0a4c6c6fd849901320af446a415782ea374a02bc015026a004c1e9805705f20f5c01c85970b1a16742cf857900c21d9406580b90dfe17ac1698f531f0a3b0c06f8141034a055c19642f980ae018400a8765023604d445583d305a612da02bc015023604d41e9804500ae4cfc3728dcd002604d408d8015008a015c030933f0dca0f4c3fc8765022a1bfc8a2832b05b317640a9c2db05e5015e00a813500c20f6402b931b1edd015e00a8061026a0f64031823f1ec9011603088f707ae0f647c14015826a019400a804507ae0f6402b82d905f23d0c2c88f210356054a17cc2d9023604d402283d707b2005402b90d50dca0f4c0319043001e068c11f8153210a434c9a1858911090b6608d8135008a0f5c1ec801500ae43543728013027a00e408a83d30a264d4425c885f09ce207447d844080af0f4c79c83d3019602e402b84ae83db157427340578026011409e813507ae005407c83d30192018c2bc859d0b1a165c02b81a301be054c822823f0e92339a0a9c5790026011409e813507ae03e4239888d0a021d7428488a10f6622c42b882d919a5015e0318fc119e208fc7e54045802a004c08d813507a6011409d83c103da054c02b848d0b3e16742c685970695015e09a80150026046c022813b02a632fc2c882f9019600941df841500ad0be674183d51d2d015e00981350236005402283bf0276054c65f85990b4225bc08a81ed07820f4c37f80570d3e1b2417985d70c4d015e09a84730356004c022813b002a32fc49b811b02a614040648057223e0d94148849d0e4601d406d895b0fae12c409a8015126e06ac00980f908e6046c022813b02a6477c17c8cbf0b2240740f6806500c6015c69986170bd249444c48ca105f512c606580c90cdd127605c8017013e193c140888f047638ba1dfc13b02a632fc2cc896f03da0f041df4417830e02721dfc3d312a21c421a5ce2712c60efa0f6c3d30dca07b44b04153822a0f4c06580c70172054c28984b909ce157c2ae81e1095232fa022c015023604d400983d3008a0d2c0a985128697045406380b90042005c25c84e70abe15742a881e11122058c04e893a82a70f4c37292ff12c1011602285091161011600a801301f204d428088a119a6215c3fa804507aa119c2218579114615cc74181ab09390116669885d0fb22154009850111421abc44180f9026a018c02b83e106be011c1c284cd0712227c453864d0d6e01143c188ab1c7d011687a81f30e3644f44468706802b046c009837f002a01143728153027622c49a4811b008a1b9400981530276068c07c83d300720d2c28984cb244a1d5c3a7811c869715e4280815301be004c007811b008a1b9409d88b103460f4c1bf80f9004a005c1db88a10b9a48948f3877d03ae05e41958cd30d9a0b6c42b86ad0fea12cc267415382360114372801506fe004c1e9806500c6009400b8519082e054c458834b076e32342d886c90c2e334c32a885d0fb21c9c1f08681047e09047da434b823601143728013002a105c0a9834a882f046c02286e5002a0f4c0098f39199e105c01c813d0b0a140422084b126a116161bf80c9223e221c4748ffc882f0f4c08d8045199e3ce400a80c900c6105c71f45198782146499385010b420f4c3fc86148a33046c02286e5002a0dfc09a801307a6009400b8153116222a435c86d110ae217442f87f50fb220741f08039088214048ec88d9114210e46b088a3088714f425a84ce888303e445285130b0a132c2c385a51119054e1e980cb017204f471282d3095e0f044554045802a0f4c009804502a604f41df43c19ca20b5a1dfce9903db3ce4714415383da141408d81ed0dba011400a837f00ca01844508509114a054c2a1856309fe12cc26787f51032161a0f6c883008a00541e9837f002603e409a8025002e22c43578441076e0ecc28981ed0da2217442a87d908864c1445483bf07820f8401c851903561cb228cc57900c6015c91287570eba1ecc38986711e7210e42c68fc71fee3fcc0f985190ae119c6032806300c241447fa81f30b2212cc27f444387a611042898f4f0ff2011400a869911561bfc2d08ff48883011400a834b802603e4032806109b21404452935110ae217c3d4881d0b0a161c2b181ab111a1bbc2a3853b09fe1d5c36691c7112a05649178896808b00541bf801301f20f4c09d81a3008a15e41a5851326a2132c42e92250fb21d5c3a783e1007204721a5c0450af2004c09d81c307a6046c0328061004a005c36e86e302a6158c3a9850509fe0ecc7a784c11f1a1bfc2248d1311f60d2a022c013027622942848013027622941e981a306fe03e409a8025002e22c428083b7114248943ae87b303da011436884730ae20b6642b853d096a246a0f6c6b50d724c144544045802604ec45891d10da100560098441027619c400984410276126407381a3026a0f64064841d0e2a110c6ed84451d2a07b472f8015008a481c71b41ed82760b6200ac13506c60f6465580631c86004c09d81a301ce126438a8ddb1106119c07c80c900ae397c903889b1c6e)))) (q (q (ReplayFast.packedGroup 6 0x151429d8c16987f306429f8c3e9e7f16c48f24f3997ca15145fa4521896a1482799cee1103d17ae31c85ea826b1afc09a4f2fa032134a630c5430a7a3182796c2b906a53cae2a1853d17913c9e03e8083016e031493e489d80262272792c53b188d3c862d786570c6121462af84b910a13c7e03d91fa9e3b079c0cc4f05832e066c07581e69bb3376422f4f018536095a777c36f08291c0e32c8702900b0ffc4024e898c723a22770c6390c8a2bba74bc6391d2d3b6699087049daf484c6694d518c9a3542292c1470a493b0e32c862f0d161c1274dc81f0f6e0d6a74bc64516013a462a1853b18893a362a3854514e53a2e1b784189d13190c3228adc95f319143208af89d0f012c04d4e839d0614fc29d8c329d0731842a28c2a9d031b2c2dc86ac9cff39fc6308541152539fe29d8547151539f6353869d045a185a73dc115030139de02983b49cdf2f642a38a569ccf15145474e658d921ab272ed16306a9392e72585450a8e29ba728ce51176a15345274e518a8a151c5244e4b985a15345464e4980aa01442734e478cc24afc8d092309c832b7c29d8ae094f3390429d854114f1390661f854714ed255631d8955259538fe94f882a9c77152c71d4e3d8a7a150c62f4e3b8a7a150c5414e3380aa0eda718c4b51c1d38be1c591389c57083c8844e278a7a15242a18c229c4b1b1435647fb8ff620aa711c549109d28c62a18a309c43205442a4e1f8b521ae48844dc18bca177c1d68dc09c2f4c846be4e158d960c8a708c7bf10b1383e35991729c1b1ae43684ad98c762b62705c0f5058d381e70386490c8e2b72703caf90c9630da56cc63f0c7a2b62702c4b309a137fe6ff8e0514d2151453c4e058a8e153460c4dff8a92150c2a58a6c9bfb2ec42a68a4a9bf7072c6404df9855e0a126fbc0ef01391fee3fd84d69beb0dec2dd4df388f210526f5c085051537a61ba8481082931fe63f88809bcb16ac31d8de3a26617126f0c5ab0c764b526acc0bd017e3562505c1cb038e282a6efc6c90c2d37760a88a609bb3331c23c8460926f24dc52849a5839626926ebc02f198d251e0098946922f004c48b4dd5805a00bc12e80d1198d374e06680cf1ab1373e3208e769ac7358c6694dcd915a1c1a6e4c147033136fe1d088849b5b130c0194da7a47e1b426c0c48d110935f635f87049ac7158442b885f0fea20746d64d5984ba00c466348838d7237fc4414d5187424ab269ec65b22f934ce0da810902c5347607984ae9a2f0dfc26a4d038c3216c468143678c320d9a689d19f1a23211433d4d0f8d7a4c92682d1070cfa08ec2f64d038d8618325efc65b17bd33c632d8c5499cf12d49604ce1898a1ab2667c4c5026e446265fc5670e5932ae63a856718d9329631d8bd29943045c3944c9d9b7e135a646c0cd03cd32260648032982743d480d49dd8742178a0eec1dd21e527061d6821b0bc526760d680d292df072c6a849638c821bc24b0c5ab12b71adc884495185360b3a49dd1bf051524de0e489dc9177004c45d491b9b3e371246cc6b111b107960d681e491f719648be48f7a45e23a6456870491b318ec46c48db905e371246cc5ab221923563208c78919b156c96d48bd8d7e474a0abc0e502ad22a607192fc914f01d497548538356214a033c0e300cd171e31d85c68a53123429443dd80820f72402c6591009229631d92cc913f11d4925489b81ba3382448c03f1b01148e29d8522911f03ac69e488b81ba347242dc29710b5212e01b884a8607080c18144b780aa12da1b2c46506c90b4e0dc82d2910f00fc44548858ac24582441c639257d20ee0848d628ff303bc64e47cd81ae20ea127c0770dd201ec68891471a1e01e468292471a06093c68b86a10d321f32065c6e9235a06dc0b440238046032412e8021018e45e48eb80610eca08e407e80650f32009437480cb198e04c423688db00c61e0c14881a702d246ac90a922706a113360dc84cc8327012c0c947d982b6105425d836f09cd1f362f4861712151d4e24b85808e9f07e41184749a20a09b238ac715257d1c8e3cb826c8e2b467c422867c8e270a7411b47118f9a00040068d7886070c0c11a470f83f208d236ec00d07851ad632085c28d03390434146798d560c8a050c0ef01410cbe242832e8ce306fc2bb466b83e24b8a334d1c906760cfc52545a58a7a16922e3c38b0b8d185631c86430c8230da2f5c64515c916962a5854914d516164fd8541133914a61ec8d588a33196c32c8c1289bf1b2c2d8860c899f4abc33e44cd822214a225bc2710bb212760fd821e889312ec29844418372261a1e0c6ad18fa0efe2dc803286cb0d8420f8402869717dc97a432d8402270217dc5d900aa087c31582770dbe22ac37f8449094d0be6088852d22ed0b4e24191a882f31b2430641778cd2034433541358cb61c1443d87a310620bf434985ec82370a741194057809e026a022c35f08ce357439e91f70785005632385c28027018400a811b026a015c0098045264e37d2022c3d3019602e425783d307b2018403180451eca3e3c667931b1eb608ec7b7401380ae018400a813507a6018c00983d925fe3d9498d823f1edd004e0e18057002a04d4009811507a6032c05c8061004a005c0bb8dc902ea05e425480451c0a0ecc65284df033905e6009801500c205dc6e481750386015c08a83d30196) (q (ReplayFast.packedGroup 6 0x25ee09e813b1c5125c616a82fc927b38ec10682490509136e35684db05e512c6258897112f6004c285893c92e716a4320887910f621f441288310e4e34124b8c9711a7a25ca4bac2bd0c8a3b5a4b8c06500c6377c35b8013127a018c03286110c3625c432085a7221225d432c8ed7048208ec7224157807e055a454c46711514bae09d936aa21b155497550a3813244327e0c63b214538ee31d8fc094f338ec53c49c18ca22702965c63b25953bfe3268efe87bb036c1ee489181b222428f1c54f264942b62aa90aca383193c99943f18062470217dc3f105f5456e02d91e288b706848ad445988b61bf422c536b83464ab29b4c3db007a01c26bcc13f11520f6489e88410022000c6bc536780ee3f7a9b2c6b1103d4d8e29f8720a6c3014c8a48128a6bf0b0c88a535d80a60eca9adc20d0b914d6631c864318794d562b3915ca6a7013c02981949e3b01fc03e8f1ca6a301f4041845ea69b01fc0418534a69304dc191534788de14748155227a3f6489a866c07f00fa02dc06090cca68716cc1cf85dca68314f42a4894e9c6314f47184c898186322299fd1c70e614cae2aa932a837f06fc1a64f399e72150c2a48be8a67b11e4254533b8d96184a8e9c3af23a54cce2da82130bbd323605e8c8ca66306b48bb532ba4f6434c019523fa05e08f47304f7d8d9a3df2673c21d247d1fde3fb8ce6a64f0b6c8f4426b849609aa992c573235d379e7838e1b2662379a1e0c4b9078102ae12980ab0ea94c7e1cf84bd09cd4c5687a86850e0d4c4e347870699c31b2467053118362332c0f3530fa61e313c2a28c20a61f150c2a48c329e3b02dc0608f1ca583020c96053098dd247ec967530584a605a438c8766a6032afc2a18ac2a5ff150c2c352fd8ac646ba97ac5430a8a2ec2978c0f103cd4bae08f815f033542b60af90aca59f130496752e384960cc27cdc0bb1f353bce8378ef304d2403296dc0550bb9353e6658d4e8157466c05582630159226e021889aa5ab06dc8bb52cd833206748988168a5830dbc01952b5883216cc1b785e2a55f089c62552ad81f24892950c2a504b91c668cd87189c8f18f4723529fa4d23e5e9138f969e5b0d04796451b8f521b5428d8332a51f121c1e8528187b6091a93ec2db064949d619d922ea4d30b6c967508b867a48ba842c40f08ad396e72d908507ae422a7a3cf471c35434e2aa84c902be434c933cf550a69434e2aa90d30a6210540af9136a4a30574298523fa226481c91f524b8d9647ec356523f823e0bba91bc03900e148c64178630a2c7074442c4e2da2c638b49878ff8a4570c8c08686ac89d313a427881fca44f1b3467052118bbe1aa42d985b505e6483e08f8032a40f0b7416f8032a3a70e7c8e951fb85c247ea643c04f190d0c1618286aca3fb13e427686aca37f13048695163a37e458a8fdc2e30065479623e84a8a3b741fc73c823f207d475e1558232a3a704948e4512da25a3c128e8c33b0e0e22b419a51c9a5860bcc16e8032a37f090411d8e38a377049417a51b18d9a131417186aca35339b483c91a1847e40ea8c4c2f505e60b6c195517b84320a2a8bcc099253945ce36686ab063d458e813930f1ca51c4602f8710a29f014c8a783b2a2c3064437f514f85b631f28a2c7a310f544ce08281070d5944b60d98196a21b15846b450d38aaa14ba866c1e703293ee616193229aff12547dc41db9afe465a048c1db01a6024446650b3892a10ca856c4c90a613ee632191969f07190c2a491148f0f190c369440ba252364420587869f030e247dc4e019f0638041ec8f809193004c46450a984920fe431a50a38b5618ba850c53d0a9230a284fc6cb0c1d423635b8e2aa10f1ac46e750438716410a688c8251a21416e1a086bf20b5419632c905d841e3fa282dc659209f0afc76c504d86560bb263fc6ef18fe35f2825ccc10fdd412643a901aa08b411429e853f1841411662385491855410e1c48bf0a0830e2495444a5894a128406950218d921ab41dfc5b7077d407e7408032a0330e6c27350178062087a1e0c6c9078138ae2d5863b1c55404625c900f89ce0dfc2e44f5986823d62804c05519651f6e3ed8352a00f130c2db8e64a00b13043564ffd898647a27fdc813093d3fde3e087389feb4a844214e178cb2385a408c0b5102215c27f4c63b0586133c93443e180de0f849544fe7a3761c1a7f2d1db0c613f8602883fa9f9f196433e4e278682389a57cc63915f13f0e2a18e409f8316ac3184fb9a2664b2a7d6c5430a763102410cfad0d051d8e3b188209c0f0afc87788ef9f5a0d4a415c5af0d82195c11385ec8fb71edc3cb826a8ebf1d7c3dc430180ba0c0447743e190561f6c1f04ad995b2381a6f2c6b11bc910c624a84309f6b0aac9744fad8e4e1eea68bc53d096a0bcc2f181151a2d3e6e06784a89f2f130c8894f8d85862aea7c5c3f922f538461a081d11c221bc27c2c2bd0cf93df626186ac9eef11e40ad4681857a1a027bac6591dad3dbe1fc837f08ad212615f88489edb0ca48b448038246087417947f790061fdc2214f658cb235f27b1c2c30cf93d861d385e0902b20544214f5b857219f27acc2b926453d5624184149067217441985ec9ea716c47a64f4f8b6217827a6c3cb02f13d26212867e9c4f07441ad4c3f9c4e30fa7a2c197033603ac04f4f41803a00c41d94c3f987e) (ReplayFast.packedGroup 6 0x517612e8eaaa8b750a4a2d460b8c0a182c356545b805a08c2a2bd457051a00b4118944128ad51661ec8dc6a8af3aa414a8eab051a00b412e545586123ac273ec2e11cfa3a02a24c46b08ea11c475c8eb51d6e020c0b343c588ea17a41e25447893e1074a1d85a29e9751442468eb71e96119424f543b8a2a15c2a1cc06d069d33561508cd4a6cf5084756486b9d5217fc75e406d9b8e21ac1e994491d725144a1c8eb500da3aa406783db1d663af469584ef0bee13dc75d8ebf1d42511ca1d829926ce5152435d4491d7221ac2348ebb287213bc75a486b9b8e21ac03b94559d4606dc758486b90d63af2a29c7f3093d21aea1c8eb528a63afc2fb8eaf07da21aaa29d4491d725144a1c8eb500da3aa402e819f28760a648fc873300e2000c8d384f71d4151460718dc6a89f0fb475e543f80e200141e25439a87250faa26c3d519e950e6a248eb928723a9423380e7289735e46e3544788e6511c75a54499b8e01b47548eb11a862422a23c47708de3afc75b83750695459619d9164a88b1d743eb83c680db01b4a1d8dc6a88711d475f406d819a01b411b94419d5e0c1c758406da87e3af42fc8ebf0bfe3ad423a8dc700da371c05d80cd046207e47538241059e3ab2036ceb51d7e179c0cf82f702661d743eb83c7079201b4006801122b60a5ca12d4251d6150eea1d813f287f3a840dd8eb0a87b155c273543b9d4a50e60d88eb0a86f0fd40b2543585ee08c2a19ceb901ea09047565425a84a3aaa996c46506c21012005c00900164cb2469c29f1d6121be11488d310dd50c675f80bd08d611d423b84711d723ad475d8eb70796451c2b9912089fb03d475c846708d213f475a542f827e04e475044fd89fa3aeaa16c16b02c150ae757830d1d5147ae63e91eaa8530c34757542788ea0f1aa12d38328470c1c75751dd85ee3aac8ee8ea2a84308fc6e3541f84f6321a945c5f5251550761f3834aa8370bb48b493a980a204a2787d3a91e1d506627a84eb0d5949462aa9250a82f158422b4f4ba82e3d2c2158eb8a82f10bc20f8eb6a82b01541dc5413834e44f4912496f868625baa08c0110785404e809903b047a39b22cdc59b10e13cc679a8df1047e3cc2a07c233064d4ae61a1833b146d05ee0bd92b8a81b0f641ea8e84a817007401883b6a813152c2a68c1ca80f12e473249538c9a254a8aac4b5022e13424b4d0f322aa43b24a9c55d07524d424a7c96912a614ec4a749698a7e15144b453418de225763df8d18929b4d044ae853f1299501637d8f1c9bc31ac46f054038ca24442a00c69f0d521832918c26b049648c43ca53ff8c8a485a9fecfd1027e3dca9fdc0c301820d3274dc547067e072c74d53f98e7a4fde8fb92329e4f193479383a126a14fd6337861092df151c4b753f382de075a9f8c4e3076d14de26085369b8319346e049758cb225d29f7c8391a7e11729f6c64d0bb9073e2ae83a9039e3bfa9c6c63d0a9a207a6cac02f098e36549c6852ea7d72efc2a38a4aa7d32a042a18a92a7cf151c2a18a7aa7cb4f942a0853d14754f9651e854b16f94f8e230845d06fe0fe41dd53e1851203b404e53df87164b2a9eec6410cf94f6e32086d28293052491953d9887e03bc23c84aa8f8746f43e153d7889a364a9eac0dd246610946c753d381c64da29e8c6cb064d4f3e35f833f1e294f36494920926ad37e619d90ed06a609246fc53cb867644529e4c2af12794f1e24a919684070aa48c2823104060bb29e2c20f26ad1106220852e84d70cf413553c3a27236e2189c6ad0c2e45bc1894cb5803a32d2189c2a9062608c2051c04b01454f0616493bf8c9e08649a752278c9e177a816c4950d053ffe91380329a6334c47ff823f047a402a7ffcfff048240b29dec6f5050a4c129ddc05901c20a3c05a4e358dd238d29dcc175007e0364044864b110d4ec60269190a757196431853a9a7624ea49d553b78c9a17929dac103020e14c29d9c55f09cd4ec60ba93aa9f4f01e403b8fa6a75f0a9c12e48758c724ebc41a862f1d861a1c43a53af90fa213c3428704a2cb459487653ad8d66152c40f53ab9da605b476453a982e63e4a01dc03b00e14e9e11b8233061e45ba9d2c02b07694e8e01b8088808300dc0208e36a74303f4912539f81fa05629ced25504ad4e6e92a825ca733120c29592eca72f17cc3565395819608e29c9c16b24694e4601b8070959f19143208acea71f02ec06784aaa717006c9c5538d83720582763c07900ee3b1a9c5c02f07694e260b780410115268e54789a303a2294a9c3ca5f0ace29729c2c5b10c32177a9c1c201054608c2999d333046e043406681389e0b3c140d781968b97196c80d82c310fa172c4405381854233f488e537f87e621aa7aad3770a6a14c42f0836f1ea94df62db83cd0c254dee35886d30d16378a9bcc12522d14dde35385310a6a0dec7aa53758906104a9b9c34306a94dc62b88159238e20329b7c6591a224d5a9b6d01b2412441a9b5c33f103d24f62d58829106a24f42e251578dd2455a689cd130c5d4cfe02a92c0a33310fc8cc5333a2de08d2994c03901f605b406f8159267e01c2992c1ab255948ce23683630785442607d81a102b13dee0778479087e027400f841288931544224471f8e3e08a2722cf7b265239aa3a9c5450ea503fe07f80f909a1377e06f81d5246601c2682c3d721a9))) (q (ReplayFast.packedGroup 6 0x3c86028804d03353bc612589089b5b041c6d64eeb8c624a1c1984edb85b64c9c80f4441888249da75fcdb30432234a75ec2192391058e08181629bef012c6fb4ebb81d63ae6025809c89cb086437e84e51d6f462c1794eb5a40e05a43564eb39856192c5784eb19ca641d41ed90709d5f00b400d821e9d5b125c33d4eaba0a6408c11e8e9e9d534c1c8284ea7a40e0bca752c38b002907b61d581ec9d4716c430d8f609d43085c6e3c12305e536ae16d82ed221e085c09b80329a53071c96e4d1b87964c0a685c06f1cd923be477867c947b0d0c19d8a3c94bb152c52e42618106120c911406d80da3bc476d82611dd507a625181e899ab3de479d813d1cd132c62d98d4b06da1bd42f14c938ca212aa1a3c063068d318625d86b709ce0dfc4aa44e5873e0ebc27291c892230b7c08f912a921318e479048d38c9e178a44fc37f07f2428a435c24b05aa0cf4198485386fe4d6a3b6cc93032917f610b812705e513f69f4854b0a8e313a1cdc03321e20e6c9d944b798c23c9462744118ca245e21f5c6a90d360c7a1e0c6450cae16bc9184235855a48b2097c0e5082102ce23480dd084a14740ac876d0ed61c0439f8403000a022a036c06d20b2099c805406d84d2098c8004021887e464400f8df28017039c69440038006371c0058ea905220a5411e8ead1d5643e4753400b9d62000c059800a800704bc00180211d6a214c05f80bd00da512475f8ebd0bee4472097c0031222214c6e3812f1d4e50cc0108eb508d217f2010c46708ea11cc75c8ebf00423aea097c1f910a602f41198ebd25e617e4a218eb480073ac40018ea90017508c11a8ea110a6035405e8dc7046e461475382411d5a3af407a80f10bfe3ae47528d791d69000e75882351d42214c06a8dc700b208fc11e8ead1d7a3a9c75780f501e23ae4752813f034604bc3ee872f0016000c8d3412f846a3a8442980f11d4a068c6e3813f00f201dc8ee812e8017214c06a80bf017202dc6e3800b19624da40388eb307b2176402a8eb519221b94695836d065647ec1e0434783f247aa097c85301ea3ae411a8ea101aa371c03c80091d5604bc25b913d1d661cd49b4423590a6371c005806d10d603c47528235068e50ba11ac235068f5154757423590d608d475483eb0d9213f211ac23509ee3ad211ac235237a214c43580f11d4a03d475c80d51b8e002c1ec8467113e48cc1e38ebf1d6e179c1978eab052a1c440d2834689fb08d48de885310d603d475c80bd1b8e32c41f585e725d213ec75a84fd240108d64358cb1046a3aa41f586c909da45bc558942b046b1fb46e3823d1d4e3abc429886b01e23a9407a8eb901aa02fc05c80b71b8e002c0368cb109ee13b427c84f3046a3ad40fe8ebb07b2119c469857f093e3acc20e92d71e9521ae7568909001601b4a14813890a7214c435890891a70b948f5486b90a6371c1208ea71d5e36ac75848539d5a234c167466da2de08ca208c29323f10faea208712868f346c75d43058bee19b211ac13909da13e4182416781e611fca1b414d86da5072088c4ab0ab212ba087c1a52479043607a8cd48043371c010810d26363ab2010c10f00da0084150814c821f002c01480190056020c75b8ebd08da3ad42fb83eb25ed0436031920480433ab47588dc7047e3aa4036802128460d42010c2ab2409002e0368027004200bc0878eb510d63a8c005846308ea11cc23684671d7e3aec75b8eb90a56104c16982350949002e0058ebb02ce04444358ea3021e3ad40868ea10042342c75684111d720d1ca258ea4868f059c685911f1d59059e0b38ea91d620a7c9b341118042009c03680d528a2034c23e8eb8801700b40058ea91d620aa4a1a800b1d523ac4154810d1d4206aca2b80f70222477c03c9424822300b442985e70465002e08894211d5a043c75a83471d7e17a4469810d1d4206aca2b80f710a6002c8ef4347a8423ab40868ea10356515c07b806d0542517c7ef91df05ee0d1c7584fdf805a01e4a2e486b90d6342c756486b90d63afc0868ea100ee043c75a94570042009c03682a128be456c06980f101ea371c7528eb9027e119c7ef515b90d63afc0868ea1034e01dc0878eb500b6515c231848508fe070475b8eb90fae0d8ca2c83c29a17059c484d4211d5121ae0b38ea926ce234c7589439021e3ad423a81671d5217a40868ea1034e01dca2b80f705ee477c429c10f1d6a043475080f70042009c03680d528a2034c75c847d08f23aec4298eb682cf00b475882a9284608c2088ceb11b8e0bdc036834f053e2422087c10f05ee0d24758410f821a3a84a2b80f7021e118c243848108f63aec75b8eb9035601eca2891de821f371c0878ead005e513c1e8823f10d5043e0878eb9005e513c1e88021004e01b408880f502ce3354a18410f821e17f62778eba821f5144017944f07a2179c262810d1d42515c07b8cb1035611a48ef807700163a8c754810f0c150446469810d1d42515c07b802f0042009c0368cb101a603540788dc71d4a04fc0d1812f22b644f403b80010e6a3a8c038810f02220f4c4348ebc846b0aac75482a126cd0436685810d11a63ab2086d4211d5200b4085810d19623af4757830d046a17f49cb49119222371a685d45b1d523ac46e3823f1d5e342c7564cc7998e10542a98530a8bf0084013806d01aa5144069847f1d71) (q (ReplayFast.packedGroup 6 0x8e278872d004513c62b184f100ca018c0308679223113c669e80610192031c49840239a7a4cbc08a806100c6480447f891f0e06008c06480c712ca3414258854303a2386c2788563203a1ff493489308ffb12cc26887fd0b071efc11f835889e30184722858309e2205c98590f522ba23e269ec0c70172079c682c507002523fe281801291e3049495293b280270c7468281c3123e251c00988f10d761c0c36888610f7e346447f4d058192031c030889d12630d3c94f491fa052247a495cd7d124f21f43938f62923f1c0c06480c7069e02e416782c320dd20ce2d488328cf718e432b867a922f15049b54703922e0194030892b0962142c49887030ac6159c48f84c109fe1b2469e89268e07245c28587029257141c48b470392621adc368885521ea1c0c49545298a523a6468290dc9f6b1aa434f86a50d56184c7da9400a81b01546af45298a5250347474b638932125c5b141f58c9a0ea42ae81f4a8db195c216c42d0cf551ae21287cca8d3491c141499d80fe2672a33c79d04d55196633856718e14386235847708e24382a31c3b7076619349a75445a88a04ca767c07500f63b3a647c57f191d21d632c8874a8c31ac43598c5290271194212849f102602327ffcf7d1ffd132637486ad098f13242638032a8731a9ca1c545f8ca207a24afc34319011f3e4af87cea88b11d4a22445388a6364a218c643070e10c2a2ec1f1052a0942a2dc32d23360c7aa2cc4850829323e23280e7021e323a61ac1b71ac918be5f68c1d071230d2216c42d083e18ba87bd0f321ee35f2833d0d920ce18b48684f6780b601747b352f9a5f20652a2bd09728ab45a41a45451872a421297cd2f92329513e03c828f23f133ce8158cf3246551362a4838b0ff63a92a25c69f0d52183a9d2c64310cd4c4e358864126d54bce1248334a1fb1ea440083330d2a43f2876c64125e5329e24b86828acb00649d242bb8c364d3a072c28f01ca0aea0a5c0dd0295077616a90f303ba1cac42b88610276069407c92eb0f521efc8f390ed245e0d4c3be8079051e05b465380e5039a15940eb487fa38a4baa404c809100e1ec443f9312a89301f414154438466498414e8282a88304dc0894c9180aa1764648414b884a11940a54dfb8a8e37eaa1cc113077d5076433920b243e1a3ca0e5313a6265072a1bc0d9011950d61678282a867074468c4f578396346278dcf1b12f63d5a9f5c6a92409293e9f5854b0a86293aa18c0db029550be9bb85e2994b32945eb542b83a2071c51f4f739e6e3f4409d8f72a853190431c8a1490db21b45eb8a91038e283aa12ca4703a2297aa11cd6b235d508624c849518454e860d093a09eb719147ad481b8c8e206a983c0f3260d455629e9154a7fb07449fe5001834240026cac40f1b294eae31c93aa84d718fc13553bb80f24eea9c4c0d92711434e01690d2a05711b481553f387d24fca996c41f26594876233944ca2af19448ab515f84ea457a8e1c1af243940662ae90188157470c0554b9d80fa2e729c8c0d727214df6364937ca33311e48cc510982da44226d4c5511b513aee0c68eba9d8f01d47635195836a46529ebc0ef27ad0fc601583f09f2f0b6c7cb42fb83f60bea022c3d5008948ae171922a8603016c1804e078682381a761c6391d85434e00d90d28d031914340541d86760cca842c55321094b3e37492ce9b6b15146da4fc38af23f0a290c53d0a413a061708e8086ef0db41bb84e6a7e711ec91143df87be4ab29e1c0eb1b254e8e1f18cda882f03ac20b516780a2459a9d0c0d927e5498e0d393a0a3e7098c9d1494b88f2252a855c1b723e50a9e1538da08cf31a7433c487790ee42aa22bc5590c9a128c1d084569c630aa411b49a5a4c61722436c86d0392074452a486d934a278228fc54507164f0a214c86d1c62201c214851ea7fb123c68c53f1855e123434153e98f460bf29cbc3ed06954da60fd93aea6cf196c916535b8d86340c981934f05561d3a47ac1cb11e93ab63218eac996f16c49818cb70c19160e0e88582a65308b41055193a2ba0b0c8c9887c9b7b1acc6de5213a4261b42717c1c71a31206e2a48e2e8cff1c1440d867ea64f191494c531b868a1914390530788fe08d293fc2d524fd4bde1a1935ea5e70d0c39048f5a2ba23d49b94f758c723dd296bc6590cb631ea94fd3fd1cc149462a9864d081e0e7422f45758aea4942882c345010e1534882826ea5271ac43598bf6a47b16e412e523184324622688c6410cb23444965522d9fea19ea15dc0790575488e2cf8870a413014c9f84e658b623992902c32106460aa43364acb95962aea900cfbd1ebe04fc71c4acba3922b2a8ffc1b7069d2b2e2828acb059247fc55582c31542045419d83530f6e1ee43fa87a30dca14246988acd0442150c9498970a3ff0b0c8eec34920dd47261948d2e9827304c411518b858641e28bcc5a91d49456e16d929ea23b45bc8eb46d585aa1b524aed29919a61cb4430857d12b941d61f5860ea0b31524905501f87ea129a6bcc4671af1402e0d181d6a00305049944f818c763e0251ac3a1276d286e51a8a1d0676286a51ac341067a28d26c7c0dd006e363c0b84fdf803a00b40944d07817a341a7bcc02d00623d046e083b69ec3048c08f83be9e97014c6774873a4124b2a214c41f085221ca79dc46f23fd3c960cc804b032d) (ReplayFast.packedGroup 6 0x155445148b191020e0a451c6bf245e051c451854323c63032451c64125fa482a096c8a30b7e1adc669885710aa43d4458812d19a6215487a88570d6e190449493ad14c922c65fb8a6120424eb2451c2c501fe16fc669885521ea215c3d485550daa48bc8ae8721828e4bf236ac8fb16591ad65b786978cb222c22dfc5bf16e20cec5d745c18cb224a4458887c8b7f0b1419d88fb17590e3647d8c0e858b23ec5b740ff81fe0b145b88a67067e40a2162c38d01fe232416286bb0b7e1b4c66988570f5248bc32089e68b7f4f6c5b5438d81fe0e3428dc33f22fa1964532438d81fe07cc35d86d110ae1fd45b28a3716ce45544e341f3960a0cfc51540ffa52603fc0f98bfd18222cbc5b88c050d7e190416a84b50a7a219c34b85ab182907ce07f9293058a1aec368838d0b821aec36888570f524a4c91781f317e622f428b8dce83e70b5435d86d110aa43d494988bd03e61b4442b87f5088614f428d85bf253117065b288a316cd0e3642b88010fea2fdc5ff853d096a3fbc2219299123e04541bf8525159d0b169498b2913da373a07fc0ff165e2dc4602833d15aa0e341628878871b1afc1c1c92918290b165fe84b518221bbc37687f5100244e47f7837f102e045429240ff99a6215487a8a5b10ae1ad435d8b2501fe07ce4948c0281ff1aec669885521ea03fc096c92917f503fe9498cd310ae215435d879f05aa0bf43958301067a1fd437786ed2272206c07f84b51fde0dfc1c683830daa07cc08a85ab0b8204b442b88010a4a2b4a096c6bb19a621543cf885d24ba1c8449c813d025a22f412380b90e2e15b416291f88a4b15842924b2592522dba35ac8010fea1bbc3768b23160a2c9435a9139067a12d47f7856106fe2a8408a852494b71adc4948c0e93cf37745ff48c99192279c52d5029a5262ff46088b2f16e2301453388c90c8249fa590c32b213527b6591853d1649247e9268857252623e440f891f17e64d8c5f246b596461ad459049e78a9615045f9472191f24a4c4f389ed13e6279448f87209c77495412d4be98d624a12434cd4b10d1208e411882f1c75297e25c8eda94b328ac2a38b268227044c0f68032897f12fc2a6854717d112fe52f854514b1074e27381d3097e12f410b8211006523fe95c88ff16a140863208beb8c72303a2f7c5ef25a123e632188f917d51a5634a819aa03b4fc44424fff855e02927f6c28524b60a2244ac89516a20d045554f0590763c124cecfdf05e5004e009899c8993004c26444c78026131a7e3c01328713ec60098ffe9f2f004c8b34f7980264c1a7b0c01321553af60098ebc89cb004c2724ea780263a9a75fc0131d7d098600982609e07004c7bc4dab802636aa6d6c0131b590efe00983be9db7004c8104eb580263d82752c0131d6939160098eda9a77004c69d4e3f802647aa6e0c013267d0436009810c846b004c11a439b80260e6a6dcc013249536ce0098db29b2f004c9954d81802648426a9c013258134f60098f969a0b004c9844ce78026339a674c01322b52fd6009920697cf004c8e944a58026129252ec01323f502460098090931f004c6e0498980264aea132c01304c90fc600983f0930b004c91449818026365a4b2c01319d12546009911281a7004c0694033802600ca4a3c01321e124c61a181c706b51c8635a8720923f14f42a48be691ff0cec19f8a4691f3191c31d8bee904f11a424f47218e421b4c413868b0d763a9459046b58dde0e2c47c868b0d1a38fc35a40238a920e2c011868b0d1a38fc00a48f9903636e22c3c37f1b02161a292c0992146066c1fc8524919314f452e482d905a4d5a45dc65101320a22458c7270c824f2433e48a38a7a373a416d4671059228619e92e2913b125c5fa489790363c0a44ac33d06762aea41bd0d721a214747d8481797fa410c60847fd839627aa3dec2c311dd1c4641d88368e071ef42c34695a662067233cc0130246483a2b4c0f112a1147e116909e89630d7c1c742258432193c95541d383a60bca064c1251b4a1aac9d940c7844e04d205cc2d5044a0bf2030c2eb1a61005e1eb8fec80271c0c03080130dca005c2b489470586186c4c0864101721eec393867d0cb2263a05cc70300c2004c3728017128e0b0c28f80b906b1005e3818cd310c21efc00b82c306b1005e3818cd310c21efc796851f03a212c400b85071191005e381851f038e005c05cc1d1018d009616193dc802f032405c82cf0ad2004c03086e506560b6c01280170c5622ec2d882191b4a02941d988d28b07154489745698026018437287030ad226241618f75130915a62e5870280c73eec714823d1f8d01860098063019202e41678d3105d61c0c16180c901720b3c0318f310a3e018472f813d1ee1147e44e850b1162147c2b1872c8a3f004c44e851f0a160cac16d88b109624074967872d0ace228a28fc50711390c7632b8f5a83bb119c1e141d38d56139a0e2c64f1aa5029604c86510515019605280708047191c28f40138046004c47f88a08027008c48f88b100260194063c5070961019618e80650af21c0c01180c70172018c0f388951f7a386c879858310c10196381802303a6071444a90f310ae21543fa90f50f3e019444b833b03ba1cb2032c023112a150c00983d30192031c03284d10d2a0d3c8ae8d7d0ad2452c73082990e224252278c1a503ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc76750198d5e518225ec4bd20314ae614592ab920a0a226b1c5431ac54a962a186d2a5370b6ca0d527f81fa504a689c6391a2506a60d493709a7b1a9c69e50a98c324d6a6c7c4251b1d3c0e00e8f028017069400540b3835202ca75fc64126dd139694b84e499cf4a5c75f4ca599ce45522d6c8bb2152428a1c0c3810b5a170a546c86d0c76294450589371949294652889a103a22a3267bc05319ed26a61a0833b1351265e4cb8abf067a2d524cbc34106762aba2c3d27f06860cec4cb402386761bbc3768b952422274c011913903a2161c5bc528596060cfc514527f93320cfc4e24be7a52a2f9a93bd24b158e0cf45af524b86820cec55b4a27944e2b1c1a28a54944f0d041a18a26a4532ee419d8b78a4232e0c19d8bc49d233a445a9833f1491483e9038b5f067e2952903c3430676290a748c343067628e25f2c6c90d523a445fa444188821054067898717c947ee9d78610a1ef014c1dc50ef99a61a5c42e500f8d5a31f426e935c90a7214c4784397a52a03241cb8da49d230f3430b4d298dd249ec2608eda94ff31342a38a7e968f0834175900e945f43dc8778a271a5226d222cc4af08b128b6516854b0a7a28ba516cb350a8228b259ccb390a862d1a71ece3d1d2107b616e8a2b03da2fd28f5ce4123d638f41258b24a3d73a441258b7d96fa14ec5bf51119f5a3122748ce91189943de1a9867721ed082e124820a94e74444544853f14e544462a0854d18513a3674691110a9a30c271ac70d1c6932763778c9c8a4b0dfc2925145a28a24a2520d1eb14820d0c5ad4e059c0a1ab28f5c33b067e29428e9c65921ed43f609280c92766087487e42d184f60b428bdc21d1d452a3e2a08c1694fb29f42a1854b151d29f6625854714f9456e29d8a6c94e3456ca048a70a2cf459c53f854914e5459e2a5854d183d4466355869f25d2512a616c32b04492ca6594834106762ad25f9cbd30a862f025c3d11917e5247e48f8b8718592fce5f98a7aa2b7502453e4b49867a2d621d2c12511e20bbc1cbc3a5072e2fd2599c54916252cc65988b330a922cda59dcb490a862cea598c5450a862cc28aac2ed05ea048c5fa51538cf20bca8a5c67917ea0bba6fecdfd0a961524524512f9452152c58a4a3194622cdc2a38a2ca233152c2a48a6ea2270bb41778eaf2751267616e899ca2233a345484d1b8d92346a882cbb70a9a294244ed3e7113a3122733c54d1ccd43f610a894699f7194467d50f3873e0b7451550f18c7219145694a318a9628c2868c3bf0c1d3f0e7da83cd17e9306e2e98c1a9c833f0c720853d15d142ae1ce93eca13f0a2414280ed1d7137769308ddca0eb44cc0945043809a01440ce5029806636cc7be4b65873e2d927f0c3a927d93af6990892895b719143218ada985f131c2974b5d96ba30bc2a48c4a9d5b193c8bd4c078b66301a6eec233053a0a125b2c5b1075e2d926e7c47f1b9b08bc3374c1d94563af25b3cb6702d128364d181c70396283260dc4d90d5930464a885b319d1301e2da8a2a97ff454c8994a718a9229c25aec5430a8a3072594cac5067a2d72554d1532361286e50d8b29067e0d145544bf78062007c10f4bf38a9a306a5f2c449090611025c3c549189115d62608574888312ec2a8844096cf199c0554b65928e36e2152c2a524792d8e02982f2965f0d0455943f1803e0fc2596c2ef1fc234ba515c12714552ca61a18a1a964b14f42a18b86959f19e40ce4a61a71a4d8c53b4a5b8d4e181427f4a378c964412515c121006527b615c8d0893cf152c29e8a84927b1b2c14f82a120e924e6116933a923f15142a18c1a91e7131c72248c992522f6a45ec64511470afc9e5489da7ce152c546475386864eb2396c4c31db51cae08181288e2f22745f246d5981615145f745bf812a0ed228dc49717d9145e32c8eac8777196459643ab867e4d542b3815121fa21e21cdc21700650e0e31d893c858b051c096c555235d03fe04c8561033100d607f803518222cbc5b886b10c820b14533833f025a301418088670a8e14046064301a1ea487c8ae8563060248ba162c0ff006a2dc41628b2f024a157c60886410d621afc1cd8c0509764ecc1bf83ab070649da1d5c3f9077630521cdc6bf0a0230341c6c567266d0e0e0a38da9245e158c6e643399cba493c2b18301828e1122162c55f165e304435f8949067a2b5409281d306fe0e0c43c882525963052096c1510a824a6a01ac6d501fe0b1401a86bb025a190436886d310ae1ea439688fb245e158c28b81470892300a0f9c70d222104b65948cd30e5a215c42a85630a021ea487a8c07245e4d540a3844917fd00d601a851b025a334c42a90f50d762c920f7c5670ea500d607f812d0dda0e340f9833d05aa4a5409286bb19a645f439688fb10ae215432f8563104a1ea487a879f06020e6c60184bb089236a49d9814706de0dfc19c85c90b86269403c81ef04a216b45fa8791006a1c5c39582fd047a03e43158df087374d542808c0a83e703fc1c681250abe1bbc37681f316ce31845b741f3a52a0494669885710be209440e84b90a024ecc5b4837f0ace26942c082df05ba2d8c1d5839a825b03fc59488f3160a07cc35b833d0abe2a8409281d306fe255459640ffa52603fc2df812d17fa30445978b710c82228c533854b279e22c632c8c1491472ff435f88b10f62) (ReplayFast.packedGroup 6 0x40927c0d07320e20f5c7294f6fa02e0eda75bc02f003e04a2734c6eb09ae17aa702c11505ce381272cc4a7254e1a02316c62d20ce0f5c7344003807200dc0014e579cae0f5472c4ea787b60f5c7c442f580a6015417a462d9d2a393c3168e9e9cdb0f648734e69a1be436c31690688f331f443c783d50f31388685a8e6d07b642926b1c659245921de43b8d63263239a2707ce6d216a0f648574df994560bba3fdc54b022e0e243fd88a49b83092c5734dbf8a9614f45454d63a66a0f547314cf787b63f4a673c6b11f01338e17682ef00a2449a64ec053241200bc0944c31a61a086467b82f48ec712640e4806f022e4bfc3b1814496bf1acc42788290712170c3488e0e9693129ca2b4b3386923a92597c6e90aaa4c72547ce210da129a62a2853f0a9a2a0a514c6ef14522a3c5344a7b94f6153429f8a2294f7287c2a08ad6936b26d45d985411491292e52585411779279e412919f25963dbc7e0453593ce31042a08a7a844712ec111836f0a692c762a0853f14d92c6e8f483bf1b712c4e05288bb05364e6a0fdc0a5257a221420881fb1b8242b46ea4aa7976a0e2c5df4aa3894636fa548caa30a862a9a53fca7f0a86152c5484b0da61215242a18c3096070204292c07d2505135641287f50b861a4426a44439fde110c08a8524953f020403e82889383086432882f313821aa490649c184324a5c1798ea70d522702530cfef088604541bf8eb69037152c40d4a2f8b5625546739356945318f453049b58a9a14fc52643a5874a0cec59749718d520b7c16e85e3073a0eb40194969a2223eb429e8c5a929f4a344a74917817a0972429c54516e5206e29e8a4c874f086494b930d05da0e641d38bf48f3f084475344e589ca4a5c10c8a0b22564c7c1d78bf48d0342ac4a8898e88b719349a293b6874b2d245614301a52e0864488912b0d520b74128c98911a5088e25d9267089107b610c83a31415008e0f68023161a334c43087bf163a02e61618d08804707b435d86d110c21efc01189e101723cb44da40b983da008c4f0825f0d761b4442a879f10ae1ea44e9833b05aa49d44b8896901720bfc22d822304a203f46718790804707b40118301144e28bc01181ed06021aec368924d158e0e945e28a550a961abc98d43a58a021aec36881ed00460c045638a55249a1abc5eb854726350c0601186bb0da221843df81ed0602481c3d5430180461aec36888570fea07b4367832b14aa483c5af8301178a152c08b84d706fe4c348438bda860324bc367830121e62f6a180c6bb0da2215442b8a550d5e190448b8301179d008e35d86d110c21efc0f686810046492c3d540238d021aec36888610f7e215c3fa87a903da1b3c19580230c9e4a5c478821924624c346528df9022a0dfc1ce8b8316f2152426b40238d02008c35d86d110c207a63df87aa804707b434086bb0da21b3c195833b074a206c5cc81ed24220264328833b0dde1bb442f881d10ae44e4963837f258207a4011481b8d9e0cac0f683a50d020cec5cc81ed0d761b4442b8853103648a2429c1ed24211a0635d81ed0d9e0cac4978853158e49dc4768bc505921a04322848d260e4a6429e8549179e2ee45148ca50c9a0e748424a298d9e0cac15e935520f123b6478932a90a707b449786bb0da2215c3fa86cf065623b442988f124624c346528bc5022a0dfc1ce84d70a922ee2429c6bb0da2215c41286cf17b619044298bc5254a2f5c1a49355213523b635d81ed0d9e0cac4768bdb11e2086464e8bc491db1bbc37681ed0d761b4442e872710ae2094367832b10a62f1440d9139258e2ee41bf8bad0ca2026480e81e9041a2f5c2e286911ac5214e42991ba83db342c0f691d312ea2a7a0f6cd0b1666474c367832b0d5e23b45148cd30c72215c4128b1b05da4a145819299271a245c5898b171b2a07b48974b1b841a08649ab8b1a96672ccc685c2c31ee90e9636783a51a152cce8e986cf065623b4669930b10ae2c6c3fa88f124624c346528b15022a0dfc1ce8b3309ad4c2e2d5863b0d9e0cac669895b10ae0834412919f231246ec9658115162a0dfca26930aa6c70724561535b8b62501a879c21924624c3487982eca09b08548264569814a15a445d48f191e24a541cf8ca4a6ab141c315534385864f2a685d2c10c56342a99fc06f1c354cde1cf8bf4a66308fc837532f910a354c208532ba3760494a0688f0a643151c94c501da03a0292985c5ad162528be35d86d110c21efc42e8727145d4b7e4da92df15e94c2660f854518994c1e5eb854324ee1b4a5ffcbff0251008e0118b98a5fb1c348ab52e3957e2f0c7788b54a59b126433d515b86760d045564eff957a0cf45a94d8187ae39b260ed2970c9e307264ec2f5261a04541bf8c9c983b177c3548c1c99cf08341bf85ac983b200c6c04bd3838e27d20e7ceff12a6073a46fc8df1d123bfc0e7cc07039d29ae8ad8a6a94a30d240b44a0ba586339c46986a90bf9179694b864f268647042f283af183924de5288a0b126e2f4a69ec6a31a7907b635581ec927b0a7449e52c18d9e00d252dc69b14b547ce06b91f29e0700a47814d7981be35e24c7d0ab131d2f9e5f390fda52a43f27a9c61b1ea50e9694a83a49a37186c68d451f8b72147a8d6c1b723593c8e3208f229b2b154c6ca50d3805e434a95dc6f7259942ae2d990aa9d9f)) (q (ReplayFast.packedGroup 6 0x47c367862908824a144c7444184462f9c367862900460b6c179836b26ba0dcc7be4223888216c401186cb04460b6c2b9917b057515ce3678223143615cc22d85e08ae7008c111844111be0dfc50d86cb0d5e334c42b88610fea1efc9608115249e39a43749211253111062208a1f04461b3c46f864d13ba28d435386a10d36334c42b87f50cf617ac5308ee10aa6220c37f85730e19220ea1190ba8cf7334c42e872710ae467c50d92990a72220c91f854b0cf6294a50fc4411436088c1d085e088831b3c220845b0446237e50d85e08883286c111802305b61b3c31484411e060dac11980c3017a03443668c7d07a2178432683ad0d02026c66785130ae6163420545e1a2ce3a2494c422380460b6c11185e10b62178c37a935a8fb323ec51345e1839e178446f8a1b2532143447d8e8c8bc3008c16d822305e6049c09086cf0bc2427c220c2c9074718a4698422380460e8c0e782db0d9e088c36585b11a9e4a9a111ccd310c21efc0118a1b0746073c95b839f0d6e1b3c16488df0c524a641b58d310a724b4c93084bb0882088c03682f11ad64e9c0688d07143e1f644bd8d6113614b4e4da8f2d14f54b0636791888bc318a42f052a7a01e46226a7c1691a9e4c128bdd17b0dea41d417943df83560f7a8b3c8fb22cd4a9615c90568a4b020478e86fd0a494a36696852d08214a1606080b7018603149698d30a50731f46aa526789d6182a84fc2051b66030c1194bff9b661322482c64f1fbe2ffc482909e97ff3f7c7568bff122f245c75c524f8c9a16c47d685e2a42702f475c4bff850a0a0c327804b17fd43f6040807d016e030ca1a49dd8c9a27742ef50f78c722a52857cc7d21ed37ee1a18dfaa09b0b0c85747db86821f6a4eec9dd0c513c5e3228f169047208c9ab4d5583fa35527a2cf211e89370616e904c98371e7c0194631a33e207c359868718b2370431842d1809a0b42478cbe711e243f41728c1a874f0cec9274225874e18a411250f7a1ee505417950af857a2b227e3c21903da18a42f24a759f8e2a2c29f8a749f8f15342a08c2a9f77186c9df4f5d8d523f1a618c32b186138de2fe82ed042237e250fd3210da6151450f413f9f763d7409f8e36a14b31c454b81cb17b93c5e15e921287830af41e04da78586369a72dc12714bd27d64fa8a57067e2d82424c6451091395e72d8f171cad235631c88d49b0342bc6c090a49f9719343548bf5075a178a6f5c2af1bd530e654d854d1875205e61c88169f173f2c63c4a71a52e36ca4fac343067629124f2c9f513c928a651486b914e128a635786d30da2459c2d28857249a28a2571c39f14552a669678df51ac128960e88a249107215487a885d0e4e2b8c2a58a988cf7295433d8f8b11052a6647d901b1531484650d881b24222882925ccf122f948fe9718bc495c733c47ad901b15c5279e24689e6944328842a5854115bd25be24b896e9443288429e8a22a25f150c5c84b5596b2150c5aa4f438a922dfa512c1c7144906a607e81a88e0707443814a93a25e3d0c0e88a929e87278c8978a56990b2ebc4af8a66802f32147a183db002d48a660a8bf107fe3012908c645057e207c68493e4a41b4eb43db484986822122903cbe306762e828fdd24723f5474e2718c9ca3771254703515b81ea09928a5cbe306862a72879c8ab0b1a10f42974e71a1e6269a4bdce7112f637c286fce791fc6050479e4fcda2aa452a1d7c3af266d3f2e5cd824b15f5386670c8fcd07ae3f2a70dce1b21be3f4a8aac33d06822d82712c9e306762752261c4c31c49452e55c833b1591430e67885430cb2430a6e0cc591b822e12678c65919e10df62db837d0c1944e637493169dff456c77f415b803e00c404184c902b521ee35f870527d221ea6dfd3e1050930e689c8c3918a5292e6df8c470a822a0240dc81b149530e61c28389187144e61c38389184143a6472824b122930368748c0c93fb1ac435989fca25f07240e38bd8a223190c3208c38a1e728440e589e2a1bf0f5c7ea4c238a8e308a3fec7fd13ad378e3588de299ef33dc70d50db941a277a861c65b18e516162c2854b0a7a267a85ec6bd26cd42ee1f684fea16b4e6c14150ad89da0c8a843d1550422085c8a550858d7e4f32661c33d1986422a60cc3870712306222cc07d010602dc0628458a10717643134e6da1be39b474f506d85d2352a834d23f20193dbe1e68fb49e371b241df8616852b0a6414a906c93d327a42b389ea9a6f06840d182391a6e1d9278ccd2925a93c36315836a9e1705dc7554f0989c64d82059c0fb01653a9e14e92e88be317c4a0c4e9580aa3dba739c51d1d2939c678d8141027e3c32704ce091ce60f5c1ed90c29c1342f473883d9217537b67538e0891c323847848c85027637b2396cce10e5a00ca784c13d1e123c2a78bc3db07b2420a6f6d3391bd93c2e78b83d71e313c260a0813f1e120f5c7855067805e0eda80bc47b095d30365f8849718193e1e2af8561076125ee4bd8e0893cb279424b89ea9d4f3e3c1ed8f869ceb405481f823d1cf139ce73983d51ce9380e17a808306de37e24fac499092a27d2700d0171c7123867008ea711c2380a80ec055076937e65fa8df88d3b18ac8d4437d8d3a0df280bd03307b240da7e0c16d119d3eb60299074887710ec99e4cf799ee3f627c4c5d91edd099e7fc8edd04ce) (q (ReplayFast.packedGroup 6 0x388e3598e22a13f0cec427504b936e092c4ea43659fde412c1b2458ba7620a042c55067809a331410f5015819a34b206dc0db289d3fd6899895105d2130a7f7c465083e218a239d1c5237a11cca08888c9f8b00f403893d301be3f127a2ccc51e893d6e15e82c313553cbe13e82c89e57405483f82411cf11f6e15c87da9e474ae414280ed19f13bd61648d2d01ea3bd267ec0d119f937ce9738df29e2f15fc4f54c2f833a30bc0cd4ef7a5e2033488f4ef581a2324a748c70b22053a3600d90669cd34b9c2094e67a5de34726b2c0bb1ac933fe05e8cfe9cb7193488048d3a256086435488d29ca350940e481c7174d374677b8dd107ae3bd2725d03308e640e26fed271010224d447292a521d2264a618d16900a208546188ce89bd7189c0364dd79b7646d41434d138a1618943734d0f8c321b9a683c2191a5d32c60bb921a8907120c2bb45af8b5e344a630c64f2571297652e80331f62032c2114c318d4e1a842d989058d9a297448280328b6b193c2da82130bc5308e611913a985f06b49784c23a2b23fba535c6cd14d53076124890888470b8c2114c138d8e1c2c3734bdf8b5e36c25e9cd85232d2ef61d4845a976f01540194b878c8a196c9358f848b0316048d98d0e96e7196c8a64ac78c72191456346098c121d9a1d6c39d075a29725afc623209a0b2456e4b1d940601bc5fe4add82ee4b5c84848098a9a4f1a290c5670a4205444044ad998b2150c63a47f7910a10441bf83f90fed2af675a82110991227e688889f1a2529be45d80a506fe0a6c6968884863313b418c4a6d8d2e21f2535c2e3269129a6973841894a7304c7914a49978e150c5ec487390e624a2520cff51eb528ee3208b5e8c5f16f4317838b15b928e692a8dbe8f1729a45358abd18450efe36683bf045a1e2a29dcf2b0a7528565e2854317ad1f0e3e184b091e71ba44794423898a5102189c08100fa0a1a003c6cb05b64a6c67181071c2a0c8411785f90bfe17cc1898423000d27de36682db05da08448b48eb719c636ac4f3d18106450fae9fd85f307d5253e00c802b076e4d423b8c549177d1c669b68b5c8cd30204a24453b977a14ec5df463d8cb224a46b189e710f118566eb91768c131c64129410d995e043430484108a43054429044278242396a0c1c223084e060c5db8a6f0686334c43087bf13ee071c1ab4183830618f411184270c2a1404725463d884e088c5c386150307008c16d8669084e088c37686370dd618f456c8a9519a60bcc42b8861142a04543b887bf038e24c46f581828cd3109c111910517b618f430aca412531109e30a8e91084d18562138615241e1adc4aa83870a0623fa2b9c5732571185621388970cd1109e213894f0c2a4a647288cd310aa43d496e916b0afa2f4c536494f8a02109c30a8a3b129e28e251dccd3253221846fe854b0f7e02e45b9494f99a621843df80b91491109e51d802305b6191c5ef8b1d129e29a435b8cd30dd212ec42b919f1d1a294c4aa8121024e109c58d92bf1ccd2f7e2808a3b963a15342a48dfd1476334c43087bf01712dde28a85a2963b191c94c4add870e2fe226ac11509a929ae5348a6a8f3f00743cf42e18b720b8255ec53b16392abe10c8c1c9417086450545e584321792089c4bd02252ab619d941c94c348ec9ce495d86762572529c55118c1289e35b8928885b19642164615844618520d4c4770351287e1c585c8922f354c6174905826e4812115c22b1bb9204e06e881291bf19143218abc8ae7012c2b9486d8cc221b23d2c0d10f49220e35386a127d5200e46983f3244d0b8617093288f171cb401986ab079a13fa348c6cb23360cb412d83691c76081c73e84fb27a119ee30d8f4e8bd7425484b83d91cc110d62a68434845749841158fec8447088c01182db1a5e0c3c40192970882234c3678c1d17ce17ac33d861b0d9635041d9816919620c1c87d467b84460c3c0118d2f252e1104469937f183917ae16d8803252e11044888561013202944ee88bb0ad24aec0cc829b1a5a0b3c722841101760be22b9c9171b7d0c3e3678223061e282c469869b0b621aa42da86a10c9e37741798c31120a15cc19381010252012c9558eac8bc335ac3c58986861f1b3c111918900a6193c18786a10d521a6c2d88a710b6a3f1c08080231bba2414193857399964a8467c871c861f1b3c1119189252e489c187861b0ae6073c1d784dd00463cfc0b4866719963ae40554573a31230c44ce93610d96493c0b492a109a7199c38e430f8446489c36783f30c51088e1118be7061e16c401182db1a5e1b2c17985730bc61bd43268cd310ae1fd42698e050a92334c43087bf0bd625d45dc89ed16f115ce1bf822300460b6c1798115061e2f9c2698f2f0966353c79f44d399a621843df84d30ae623ec572457393da25d45e244d3955e25d45c1430f8d9e0c3c1118be700460b6c179811509a6158432689dd26a21102269d24b09a61524669885d0e4e15cc2f085eb91f62b722f0c6b710c21efc78b89ed12ea2f7a2b9cb53155a2ddc7ad44d39d12334c42e872710ae467c3fa84d709a24a6434892771dfe51b459444418d5216cc2da9152861f353c1bf822300460b6c17981151a5e334c42b87f517ce492c26984b30882200c08f82c90bc21ab418785728bc317349428db28ae70fcc698444180460b2411182db05e6) (ReplayFast.packedGroup 6 0x1ba432881f309a51a0e17e86ef09a6334c96e885710c2070c3d487bf01fe0d4c157814725e64af2325c65103e51716629854318e1132625b86e903e5131e5c28543172d0bf60af82fd22fa196432542fd95ce150c57b415f82be4c0417e8a910dde1eac3da90f51eca192a17ec15f0ece1ba426985390d8e3c748e48f6d0652048c08f82fd1862130465942fd85b634a20afc76709a6057c1ce86ef098e0bf45f986bf0992150c1618ebd18a1132635f839d0dde0b0c75e8c6e85fb131c269815f0a7249ec37494030dd61bbc26482c3021a1eac3db87b90f7620943d18727043619f434185a70d161a4c861848d05fa1b0c2088221081e25a430744c98ca214e437586bf0c7a2852263c4d302be14e493d84c9073a2ce4263857b962a150c58c44c789a6057c29c927b09920b0c2638b3a8993026488686e90d8e472416d8329042238fc843840f2145131e269815f0dd616ac10d8825098721147e7421b8b8a170c1068a6e84274bd43b88bb482bf15ec48f864f02be2cc41098367018e2d72109c57b123e1324374853909a649ec10d84c71312084c1b984c2898f434c269421b8af6247c374853904364c72109c2130765086e35482190435057e2bd891f0a72134c93d82db02bd086e32786df0bbd084e04a821b18c1057e36384c9098e057c109871917fd13262da91c10c3e3d02109c21304362ffa263c6c7098e084c79093770991131e363864f0dd225bca178d410c3e47042638f5492df007438cc09518c115ee2bd853924f6134c8e4896f041a1c62429c8531e862dd2429c54310a525be36391c91eda0b6c0288abc8af71bbc59886bf0af6158c7dc92f50dd61bbc5da9059177d15ee5988349127a2d742de857b2192187479c84a70762431485f8499183115ee59886bf0dd625bc43c887d104a1c9c2bd8b0d0cb24b2c33e82c3154d25be4948b0c92d31b84843457b8dd6150c2a2857b1b6e2ec249ec6bf113b196c4b9901a82ab183c309848902a91d9e720853b09a630fc1ce89690132194429c86ef1c7a4f8c34b848d0f763afc1a9820d1ffd04363b382a102191d9e052936925791d565928b7c8daf0ca4200464b95ea150c57244fd855e1c72187c951061d134e52784d314621afc37782c31db2196453f44d389a613f447d8a7e89a71b5c52782c309a622743638dff0a720ca432586e720f21be449e8d2d24b64f8c53f46d78652192c0038f6c8c9729f42e58a4e89a714e453c8dff1e4e134c1d683290c950eb632686c70dd20d9c2d883ad2009192e52782c314fa196c85c938120f1134e52786190b9629f2247c6c70652344a230c48f13d909c64d190da849b1a841268219244d093637b86e9073a1074327825f09a6491c325821304e2176413a92a1275e35a42308ce507f2451c24687e323ea1e3c9ca82530eaa486c23a8043049a50c2325c4d30c9e1d9c32586670515192e923878304e608ec12944d38432134a220cd3705ad0e7632591cf01fe040c1ce9403165e4b540b4439d92de1104379864b239e03fc081807f01321b5c874839d24a2428c9738dd323d91b5e32591cf01fe040c05289dd014a0a6c32580ff08821bcc946939a8883192c8e780ff020601fc4c5898f0dae11024eed27922ed262e4b7864b239e03fc081807f013243a41ce92512146374c8bb496f8c96473c07f810300fe026445d92bd21d249e492891768c9708642b444418132193c10c89c112223ab445d84410bc6048c14d839d006634b41678dc1253a34146ac43ff8c8625ba0e9c55f024a074a112c225173d0c061ff8874844b2f844c58225041a0c0454d864b15fe083c63b8be70882315c35993ff0a92277461d464b8c9631dc3208be106760b0c3d587bb0e4e4b5c33e464b86022a6c112820d17c20cec4c5864f155e2f9c2208c570bc61acc31482c30742345a180c16b060230e463587b70c962bfc551931318ed192e63587b70f2e0c0461d8be106760ae4325808704da092c63d4c6b81722f82180cbe106761eac6358c7706022bfc32887bb0d2e31ea635c30115462bfa180c225041a2f8419d89ed041e1edc63b81cf18ae4eb431f8c7a844b466c1128a9b17c20cec3d587b7104a0c04551cbe106761eac3db8fc718ae45ec9d6422597c20cec8cd8225058631ac557916b1f8e18a462b8aa31a2f3e0c61d4c6b97c20cec3d587b7104a0c02112d19b17c20cec38687ab0f6e20943fa8225060331dc9ab8c7a844b262c3278aaf04323f1c1128b2f0c52110462b8c6b06020b9c68b519b95fe2f8415c89ed0f6e1e5c1358c7a984705a437f41c98392308a8bdc63918f545ae3598fc718ad200e10c880290d71afc43548038882200a8b3c439094e143c1d8515981be32b28a6c5d9076117e62fc82ab24a537c601b803f1be13fde29593749e770d842158f3b1fee022a388c5530e224902706c4d9076d20ce35c88331c19340603c8d008edb4d4c3b651458cca1012853ccf5078e429c2f49030a27742ac6524f858c8a3e12687c6c31a1d441610c822291d30d2481741e983d2220212ac255257921ae474886aa2031afc8a282fca1f7461c67c50e98436084c0194003800601c25eacd050271283602f807b08da47e24d1c9a3141a07245ea50bb8cb2432a132c6f9059249e4132828888bb01f4041845ca0b31acc82c4d6187f23582688c38b1a21)))) (q (q (ReplayFast.packedGroup 6 0x73425b87f10fde1ccc3e38cc109a6409c07680f11dba38e42bdc57b2721134e149828f055e38e48d4903d039a036c81b814d206200f420f8361265a0e441208822896f073406d903701aa127c212841f1dba40c40769027052612da263c2fb1dba03b4813815781b640dc33b903d02ae40ea17dc0db206e40e423481cd01aa01d427b8f5f00b606ac17d44b7a07a053481d44619c7200dc81380db206e073405e881304be098c3b38e2c85f71f7440887ed0a2a127c20e842505f5106e02c8e38839b073481d42fb8b4640d20e6c1cd01b602fc17d85f708c10bee0e680db206e035405f80b71a9a0bec81c841b206234ac2f884f71ebe06ac25b902701da03c476e8fbd240215fc2638f2900a62f92263c1751a1a4baa25bc0db206e129633b903c8837036c81b830587b638e217dc4ef039b036c70040f381f2322a06dc0d51a9a03d407780f3204e3b747de8e3900ea00dc02c84a501b609040388ff907a6134c8d081cd20664acc26385d905f61cec315902522ce0a3c81a846d249107360e6903d01ea409c71c91a102af02fc05e830481b7073481e8e3901e63ef40778edd01ea409c06a80bf017a1cc4399873b096e134c0ab8f2910a6036c182903a81b70f4c71c8059006e4acc72584e300a6036c81d902f204a227c7fc83dd083610740b5816f229248d47cc489fa29a176420e849d04be0232429ce39006e163427792b300a640ec80f841d07ba02347fc825f04c617643b8c49d20491d9e6d09024896f12dc3b890350ece1a2a3b8c0f5039a40f425b83e906ea0d2c8d4476781e63ef40e6903d09a6035407a902701de3b7471c84a502ae3ca439a877f0e5e016405d810f0ece07540b5816f130e3e623b3c0f5056e409a0abc7310e7605d40ab889123e63fe412f8721854e409225bd0330e5e471425281cd207a12dc2368e4b206a16342798f5f24c60b4c7cc44b78e5e46f41e18cf524660d74818903508725162252ce3901de3b7403a80f31f7a03d48138d4d24020504794810109ee13cc27684f92066392c81c81a5094a38e40798fbd240202ec0a08f2909ee13b408083ad039a40f405f80b71a9a4acc029927d1c8a32a2252c05901ea035405b8e2d1f2e0d7415a91b8839b38e40778edd006e03cc06a84b7039a40e439092b3094a01c43aac4f324011296390903308ea073481c80f5204e0a4c71c805901de3b7403a80f31f7a035439784a50fba06847cc4721839a1a2e2779038839b12dc07a90270526195471c805901de3b7403a80f31f7a035423b81a5114e49243ee91f70e661cec3bc853b25661a2c0e68f2902ea224415c81d4839b03cc7de81a501de3b7403a8e3908ee03d48138293096e016445387330caa47dc29d92b30d1638b405b8d4d00a213dc7af84eb09ea07340fe80f720da00ca345c0f30af713dc900453b9c724e4490084f7214e40ca252c7310e761cbc25b903101ea409c1498e3900b203bc76e803700ea03cc7de80d5094a1f7481781a31ebe042429d842b206a14ac8ca453ba726022a252c0bb017a02dc23a8471206640d4972852b094a450a263c055006e46842ec84c717ee097c0468891083a3ca4271914c896f03cc7de84b709a706940d19039099313cc7af44b7896e40cc23a80f5204e0a4c32a8e3900b203bc76e807501aa492439d83ef1c7203bc76e80f31f7a03d481380b7234238b42ec8055098e00bc78d8624898f0ed4904841d110e3ca225bc0f5204e0a4c0778edd00ea03cc7de80bf016e35341f1836d228213bc27b84eb20723d7c9008477039a38b407b81fd176d118671c90371c020f6c6959030875b3ef471c920102821d2c794426b88ce038c24f87f123ee1ccca1f42138b5602649f1848d113d057e0af821304d62d5482d876684d7084c0af825f0a721bbc13582bf22ca0d4c8f587b70f524c8c390927484d7084c16a815f0d162852109c21302be097c3aa826b06920b2415f8b3b0496196482b8369210109ae2bd821382be097c164821302be14ec15c825f1c7a47ac7ba8853096d084e109815f04be0b241358b550ece0ae47ba8659098e4174264861902ee0ca483d426b82be097c16482bd04d628541258f7510a62922135c2130a7249ec374815f04be134c13585cb0d8e1dc430c91c91eda2fdc75784c11f2d084e0af825f059211843b3815f04262d5415c853924f63dd432c84c720ba13241d68177212111860af825f05921184269815f057209ac2e2c32920f1134e0af82b909a6084c12f86e90592092c429870d029e057c38c8f750b89214e36382db0652516c82a44618a7249ec109815f09a60af450a8f750e3229245f98329227509ae0af876715b21184669854310c209ac5e2446182be1d9c56c846117ad09ae3df89ec8427084c135930f02be0ae466988610f7e3424429482d86a6366c3dc426b82be084c15c86ef04d608348e48b3106a61edc3d4882c84d7057c10982b9161a214c13587470f763422416c21302be2c344b588528d831b0432d8ed88d17092c341c6590dd61bbc1988eeb0f621a2c341477198e6150c62a47679706150c5ca4755960e150c5854719857a083c4164683910224a2264d12f17010bf60bb90b882bf057c17e84c910aa43d49878a2716191326669930e85fb057c17e865109a613240af82fd0d061c6429d468382be0bf434187550e33) (q (ReplayFast.packedGroup 6 0x11a49dd877f1b0d028e03380bd0145024e16d83ac81130cbc81c800b1f7a036c81b857f08d2073406a80af093e1fbc39d8089011600dc71c408981e23ca40058fbd011202ec0b5816f012502be06d9037085e02bc81840f181b640dc197903900163ef42bf8469039a035401f8175072240c40578ffb011502be04480db206e02fc20e842525da40d2005c067017e02ec05e898101e23b74813800b04be098c81280a3840e095a005c00b0e7a02ec05e80bf13023b7471c80370112036c81b80d51aba51ac0469031206a1074976400b81463ca405d80bd017e260476e8e39065e40e40e691f70e664e4409e8f5f09ee40cc0ab92330015028e03382e901e238b2044c515011202bc7cc80a31dba05bc0b98fbd1e5203c408580511c59042e0338515011202bc7cc80a31dba05cc794832f089205ac354869f1a9a41d2051c32f00ce1aac28a80af0a62154c37e8f99011205ac0758fbd02da3ca405182e905ba15ca057c067011205ac6b2408981b640dc197903908d2035418a8edd02163ef40788e39204e02bc0ab903305f613dc7af8089273e3e64230902e811300dc02c80750ed61cfc05a82b10111118607890271c72019c0e68c3508ca0614425813d1e510bee1978157206640e40d584f71ebd02be0858fbd01e20c5476e832f207211cc05782fb08c240cc005c00b206911ce06a80db206e0cbc81c8469062a3b740858fbd1c7203c48138571006e203439d82bd0111042e06d9037065e40e4234806701aa02ec0e1857f034a40bc08585710f661e0490081d6872310bc7fd889a862b019c05d8391205e042e08583148723036c81b832f207203ac7de857f01da409c71c81cd01aa02fc7af920120161df43bc873308e63f141c890330cee40c469585f720791196033869f0d5602f412f826314c240921c8ce39039a4e441c88edc865f036c81b902f1c720a3c7de859126210a3e27784b72065044e23290348127058c7cc406781263b74197903300ce073405f80bb017a02dc6a68e39093a3ef42c88985204e0a3c8d08e2d098e40c408990350aee145467944c79f7a036c81b84d3098e1cf2269c0b7017e02f44c29027057a1f32263d1f72439044e1b783f30b2201542ec8e33241238341da82d309e613a4089428f816e02fc03380bd065e40cc049849d1f7a26148138e391dba036c81b841d084a10bc1479034893b38e406d84b7206d0f1e7cc93992069024e1978067039a035407680eb1c721d541e39031009e12747168071007240ec79483f309c645340498f88893b127439744b789e612966bc8f5e893b46f4033832f01d61d541e3903101da409c71c80db206e40cc6a68677207a40ec1f9902f19d6179c945817109b2463481a43c79c7240cc0e680d5007a01c439780db206e46f490e439181da46a2197c4ef00cf036c81b80bf1a9a40e4033857f1f7a03c471c902702ae40cc8d082a787da13d4275886884d30fb4275886482af02ec05e80bf01b640dc81c857f1f7a260476e8e3901e2409c0ab903504d21074217828fa0620dbc8d08e2d0bb20fcc80e4269817602f405f80db206e15fc7de89811dba03c4813828f04be09a41318ff9204a0a9c252428f817602f405f80db206e15fc7de89811dba38e4078902708d207343e6873d23ee4684716921d078e40c42f385d907e618920abc0db206e15fc7de80f1204e02ec05e80bf13023b7471c81cd02ae4fe4a354157817a097c13482630ece3fe2033d03902ae40cc0338edd051e3ef4078800b08c240d2005ce3901e2409c00580db206e11a40e680d5065e127c3f78e2d0e761f3412f82630e410cbe06d9037017e1074217857a851f38e40d280db206e11a40e680d5017e0a3c3f8880f093e1074212842f206a40c4a1d92ec851f070c0e680db206e02ec05b8d4d23ee1ccc9c8920102820eb479481010d9a13b40ee835d1f2e34ba005c05f01b640dc23481cd01aa40f4147902701e23ef4005903506c6109424f8c8f0fe21fbc1978cc12289002e81e828f204e03c402f865f00150cbe0e691f7284d002e71c8fbd034a01d406d903708d2073406a800b23f21cbc3f691f720764e4424f8141083a3ca429d805309c60dbc936428f81b619dc81b406782ae40cc81c80db206e03b4813832f094a40d41b180eb1f7a03b48138e3900be036c81b9039039a1954147806720610a3e01e8fef083e1fc43f78c8f04821f1c660828f0722208c9964067a06a03ac7de81a501da409c71c80db206e1274812828f098e019a24ec04f01da38b413a849d0bb246a2197c0eb1f7a0694076902700be036c81b8469039a035405f84b7093e19dc20e903b207a0cbc812944f0be247dc269432fa5b2516419785f502b517c605f835f0af73bbc81844d381b640dc07690270cee40f471c8663098f179c33944b781d63ef402f80db206e11a40e687f10fda47dc25b86dd001512de0769027017e0a4c147903d204a12dc20a8031275d12de0769027051e409414984d32079055e81c84c7096e40d41ba81571dba03b48138293051e40f4812945909a7024c1538e2c82af15ec39e873302ae409c07884d31c7115ee81c84c71c7212dc81a85f1204e03c42bd45f186ea0a4c81e9459083a0ac43e6457b896e40d405780db206e11a40e680d509a61cbc39b880b0fe6511a269c1cd0af512de06d903708d2) (ReplayFast.packedGroup 6 0xdc9c887310e6a1cec3bf808b24064e8420e83c684af40cc1f3903a839b4f4c71c410b9b06498a049d037021638e404990311f7a039c00283d300ce4f4c39b87f3039a081c14790390afe209a103c00b083a10bc75c8edc839b019c049903127a61cd43bf8fbd01ce05ac4458edd03163e640d081d70afe0a3c81c40939f7a039c002806707ca38e4819809302d607347af84f3207206942bf81d70efe22a20e6c00507ca40cc6bc8e38812700141f290331c72014c7de809302520404252410ba06e00140858191a06205c61f9903a821738e4033800b02e10016033800b000a40c471c81cd1f7a042c81b8171a7a61cbc8de91c5243a40cc27b8f5f24c605c47cc410b832207347de80052062002c71c803d202e40cc085872f237a33d44b68e4a8217019c6a6810a839b064403381cd0ffa266a0e6ce39000a40c4033816b039a40dc103888b1db9081e182816b03163e6403b81a101ce019c0058e3900b200f49e98ddf0e5e1cd43bf81d709221f7414682b703cf0b3c81341cd801638e406f81e71f320734103872f0f82448425384af233240e423d9035206610749a34207800a40c471c803d00ce064403841cd800a40c471c803d02d6019c0e641e7800a40c471c803d02d6019c0c581cd9dba0734045873d0e6606449c841cd801610742158f9b19fe34ec81a4191800a40c400583052566405c81b4005800a019c25389e5206d00160e680931a9a38e40029037089640ec28980530dbe4d2a002c1912066019c1ec80051f7a0a3c78b9038800b019c0c89033115244f407183d908ce07340298093000a04a43eb818d0e6e4e4476e4005883a064481980530126019c0059233078640d4002918d00e23b7439881710e763e64045926302d6449c7af41cd81263a342898d4d0d8a44cc2e685d32025064602980931a9a320c1b683b3083a06447cc81cd035e00b408281011ebe07840f2c5b119c107861b6806710720f449478c9f206a0344231903924c614743ab8cc1080e097495841df9a9a173427a9132835f4a4402981af19050736049805306da0ecc64185611e4e024c0298c8306da32920d8c73f01be016403b841d00163fe478193890482053476e9027207a11348c682cb21c20a3405a4191812606420d7c36d17ea2544176419180a6320c03f810306da3294029812882e306140f240f1a43a010c21787c28127140c049903702e210740784171812640dc2719031060a132c03389eb1c7200f49e9872f0e6247143e284b1071e40cc00884ef09ee40e42b592251ebd03c62719031001610bc76e81251d71024e033800b0126138c078850319b6479481c8da9256627a20abd3911c7103c6049800b08f212b2049c41d0996019c6a684e31c7240c401e809301e240cc95984b10f961cdc085d39100e23b740708d49204d03c61f4847b1a39024e8188e3900163ef406f809301e2405c95940f181be00f403380710e5e1cc48e287c509620e3c819801109ee21047af4093807a019c1e983e900e240cc39887c50961019e0338fbd012640dc2cf8e67012602be81b80a387ea40ea049c00b0146019c7de80af03be019c7de81af1ebe024c6a68e39027a16847948ebb2206472a057c0671f7a002c05180af03c1028e04980671f7a002c0c68f291c7204f47af81af03ce024c0338fbd0322002c6a685a10dfe028c818804f1716115413f8e2c8147024c0338fbd030e3e6471c8591207216842bc80a3206a14741b240a39a9a019c7de809303221bfc0c68187088e3d140518e2c815f06c48174093815e024a076cd4d06e20dcc93440db89ee3802049ce2d01da036c04990311c72409c078903501060dbc8d080550bb2421c6af40f181b605ac76e8093206238e481380dd24061cf433b91a923ee40f41f985d9029a189481985e702e103b60768f5f01b605ac76e8093206238e401b848d00ce3ef46a681010e9a014c27c84f709da34bc0fe90331c02354c9ea903481db036c0b58093206238e409e8f292352138c0768c911c5903b61f98e391dba40cc07692090c4a0dbc2f38d8f206903b62ec8e2c81b7024c818903b07e640ec0058093206238e40338fbd1c5a17648e98f29027a3d7c0d781de8127024c057c0671f7a028e8db902e812738e48138edd012610bc39e87cd07ba19dc12f82631ff21c8481e4093a04e38e48fb91a11c5a024c794921d2066353433b903d272e0de41749418812704f4044cf5f243a13dc81940679c72070c90084f70386480403380a303861d547258089207206940a08f292402040406f80591a9a0eb436684ed23fa02bc76e807d009636cc03e90331a9a0bb40fe915f196609ec71f9025204e40c49598093289d02be6a6810123fa13b43668f992072037c0e1803702de02bc0428f9905da048c9bc80db033200ac0418561206a40ec79d85cf077240c206dcd4d03fa3e5c71f837b20623cec81a40af815e338c81c84e30a02140c9599386815f112467140a383861d54725808902823ca4900810101be06d49708edd285a13b441d8101006e1b3403f90331a9a0bb40fe8051182238fc65990312566097c3e78cf481130b6c0444093a3ee33d2044c1c302823ca49008c9b205d019e0dd902e801702ec033800b0126022476e8e3901da409c197903900163ef406d903701aa02bc81280a304ea38b2057c1a50afe))) (q (ReplayFast.packedGroup 6 0x109481a836f1fee40e40978fbd1a7240ba085c10b02af38e40028f29020a03e47af806701b6212a085c25f010a002c716922104cd041681b80dd000a3ca401f80671c72041481a8c8b240504160088089a06e40c444d873d0ea247dc03380051e5200fc08c80051e5203e404440ed800a3ca403384f7264a3d7a051c00b088a364c041836f210e4962008c171000a3ca40338011014613bc27b90391ebe06ac956913d0e6a055a008c011206e11e421c803d24463ef2008ce3901ba03b48198467000a3ca401f806700e21cbc8de83c30022042c7af84f3207204bc0828fbc825f001479481750afe0972082c083001604142428235205d041681e902f236e0412085c067115244f4041800b1af222347de902f207209844b2829f207a041633b902681db123470040a389de40e405183d30902002c08285a30a2a03b44a5903681db001479480670016123423480db1ebe0f7c24d857f092603b47de8edd030e364a082c481083a10e422290371dba037423480ed01b63d7a076c075000a3ca4033800b01f206ac8d392ad051a1d5c009873b110e3ef2051ce3909de0f4c0028f290072019c7cc80a3083a10e4222903701b63b7406e8f5f02e6042c04540a390720dbc00585a323c611248d793a307660ec437e903700aa4e141118c0c8087167c256403d9c7200f481980051e52037c021872f0e6a46f43bf80a302d605d476e8f7b27ae14ac81892b31c9633d2051c479001612b403385790b1a075c0d290388087037c0028f29007211e4033800b00e20f4c255403d800a3ca40338f9901f605b40d08e390072037c021877d0ef61ccc8e3807102b200f49594043a06638e406f80051e5200e47cc81a102da11e4033800b03ae15e425483d307de01c4818872f0e6646f48e2804324c633d47af81bd1c95010e0058d3b0086409c14f902e8087001479480fb03421da40ac8515001634ec021903d0146451c81940a3834201dc02f8475025d010e156902e807b145488b403b88aa0ec201bd3d31a8a3fba002c043000a353401d803d01da00dc818805309c60db40d78c8326ba04142ac864d03ca4fba01bc00b000a38e401e8edd006e035c03a80590076028c81b859f0b1a11ec7de9039034a063481a846f06c210ac0b78f9900fe058c3808743036207020b1d0350086100c28a8163036e40ba0d8d437051a0ac40699015204d05be0b78f3a831b00ec089cd4d207609a416d88e8814700ec71c80a308d21a2a076c03b015f0fb481d403d801600140218d4d1d0e3ae4328803d115640da01ec0050a02001400580431d7215647438e391a9a00f481880a308d240e42c79124807b00f400580431d721074025803b06da0f940d783b7005a04040818f5f1f3207840ef9462807b001400580431d723a1c328803b1c72353408988ab207240dc23480a32062138c648903a8077001471c857900ce353481980af007a40dc700846701c6028c81884e301da1074135849f0bce1fc4399903b272200ec76e8ff908aa15642ec91510c4d044e2c4858f198903b6051903101c6010c002857900ce002c6c9935d1dba0dbc9c890350e6e1094a29403d815e00f4818804327ae3b742718053000a163481c859f1f7a165c0338f090e5604a421c8f99276a40d40b7851d133d00f6002859f1f7a163471c80df1c9640cc03383d7007a01c439791bd19e902be81980af1c72119c0c880a3808600142bc8067040e4f4c6a28862808700142bc806702d6010c76e818d03163ef47cc81a1014640c4076903701ce075c3be8733039903b6051903100863b740c68fbd03163e640d0800502d615e4033800b1a9a38e401e80df03ae1df4399807107a64acc23d84ab08a222aa051c0431dba06347de818b1f320684025816b000a002c051844d059638e42bc80671a9a037c0eb877f01da3fe412090270ff222aa076cc87089a3534a0f82750b16409c8128e4b2775028e0218edd031a3ef40c58f99034201dc0b580050af2019c81b80e703ae1df43c087330fe6028c819805f08ce32b471c8e01007603b415a8ff905a2409a051ce3900863b740c68fbd03163e640d080050af2019c0b5903701ce075c3c087f30efa1ccc2ad800b1a9a028c01d8ff91716454407682d123520f9c69040ed883a1114089849e81470db40218edd031a3ef40c58f99034200142bc806702d640dc07381d70efe012c03e83d301da40ec271858f24124d7464881df01fe06c40194043800a05ac2bc8043206238e40518fbd051e3e6403f82dd206e09741e98e0106da3294904425d81ae019c9c8825d0e6a40e43bf84f085bb010c81880051a9a138c1f788ab08960ec42ea85db20250b2e1f19218851f028c04280050ab63722076d2c909de3802051ce39006e010c818805302d6001403381851f32028c7af874d23c6167c81b80ed01b6024c20e8425083240d2051c067034e028c2ca903924c61d5c8e3939f0a2a147488b9034814703f40d3806719be40dc71c803701ae1ce4901808b206a10741b791d88087010c06b8e38808700141478f5f00860dfc0b5857900ce002c71c888b206e167c7de80a320150a3e021837f000a05ac2bc8067001613cc81c8e39111640dc2cf8fbd034a075c051c77d0ef61ccc39d939101164acc81d841d08f64912049d39101ae3362002c0930146001212ec0e700ce) (q (ReplayFast.packedGroup 6 0xb0c32086b127962dfa033cc4b255e04d2032cc4f11f63132024c049177d017e0af91148093012459b905b189901265bf834102be19140249299189d012615f825f02be0ca41648d711179010e31c864515e9004631f824b05aa3baa002c0110cf6142c11180050d923a8c2d88d1b1ea60aac1cc82bb0dea010c26283cb196e32bc27683bf06a22c82021cdb925d100f6698911d00250046008850b0085004600881770025004600882c88027424474f824120450046285864f2382489c2d88ddd0017088c96b8f0a800b020403e80050c9e0a22002c07d010249c403688e48007000c05780128007001481c8003206238e400980111f7a019c00580ed227a1cd49e9903708f60592002c4ef0025000e0028f291c7201640098003206a019c005903b029a40f4238803d206e038c27784f720723d7c07680f903561d5c8f38f1f1a021cec1468293204a409c163825f04e651ac76e404384464b5a01ec013001611ec2558d4d0016004c23d80111f7a112c2c940378f92012408e4013806e00447de91c3002500de7009037006e000c81a903324661f5c39b80051e52019c91b8e3880273d7c8198003206a001479480671c7200e4009803d2465004e0028f291c7200e40098f5f01f2000c81a903306c611b402f80111f7a01ec03383d31c0240ec0b3903d011240e40d5888d19ba1d5c3ae81eb19821f5c20283c9256219948d380e101ae409c76e82731e01004e0028f291ebe000c81a903308da019c00990311c724acc0238cf5007b1f4c3eb913d0e6e019495640139ebe004c81b841d00223ef41f78d4680271074001903500223ef40058425083e3b74818804f2786496420b816b1f32004c01bc0e31c71004e0d380051e5203e481980111f7a000c81a80130eae479c8e38a0d02b20a3428e903903662604245903d05260a5c81382732049004e0d380051e52019c95640118836004400990370afe039c001903508de069403d80051e52019c01b8cad02d605b47cc8013206e039c0019035002211bc0d2807b000a3ca40338d6b00fe3d7a01bc01300863b7401b9031009e00f403e800b051a01c47af80a30162029c81e82930126409a058c01320663804001903506c647dc00981dd206d029e1b68c9f09121b243008d2709f63a92051c01300863b7401b9031009e01f400890370afe039c0d2856300060014794806700161df40eb81d902d605b415b809b08a63e64813827304f60424699891725f614ba038c28d001601c40f34093851a004c0218edd00160a5c8128273059901c60028f2901f2004400990370afe039c0d28067056e07643be91e7111900de0098011206e15fc001903500ce00da01ec011002640dc2bf8003206a019c01e9031006f00dc71c403d84ae0f4c0c88003206a0d8c0088013206e15fc073846f083e127c3f891f703b9004e009803d20664acc049403d80e2000c81a801108de069403d84f701da3d7c89e805b007a02d2049c071002206940019035007a4fdc506408b88a2324c8c8407f81f2469a038c0a7000a3ca40099031008e000c81a806700e23d7c71c84f720664acc06d4071800a3ca49758e39227a1cd48f3877d014e0a340028f29002640c40238011034a019c005807125660f4c23d84af0af2024c0ec4013802206940028f2900ce004c03f8f5f25d6479c3be808b051a029c051408b802201fc7af80051e5203e4001903508de069403d8067007a469a03fc0b11f3201fc28a919480ff13dc81980b11f32070c03f8003206a022c71c80df00b20f4c009801108de069403d806722b249242bc8cc120561074253407f821206d403f800500160a34069847f207a0a4c14b9027205e409491a875b25f102c671c80df000a3ca402c8013000640d4008846f034a01ec033851d22121dac21080b50ef20a34051c1d501270acc69690268117022c7cc807f012606d471c8003206a00440028f2900ce002c02c803901be01c439791bd021e0a34069847b246640ca049c0051e52019c7af8e390072037c038887f0e5d022e0088003206a0014794851d200238e2009c0051e5205ac0ba93d71db9004681c84ef0022380481c80130113002c23e88888023004481c4043800a3ca40ba8088807b037c71c401189de40cc0019035000a0044794401389de40cc0019035000a3ca41e9801189e648cc0458f5e8007044c0098edd00063ef40028f2902ea02240089031008e019c01e841d1c724acc0494013808610fc009408ba27e4baa021c01300063ef401e83e927b1000e00580031dba004c23c843f0085004e81b80112062019c009872f0399004e0089031237a471490e903309de03b481c4003810a01d40028f2900ce002c71c80d7011605cc7cc800309020dd427784f7002640e47af828d01f206ac8d38477207a4e5c81d40039c72004481880051e52019c81992b300061cbc8de91c519ea02c472592ad0991022e71c80d7000a3ca40089031008e019c005808908f2167c04592b301261074256408b8112001479480112062011c9f984ef083a40e40458d8301d9004605180111db903ee00f841481b70524038408981f646a407d90271c7202240858055000a3ca408280f91ebe019c2ec80db1096097c131877081f70014794810501f23d7c06d815704be38e404480051e52041407d8f99206e00fc0338093083a) (ReplayFast.packedGroup 6 0x1e0c333807b22623aec12982390882485414880fd23be02a42318ca8863b0934374864f04324ad218ac5010a06141416d85e708020bdc0b48309060e199c3b2878304a60a448959265226216d411c92a110de07c40564305803a28e217dca931ce10b8e26282e314d6100430542f5849a353a16fd1fd221d0b7646a9359073a3a5a168ceab0e26004a166d3830e260a12165c0bd24dd027604d871d01390aee2ec893e856f126428d4299857a3e32036c29900d90ad610c82ec85670b6c8b483f11c6d0ac630c93c0852f0d0c64c893085270af40e5c293132a26ac0e589b0852728949b18a1c83a74a540e9417b868219243cb817b26c90a2e10787b70f7220943c49281255109ae4e989c5058609ac376828b139e098c32c867d1fd2210c10690f5239235f44dc426b938a0a2c4e789d30c760b0c1358289098509ae1358263051f14140af428b851609ac012828f1392151424b864304c618649df82c91eb627144d48bd2851f0a2c1318619113216c4855836b0d0202bc670428b93a209ac01282630a16079c24c828b1392190c85e428b84d60094131828b0a16079c24c8567139613042b1865b0aa614bc4e983f90b5d0a2e135802504c60a2c28581e685171af424c8b730dd61602144c6b1192909ce30f8aae84d71424131426984a6093416442678a9235fa131c9d311f62752130c647104a15241c584d51349097616181b4842708441454207834e02a20f3c9f1040e26b432c81e7137a077c4eb41e78cb2081c4d682bd03ce3e144228825278a05bc10989ef0c320b242e24213840e26b47c28845233e3bc44e342078c72079c4eb82c3042605bc32c82068427084c4eb82c30c72079c30c89ef0cae19f44238831105626f412bc2192391084e4eb82c30c72079c10989ef0cae0bf433e8847106220ac19489bc8427275c161863903ce084c32a93bf02de081e7f4867d041a210c87a91c9040d084e32c82c30c72079c85c867d108643d419482079eca26f20f5c7e102d1036e31f80da83cf23ec4f94065865201920f2cc310b6233a20f0c64d12e1077e35f8a4081e30f5407841c9822e07220d8c341036107662dc893883af00a43cf41d5836e47b20e6c639085907062ac90f2837f0cec19c41b58c86329a0d8c6451b4506be31c8d62832318ec517418d8d8e0b6c1948f6d2392048c1fd840102e742b4659416f82de2ea20b8c007091d05be5b58beb0676303c0b6c6590f79059e3428ed881271fd4400809282cb3784944841f17d1058e11f800282b325ec18490de82af167c733413d9ee2397c09e8f34829b3cb41a087230f6d04be0bb92d715ba408c11d90528113352c1be405f8762205c96b90d8804b2d6402f8089172e00945c8910515660e94322810fa532140c0af402581122e5c669885d0e4e009432c8b948113142c02fc05f172e043c0af80890446086455983a5264d017e02f8b69025e2acc15e814d1726273403782470f1a21345ac831d172905365b489cd00de022430c812f15660af41648e5e829318649df412f96b2017c0448b690586273403782470f1a497442687bb126228fc1ce8b750c8640b202fc20d0112088c5ac8b972392017c2e58b92821f14145cb8b69025e2e4c35c86d110ba4974044910504462d64559820d0572043c123412f825e14145cb8089120e088c1068cd310ba497488282db043a08545ac8ab3128e0ae479f800f048d04be282812e8227394c3728e5e81132e44044814900be044a044cb69139a01bc5ac8b91172e334c42b885f01121d840a6837f070e2dd40a18115024a50ac0a2414d972e1adc4aa8b9481132e44024815f01124b1a0a4cb5916d20ca40a49379139a078ca15933e82930ca45b48b9100920e244e6806f1cc604d619486c705b6100417a8cee80bf2e5432c813517222d641618149172a16ac31d8fe90cfa08344228825233e017c2e1834306fe28fc2d680c916ea4f7c0244149874a04d402f8b90826b18649df8ab316b22c2c82d8b94825f008c5cb405f96162d64161805f172e1aec416405f8a0a017a08ec3491cc1017e5ac82c30c821ac402f4113961624f45c9410f80de2732085c65b1dad04267f88feb07ae38a2082c815105503b637786eb1451039e60a8bf12452391a071d2db0bbd0386771823d1bb5036e12587da81a716cc2f140b5a6623982058c6590ac2194410940af85be25447e540a784961a0c78840a583323c94045c0ef0115028e9fd8dfc81132be431c86430c8230dc31c864118a202243758cd310ae1fd440080930c72190463288570fea158437580a3022a134426b84b306fe4d3444290a308f2103c843857505d602948ad88ba8147473c0e188610f7e18e432086ed06ae2f6a049c4b508850226320863928523144375809319a6215c3fa84d10d1a0222049c641022e43da044c6390c821bb454a8bdb038e369a03fc6b9151e17b2036c3c50bd21c7c3ea40678ab24542032c50b05b634bc10b86d722d201941088fb11b5a019c7fe8edb1b5604dc53582a9037e296a033d1691a5e084410b8dad05b61b5c7d88d070d8e3d2c4fb8883120a13dc97390a302ee33c425390b10e2e42da032c525252101265df804915c2019c03283291a0e31240af806c80e30d9c9c290a900aa32e2033cb3700ca012457080711892193c10c938500cd01c60af8bbf00db))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec0bd4103a2ee00bc081911f239e104a0d6c0cd0c2906760a58ec700ea01e465d8131033a1e4c1a481d5257a1b1c534419d8296067207fc13101fe36ec0aec0f1029601dc03a8eca81ff04c46e940bb8262052c03b807502ba02ec0dc81b3037a3b3c07f81991d8a3b042d18ecd0a1610ec6e58d791da10576098814b09061b1403d807519923b3c8bb91ed099a00b4356857700ea01ec03c8ee701a2122c243923d02ba242a0cec07500f23b920aecd6f04663b7a098c131029605742aa807301fe066c7678569081e06720aec0730dd24434328940302ba375c0d6852d081e421c36c8b1303fa0e6a0d6c07b00ea3bea0cec2eb210d052e04c81318262052a0bdd1950b461b1474984ff1cd2033c17c414b80ee01ec03c892512ee371441f87b123460092098c13100ee01ec03a80791b6a1f9490f808d121a468c496413180ee01ec03c891d12ae371441f87b12346240a078cdd31baa45da073c8c30d7e474206ec8fd1eb2239a065c0cb049d02ce9438dc4811b01ec03a80791b6a370c6e2405b9b8a2642027c027005e38dc757404585b60b7c18c89e6807f011432486cf007e334c42b88250abe04948c4820d202100fe35b803f009e38ac52a404f99a621843df86b7007e27b47158a42808b0114846825f24ed01160af8649253100fe10783450c924dec2a38cd310ae218441287bf26ae2f5c0bd8858806b00d4097850103c500d605b832b006a04bc05b850101cd00d601f8035025e140c05b8d230a0201140b784bf009e008c3238c84808b140c2808ed3025e097c2538fd900b63f5402291d31fa5016e67b836d1ced013e0118bf0807f02dc281812f0a020cac0f180e71e2600d4769804f1faa016c7eb8363007e097c2538fd901ba1094046873d23ee3d1c0ee405b816e140c097850100b6039c0f1832b006a013c7ea8ed309963a2c7e980f11eee3f6202dc32b0b0632d4701404f825e14040f18503016e097c27b84ef1bd2013c66d91871fa1013e7eb8f511fb606ac789805b1da600fc0278fd901ba052c212828d011a1cf48f392ad23fe3dca027cf0f1e263f647ed8ed31f2602cc7eb4035825e140c05b804f1d7637dc09884e30a02039c67b8034826302dc195404f816e0cac280812f0a0602dc0f1804f01ce00d467b8e1b01de336a027c1e300fa4e2c65a93d7009e364c01980bb230e0db409c8de70bd6079a097c4b9024a04c42af819b0132140c2808505016e0cac782912d0802067409783771d260bba0c3c6bf035d04c609280b70a0604c405b855f0a0a0cac28083491b1a06740c386510132473c6178c8d12764af20cec5050a021c340e24187816e157c282832b09724ecc2808503076a04bc7248c2f28d238b2098c55f0a0a008c195850109724ecc1bf883b097a0e7c1b69111026206749778c8d10e206b41a785eb006904c604281871bce079c4fc8a171422151435884931c4a4b12073c02305f502de28180b701ce04c428282db0d9a12e40e982752505074e0e9827c82b74b9c1bd825502b509f605b80e70262141416d827525a2169c280827d03c60834313831d1fb909f625c86cd05b604c407380b70a0a09d4941850103c64b446aa837903fa37d42d3820d05d612f42c18627063a04247f9816f11f2256c91442758c4e0daa05bc0e7042e09d405b827f19f502de14884b905b609d48f486cd01ce04c428283b5016e139c090831305d609f434e431d85f624dc546895a816f12e416d827523d20a4407386cd0dfa02dc09083139f2e0bac0608313236a0c7a05bc2750d9a0b6c2a8855f0a7212e48f48131076a140414892d10b4e039c0fe820d063a297c89b80b727f612a419384f71c1205bc47c88ff1bc50c763668137084646b4193429189720b6c13a91e901ce04c4148855d203a12e4366813101ce09d416d91e925a217cc148855d0abe15441978557063a17cc177830d03c6296c8a191e50a5225ec0f3432f83fa014417582cf1bf10a4616d827525a217cc07384b90522139c21382eb059f4fec84d429184ea039c25c81311c920b6c8f483b5224a09fe28285010e1909d613a850502621a84366840104fe0c1c0b4427f8c56184a13ac00f0dee1ba407382f709720ef41e683cf02d209fc28084e70ce244c427b824f1a2a1d943f184010fbe08e4183846f01fa2d9c3c1866704ea223c2708253242a477a13fc1690972039c37b8e490dea04c41da827f08ba350c189427f8972039c37b8e4902620ed435082db1c6e08445b382eb01322972073c50301cd04be2df93b281cf0b6c17981310a0a0b6c36684b905221bd432892d1065e039c8b7812f0c4216ec00f8c7d0a02129c328944323ae14a413f8519002504be14882db0dea43f421340e7865e039c09786111ace34c415082ce825f04c4282862a81cf04c416d82910dea4b4436685050ca20cbc31086fd024a05dc0c1812f0bc2089496b8ef526ee39b4073432f85b60a4437a92d10ca204c428286cd0972352c73b84f70bfa0c74193885102424fec722862703060f4467e812e863b352c8b7860b0b750c1686b90e507b63a72148c4e305220dac0e985010a0a1b3425c8305062b1c3467d4305860a15ca160c401058205a2148c505268904c616d912b05b604c4968864f04322a7c603413188020c5416d831d02d20c1c184824d05ee04c4895876516ce) (ReplayFast.packedGroup 6 0xca40ac805901e3161494c40ef819e11ec088409d8246371c79081950ac2166a04dc01b003a4fec0db92d502c21554567859f2621018616d8061036e026c00d804d1b8e058204dc061036e4b8423d93fb1a7e03ac19482db2432113c21f91891e3200b4045809909de356a045c72d0b62087a030c47b27f60c1c69f80eb05b60184045809b00960bac33c872d054a027204dc2db065211ec075830700c2022c9fd8423006601348c4408b88f634fc0758329003a147c90c808b089e37bc04d8745262101869fd8d3f1ef218042fb80ef24321cb422780610137075c0cb809a81df013469840eb82d2199c5b3830904a61d9406e8239034e463c05440dda472467422080a8819f03bc07a80cf015702ac0b440cf819e34fc16d8ccb09ee4f42067cd3f05b6499a03dc0cf01ba1b3469f840100f64fec17182db045a18143058033280e43fc94d40dd8d9a34fc200807b27f60b8c16d8e1509f651547cb82ec80f70b6c887807b063d033e7108401019e037431283d1018a039e0f291c881bb388420082db0bf617fc27d8e14819f388420086cd05b618a431585b11e7e17fc15a922b22e60b249fd8eb1194a0c3c82640cb8e1e0b3205dc105259902ce718918523e23c0c7a740939a1e1be49c2408d857a0b0c560407b89f6182a03cd22704a218a203bc47b054d01d635f88f680e70b2468f405b8cb22a7202cc05b1406286402c8e2513c60b0c70b80b71385016e50c89e304d61acc02d86392685016e02c85490a9627e44d3839d0162285a02cc26b13c626dc4f687b70f52467c50c904b11421a4c9d540378d6633b2010c0930fee20646d7400f8d662c74358894902de00845d786b102de1acc58e800f05b62b5415c82c926b618a46c24021801e0b6c2fe8a0b246217941cf85cd09ba36e4314400d80ba0164122400180b600040108001006e01dc03c8cd310ae1ea4006405b8002016c4bf8cd310ae1e5c098910511b901a631c881e80b7000403d80791236334a01bc07b00f200dc42b919f01fd00de66980008043334c6cf8d98800300dc03d807900021e5441780fe800300dc0108001118e0d1403a80790c8a0af41364037800200dc02d80690a12235a034c001006e008403b80791b3a1dbc90f91a31189008601088b9000222d401bc2b900ea01e4322814c80131ac44b14001804201ec03c8001001222fc0598036801301dc03d80790a8e00246ce87730ede20d490f8dc5001b468c486400980f623f4496833f10e9000603d80790012371441f883d106a1ddc3d887eb001a00dc0008068806f008403b8079116e468c45c400d801a016c01080cb123a3a44492400d80f601e46e2883f0f62016c01080cb00ee468c0128e911205002602d8021019601dc03c88bf121a24b44bb91a30f5a1fa4288894300123a444ab400980f601d42a690b2800318e40068009000201dc03d807500f20d0c2a684351c4610cc46c818102fe12540e38037072501a602d808d0a12249202dc0211182016c2a3854b12fa14044b3405b92660084460834300ee01d403c806911c606c43cd877500b501a64c88933004223041a1807b00f218e403488db10cd01a6499807b00f20084460834311b2260c31c807700ea1acc34389670c6a20fc27287771cf5016e0bf81c7116500860348795105e008403d807900b501a6010806911c602ec49940698042244c03987ad106a01a44ac839d130636644c84069804224cc0348073243e0cec28089670d6615249d24073926601dc03c91a280d300844be893300ee01e445981d122da244a010c50900d20ca4034802100ee01ec03a8ef901e23eba034c02100d201ec03a8079069201cc06788c520be3bec15f907d053645d2067c069004201cc03b807500f2468c3d6874701ba06c406740dd8ac601dc03c91a30f5e201c3d6874700f602ec46b8523237e234205dc07500f206c2039c07700f6231c47e892511d60cf491787af0f62201c440852322ba24842b191be804301a403b80210ac601cc05d88c711fa23ac19e922f115a457205dc0730042158c034807700ea01e406780bb01b9033e03b807901ce2312039c0cf00420b4c363824f00e601dc03a8f6d023e0ca416d91c91d924b9c4a8915e819f0084169807700f2033c1948f9e819f01dc03c83491f41008603c80cf01d6008403a8ee903163db41a49060819f01a403b8079019e235c46388c523461ea43db94331125033e03d807500f2033c47e81b10f2a43d44178ec31219033e03480cf00ee01e419e83350f521edc3d688350e8e1ec408180fb026301d403c81b11259040e03d80790afa0d5407fcdc5125903ee03d80790c7e18d434386f081e3062c7b640eb804201a491d80f10a5a1b1471d402180d2008412c825b01a200c49214021804201e403b8fa91d8e01a48cc82c91f4619dc7ce402180ee01e47d280210dbe3e9a010c0690041033e03b807500f2249401288d70177468c3d687470361008624286551d8e093c03b807900423e8c05d857f1f2203ac8b0844701f6027a05dc07700f601e4492802511ae25dc8d1863f250e18ca034c069029602ec767807500f601e47738efb19963d82034c131029602ec03a807b00f23b9c0688ecf019e01a205dc13101760344067834d02ba067205dc0bb0262052c07f8ec7035a05ec95e9279020505ee03c80751d8e)) (q (ReplayFast.packedGroup 6 0x34bc200800b004e21dc8b480451ba2013c0288193008e0b6c15a80990596001a027c0510326129c023c59d115633148f74045808e013c023800b004e14240224047a2d2014c04280471a5e0144005802710ee100416d86cd00aa015c69684a708b2428c843847902b5015e36682db07f605ca02ac1e508b2129a029c0470016009c43b8053000e341c70582931f01001e02991690016009c43b84011b0234b47c0901f0526189422c82b3000d014e0278027001621dc8b4859d008a304c2878170809f1004005802710ee34bc45585d71b01011e005802710ee100405e80d1008e0b2c4558c930956002c01388770b3a100416d8e5b2226143c022404781a202f4005802710ee12bc06880bd0016009c43b84011156324c255800b004e21dc2ce8401029e0634022c62b1b01002e023802705b6002c36580450b62013c1948309061a4c0c0b485d91e7e31f41118053201e13747d6839d014619e434882e080a7011400580270d96011c027830d05b24c0a027c5b10d960b6c2008f3f22d20b6c63e84dd1f5a34bc65285d9059d011600586cb008e009c16d8045009e015420082f100a604047a584dd0d5a0fac58d405580aa0112027c04f00ab0ca4315404f80aa1b2c16d840118fa0aec2f7804f1cfa017401940458016009c02382db03b201143658f0d18fa01ec186933b2412015c03580a880af1a9c16d805680f7482417740458a0a04d2005c2db008a0bcc16d800b0c4a0dac023809b062224fc05b80550c4a0dac03d409ba2d20116005862506d6011c16d809b0636011204dc00b0c4a011c04d81bb061246d48d4409b85b60c94023800b0c4a0dac16d8311008b31f4904400b808e026c04e8045061a02fc175800a817f026c023809d008a0c341b582db24620b248fe85d31a61011668382c901361004023809d20f2413411185d30d9a011204ec0270652304c7078e5902023db204dc6290bb2472202bd00905e5011e0238329013a18a404e8057008e0ca401382db0d96026c8c480bf27a208b42f9805305b618ac87e8169226640a205fc3290d960c1c31587a50b62463c30b409b8592026c013804700ae027406282db1b4a1b2c19480bf18fa3d2c11180a30cf239f41b482e0817f0b6c3518609017e4f42062c0530d960ca416480c5193a4d8409482230b6244cc8268268818b014c36582db0242137405f832727f6182458d40bf8d960b6c19685f3277a1ab2056c2fb039600fc49b409d80ae0b6c04e86cb06d631f4179805309c6518a054cc7d277e46247a58e771456194454f409d80ae0b6c04e84e305e5027602b8047004e0b6c78186cd06d602a4193823301860272054cf0305b64fec04ec2f306521b3428982db00a636b427f858f1e96396c8a7409b80ae054a03bcc890465015e366804706520b6c02b908300ee174c04d8077013a4fec69e409d80ae01dc2e982db064e494c061816919d1026e1b586ac80ef0b6c02b8047065209d449f805500ee01ee25c8cb280ef0b6c13a806b816e24fa02bc055008e0ca416d805700d63c34677406b80ae011c01380b700aa0ca410f862b03b1017602a80290aca087c3288b0280af174c01385d9267608bc3068057018a19ba02bc0470ba6009c2ec933b060e05a42e98ce8808f0b6c02386cb1c2a0c849fd82ed045a1b2c20082db068e015c0f28e8c80af0b6c5b2804e808f0b6c88782db05da0b6c8c086cd0645009e27b8057008e0db436682db00ba009c03593fb1c7e2d8c019406b808e0db416d86cd00ae13dc03583d100ba01da013c6cd05b6009c035c0d10f4a0f3ca07402786da01748d8801b004e0b6c1e885b11d1a02dc04592c280bb1b3416d840103d60c9c3d280ea80af011c1b686cd05b60074014802d00ae1a842dc82051b6607fc1e88cef01a202fc3d280b7058e0c9419483a280af13dc0168029003a0db436682db00ae3d041db895105ea506202bc4ef005a0db426c84e30d5a0bbc0eb816916ce45c433382531a2a332c05480570eda0ab4726404780ba00c416d802b003e011c0b483791f61011e02e8379003e00ac01882db008e01862008fb0808f00041ae802f005600c416d830b060e0c246a583fd0f1e1d943c191710cce332c3d292a10472094c05693bd034e03f40f882eb01521d6411a804705ae1c6c09d927e80bb026c665807b01360c24183806105b60bdc3d283d10bce13ac277809d01d617ec934860720a20a947c78e9900ba06ac182405d80ba0c14873906b08ee19ac3c28cd7227a34040358132813b026c3d284ef09d60f442f3807b06120c1c03082db05ee027415394190c0e0a940678cf921123a1411f9046819f0f6c6f68e431d3a3d9c0d584691d3e0a54727866b03e2335c4378d011c2603a43c98e5e813b1d943338b6704a60dac06e834b040e08e204dc6cd05b613dc2758327013605a403b409b87a205a4068866c80c301ec23d8d3f01d6018403bc2db09ee506430293d080c3033c67c80cf08f64fec03d8d3f01d60b6c030809b013a06dc03b80ef011600b42dc92cf25a903be6498dd6813b026c03d847b27f60c2469f80eb05b601dc1758f5d283101de03d847b01d601da04dc07b08f603ac04d8077860e0b6c03b8d30813703bc03d80cf05b611ec030809b013a325c075832905d6085c50d807709d613bc2738cc70a5e144c455863701eb) (q (ReplayFast.packedGroup 6 0x17cc312400f8592001c14c8007001e05bc00c820f002e1b1c00582db05ee400c729801306463da48c082a907f617e42f385ff069a46ac028907b20e6067c78394448027003c003816f0032083c8018bf71d5e005c66584010f4a004c363800b05b60c5c0dd8d27000636ec156905503e2009c651907b05ee41cc73e806d1c7e0d7c83840278c4a002a00cc01719961e94003800f002605bc36382db05ee2aec5558027041a2fdc00c8d090f6e1ee4412878926ae090c11083230376349c6dd828d055a415483d945d03e21e4466b822910b6179c1e89072804f001c56582f08033001c14c4017801e1b1c16d8b2d063d004e014801900fa4fec4659271043e3bca007c00705920a6400793fb20dd003e0038299059235cc073400b800e00f4106836b001e002c0098027043205bc3208e1f11fe4dec00b918b1232291c5d5854b05662e8a009c00700260b0c007800b03ce334c68588610f7e24c45324013801e001c01e8013007a0bac00381e705920a6402b400b801e001c005804705323dd45d64047801e001c005803d0027083410c816f0c82011a005c00f0d9e00f400580070586004c8b49079004e014408f925719fa49e410891b524fa497c14e88f30121004e00786cf007a002c2ad836b05d6014c01e82eb000e0b0c02b81e6801f001c0078013009e0b0c5d7404f801e00f4009800b000e079c02782eb00aa015e09e8309061a476a02ac55b06d6014e1648f2f04f61bfc2d08d7a809f41e400bd279236a426a009c03d06d6001c363832918263db4373802700a2047ca0282111b5a391400982fc801f003c003801714cd003e003803d041a079c0b58017175e0b0c1a181c706b6013c3db87b90f7e05bc3cb87890432090c12382c9004e2b54110800f05d6191413786f102fa3cc2027c0070c82079c0b58017175e071c1a182c3129200f41b5820d0096152c1ad85390a822ff43db8c05097620948838b47044a0acc01340178652304c00b404b8c821ac41618296808f25845d6404583ce078c7288062807b011c16d804505e6001c01e804f009608aca2182330ca2484a027c03d05b6011417980b71fbd00f60038047008a472416d8da5155e05bc01e8f030096088411586510a3205dc02f90d9106618ba025c5191e1500f6023836b000e012c353869b0a323c2c08d803c8097011416d8dc721fa0dac7d8404786d60b6c02282f321fa011c6e38eb51f621b2c116815505c1011e02291c9008e02dc2894047800e01148e493bf02de1904023818306d61b2c280865105b60bcc4ce92b9009604a40808107009e1c7469882a32735013e95c875b19fa49e45ce8f23064d011e47f8baf058622c447740459a5e001c16482991a620c1c83f402785920a6483c4017800e0ca40f381e31ca23f72009c0070a31002e1b585130d9a12e405b885111e24022003c0270016001c1948017008a011c175804f1156167402a8053271e18a477a85970b3e163416d817700ae01740c18cd30192047c42b87f50d9a37cc8df9177119a029413c80d10c5a34c4009823319e208148508e0480bb05dc31492d70025015e3298223209a2b72029cef508a210f472d910300a62d7c669885521ea015c1968d3080af05dc6f5862d20362bf202ac045000e011c00b804f11563bd42c682eb0652002c01380570942014c02e806b00aa1842035c6031a610176365933b1b9a183202bc6cb008a001c0238017009e22ac31b8ef50b3e0bac08a83290016009c16d80570d5a136c2599007259e017431582230c9e1a4402c904d014641147e682e11c3219e46de8a81038e2f1a02ec04f008a011c3658027000e0ca417580171156015c99d8dcf0c19015e77a85b90b6e16c4329862b0cd247ec33c8df70505013e003804705d60ca400580270a5218ac9a282230c9e41341648e56808f011400b80070016009c16d8047009e22ac2948ccd11a616c41648e571eb6017437f85a100ad01762cc8057a3fa2382027c047000e013c194800b004e01ac31580270016005c027804700d61bf437c8637000e0ca4366820d008a14a40ec858d0b3e3bd48338057021235ec23f8dcf267619bc35385a7017a50f42558c930382017450d895b0a6a4a62035c5b10bae4cec2948dcf09bd011e00580070652005c366804f008a009c16d8047043a085431485290b1a22ac66785d118223df48fe93fb00ee0c9a023c017001614040038329009e011401382db0c4e14a4455859f0b2e18dc035807b003a07fc02392cf1af6286c07a407b800e013c00b800b004e0ca431385290b2e167c035821f20862fdc084804511563bd431b85010d9a0b6c02e8a991aaa13b450d897b01e1017602e805880d70114003804f002e002c01383290c4e14a445586370b3e140436682db0422194413b828102ee37cc54c8d7b00be18b4076920f253101768268f350282397a02bc6110c1a01561868a5a809f001c1949188808b005c00580270f32163434c86a3199e0b0427f4017800e0ca400580170d461bdc2898851016e139c0f182eb009e0b5a00bc0070652002c01382db0a26214405b92d103c601140278109002e129c029c45b0c55013e17d822301590116289885103c60bac0a184a70a52005c2e780ac800f002c0138877000e055c70d40079a5e45a4028800b004e10040228dd100fa001c0f28056800f) (ReplayFast.packedGroup 6 0x21e04182c9002e0244046809b1582237c5268bb3010e125440481db014232f204dc08d01060b2400b809101361eac2e587bb0e4e2b6c8168c268137005c30c8509094e508484740838592004c05180130106026c73f85011495026e046809101061934164800b01360a3c2878a2d1442416c3608c68813718649a7850920f20bac04d40838592004c04180a397a2023400b89d9013b01bc08940838592002c009809d01464134041832b1ae1028e32682c901462b7c2e583a906ce2bb2051c2b927fe36143728d70813b1acc04e8a231dc24bda04ec6b31dc2485a041d3ff15e1004e051809100263b8494c40138026028c04e80a900ca354404140a98a6a02962818064813b1bac05186b70046334c0058857013a38ac28180ac8027028c052801314f5029605280912531029605180910dd61adc3c3864515ad028e05186410149028e0489299014a334c42b88250146060c106935714e5028e01180a519a6215c0518651015243bc056c09115124eb462240a98a1a002a052d105150a2e2466988610f7e2f2c7178a048147008c8828cd310c21efc0518b89150a316c7ab8bca8147002c0488641021d02762818a208137057c0fa878a81073b8404182bd12ea042c6344091947a2d5c19f8a4c810723ec57740818a06002a03fc65918b101f632c8ba080f7026432884a30822102c6c88cfd03f501de19d934080db15543288099081e0e5422f404580b2005c005806f0239005e00b850900160112010c56700410116036807700fa2c4403d8a47174e2d441d58ba509821ba41a48017008a1b0c0f381e31ca2387411e82411f7e3a9c7e4407d869201ec0f381e31ca23eda03bc06d00f6291c5d388ff00ee05bc2a3820d1bca2eb203bc06d174e01ec5238b111232011400b80770c3216c40718b5107562e9437484c11f86399203dc06d002e01ec0af804f00da2c4435f8ba7008a005c03e814902de2eb403b85c080fb2d4435986bf15762254322920b19860e342b18147025a2e92039c7bf001101b600b804500e601fc040807d00da485c566814902de01dc0418c0a8103005c3598505009101ce03e8045002e079c0e8808100e614140af8c8102924a4a039c07f03ce074404083550f6a43d403e8f650122078c0e88a6515a6151c4af82bf00e5024603f81e703a202041aa87b521ea39747b285670ac62dbc60182c5074d02060408894810729b47b24081802e01140a4816f0676079c0e8807705860d6435a87ba80ff01fc19d8b0480ff2c9c0f381d100fe01f403d8b230d66320203fc07f02be04bc52c407f95420afc59381e71c4e1eec39383bb1f0901f687880452042052400b4045808a01ee2828016808b057c03d8bab008a05bc358864126be0cec5b64045802e01f4282807b16562eac60486bf128201dc0af8bf90d664ffc56880cb0586011415b8bed0c86146433f40458432005c1ce81e1056a1b84022407d802e141403d8bab03ce01ec5fc86b302be2cac00b86c50d7e302403b81d11fce158c2b38c0122721c4453183ff17d901ee063800b0b962c4203bc0770c9e05bc005807b00fa0b0c5d69085162101f6005807b058608ec5a88bad16220b54880407b801601dc00b864f02de01ec35886510c6e01f432c8b6f17de4d0c2a486d50a1e2fea03ecf6311de210c19d90f51afa2c1203dc637175a2c4432c86bf239901de00b82c90532002c1a4907f0dca41ba036c28f002d01ae2d5816480cb002c01140178016008c00b405f84922f7a02ec6450c722ada02ac559129e128c22e40539eca196449340298052013c5e391051782014c5d8804f178e334c42e872710ae467c35b80551789015e029804f178e334c42b8825030608349ab8bc480ab25542d581cc80a7013c5e38cd310ba00a4328910517821a5c5e2404f805200ac027851100c9013e005802a8053013c55f8029178600ac16482bd0652002c30e9078809f2afc5e28975178d00a632d804f178200ac0148bc704ae179c55f8bc525c6467c4228f848053334c42e872700523e1455f40298052013e35e889c807b196c2d4864100fe042c11d8e1e805700ac01e8ba30a12012424c8b150d7e06bc5e24047865641e201ec50b0057008c5e34029a20a2f02013c39f01a5006632c8c44802725d4539400180024922007ca211e5a206a005c00f0652002c315800f0652001c0098223002f2ebc5b88c1505860cec31c865911dd004e00985b1000e083410c82c90532094c67489011232232c06d89448027003c19486290015003e009800f0016001c16d86cd00320bb49bc9169024610040fc82bb004e0204015807d0106240448c8949002e3e54851833b0d6e365c47c894d0da5009e00982db00320bb40fc840122d2047c091800f00163ec460885f30c4d00663668013001e002c8b480191a0e02dc6978627042e17cc2009074803345a4009800705b6005c00c8d2f00a207e48c0840101150066003801722d2004c16d910f026e1004176805118220fea00bd3fb1232232c93882b920dd004e16d86cd063e4fec535800f00160bb42008c110c55003e00582db0d8e003c1778d071a5e0144108801306460c7c08093fb080200cc80386248027003c69784010026030416d82ef00a2084400580cd24a617cc7d840138d8e0b6c00991e10641004e007840105b6341c005831705be)))) (q (q (ReplayFast.packedGroup 6 0x9e35890ec803b002c1954019803a025c630401583a20162007c2c310421eaa006d19f104a16ac0e692ca8013005c2ee8e211b0216cc2d88d3e800b154c000c001000a2f340078bc900322c5c033801701762f3a002c001001e2f24004800d00322c5c282804f000a193c5608bcf25462d5a002c0270012003400280670032000449189d9001e005c5e48499002a141403887d1029d009e004800d00ce00640008923001e16c430c86c3094e193485580e3215213ac59940158b621b0c37c86f30df61b8c9c28ff51e0a33547338de6801f1424004400d80ce005c0008bcb00120034027838900322c5c35f8873179d0006004850b0002003c00a8aeb0572005c00482c9013a009a00ac017000200640078b3f0d7e00240028053002a30946328495035d014e000800f00322cfc35f8c5b093206bc632400f801e00240a485090a0a014c35f8067002e020c5748499035e2bba041c067001214140298019001e14240af8149011a0ac42d886190d860d040ef8f2d0caa1edc30780b31aea3cca033c50b0011014e00c8009001e142459e8149154a191459a815f0d6638444df400f8032003c2e58b40801f002402980050b96003c576839d04e6309c00b8495030e31a2007c5cb001d014e00085cb18c5006600380088003002400080078a16002a000c00700022c22003c009000e142c00b400780020f4c003833b0c8205b45a140018002190400c805315dd006635880090a0a19040ef8f2d242e00643db815f0a222094820801680af05a4a0140158ac21c2c0414001800219043589343125619645c6400d8a0a0022000c0090a0a14e4000800905ee057c38580830c82014c61440018012191c00085490a0a0064495400180121414323892b00020e2c00c40018b96191c495865918d219541618001002e0024288800d002a209442281b518bd0036004861d0b4e3d32000c2c30c8e1afc4398495205a48b48c98845108e213432f865d104a1f9c3c487bf070210c421b800d06b210240d280d919820002004c009010a441400480571796342c632405780ce021c0048cd310ae20949ab820d000a01941cb8d0b00ad021e03380090046334c42e872710ae2f3c614806505b60984622825d0a1a317a033c0090d6e021466988610f7e215c8cf8825000a06445e782c300cd02160048cd310c21efc0468f75179e019e6848b8c80af002401488971765004635f915d21161c140d482fe8013015c0048e830a024112004c06715e22e3c19e801118ce083c02b8c2b0c8e1ac415e8009226a465c3ce842f04dd019e0028067025e311a033c067168a1afc02b8c2b0022319c1c5887318d9019e0338b8f000a015c615801118ce191c35882db1b4a2f44822934280cf31b402b8067208a311c1068b8f1856004463386470d62171c414909f17a1019e09780048023015c6158005002208645f38c47208a190c3598b8f26862f42008c01115e22e3c636824b0cb20cf402b8eb318560af403390450c62446c3a488451e91019e5788b8f18da092c02b8eb3000a2f9c10687db17a10046636865915e22e3c19e86b30d0e311c00880811689015e002805718ce0e7403383a918da2bc45c78c470d6619645e880a70d1e2902033cc6d000a015c633839d15e219342b080670b6616c46ec8225010a2e3c778824b107e1e740d88bd080cf31b432c800500ae319c1ce8af1171e019c4358b4480cf2e3c005805718ce19342f1820d18da00141ce8af11aa20f041124057800a015c5788b8f0e3231b202bc0b118d900ae24a8016802725748be86750e49003e82d8c68800b0014285800e800b004c00780050056140c5254005802600143208c668057004c0158057057a2bc202bc0910026001463386b1109e015c6158c6d0cb201aa02bc6510d2e31b2015c013000a319c0488289108a19f432c8c6c801f004c005800f06560112007c505002e00140078a851796281462081c700de045c0a2875f26e5003e28280170122003c2c289fb19ce2822007c505002e003c52680570ff62f3a007c5050016005c01581d1038e2a0c53b870b0712019c29c85a5001e020e5289124801f288400782b905160f82033c091147500ae00b850501220d543db8825005629dc4528a8880571414025850902bd009e50289d91eb626bc796828b1c0d001600282190c9e4a5c01585e503da139450581cf004e002c09383af15c6137471b8dbf0656294436d92548057001410c80130122020c0158fbb146a187c5258c47044a4b5c63686b300d218e45ef8845049213f433e402b800a086494b808303c20bb4005802b02920caa015c09100260014041802b002e0934327809b00ce021c5438c5d0ec6281a04dc00b0c5230b2043c005049a193c03385cb149a2f243b189d88057002c0154083800a004c04880870136005c0058083014200ae6238b350056052416186c1188502863598091103e21e400280a10292028c80d8c2681471acc24a838504ce4b1415780851d5902860098091151630ac5e882c31011026e0438005002602447dd80830a16311c11286b32091020e31c86431851001600980910106026c5788a8b0a060af45258c470d662e1c1128d510c3630ac51b820d0009026e2858082810f169460b854d14ed020e0098083010e29d404d89b4810f020c00b8013010e2bc45e891bb1855) (q (ReplayFast.packedGroup 6 0xe7404c87ab002a1edc41287a9001e086c24686931ada0ccc198840f028e09248438cd103350386043808d00aa01de359934280db021c359808d0a7a01b403d80e100b2074403b805481c301b403d8087011a0374047852100a901b603680ab011a01b40308341010e14f4359881f0f6e27b402a406d80da015203ac1c700b101b6043853d0d660234036808f01ba4d0a036c08d0676097c043815100da01fc042927500ea1ea43db86751a1101fe283800a80db0544046833b0a7a1acc0368aad0ea6219c2b7856d0f6e487c8d1833303ee44540728d18801b003403f4015801a0052022c00d008901f6006807c80b7003402d4059801a016206ec00d05b9036e00682fa81ab003411240d3801a2d7a067c00d13e9032e0068c0c8193003490340c5801a452a060c00d1cdd02fe0068fcc817700348aa40b7801a4132059c00d25ad02b60068caa8157003474b40a9801a2352052c00d1269028e0068b60814300345ec409f801a2f1a04ec00d1841026e0068c3c812f00345dd4091801a30ca047c00d153902360068be2810f003462c4085801a2d3a03dc00d18e901c6006899280db00344c64067801a2c7a032c00d159101860068b0080bb00345a54055801a2e82027c00d16f5012e0068ab8808700345874041801a2e1201fc00d122900f60068a56806700345224031801a28ca017c00d1501009e00693588047003432c8b00803f140c3148fe080270cac837400d809e004c31b800d021e0192006c00d002619348828cd310ba1c9c02783a524ee145c77f401380260034027801f0a7244147449299001a013c00f910519a6217c40e80230aaa0e9477f81ef0001008e00691051435007e29c910519a6215c35785610aa6000400f87d9103d007e65f804280270034882806519a6215c02786af003e140c0af8a1b103e010c563801300b9007e02786cf003e332c3868c22803f008c0069105003e027c02786cf0e1a0b2405586fe80470034032804f0d9e008c0f983f506d5008e6698857220a1abc052815f233e01946a883a1282e0fe4011881f10c21efc0138ac70d9e00bc0128ab722c6098a017c9ed25bd009e0328d51220a1b3c31f802715e62b144d993fd1569009e6a88661196207ca011c6ed24ee4afc594400d99a621843df885521ea003435b802301722322011c00d1732342c5ad401f843a088a00ec1470a6e0002006c01d001a16f436780350079003600e800d003e225c5bc8d0b16a5007e0068cd310aa43d400e86b7112e24a466988610f7e02e45dc400d803a003447d8c1e801b007c669885d0e4e215c014833b001a2e0a00fccd310c21efc3d58028803b008c01980650a0600f401f804b003a334c42b8825233e0b6c1ca804110c21efc9268651003e128ca288001004e01c200fc03d0046334c42b8825233e0b6c032850300660e54020803f009600740af8066803b0e540178561013201b4851801d06f6007c01882db00c1012e018850305b619441798eb701324ae2020c63b0b564d5c10682f30b5a3ada019c023007e019428182db007a334c42b919f104a19442de80410c7616ac965935706fe08342d682f3133a4ae404b80330202015492392a10095015616d82f30202194495c871d1e46496c14e804b82d24f4455440278a821adc0138ca100962f12013c02713c10106367803d0046334c42b882500ca00fc020850310c21efc90780670dd601c49d6805480e3483c3d58a5480cf215c907828880ab28045c18e2f178901061e982db0ca2107412f85bd02d6158404c90871d4201542bc84a32252517c1bf807b0dd2455c886840d183600cc1758213117615a41329279248e08240cc80d505f22f5474086230082172409f942880833aa40708041011e1d0c3f9849f08d63c2a02ac09916ce192a01fc0650a0600f46698857104a19442de8a9f00aa08349ab88af121e25e49fe892e807b00f401f804f8a0e019201ec03d0b7a1abc03280670af2334c42b850302be013a033c06500ce141c561406799a621843df803d0f55013e57c881e807b013c01e8b28809f02944cb8a1b0046334c42b82db04c23bfc2b086b70fea2094377804f05e6371c08a811f0e52134400084b30dd24d34722404f841a4d5c93b40218c8e287a00ec2eb0d2900565ee801d0042005454b401d803a00040278b9a80a700c40eb402191aa01640e3801d000215041a1802128ca021a010c50100b2071c1a18c530ea6469200ecb9b00422bec00e805318e100865cd8021152e014c63890a51eae1edc038875300ce314a038cb9b00a61c348ab911080a701c405c402197ba00841618bdd173601c4684402197ba005600a8c7115f600745cd401598e2014c00a812f02be40645cd911100ed0056097815f002a1b340428c7101320b6c7508a1700421c0c000848d0dd21304967910d265e07fc589408786aa320498a87b4802b2d345cd808518e2021c0008555098202342b18531028e00541d3408d80a63972043cc71010a159c00a8e5c810b0cec5cd4083896a150c21440218af2057c62981c900422a5a038cc790f6a43d43db919f1ac23b0a033c1bf016e2d32029c1d1142d013e63c833b0cb20b0c3d58ed90f6e1a14034853d0a02314a00ecbdd0682097c2bc82b91e5a1edc3d4804f0c8a3a6c40f8a9702be140c00e88ec809f2f743448f8b21d5) (ReplayFast.packedGroup 6 0x20dc03f801e800b01fc04390ce8007002c003800b0a1600841a48e61000a002401290930026000c84b8087213600a484a4003800a34b4001401380161d3c11880932815000e1a48005016a004c3a78002804b00841a48e61000a023403f9095212e426c69685ff02c641ba010c3491cc2001411b8003004a424c03f8020804b0d2401290950012001411b909b005332448344025800a08dc00183491cc2021c010d0971a5a02d2002c3490042034406680bd002a006464680491cc20014001829d00261c3c84d85ff095e42540439096800b002c02e80d1017a005484d80b5095e0b2484b89e5000a1b7c8924023844e172c4dd40218692008401180150ace276c161906f0542427432c8a0e80430334068801500f6426414f820320ee00840014023802a323406683490091008611f8e6a803b001c00540198a16002a00ac5090015004e730900d048241ba008c18503c5003e0f1806305a221b4138400b8012002a006c03500c1002e007801d0026004404b80190d66011c32c803d001a033c0518069109e4f3c4228067001619f441a82af016e19441c180151f76086406a8c1d0e39007600c800f0d661964009800d019e01a442280471ec5006600c800e8023003c00880198cb200a4009802f0686003402380410586059c9a14011801e004c00686b300320074067803300d21edc1618010803b028c00cc00f008e004c359800d019e01a401b8e2310f21ec441a865912523b0c02d87090d1e0fe42b1801d0665004e0108013008e006401180bf06760b6c7508041009e00fc161802501aa196c33e8845104a467c8bc80151222193c10c8a71001e01e4115820b121100960058fbb002a003c03e84cf27bd008e00c80470586016447740198052008404b80470046388c39385490032019435980130016003c32c806b0cfa00541578fbb0c9e0864142805f01a9008e00c8021012e019401480a50026002c00780231f76005468884970a0e027a011c00b01aa008c401801480470e2c5294019803200a401080970a921acc01280470176028c01b8e23103e1ec441a8879001e1964125910b1b62446c7f2869307f2158c04c833680330d04010800f0cb20064020804f0d66152442440218056004c023800b001e008c06a80b302ee010c05b82c901a6362401083f90e29010e1ce80b10029008e007800b1aa20054058800f017e02dc38c8065004623ba015c0130016028c007802b1aa2005483280b1009500ae2e580d48043193422b81f28027011c009802100860b0c007807d22fe3d92010c0a30027011c1a480450052019c35982d500a2015404b8021016e0b24009402180b2031c06a86bf10f61c1443e872710f22094916802b1f7619f400a823b0041015635f8025008e01d405f8651073a005402a800e80eb1afc78a80598cb2003a028c06705aa00a435980a50692152404b800f014e1964032810d06564272022c047067601143d582c30f761c9c7e78084808b01440af832b0a0e0112028c2d506760d2402380590656362c40f8c810f42070c35f812b253d011e31c800e806b01d40cc40098a0a1404004812f01020cac0f180db1a4a00d2004c0090a061414040862b016e0b2402340358012141401a8501062901267e88e61253e05043a58f36803f3ecc872851d21c5002628280810656140c28280090a02448c0658b48801314142818081009219341d4801f0656002200fc0770b9e0ba402489530a0a01441758219042a1004045801e80ef140c2828bbd0093141409285030102140425380cb0656078c06d8fd8804f06cc03d40258ac2009c03685610ab6157c0548049004a01dc014809701060282012c0490152156c036855f0ac2013c012804101071acc0414077809202a4036855f0ac214e403b80910d0a07a4383407780ee0272048c53924161a3404d40498152156c036855f0ac214e42b380a101220124359864326bd02a62ad809f0ac201b405580a9009d02ae2ad809f0ac201b419d809701532014007409f81420cec012409b8ffe003a04cc1470001023e74e8e731c25005e1ea8016811b0f5c00b408787b2005a03fc3db002d01be037801680f714542bb40758a2a45da000c533000101c6293800080db155400040618982000202ec6e90001016e29f830080ab18e431e40318d4a446200cd04f0d0a1a3c053400d8032140400686eb0dde00c42a587bd007900c637586ef0f7a027a006c05b0a96003200cc00f0cb2057c281800b01b6030463f805d0a8e00c2007c01900aa0184327800f0a0238d200cc00f0a02003c046807b015a01b404788f5003101b602a812f001d01860078055025e003c05480150d62023c0468dfb0a0201ea02ac00f0a06018404682bf00160b2419591dc80330204042400f801e02ac00c800f011a002c05485cb1f76035200cc00f00320374047401982d60064007806d00024bf40134019811a021400786ed00da0004038854f004e02a46ca80c71f72270410c8019015e03542b193b51a51003e0468087001e023c3a987b7018a01d41ab401192620162007c06d010e1acc046800f00c201fc04280550132150c15c82d5011a0d040b583530f6e1ee43da87a90f4643d4008407f801e018404386b300fe015404cc8a3011901fe03f815e801f01b40008555010e02340388055019203842a4809b0ca2))) (q (ReplayFast.packedGroup 5 0x9ac79580110042460c3a78219000604e415589fd01ee50a400682c30026005c85d89e0801b3eac72a8fc9279600e406f81a11f81001e0008005005e007400b927300263d6c6bb93331e56001c8c181f90272006c0454005801e000400e83491e5605a4003802123061c3c3a781f9002a030c068800d009a00643968a5b1eba01ec038800519890066026801d0e9e030c0fc870f000e022a006c009003a003c009834900023cac00a815f0042000c008826b001a3d6c7b58d751caa3f2477680f9034600e406c81750232233c3a893cb0e7a4ee2006c009003a0d240008f2b0e1e0054015800702d24e0c14382190ca242bc00c80248003002400e8349270633f493c82c90e261e9c5588b9d053a05a40158001007a00b44ce800d22dd003e004800f0062002c164825f003a43ec009803300524e0479e903f1cf239d48658023007209ec87c89ff142609ac77e90630cb2190405c833b01ae48343a04033801e00c4164825f003a43ec0098001006609ec77e8f3d1efe3f8c6f8889102ea03ca019c01d21f639d2007c031003a43ec0108e7480170b2400e821900162abc9c08015001d00c600e834923b500a6009801d1376031c4ef400380020074001870f05e50096253803e8027006400e834900de39e2008cf2b00423cf2001c3030005001e1728002800b00940014001800600a400e80010b3e399c1f492ef191a4fd4118866f0b7205e2000c033002a078c000856100da062400980191f0e00145bb800680030074000400587ee0012000c037002a3234000874f006a323469a8f2a800300640018015191a00d4977802502d21bfc008866f26fa00540f18f1d00124bbc019802b0c22183c2778eb5248600ec0004011802a4bbc01a8037191a002401980110cde00c41798e95007d00de0048003002a078c9778c8d00660094015801d006a015c5288041006e42bc022866f0112010a022d1d522c1010e001801503c600ac977801d14a200dc7508c8d1dee19bc021818f05d6047c78e9153050608048684043802a323477b801d006a014c11891da806f000c0f18c8d00561aac17282e7219a010c5fa8ef7006d010e00e8f6e808300ac20a83751f6a4b9a01fd0c1218e01fc73c403b8076066a019c5b10056005464692ef003a00d40b4866f0c1e00cc0189266807b1bf47f640278f562662009d2ef004d00160018029000a004a01bc095216900060038000806b461c6ab401380264352005c2b1001500ce681800a805f1b14005402b8d86002a014c6e500150096371800a80430bac001401f80161b940014017803a0d22002c0051d0a005c7474013a1ba023474c4007811e) (q (ReplayFast.packedGroup 1 0x5c000800323b60084164800b04f600540af8ef7032a3b542c3802700e62682001c001002e39d2000c009000e001400a815f0002007400980171076) (ReplayFast.packedGroup 0 0x1f0012004c00e80051076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37530 : (runProg 6 (evenMask 217) (s37530,get4 s37530 0) p37530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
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
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h93 h94 h96 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37530 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7510 u52 52),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z4864 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z5682,Z1885,Z1885⟩,⟨Z2651,(R Z6756 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3886,(R Z7704 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,Z5019,Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R Z5918 u31 31),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6858 u68 68),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4376 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1367 u31 31),(R Z5308 u117 117),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6240,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u63 Z3228 63),(R Z7020 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z677,Z4686,Z677,Z677⟩,⟨Z1715,(R Z5545 u93 93),Z1715,Z1715⟩,⟨(R (R Z2475 u44 44) u64 64),Z6516,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3475,Z7265,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3764,Z7558,(R u65 Z25 65)⟩,⟨Z917,Z4927,Z917,Z917⟩,⟨Z1926,Z5715,Z1926,Z1926⟩,⟨(R Z2713 u120 120),(R Z6786 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z297,(R Z4010 u76 76),(R Z7743 u28 28),Z297⟩,⟨(R u71 Z1165 71),Z5210,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R Z6005 u68 68),Z2058,Z2058⟩,⟨(R u121 Z2958 121),Z6884,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4439 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨(R Z2318 u61 61),Z6308,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3327,Z7088,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z707 7),(R Z4745 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,(R (R Z5582 u93 93) u117 117),Z1750,Z1750⟩,⟨(R u108 Z2499 108),(R Z6592 u31 31),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3574,(R Z7334 u31 31),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7605,(R u1 Z41 1)⟩,⟨(R u20 Z982 20),(R Z4973 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1955,Z5762,Z1955,Z1955⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6815 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4115,(R (R Z7774 u31 31) u52 52),(R u71 Z324 71)⟩,⟨(R u20 Z1199 20),(R Z5239 u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6064 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),Z6901,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,Z4496,Z557,Z557⟩,⟨(R u62 Z1515 62),Z5483,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2358 62),Z6376,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,Z7147,Z3378,Z3378⟩⟩,⟨⟨Z754,(R (R Z4809 u76 76) u117 117),Z754,Z754⟩,⟨Z1771,(R Z5611 u96 96),Z1771,Z1771⟩,⟨Z2570,(R Z6704 u52 52),Z2570,Z2570⟩,⟨Z3620,Z7415,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R Z7657 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z4996,Z1077,Z1077⟩,⟨Z1976,Z5821,Z1976,Z1976⟩,⟨(R u63 Z2836 63),(R (R (R Z6839 u28 28) u31 31) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4246,Z7834,(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5270,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),Z6168,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3115,Z6966,Z3115,Z3115⟩⟩,⟨⟨(R Z646 u93 93),Z4570,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5519 u93 93) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R Z6460 u31 31),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3437,Z7219,Z3437,Z3437⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4834 u76 76) u96 96) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5645 u96 96),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2610 u122 122),(R Z6734 u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3666,(R Z7454 u31 31),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z7517,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z4879 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5688,Z1897,Z1897⟩,⟨Z2658,(R (R Z6762 u52 52) u68 68),Z2658,Z2658⟩⟩,⟨⟨Z268,Z3947,(R Z7710 u52 52),Z268⟩,⟨(R Z1127 u94 94),(R Z5032 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5961 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2937 57),(R Z6863 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4402 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5423 u93 93),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6256 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7045,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z682,Z4702,Z682,Z682⟩,⟨Z1726,(R Z5560 u93 93),Z1726,Z1726⟩,⟨(R u108 Z2481 108),Z6532,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3510,Z7273,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z7581,(R u65 Z29 65)⟩,⟨Z943,(R Z4953 u96 96),Z943,Z943⟩,⟨Z1930,(R Z5728 u117 117),Z1930,Z1930⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6791 u52 52) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4030 u76 76),(R Z7748 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R (R Z5222 u93 93) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,(R Z6020 u68 68),Z2078,Z2078⟩,⟨(R u121 Z2962 121),Z6888,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4451 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u90 Z1424 90),Z5448,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2334,Z6320,Z2334,Z2334⟩,⟨Z3337,(R Z7097 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4770 u76 76) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R Z5592 u96 96),Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z6612,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7342,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,Z7613,(R u1 Z45 1)⟩,⟨Z1023,(R Z4980 u96 96),Z1023,Z1023⟩,⟨Z1961,Z5768,Z1961,Z1961⟩,⟨(R u62 Z2790 62),(R Z6821 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4206,(R (R Z7794 u31 31) u52 52),(R u71 Z328 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5245 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2128 121),Z6080,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6922 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z602,Z4508,Z602,Z602⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5490 u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2365 62),Z6404,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3385,(R Z7156 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z771,(R (R Z4815 u76 76) u93 93),Z771,Z771⟩,⟨(R Z1791 u43 43),(R Z5625 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2586 u52 52),(R Z6714 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3637,(R Z7435 u31 31),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3874,(R Z7671 u52 52),(R u20 Z158 20)⟩,⟨Z1088,Z5002,Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5828 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6843 u28 28) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4318 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1322 90),Z5285,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6184,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6979,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4624,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1677 1),(R Z5525 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2409 63),Z6476,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3445,(R Z7238 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4841 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u108 Z1849 108),Z5656,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2632,(R Z6740 u68 68),Z2632,Z2632⟩,⟨Z3675,Z7465,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R Z7526 u28 28),(R u1 Z16 1)⟩,⟨(R u90 Z895 90),(R Z4887 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1918 u117 117),Z5696,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2662,(R Z6772 u68 68),Z2662,Z2662⟩⟩,⟨⟨Z287,(R Z3974 u76 76),(R Z7732 u52 52),Z287⟩,⟨(R u7 Z1135 7),(R Z5038 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2038 56),(R Z5976 u68 68),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2945 57),(R Z6868 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4414 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R Z5431 u96 96),Z1377,Z1377⟩,⟨(R u108 Z2285 108),Z6272,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3318,(R Z7059 u31 31),Z3318,Z3318⟩⟩,⟨⟨Z693,(R Z4715 u117 117),Z693,Z693⟩,⟨Z1735,(R Z5566 u93 93),Z1735,Z1735⟩,⟨(R u108 Z2487 108),(R Z6548 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3521,Z7295,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R Z7589 u28 28),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),Z4959,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1945,(R Z5734 u117 117),Z1945,Z1945⟩,⟨(R Z2741 u61 61),(R Z6799 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4042 u76 76),(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨(R u20 Z1183 20),(R Z5227 u93 93),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2082 u120 120),Z6032,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6892 u31 31),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4462 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5454,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2344,Z6340,Z2344,Z2344⟩,⟨Z3352,(R Z7105 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),(R Z4777 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1759,(R Z5598 u96 96),Z1759,Z1759⟩,⟨(R u121 Z2535 121),Z6644,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z7375 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R Z7625 u52 52),(R u65 Z69 65)⟩,⟨Z1046,(R Z4985 u96 96),Z1046,Z1046⟩,⟨Z1966,(R Z5775 u117 117),Z1966,Z1966⟩,⟨(R u126 Z2818 126),(R Z6828 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4223,(R Z7806 u52 52),(R u71 Z332 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5253,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2159 u44 44),Z6108,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6927,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z609,Z4526,Z609,Z609⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5509 u93 93) u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2380 126),Z6420,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R Z7192 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z777,(R (R Z4821 u76 76) u93 93),Z777,Z777⟩,⟨Z1814,(R Z5630 u96 96),Z1814,Z1814⟩,⟨Z2593,(R (R Z6721 u28 28) u68 68),Z2593,Z2593⟩,⟨Z3645,(R (R Z7444 u28 28) u31 31),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z163,Z3878,(R Z7689 u28 28),Z163⟩,⟨Z1103,Z5007,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6848 u31 31) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4322,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5290,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6200 u31 31),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6990 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z656,Z4650,Z656,Z656⟩,⟨(R u65 Z1694 65),(R Z5530 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u43 43),(R Z6493 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3452,(R Z7246 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4845 u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1856,Z5661,Z1856,Z1856⟩,⟨Z2642,(R (R Z6746 u52 52) u68 68),Z2642,Z2642⟩,⟨Z3691,(R Z7472 u52 52),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7541,(R u65 Z20 65)⟩,⟨(R u90 Z908 90),(R (R Z4899 u76 76) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1922 u117 117),Z5710,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2694,(R Z6782 u68 68),Z2694,Z2694⟩⟩,⟨⟨Z293,(R (R Z3996 u76 76) u93 93),(R (R Z7738 u28 28) u31 31),Z293⟩,⟨(R u7 Z1148 7),(R Z5047 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),(R (R Z5992 u28 28) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2954 121),(R (R Z6876 u52 52) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4424 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1386,(R Z5436 u96 96),Z1386,Z1386⟩,⟨Z2306,Z6296,Z2306,Z2306⟩,⟨Z3322,Z7075,Z3322,Z3322⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4738 u76 76) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1741,(R (R Z5573 u93 93) u117 117),Z1741,Z1741⟩,⟨(R u108 Z2493 108),(R Z6572 u31 31),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3531,(R Z7322 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R Z7594 u28 28),(R u1 Z37 1)⟩,⟨Z969,(R Z4968 u93 93),Z969,Z969⟩,⟨Z1951,Z5741,Z1951,Z1951⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6808 u28 28) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4071 u96 96),(R (R Z7768 u28 28) u52 52),(R u71 Z319 71)⟩,⟨(R u20 Z1193 20),(R Z5233 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6052,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3020 57),Z6896,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4471,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5467,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2348,Z6360,Z2348,Z2348⟩,⟨Z3372,(R Z7130 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4799 u76 76) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R (R Z5604 u96 96) u117 117),Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z6664,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7404,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R Z7641 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4991,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1972,(R Z5784 u117 117),Z1972,Z1972⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6832 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4234,(R Z7817 u52 52),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),Z5262,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2164 108),Z6128,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3104,Z6954,Z3104,Z3104⟩⟩,⟨⟨Z621,Z4547,Z621,Z621⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5514 u93 93) u96 96),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2388 126),Z6440,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z7207,Z3425,Z3425⟩⟩,⟨⟨Z783,(R (R Z4830 u76 76) u96 96),Z783,Z783⟩,⟨Z1825,(R Z5636 u96 96),Z1825,Z1825⟩,⟨Z2602,(R Z6728 u68 68),Z2602,Z2602⟩,⟨Z3656,(R Z7448 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,Z5014,Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R Z5858 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2894 56),(R (R (R Z6854 u31 31) u52 52) u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z5299 u117 117),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6216,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3201 126),(R Z6995 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z665,(R Z4660 u117 117),Z665,Z665⟩,⟨(R u65 Z1701 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,Z6504,Z2454,Z2454⟩,⟨Z3469,(R Z7252 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z840 65),(R Z4857 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5667,Z1871,Z1871⟩,⟨Z2646,(R Z6751 u68 68),Z2646,Z2646⟩,⟨Z3712,(R Z7491 u28 28),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R Z7512 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4866 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5683 u117 117),Z1893,Z1893⟩,⟨Z2652,(R Z6757 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3895 u76 76),Z7705,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z5029,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5956 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6860 u68 68),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4379 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R (R Z5418 u93 93) u96 96),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6244,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7026,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z678,Z4687,Z678,Z678⟩,⟨Z1720,(R (R Z5547 u93 93) u117 117),Z1720,Z1720⟩,⟨(R (R Z2477 u44 44) u64 64),Z6524,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3501,Z7267,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R Z7566 u52 52),(R u65 Z26 65)⟩,⟨(R u20 Z919 20),Z4929,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1927,Z5725,Z1927,Z1927⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6787 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z298,(R Z4018 u76 76),(R Z7745 u28 28),Z298⟩,⟨(R u71 Z1167 71),Z5212,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,(R Z6008 u68 68),Z2067,Z2067⟩,⟨(R u121 Z2959 121),Z6885,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4440 u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1391,Z5444,Z1391,Z1391⟩,⟨(R Z2319 u61 61),(R Z6309 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3328,Z7090,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z710 7),(R Z4746 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R Z5588 u96 96),Z1752,Z1752⟩,⟨Z2500,(R (R Z6596 u31 31) u52 52),Z2500,Z2500⟩,⟨Z3575,Z7338,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,Z7607,(R u1 Z42 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4975 u93 93) u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1956,Z5763,Z1956,Z1956⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6816 u52 52) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4195,(R Z7777 u31 31),(R u71 Z325 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5240 u96 96),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6068 u31 31),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),Z6909,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4499 u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u62 Z1516 62),(R Z5484 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2360 62),Z6380,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,Z7149,Z3380,Z3380⟩⟩,⟨⟨Z758,(R Z4811 u76 76),Z758,Z758⟩,⟨(R Z1787 u43 43),(R Z5612 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2581 u52 52),Z6708,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3632,Z7416,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R (R Z7658 u31 31) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z4997,Z1079,Z1079⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨Z2837,(R (R Z6840 u28 28) u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z341 7),Z4247,(R Z7835 u52 52),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5272,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),Z6172,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3116 108),(R Z6969 u52 52),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z647,(R Z4574 u117 117),Z647,Z647⟩,⟨(R u1 Z1672 1),(R Z5521 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z6464,Z2401,Z2401⟩,⟨Z3439,Z7220,Z3439,Z3439⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4836 u76 76) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1845,(R (R Z5648 u96 96) u117 117),Z1845,Z1845⟩,⟨(R Z2611 u122 122),(R Z6735 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3670,(R (R Z7459 u31 31) u52 52),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R Z7520 u52 52),(R u1 Z13 1)⟩,⟨Z859,(R Z4883 u76 76),Z859,Z859⟩,⟨Z1898,(R Z5689 u117 117),Z1898,Z1898⟩,⟨Z2659,(R Z6764 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z269,Z3955,Z7713,Z269⟩,⟨(R Z1128 u94 94),Z5034,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5964 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z6864 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4403 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,(R Z5424 u93 93),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6260 u31 31),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3302 126),Z7046,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z683,Z4704,Z683,Z683⟩,⟨Z1729,(R Z5561 u93 93),Z1729,Z1729⟩,⟨Z2482,(R (R Z6533 u28 28) u31 31),Z2482,Z2482⟩,⟨Z3512,Z7275,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,Z7583,(R u65 Z30 65)⟩,⟨Z954,Z4954,Z954,Z954⟩,⟨Z1931,Z5730,Z1931,Z1931⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6792 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4034 u76 76) u117 117),(R Z7749 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5223 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),(R (R Z6021 u52 52) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2963 121),Z6889,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R (R Z4454 u96 96) u117 117),Z493,Z493⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5449,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2336,Z6324,Z2336,Z2336⟩,⟨Z3339,Z7100,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4771 u76 76) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R Z5593 u96 96),Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z6628,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R Z7344 u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7615,(R u65 Z66 65)⟩,⟨Z1032,(R Z4981 u96 96),Z1032,Z1032⟩,⟨Z1962,Z5769,Z1962,Z1962⟩,⟨(R u62 Z2792 62),(R Z6822 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4208,(R (R Z7796 u31 31) u52 52),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5248,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2136,Z6084,Z2136,Z2136⟩,⟨(R u121 Z3059 121),(R Z6923 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z603,Z4514,Z603,Z603⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5492,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2367 62),Z6408,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,Z7158,Z3386,Z3386⟩⟩,⟨⟨Z774,(R (R Z4818 u76 76) u93 93),Z774,Z774⟩,⟨(R u107 Z1799 107),(R Z5626 u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2587,(R Z6715 u68 68),Z2587,Z2587⟩,⟨Z3641,Z7436,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,Z3875,(R Z7680 u52 52),Z159⟩,⟨Z1098,Z5004,Z1098,Z1098⟩,⟨(R u7 Z1987 7),Z5830,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6845 u28 28) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4319 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1328 90),Z5286,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6188,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 Z3191 62),(R Z6980 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z652,Z4630,Z652,Z652⟩,⟨(R u1 Z1678 1),(R Z5526 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2411 63),Z6484,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3446,(R Z7239 u31 31),Z3446,Z3446⟩⟩,⟨⟨Z811,(R Z4842 u76 76),Z811,Z811⟩,⟨Z1850,Z5657,Z1850,Z1850⟩,⟨(R Z2634 u52 52),(R Z6741 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3677,(R Z7466 u52 52),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R (R Z7529 u28 28) u52 52),(R u1 Z17 1)⟩,⟨Z897,(R Z4889 u76 76),Z897,Z897⟩,⟨Z1919,(R Z5698 u117 117),Z1919,Z1919⟩,⟨Z2663,(R (R Z6777 u52 52) u68 68),Z2663,Z2663⟩⟩,⟨⟨Z289,(R Z3983 u76 76),(R (R Z7733 u28 28) u31 31),Z289⟩,⟨(R u7 Z1139 7),Z5040,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R Z5980 u68 68),Z2041,Z2041⟩,⟨(R u57 Z2946 57),(R Z6871 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R Z4415 u93 93),Z436,Z436⟩,⟨Z1378,(R Z5432 u96 96),Z1378,Z1378⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6276,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3319,(R Z7072 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z696,(R Z4716 u117 117),Z696,Z696⟩,⟨Z1736,(R Z5567 u93 93),Z1736,Z1736⟩,⟨Z2488,(R Z6552 u28 28),Z2488,Z2488⟩,⟨Z3524,(R Z7297 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R Z7590 u28 28),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z4964,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1948,Z5736,Z1948,Z1948⟩,⟨(R Z2743 u61 61),(R Z6801 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4043 u76 76),(R (R Z7757 u28 28) u52 52),(R u7 Z316 7)⟩,⟨(R u20 Z1187 20),(R Z5228 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6893,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4463 u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5457,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2345,Z6348,Z2345,Z2345⟩,⟨Z3353,Z7123,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),(R Z4779 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1760,(R Z5600 u96 96),Z1760,Z1760⟩,⟨(R u121 Z2541 121),(R Z6648 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7390 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z7632 u52 52),(R u65 Z70 65)⟩,⟨Z1047,(R Z4986 u96 96),Z1047,Z1047⟩,⟨Z1968,Z5777,Z1968,Z1968⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6829 u28 28) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4224,Z7809,(R u71 Z333 71)⟩,⟨Z1235,(R Z5254 u117 117),Z1235,Z1235⟩,⟨(R Z2160 u44 44),Z6112,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6936 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z615,Z4528,Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5510 u93 93) u96 96),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2382 126),Z6424,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,Z7194,Z3417,Z3417⟩⟩,⟨⟨Z778,(R (R (R Z4822 u76 76) u93 93) u117 117),Z778,Z778⟩,⟨Z1818,(R Z5632 u96 96),Z1818,Z1818⟩,⟨Z2596,(R Z6723 u68 68),Z2596,Z2596⟩,⟨Z3647,(R Z7445 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z3879,(R Z7690 u28 28),Z194⟩,⟨Z1105,(R Z5008 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5843 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6849 u31 31) u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4324,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5293,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6204,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3195 126),(R (R Z6992 u28 28) u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z657,Z4654,Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5532 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2428 107),(R Z6496 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3455,(R (R Z7248 u28 28) u31 31),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z825 1),(R Z4847 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1858 108),Z5664,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2643,(R Z6747 u68 68),Z2643,Z2643⟩,⟨Z3696,(R Z7477 u52 52),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7547,(R u65 Z21 65)⟩,⟨Z909,(R Z4923 u93 93),Z909,Z909⟩,⟨(R Z1923 u117 117),Z5711,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2695,(R (R Z6783 u28 28) u68 68),Z2695,Z2695⟩⟩,⟨⟨Z294,(R (R Z3998 u76 76) u96 96),(R (R (R Z7739 u28 28) u31 31) u52 52),Z294⟩,⟨(R u71 Z1158 71),Z5049,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R (R Z5996 u31 31) u68 68),Z2048,Z2048⟩,⟨(R u121 Z2955 121),(R Z6877 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z462,(R Z4426 u96 96),Z462,Z462⟩,⟨Z1387,(R Z5437 u96 96),Z1387,Z1387⟩,⟨Z2308,Z6300,Z2308,Z2308⟩,⟨Z3323,(R Z7080 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R Z703 u94 94),(R Z4739 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,(R Z5575 u93 93),Z1743,Z1743⟩,⟨Z2495,(R Z6576 u31 31),Z2495,Z2495⟩,⟨Z3533,Z7325,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R (R Z7595 u28 28) u52 52),(R u1 Z38 1)⟩,⟨(R u20 Z971 20),(R Z4969 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1952,Z5745,Z1952,Z1952⟩,⟨(R u62 Z2777 62),(R Z6810 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4074,(R Z7769 u31 31),(R u71 Z320 71)⟩,⟨(R u20 Z1194 20),(R Z5235 u96 96),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 Z2115 121),Z6056,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6898,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,Z4474,Z547,Z547⟩,⟨(R u62 Z1504 62),(R Z5469 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2351 62),(R Z6364 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z7132 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4800 u76 76) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1764,(R Z5606 u96 96),Z1764,Z1764⟩,⟨(R Z2556 u117 117),Z6672,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3617,(R Z7409 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R Z7645 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4992,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1973,Z5817,Z1973,Z1973⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6834 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4238 u117 117),(R Z7821 u52 52),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5263,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2166 108),(R Z6136 u31 31),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3106,(R Z6957 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z625,Z4558,Z625,Z625⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5515 u93 93) u96 96),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z6448,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,Z7210,Z3427,Z3427⟩⟩,⟨⟨Z788,(R (R Z4831 u76 76) u96 96),Z788,Z788⟩,⟨Z1831,(R (R Z5639 u96 96) u117 117),Z1831,Z1831⟩,⟨Z2605,(R (R Z6729 u52 52) u68 68),Z2605,Z2605⟩,⟨Z3658,(R Z7450 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R Z7696 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z5864 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z6855 u31 31) u68 68),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4370 u93 93) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,Z5301,Z1361,Z1361⟩,⟨(R u107 Z2230 107),Z6224,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3202 126),(R Z7003 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z667,Z4666,Z667,Z667⟩,⟨(R u65 Z1704 65),(R Z5540 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2456,Z6508,Z2456,Z2456⟩,⟨Z3470,(R Z7254 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z843 65),(R Z4860 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,(R Z5668 u117 117),Z1873,Z1873⟩,⟨Z2647,(R Z6753 u68 68),Z2647,Z2647⟩,⟨Z3713,Z7494,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7514,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4877 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5685,Z1894,Z1894⟩,⟨Z2655,(R Z6759 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z247,Z3927,Z7707,Z247⟩,⟨(R Z1124 u94 94),Z5030,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5957 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2933 57),(R (R Z6861 u52 52) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4392 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R Z5419 u93 93),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6248,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7029 u52 52),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z679,(R Z4694 u117 117),Z679,Z679⟩,⟨Z1723,(R Z5549 u93 93),Z1723,Z1723⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6525 u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3503,Z7269,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R Z7568 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z922 20),Z4930,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1928,Z5726,Z1928,Z1928⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6788 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4022 u76 76),(R (R Z7746 u28 28) u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5214,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R Z6009 u68 68),Z2071,Z2071⟩,⟨(R u121 Z2960 121),Z6886,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4443 u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1392,Z5446,Z1392,Z1392⟩,⟨(R Z2320 u61 61),(R Z6312 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3333,Z7092,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4747 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,(R Z5590 u96 96),Z1753,Z1753⟩,⟨Z2504,(R Z6600 u31 31),Z2504,Z2504⟩,⟨Z3579,Z7340,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,Z7609,(R u1 Z43 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z4977 u93 93),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1957,(R Z5764 u117 117),Z1957,Z1957⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6817 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4199 u93 93),(R Z7788 u31 31),(R u71 Z326 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5242 u96 96),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6072,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6917,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4500 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u62 Z1520 62),Z5486,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2362 62),Z6392,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,Z7153,Z3382,Z3382⟩⟩,⟨⟨Z768,(R (R (R Z4813 u76 76) u93 93) u96 96),Z768,Z768⟩,⟨Z1788,(R (R Z5613 u96 96) u117 117),Z1788,Z1788⟩,⟨(R Z2582 u52 52),(R Z6712 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3633,Z7418,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R Z7659 u31 31),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1080,(R Z4998 u117 117),Z1080,Z1080⟩,⟨(R u7 Z1981 7),(R Z5824 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,(R (R Z6841 u28 28) u68 68),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),Z4248,(R Z7846 u52 52),(R u7 Z342 7)⟩,⟨(R u90 Z1316 90),(R Z5273 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2180,Z6176,Z2180,Z2180⟩,⟨(R u108 Z3117 108),(R Z6973 u31 31),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z649 u93 93),Z4582,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1674 1),(R Z5522 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2403,Z6468,Z2403,Z2403⟩,⟨Z3441,Z7222,Z3441,Z3441⟩⟩,⟨⟨(R Z808 u96 96),(R Z4838 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u108 Z1846 108),Z5653,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2612 u122 122),(R Z6737 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3671,Z7461,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R (R Z7522 u28 28) u31 31),(R u1 Z14 1)⟩,⟨Z864,(R Z4884 u76 76),Z864,Z864⟩,⟨Z1899,Z5691,Z1899,Z1899⟩,⟨Z2660,(R Z6768 u68 68),Z2660,Z2660⟩⟩,⟨⟨Z270,(R Z3959 u117 117),(R Z7716 u52 52),Z270⟩,⟨Z1129,Z5036,Z1129,Z1129⟩,⟨Z2030,(R Z5968 u68 68),Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z6866 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4407 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z5427 u93 93) u117 117),Z1375,Z1375⟩,⟨(R u108 Z2279 108),Z6264,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7051 u52 52),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z689,(R Z4713 u117 117),Z689,Z689⟩,⟨Z1732,(R (R Z5562 u93 93) u117 117),Z1732,Z1732⟩,⟨(R u108 Z2485 108),(R (R Z6536 u28 28) u31 31),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3515,(R Z7276 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R Z7586 u52 52),(R u65 Z31 65)⟩,⟨Z958,Z4956,Z958,Z958⟩,⟨Z1936,Z5732,Z1936,Z1936⟩,⟨Z2735,(R (R Z6796 u28 28) u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4035 u76 76) u117 117),(R Z7751 u28 28),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R Z5224 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R (R Z6024 u52 52) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6890,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z499,(R (R Z4455 u96 96) u117 117),Z499,Z499⟩,⟨Z1455,(R Z5450 u117 117),Z1455,Z1455⟩,⟨Z2339,Z6328,Z2339,Z2339⟩,⟨Z3341,Z7102,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),(R Z4772 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,(R (R Z5594 u96 96) u117 117),Z1757,Z1757⟩,⟨(R u57 Z2515 57),Z6632,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3594,Z7346,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,(R Z7616 u52 52),(R u65 Z67 65)⟩,⟨Z1038,(R Z4983 u96 96),Z1038,Z1038⟩,⟨Z1963,(R Z5770 u117 117),Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R Z6826 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4210,Z7798,(R u71 Z330 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5251,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2145,Z6100,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6925,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z605,Z4516,Z605,Z605⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5497,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2368 62),(R Z6412 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3390,(R Z7165 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z775,(R (R Z4819 u76 76) u93 93),Z775,Z775⟩,⟨(R u107 Z1805 107),(R Z5627 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2589,(R Z6716 u68 68),Z2589,Z2589⟩,⟨Z3642,Z7437,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3876,(R Z7687 u52 52),(R u20 Z160 20)⟩,⟨Z1100,Z5005,Z1100,Z1100⟩,⟨(R u7 Z1990 7),(R Z5833 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4320 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5287,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6192,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 Z3192 62),(R Z6983 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z653,(R Z4636 u117 117),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5527 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2415 63),(R Z6488 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3449,Z7241,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z814 1),(R Z4843 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1852 108),Z5658,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2635 u52 52),(R Z6743 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,Z7469,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R (R Z7537 u31 31) u52 52),(R u1 Z18 1)⟩,⟨(R u90 Z899 90),(R (R Z4890 u76 76) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1920 u117 117),(R Z5703 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2664,(R Z6779 u68 68),Z2664,Z2664⟩⟩,⟨⟨Z290,(R Z3990 u76 76),(R (R Z7734 u28 28) u31 31),Z290⟩,⟨(R u7 Z1141 7),(R Z5043 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2042 56),(R Z5984 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2947 57),(R (R Z6872 u52 52) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4416 u93 93),Z440,Z440⟩,⟨Z1379,(R Z5433 u96 96),Z1379,Z1379⟩,⟨Z2295,Z6284,Z2295,Z2295⟩,⟨Z3320,(R Z7073 u31 31),Z3320,Z3320⟩⟩,⟨⟨(R Z699 u94 94),(R Z4734 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1739,(R (R Z5568 u93 93) u117 117),Z1739,Z1739⟩,⟨Z2489,(R Z6560 u28 28),Z2489,Z2489⟩,⟨Z3527,(R Z7298 u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3801,(R Z7591 u28 28),Z35⟩,⟨(R Z967 u84 84),(R (R Z4966 u93 93) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1949,Z5738,Z1949,Z1949⟩,⟨(R Z2744 u61 61),(R Z6803 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4055,(R (R Z7761 u28 28) u52 52),(R u7 Z317 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5230 u93 93),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u57 Z2089 57),Z6044,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨(R Z519 u43 43),(R Z4464 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5465,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2346,Z6352,Z2346,Z2346⟩,⟨Z3355,(R Z7126 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4780 u76 76) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,(R Z5601 u96 96),Z1761,Z1761⟩,⟨(R u121 Z2542 121),Z6652,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z7398,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R Z7633 u28 28),(R u65 Z71 65)⟩,⟨Z1049,(R (R Z4987 u96 96) u117 117),Z1049,Z1049⟩,⟨Z1969,(R Z5779 u117 117),Z1969,Z1969⟩,⟨Z2825,(R (R Z6830 u31 31) u68 68),Z2825,Z2825⟩⟩,⟨⟨Z334,Z4226,(R Z7810 u52 52),Z334⟩,⟨(R u57 Z1248 57),Z5256,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,Z6120,Z2161,Z2161⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6937 u31 31),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z618,Z4530,Z618,Z618⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5511 u93 93) u96 96),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2384 126),Z6428,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,Z7195,Z3422,Z3422⟩⟩,⟨⟨Z779,(R (R Z4824 u76 76) u93 93),Z779,Z779⟩,⟨Z1819,(R Z5633 u96 96),Z1819,Z1819⟩,⟨Z2598,(R Z6724 u68 68),Z2598,Z2598⟩,⟨Z3649,(R Z7446 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R Z7692 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5848 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2882 56),(R (R Z6851 u31 31) u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4342,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5294 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6208,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3197 126),(R Z6993 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z663,(R Z4658 u117 117),Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z5535 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2440 107),(R Z6497 u31 31),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3456,(R Z7249 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z827 1),(R Z4852 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1861 108),Z5665,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2644,(R Z6749 u68 68),Z2644,Z2644⟩,⟨Z3708,(R Z7481 u52 52),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7549,(R u65 Z22 65)⟩,⟨(R u90 Z910 90),(R Z4924 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨Z2700,(R (R Z6784 u31 31) u68 68),Z2700,Z2700⟩⟩,⟨⟨Z295,(R Z4002 u76 76),(R (R Z7740 u28 28) u31 31),Z295⟩,⟨(R u71 Z1161 71),(R Z5052 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2049 56),(R Z6000 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2956 121),(R (R Z6881 u52 52) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4427 u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1388,(R (R Z5439 u96 96) u117 117),Z1388,Z1388⟩,⟨Z2310,Z6304,Z2310,Z2310⟩,⟨Z3324,Z7082,Z3324,Z3324⟩⟩,⟨⟨(R Z704 u94 94),(R Z4741 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1744,(R (R Z5577 u93 93) u117 117),Z1744,Z1744⟩,⟨(R u108 Z2497 108),(R Z6580 u31 31),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3534,Z7332,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨(R u20 Z973 20),(R Z4971 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1953,(R Z5748 u117 117),Z1953,Z1953⟩,⟨(R u62 Z2780 62),(R Z6811 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4094,(R Z7771 u31 31),(R u71 Z321 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5236 u96 96),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u121 Z2117 121),Z6057,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6899 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z548,Z4486,Z548,Z548⟩,⟨(R u62 Z1509 62),Z5481,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2354 62),(R Z6368 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R (R Z7143 u31 31) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),(R Z4801 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5609 u96 96),Z1765,Z1765⟩,⟨Z2560,Z6680,Z2560,Z2560⟩,⟨Z3618,(R Z7413 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R (R Z7650 u28 28) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4994,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1974,Z5818,Z1974,Z1974⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6836 u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4239 u117 117),(R Z7825 u52 52),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5264 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2171,Z6148,Z2171,Z2171⟩,⟨(R u108 Z3107 108),(R Z6961 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z629,Z4560,Z629,Z629⟩,⟨Z1659,(R (R Z5516 u93 93) u96 96),Z1659,Z1659⟩,⟨(R u126 Z2391 126),Z6452,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,(R Z7213 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z799,(R (R Z4832 u76 76) u96 96),Z799,Z799⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5641 u96 96),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2607 u122 122),(R Z6731 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3661,(R (R Z7451 u28 28) u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,(R Z7699 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,Z5016,Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z5886,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6856 u68 68),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4371 u93 93) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5303 u117 117),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u107 Z2233 107),Z6232,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3207 126),(R (R Z7007 u31 31) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z670,Z4667,Z670,Z670⟩,⟨Z1706,(R Z5543 u93 93),Z1706,Z1706⟩,⟨Z2458,Z6512,Z2458,Z2458⟩,⟨Z3471,(R (R Z7255 u28 28) u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),(R Z4862 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,Z5670,Z1876,Z1876⟩,⟨Z2648,(R (R Z6754 u28 28) u68 68),Z2648,Z2648⟩,⟨Z3715,Z7496,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3739,Z7515,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R Z4878 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z5687,Z1895,Z1895⟩,⟨Z2656,(R Z6761 u68 68),Z2656,Z2656⟩⟩,⟨⟨Z267,Z3931,Z7709,Z267⟩,⟨(R Z1126 u94 94),Z5031,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5960 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2935 57),(R Z6862 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4396 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R Z5421 u93 93),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6252,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7043 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,(R Z4695 u117 117),Z680,Z680⟩,⟨Z1724,(R Z5559 u93 93),Z1724,Z1724⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6528 u52 52),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3505,(R Z7270 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R Z7578 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),(R Z4933 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1929,Z5727,Z1929,Z1929⟩,⟨(R Z2716 u84 84),(R Z6790 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4026 u76 76),(R Z7747 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z5215,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),(R Z6012 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2961 121),Z6887,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4450 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨Z2325,(R Z6316 u31 31),Z2325,Z2325⟩,⟨Z3335,Z7096,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),(R Z4749 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R Z5591 u96 96),Z1754,Z1754⟩,⟨Z2507,Z6604,Z2507,Z2507⟩,⟨Z3589,(R Z7341 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R Z7610 u52 52),(R u1 Z44 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4979 u96 96),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1960,Z5766,Z1960,Z1960⟩,⟨(R u62 Z2789 62),(R Z6818 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4203 u96 96),(R (R Z7789 u31 31) u52 52),(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5243 u96 96) u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2126 121),Z6076,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨(R (R Z1600 u93 93) u96 96),Z5488,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u62 Z2364 62),Z6400,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,Z7155,Z3384,Z3384⟩⟩,⟨⟨Z770,(R (R Z4814 u76 76) u93 93),Z770,Z770⟩,⟨(R Z1790 u43 43),(R Z5615 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2585,(R Z6713 u68 68),Z2585,Z2585⟩,⟨Z3635,(R Z7421 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3873,(R Z7665 u52 52),(R u20 Z157 20)⟩,⟨Z1082,Z5000,Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5826,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2839 63),(R (R Z6842 u28 28) u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4315 u93 93),(R Z7848 u52 52),(R u7 Z343 7)⟩,⟨(R u90 Z1317 90),Z5275,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2187 u122 122),Z6180,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3119 u122 122),Z6976,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z650 u93 93),Z4583,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1675 1),(R Z5524 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2404 63),Z6472,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3443,(R Z7225 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4839 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1847,Z5655,Z1847,Z1847⟩,⟨Z2613,(R (R Z6738 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3672,Z7463,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R Z7524 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z877 20),(R (R Z4885 u76 76) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1902,(R Z5694 u117 117),Z1902,Z1902⟩,⟨Z2661,(R (R Z6769 u28 28) u68 68),Z2661,Z2661⟩⟩,⟨⟨Z272,Z3967,(R Z7725 u52 52),Z272⟩,⟨(R u7 Z1132 7),Z5037,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,(R Z5972 u68 68),Z2035,Z2035⟩,⟨(R u57 Z2941 57),(R (R Z6867 u52 52) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4408 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R Z5429 u93 93),Z1376,Z1376⟩,⟨(R u108 Z2280 108),Z6268,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3317,(R Z7058 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z691,(R Z4714 u117 117),Z691,Z691⟩,⟨Z1734,(R Z5564 u93 93),Z1734,Z1734⟩,⟨(R u108 Z2486 108),(R Z6544 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3519,(R Z7285 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R (R Z7588 u28 28) u31 31),(R u65 Z32 65)⟩,⟨Z961,Z4958,Z961,Z961⟩,⟨Z1937,Z5733,Z1937,Z1937⟩,⟨(R Z2740 u61 61),(R Z6798 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4036 u76 76) u117 117),(R (R Z7752 u28 28) u52 52),(R u7 Z314 7)⟩,⟨Z1182,(R Z5225 u93 93),Z1182,Z1182⟩,⟨(R Z2081 u120 120),(R Z6028 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z514,(R (R Z4456 u96 96) u117 117),Z514,Z514⟩,⟨Z1464,Z5452,Z1464,Z1464⟩,⟨Z2342,Z6332,Z2342,Z2342⟩,⟨Z3351,Z7104,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),(R Z4776 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,(R Z5596 u96 96),Z1758,Z1758⟩,⟨(R u57 Z2518 57),Z6636,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z7356 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,Z7624,(R u65 Z68 65)⟩,⟨Z1044,(R Z4984 u96 96),Z1044,Z1044⟩,⟨Z1965,Z5772,Z1965,Z1965⟩,⟨(R u126 Z2816 126),(R (R Z6827 u52 52) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4221,(R Z7801 u52 52),(R u71 Z331 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5252,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2157 u44 44),Z6104,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,Z6926,Z3071,Z3071⟩⟩,⟨⟨Z606,Z4524,Z606,Z606⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5504 u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2377 126),(R Z6416 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z7170 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z776,(R (R Z4820 u76 76) u93 93),Z776,Z776⟩,⟨(R u107 Z1808 107),(R (R Z5628 u96 96) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2590,(R Z6720 u68 68),Z2590,Z2590⟩,⟨Z3644,Z7439,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3877,(R (R Z7688 u28 28) u31 31),(R u20 Z161 20)⟩,⟨Z1102,Z5006,Z1102,Z1102⟩,⟨(R u7 Z1992 7),(R Z5839 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6847 u28 28) u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4321,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5288 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6196 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 Z3193 62),Z6984,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z654,Z4642,Z654,Z654⟩,⟨(R u65 Z1692 65),(R (R Z5528 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2417 63),Z6492,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3451,Z7243,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z817 1),(R Z4844 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1855 108),(R Z5659 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2640,(R Z6745 u68 68),Z2640,Z2640⟩,⟨Z3690,Z7471,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z7539,(R u65 Z19 65)⟩,⟨(R u90 Z907 90),(R Z4892 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1921 u117 117),Z5709,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2665,(R Z6780 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z292,(R (R Z3994 u76 76) u93 93),(R (R Z7736 u28 28) u31 31),Z292⟩,⟨(R u7 Z1145 7),Z5045,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),(R Z5988 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6875 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z453,(R Z4422 u96 96),Z453,Z453⟩,⟨Z1384,(R Z5435 u96 96),Z1384,Z1384⟩,⟨Z2299,Z6292,Z2299,Z2299⟩,⟨Z3321,Z7074,Z3321,Z3321⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4737 u76 76) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1740,(R Z5570 u93 93),Z1740,Z1740⟩,⟨(R u108 Z2491 108),(R Z6568 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3528,Z7300,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R Z7592 u28 28),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z4967 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1950,(R Z5739 u117 117),Z1950,Z1950⟩,⟨Z2772,(R (R Z6804 u52 52) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),(R Z4067 u93 93),(R Z7762 u28 28),(R u71 Z318 71)⟩,⟨(R u56 Z1191 56),(R (R Z5231 u93 93) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2093 57),Z6048,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6895,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u107 Z535 107),Z4470,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1472 u61 61),Z5466,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2347,Z6356,Z2347,Z2347⟩,⟨Z3359,(R (R Z7128 u28 28) u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),(R Z4782 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,(R Z5602 u96 96),Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z6656,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R Z7402 u31 31),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7634 u31 31),Z88⟩,⟨(R Z1072 u117 117),(R Z4989 u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1971,Z5781,Z1971,Z1971⟩,⟨(R u56 Z2826 56),(R Z6831 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4227,(R Z7815 u52 52),(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),Z5260,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2162 u44 44),Z6124,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3102,Z6939,Z3102,Z3102⟩⟩,⟨⟨Z620,(R Z4539 u117 117),Z620,Z620⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R Z5513 u93 93) u96 96),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u126 Z2386 126),Z6432,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,(R Z7200 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z780,(R (R Z4826 u76 76) u96 96),Z780,Z780⟩,⟨Z1822,(R (R Z5634 u96 96) u117 117),Z1822,Z1822⟩,⟨Z2599,(R Z6726 u68 68),Z2599,Z2599⟩,⟨Z3651,(R Z7447 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R Z7694 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,Z5013,Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2888 56),(R (R Z6853 u31 31) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z387,Z4350,Z387,Z387⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6212,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3198 126),(R Z6994 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z664,(R Z4659 u117 117),Z664,Z664⟩,⟨(R u65 Z1700 65),(R Z5537 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u127 127),(R Z6500 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3458,(R Z7250 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z828 1),(R Z4853 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1867 u68 68),Z5666,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2645,(R Z6750 u68 68),Z2645,Z2645⟩,⟨Z3710,(R Z7486 u52 52),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7550 u52 52),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z4926,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,(R Z5713 u117 117),Z1925,Z1925⟩,⟨Z2706,(R Z6785 u68 68),Z2706,Z2706⟩⟩,⟨⟨Z296,(R Z4006 u76 76),(R Z7741 u28 28),Z296⟩,⟨(R u71 Z1163 71),(R Z5209 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R Z6004 u68 68),Z2052,Z2052⟩,⟨(R u121 Z2957 121),(R (R Z6883 u52 52) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4438 u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1389,(R Z5441 u96 96),Z1389,Z1389⟩,⟨(R Z2316 u61 61),Z6305,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3326,Z7084,Z3326,Z3326⟩⟩,⟨⟨Z705,(R Z4743 u76 76),Z705,Z705⟩,⟨Z1746,(R Z5579 u93 93),Z1746,Z1746⟩,⟨(R u108 Z2498 108),(R Z6584 u31 31),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3572,(R Z7333 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3809,(R (R Z7603 u31 31) u52 52),(R u1 Z40 1)⟩,⟨(R u20 Z976 20),(R Z4972 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1954,Z5761,Z1954,Z1954⟩,⟨(R u62 Z2781 62),(R Z6813 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4107 u117 117),(R Z7773 u31 31),(R u71 Z322 71)⟩,⟨(R u56 Z1197 56),(R Z5237 u96 96),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2119 121),Z6060,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6900,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z551,Z4490,Z551,Z551⟩,⟨(R u62 Z1510 62),Z5482,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2356 62),Z6372,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,Z7145,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),(R Z4805 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,(R Z5610 u96 96),Z1768,Z1768⟩,⟨Z2566,Z6688,Z2566,Z2566⟩,⟨Z3619,(R Z7414 u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R Z7654 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z4995,Z1076,Z1076⟩,⟨Z1975,(R Z5819 u117 117),Z1975,Z1975⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6837 u52 52) u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4240 u117 117),(R Z7832 u52 52),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5269,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2173 108),Z6152,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3114 108),Z6965,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z632,Z4566,Z632,Z632⟩,⟨(R u1 Z1663 1),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),(R Z6456 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3434,(R Z7217 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4833 u76 76) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5643 u96 96) u117 117),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2608 u122 122),(R Z6733 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3663,(R Z7452 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,(R (R Z7703 u31 31) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z5017 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z5890,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6857 u68 68),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4374 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5305,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u107 Z2241 107),Z6236,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7016,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z676,(R Z4679 u117 117),Z676,Z676⟩,⟨Z1712,(R Z5544 u93 93),Z1712,Z1712⟩,⟨Z2463,Z6513,Z2463,Z2463⟩,⟨Z3472,(R (R Z7263 u31 31) u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z847 65),(R Z4863 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z5681,Z1879,Z1879⟩,⟨Z2649,(R (R Z6755 u31 31) u68 68),Z2649,Z2649⟩,⟨Z3733,(R Z7499 u52 52),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37530 ok37530)
