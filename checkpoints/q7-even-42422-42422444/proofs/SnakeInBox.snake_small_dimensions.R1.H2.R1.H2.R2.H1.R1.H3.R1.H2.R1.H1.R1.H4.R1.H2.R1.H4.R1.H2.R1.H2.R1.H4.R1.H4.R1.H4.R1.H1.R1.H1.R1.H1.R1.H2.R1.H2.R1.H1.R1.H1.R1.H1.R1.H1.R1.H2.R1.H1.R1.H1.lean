import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s34345 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 936856484565254164) (lf 90117)) (node (lf 1333122667058085924) (lf 128655343566906) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1495254455082844172) (lf 8633995063081749282874) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 958547) (lf 134706147754094) (lf 958547) (lf 958547))) (node (node (lf 900799099506311300) (lf 1008892084880637963) (lf 12348604442) (lf 900799099506311300)) (node (lf 1387172460461703204) (lf 8264979100320919928860) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098997070630109380) (lf 138002266234954) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105595) (lf 792714907404632072) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 981886979388424203) (lf 1044949473765949476) (lf 1204243)) (node (lf 106115691405495) (lf 1117002666804314152) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556769312) (lf 1130507970007253012) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277083) (lf 855785093397463048) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 105563585773596) (lf 909834889216999492) (lf 6375596059)) (node (lf 56630151028807) (lf 1117002666804314164) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 134706147213344) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457353) (lf 792723703766220812) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204359) (lf 3473791) (lf 101165136298006) (lf 1204359)) (node (lf 1351139264859242508) (lf 126457528238156) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5302214727) (lf 8633995066380284166208) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 134704134602814) (lf 2023635) (lf 2023635))) (node (node (lf 86321394720901) (lf 123154362794024) (lf 12349472800) (lf 86321394720901)) (node (lf 105015777091751) (lf 8043735265026314502172) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 134702523547656) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014640521278) (lf 7453160220494521352200) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108525670547) (lf 105562445217856) (lf 1071957877524906022) (lf 117108525670547)) (node (lf 106115691421873) (lf 954857684640104492) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 134702523662358) (lf 15772442787) (lf 15772442787)) (node (lf 3326247) (lf 936856483759947784) (lf 3326247) (lf 3326247))) (node (node (lf 2886000675) (lf 13690830888) (lf 1071984267011932264) (lf 2886000675)) (node (lf 57730333745161) (lf 128649974808628) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355938164705535475786) (lf 1103509463061299236) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3277145) (lf 6051207677487115059220) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 972878684648833046) (lf 2483134469)) (node (lf 4228243499) (lf 15704342628) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 9150639008433912496192) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 138003205521478) (lf 2023543) (lf 2023543))) (node (node (lf 90119) (lf 94567328940076) (lf 127557308317728) (lf 90119)) (node (lf 136352328261814) (lf 9150638988642703196188) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762026697) (lf 1130534357481406472) (lf 136903762026697) (lf 136903762026697)) (node (lf 3482023) (lf 972852292208558088) (lf 3482023) (lf 3482023))) (node (node (lf 819742003734659206) (lf 1008922873824018516) (lf 13960085546) (lf 819742003734659206)) (node (lf 5570617411) (lf 8486484153190006341676) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643239) (lf 137999849668634) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424565) (lf 666609712812425228) (lf 3424565) (lf 3424565))) (node (node (lf 55528357437477) (lf 126455380754476) (lf 1044953874765250648) (lf 55528357437477)) (node (lf 1044953874766045320) (lf 9150449851752004452406) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 893005) (lf 1103500667102363686) (lf 893005) (lf 893005)) (node (lf 3514795) (lf 114359141662740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 15033171979) (lf 4697882650) (lf 188423)) (node (lf 97318457409680) (lf 774704904525938716) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 1117012562409193562) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 1130534363923857512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 128649974415371) (lf 855785095276511268) (lf 1433735)) (node (lf 137451705688242) (lf 126450682724392) (lf 137451705688242) (lf 137451705688242)) (node (lf 137453652033738) (lf 137998105100300) (lf 137453652033738) (lf 137453652033738)) (node (lf 3244303) (lf 7453232278088559411208) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635340) (lf 1053965467436007520) (lf 999906881227702340) (lf 1279039888305635340)) (node (lf 97926090784102505085681668) (lf 864793387331960884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032807) (lf 16844668960) (lf 8121032807) (lf 8121032807)) (node (lf 3350935) (lf 8559964867118130970636) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 105565330604086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439491) (lf 7379562422871689527354) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449927759) (lf 138004682096682) (lf 7449927759) (lf 7449927759)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 909808493555925012) (lf 286731)) (node (lf 58827831877675) (lf 123158187999296) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 8486484160886587736122) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 16443179078) (lf 974899) (lf 974899))) (node (node (lf 106507) (lf 1116978478823964700) (lf 111055641034778) (lf 106507)) (node (lf 1387172460461588500) (lf 7379562406379015110684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1098997070629994644) (lf 1130480481410842632) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2105581) (lf 666607516339306504) (lf 2105581) (lf 2105581))) (node (node (lf 3422773267) (lf 1035930178205564986) (lf 96768163889190) (lf 3422773267)) (node (lf 7084410014100092207262) (lf 116554944118824) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709958062288) (lf 134704134258708) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473693) (lf 114361558433800) (lf 3473693) (lf 3473693))) (node (node (lf 12819095703) (lf 119857237147676) (lf 1044942878038360132) (lf 12819095703)) (node (lf 12027736546106405347334) (lf 1117004865827602484) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136355080093896) (lf 134701986906148) (lf 136355080093896) (lf 136355080093896)) (node (lf 3260747) (lf 101166882062348) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 85771235328007) (lf 882787994900365334) (lf 1335435)) (node (lf 103915728511117) (lf 126458065109076) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 8486457142587358347328) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 1103509464806129726) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 136348502523944) (lf 12348604448) (lf 95118293049477)) (node (lf 105015642841255) (lf 9150539909450900865052) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987481672) (lf 1130511267736879112) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 17248821441) (lf 8559964864919107715080) (lf 17248821441) (lf 17248821441))) (node (node (lf 116558702747794) (lf 1035937874786959432) (lf 909818389160575014) (lf 116558702747794)) (node (lf 106115557171377) (lf 1053936877918650412) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304280612) (lf 1103489670912180246) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195179) (lf 909801896486158344) (lf 3195179) (lf 3195179))) (node (node (lf 6644129827) (lf 819240) (lf 8781695118660283990078) (lf 6644129827)) (node (lf 128107132035269) (lf 7084387493895012302902) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407546245347) (lf 101166210785318) (lf 131407546245347) (lf 131407546245347)) (node (lf 3440987) (lf 747678904554307604) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 12483387450) (lf 8191237156723686408214) (lf 9463472261)) (node (lf 7449600047) (lf 774704900767809564) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 8634112164368642523208) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974951) (lf 138004682096710) (lf 974951) (lf 974951))) (node (node (lf 647199) (lf 100059182432267) (lf 8781397866791225835556) (lf 647199)) (node (lf 1531963) (lf 981879282806915112) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 1130485979237498892) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 792723703497785352) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 1117009263874179083) (lf 104465954111550) (lf 50031738740763)) (node (lf 13624713411) (lf 8634085127377715462188) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 138001460477978) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359031) (lf 792714907673067532) (lf 3359031) (lf 3359031))) (node (node (lf 11544076450) (lf 12482723892) (lf 11544076450) (lf 11544076450)) (node (lf 58829979623499) (lf 9150539923744552026166) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 1130531060959739942) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 6125057704176870785044) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 15435874315) (lf 96768029392922) (lf 1237127)) (node (lf 1466419) (lf 918820090991247388) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1117015860944076896) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956185305) (lf 630578716770140168) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1695919) (lf 981884780365135883) (lf 972878685588357156) (lf 1695919)) (node (lf 12953559213) (lf 954865381221548072) (lf 12953559213) (lf 12953559213)) (node (lf 6376087583) (lf 1130534357749841932) (lf 6376087583) (lf 6376087583)) (node (lf 3178773) (lf 101164196904968) (lf 3178773) (lf 3178773))) (node (node (lf 10537304204) (lf 136347495727115) (lf 127555160834118) (lf 10537304204)) (node (lf 117111478853827) (lf 1116994970222805044) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500754985) (lf 16845832224) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506497) (lf 855760899175301132) (lf 3506497) (lf 3506497))) (node (node (lf 127005338427555) (lf 12214632502) (lf 127005338427555) (lf 127005338427555)) (node (lf 8634058124478226456714) (lf 8265006138411358617658) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407344877742) (lf 134703329181764) (lf 131407344877742) (lf 131407344877742)) (node (lf 3457393) (lf 114359141744660) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548899) (lf 3441021) (lf 1044916484390305812) (lf 548899)) (node (lf 90068884532267569981440010) (lf 112163608428616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 9150593969139103825978) (lf 130306155323533) (lf 130306155323533)) (node (lf 13651122103079349665842) (lf 16846028984) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1155211) (lf 9328558120) (lf 127557308317722) (lf 1155211)) (node (lf 34638307581975) (lf 864776897073512476) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005335) (lf 1130485978969063432) (lf 14967005335) (lf 14967005335)) (node (lf 1941693) (lf 8559955857719852957704) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 1116994970222805003) (lf 855785095410728998) (lf 14161191059)) (node (lf 864796144030826654) (lf 1053965465221333032) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 1130534358286712852) (lf 1859683) (lf 1859683)) (node (lf 3211553) (lf 1071957875511640072) (lf 3211553) (lf 3211553))) (node (node (lf 35736342732817) (lf 128653330300956) (lf 122058139484230) (lf 35736342732817)) (node (lf 57729259987013) (lf 1117009263874179124) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030211084363) (lf 1130507971080994852) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457357) (lf 1044931879969292300) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 7231862349700968775702) (lf 1597603)) (node (lf 846773498580074636) (lf 14630551642) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040730831) (lf 9150566950839874437184) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 138002669535300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6346382602072256233604) (lf 819749693805658123) (lf 127555697704992) (lf 6346382602072256233604)) (node (lf 9076653869361651925158) (lf 1008892085149630492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 134704134160392) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 101164196773896) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 954875276826345483) (lf 8560199068592405823526) (lf 1237015)) (node (lf 1153027620231151800) (lf 9150404810258172526636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1130514567211335702) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 7969903241739952013320) (lf 3375405) (lf 3375405))) (node (node (lf 12013854883) (lf 11543150636) (lf 1044949475913433156) (lf 12013854883)) (node (lf 128106595131529) (lf 837769592960401462) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126029664987136202) (lf 1130507971215212582) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3162463) (lf 114359141613588) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000375941) (lf 13422878792) (lf 972891878788366358) (lf 10000375941)) (node (lf 12819226791) (lf 1008892084880736284) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1117004865827799116) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 1130534361910591562) (lf 2040055) (lf 2040055))) (node (node (lf 1187975) (lf 109960223064116) (lf 855780697230000164) (lf 1187975)) (node (lf 1414164371814629418) (lf 1053936877918584872) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 1130494775330652172) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 936838891573641224) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 1035947770391609434) (lf 118759605272664) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 9150638997438796218412) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185963174) (lf 138002265882650) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3359035) (lf 666609715362562060) (lf 3359035) (lf 3359035))) (node (node (lf 11544076420) (lf 14227767348) (lf 11544076420) (lf 11544076420)) (node (lf 99740291179273090748661770) (lf 1008906378800791606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307833036972) (lf 16845832234) (lf 130307833036972) (lf 130307833036972)) (node (lf 3359079) (lf 7010501419716539875348) (lf 3359079) (lf 3359079)))) (node (node (node (lf 40134926016521) (lf 16644104312) (lf 91264163037210) (lf 40134926016521)) (node (lf 3959873587) (lf 1116978477548339228) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1117021358502264932) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445854497302812360920) (lf 630578719320277000) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214731789) (lf 1035927979182309430) (lf 936853187104063524) (lf 2214731789)) (node (lf 35738356244535) (lf 918839882200645672) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 1103472078591655956) (lf 14967070927) (lf 14967070927)) (node (lf 3211543) (lf 101166882029576) (lf 3211543) (lf 3211543))) (node (node (lf 103364630315148) (lf 1117019160754192486) (lf 1044953872617767000) (lf 103364630315148)) (node (lf 117111478853765) (lf 1008911876090232884) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258153) (lf 16442245152) (lf 7047258153) (lf 7047258153)) (node (lf 3195205) (lf 972854491231764492) (lf 3195205) (lf 3195205))) (node (node (lf 1035923583015338118) (lf 105565599039546) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 9150449853951027707962) (lf 59928551710789) (lf 59928551710789)) (node (lf 1076488969238724782) (lf 138002266718282) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3359091) (lf 972874286468104212) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1044949472692207636) (lf 1204357)) (node (lf 1351139264859291684) (lf 128656283091016) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1062963875027697804) (lf 8634112156672061128762) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007251) (lf 138004682702958) (lf 2007251) (lf 2007251))) (node (node (lf 42334217805837) (lf 105562444922920) (lf 101166210138144) (lf 42334217805837)) (node (lf 11437512784544503578646) (lf 9150485866255372320796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254427451542) (lf 1130494775062216712) (lf 135254427451542) (lf 135254427451542)) (node (lf 7986733119) (lf 792716006916276232) (lf 7986733119) (lf 7986733119))) (node (node (lf 1220629) (lf 981890277923356683) (lf 114361558679590) (lf 1220629)) (node (lf 175926223028256) (lf 1117019159478976552) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772475619) (lf 1130493676490096662) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 7969849198544423469064) (lf 3211559) (lf 3211559))) (node (node (lf 10625756967207516225552) (lf 12214255656) (lf 118761215950936) (lf 10625756967207516225552)) (node (lf 57729259986953) (lf 123152013983796) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801099) (lf 1130514568150859812) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424597) (lf 882782497476739084) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 11543863340) (lf 882802294054748182) (lf 1409359877)) (node (lf 1062952877763625100) (lf 15033204832) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978771065200842) (lf 9150593972437638709312) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 958549) (lf 1103509465208782916) (lf 958549) (lf 958549))) (node (node (lf 7527046286980775231620) (lf 954857684640038923) (lf 13959217184) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 1053928081826021404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 1130525561388253192) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 101164196823048) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 1035940073810214988) (lf 1044949473900167206) (lf 10256632915856606773254)) (node (lf 1597507) (lf 918828888695078956) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 1103512760656707606) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506477) (lf 8560262102494514708488) (lf 3506477) (lf 3506477))) (node (node (lf 29139809902627) (lf 112161729380396) (lf 127557308317766) (lf 29139809902627)) (node (lf 128107668906121) (lf 7379562420672666271798) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742821) (lf 137999849930790) (lf 7315742821) (lf 7315742821)) (node (lf 3375457) (lf 96766955618324) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 14227767307) (lf 91262015504410) (lf 13221666949)) (node (lf 106114751783085) (lf 774704901304713244) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 1053958868151599188) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 1103509466550960216) (lf 2023607) (lf 2023607))) (node (node (lf 1302667) (lf 119852807651339) (lf 114361021792292) (lf 1302667)) (node (lf 11584834533905444192282) (lf 116553870114856) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066955) (lf 138001058463756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 1117012562409111563) (lf 999903582692819006) (lf 18143888236557)) (node (lf 46734412161093) (lf 1008906378532012084) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274597) (lf 138004682096666) (lf 7047274597) (lf 7047274597)) (node (lf 3506491) (lf 8191020978444014092300) (lf 3506491) (lf 3506491))) (node (node (lf 56628540153895) (lf 15435874356) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 1053942375477182518) (lf 129206509478091) (lf 129206509478091)) (node (lf 909415) (lf 138002265882666) (lf 909415) (lf 909415)) (node (lf 3441003) (lf 7969732111551181389844) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205152082650513412) (lf 864776894657298443) (lf 12349472794) (lf 9740205152082650513412)) (node (lf 12282388627) (lf 7379535384781250838556) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 16845283354) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 666607513789169672) (lf 2056427) (lf 2056427))) (node (node (lf 14026940557) (lf 864793387331960843) (lf 972867685371658276) (lf 14026940557)) (node (lf 4228341815) (lf 105559827677224) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 137998641741844) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 114361021562888) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 94568469331996) (lf 114361961480254) (lf 4228128799)) (node (lf 918844288368394372) (lf 918844280247222324) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032777) (lf 16846028832) (lf 8121032777) (lf 8121032777)) (node (lf 3227975) (lf 855760899175350284) (lf 3227975) (lf 3227975))) (node (node (lf 22542605918217) (lf 119859250413626) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254455082893380) (lf 8486403096093294919738) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 24696963176) (lf 138003206242392) (lf 24696963176) (lf 24696963176)) (node (lf 3375481) (lf 114361558532116) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 7969876226739257507860) (lf 155653)) (node (lf 1333122667058085896) (lf 136351925076026) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 114912724082885) (lf 9150503897146556252218) (lf 114912724082885) (lf 114912724082885)) (node (lf 958515) (lf 138004682637422) (lf 958515) (lf 958515))) (node (node (lf 109960357789828) (lf 1035913685531148316) (lf 13960151066) (lf 109960357789828)) (node (lf 1387172460461703188) (lf 837755299309240348) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1098997070630109332) (lf 16846028917) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056429) (lf 828743704423596040) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 981886982677020730) (lf 8781695104366632828964) (lf 1543675923)) (node (lf 106115691405487) (lf 1117004865827602472) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179345) (lf 1130511268542185492) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375389) (lf 882806691161735176) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 109961632350236) (lf 114362364133444) (lf 4228112407)) (node (lf 12027628456416746422278) (lf 981896874993221684) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136355080093896) (lf 138004682096672) (lf 136355080093896) (lf 136355080093896)) (node (lf 3162443) (lf 7231862344203410636812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 3506559) (lf 82468069916694) (lf 1335431)) (node (lf 103915728511141) (lf 119860995244116) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 8043735284817523802176) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 138002669486142) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 123151745089547) (lf 11811733536) (lf 95118293082253)) (node (lf 105015777091735) (lf 8265096193911231774748) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 138001058430984) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014103650366) (lf 936831194992132104) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117108525670533) (lf 1035933476740448320) (lf 882796791127900198) (lf 117108525670533)) (node (lf 106115691389105) (lf 981879282806980652) (lf 106115691389105) (lf 106115691389105)) (node (lf 1053968771877191842) (lf 138001058545686) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3457321) (lf 7969876220142187741192) (lf 3457321) (lf 3457321))) (node (node (lf 3422871587) (lf 14227767336) (lf 8191237178713918963774) (lf 3422871587)) (node (lf 12101532535098123534404) (lf 136347495727156) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13355938164705535475754) (lf 137999849701414) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3342681) (lf 7231799298206673846292) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630618117) (lf 12214951990) (lf 999900282413105174) (lf 4630618117)) (node (lf 7449468971) (lf 16643981412) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 954873078876897352) (lf 123709085524113) (lf 123709085524113)) (node (lf 991351) (lf 138003608223814) (lf 991351) (lf 991351))) (node (node (lf 253963) (lf 1035922481624170540) (lf 792724804888477732) (lf 253963)) (node (lf 16644513974) (lf 819749693805658152) (lf 16644513974) (lf 16644513974)) (node (lf 136904298930377) (lf 666609718516678668) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 1044909887320227848) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 116554944118795) (lf 127555160834090) (lf 32437539397651)) (node (lf 6644359235) (lf 8634058105779951190060) (lf 6644359235) (lf 6644359235)) (node (lf 135805726957799) (lf 16844668954) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473717) (lf 6051198665889813790732) (lf 3473717) (lf 3473717))) (node (node (lf 55528894308389) (lf 128654404042796) (lf 1071984268622545000) (lf 55528894308389)) (node (lf 8560262142083443753096) (lf 918834386253217846) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 892973) (lf 1130522264866586662) (lf 892973) (lf 892973)) (node (lf 3539297) (lf 972858889278324756) (lf 3539297) (lf 3539297)))) (node (node (node (lf 319495) (lf 1106020) (lf 111055640723482) (lf 319495)) (node (lf 864788446912544912) (lf 819740897712701468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 8634112174264247173210) (lf 1728659) (lf 1728659)) (node (lf 1693419988130267224) (lf 5460866824533992112136) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695879) (lf 136348502523956) (lf 882806693040783396) (lf 1695879)) (node (lf 12953559227) (lf 837769590141796392) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 1130514566540247052) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 936839991085285384) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 1117015861950873696) (lf 13960085574) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 954865381221548084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274569) (lf 16443113504) (lf 7047274569) (lf 7047274569)) (node (lf 3375425) (lf 738667307118837772) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120685952419553286) (lf 112162400469046) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314800843) (lf 7527136375461634375738) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 16443179184) (lf 131407411994831) (lf 131407411994831)) (node (lf 3375473) (lf 7010510426915794632724) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 114359141974036) (lf 548875)) (node (lf 90067113590792198824411146) (lf 12885721152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 8634058113476532584506) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 16845832262) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 94560953106443) (lf 13959217178) (lf 221195)) (node (lf 1499191) (lf 7527136358968959959068) (lf 1499191) (lf 1499191)) (node (lf 14967054547) (lf 1103463281693196296) (lf 14967054547) (lf 14967054547)) (node (lf 2105533) (lf 936830095480487944) (lf 2105533) (lf 2105533))) (node (node (lf 5570256915) (lf 1053944574500093959) (lf 114361021808678) (lf 5570256915)) (node (lf 864796144299327662) (lf 1053962166686400552) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 140752589668568) (lf 138002669142036) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490077) (lf 972878683709308936) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 123155772080156) (lf 111063023042630) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 981901273039798324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093896) (lf 138000521789476) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375437) (lf 882802293383659532) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 100064618266635) (lf 82468069965846) (lf 1597579)) (node (lf 130304007577741) (lf 128657088397396) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 9150539929242110165056) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 1130534361105285182) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 136347495235595) (lf 13960151072) (lf 112710479093893)) (node (lf 100617327796375) (lf 8486484144393913319452) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054346960968) (lf 134699301781512) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 141303889002688) (lf 74768938385416) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 116558232961156) (lf 1053952271081603083) (lf 114360349933606) (lf 116558232961156)) (node (lf 141300197695665) (lf 1116987273641361452) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678058756990325784612) (lf 1130511268676403222) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244331) (lf 114358336667656) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 15435874344) (lf 114362363199556) (lf 11208532131)) (node (lf 114912455598217) (lf 7379535399074901999670) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234498250) (lf 134702523793446) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3473755) (lf 101165002080276) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000343173) (lf 12885426183) (lf 8560172038198548529174) (lf 10000343173)) (node (lf 11879702695) (lf 85765396955164) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 9150620998433449492552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974903) (lf 138002669584458) (lf 974903) (lf 974903))) (node (node (lf 647215) (lf 102258474123275) (lf 96768029442084) (lf 647215)) (node (lf 34638576115739) (lf 1008900880973791272) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 134699569856524) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 828752500516749320) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 1117009265149542484) (lf 107764488994884) (lf 50031738707987)) (node (lf 14161584323) (lf 1035922479141126188) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 138001863180314) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408183) (lf 828743704692031500) (lf 3408183) (lf 3408183))) (node (node (lf 94569074278532) (lf 12885426228) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 8486484158687564480566) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 1130534359494672422) (lf 15906726093) (lf 15906726093)) (node (lf 3457381) (lf 738671705568083988) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 15704580202) (lf 90164651393050) (lf 1368199)) (node (lf 3691421747) (lf 981870486713958428) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 9150639026026098540640) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956185273) (lf 6124949611188743929864) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7600842271574581133446) (lf 1008906378532012043) (lf 999900283352629284) (lf 7600842271574581133446)) (node (lf 12953559197) (lf 1008908577555300392) (lf 12953559197) (lf 12953559197)) (node (lf 12913153249393756454942) (lf 1130485979774369812) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195157) (lf 855758700152176648) (lf 3195157) (lf 3195157))) (node (node (lf 12617752724) (lf 136348770959460) (lf 118761215885400) (lf 12617752724)) (node (lf 117111747289283) (lf 900825483422728244) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273269289) (lf 134702925594656) (lf 57731273269289) (lf 57731273269289)) (node (lf 3522881) (lf 76970511777804) (lf 3522881) (lf 3522881))) (node (node (lf 127005875298467) (lf 126456051843126) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058123378647646346) (lf 864793389747929146) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 138001864065092) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3482023) (lf 101166882127892) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 936859783100186644) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1035930175722520634) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 134704671424600) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 102258474024971) (lf 101166075904032) (lf 1663115)) (node (lf 65425170161703) (lf 8486367050803601473564) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830153938) (lf 137997836304392) (lf 135254830153938) (lf 135254830153938)) (node (lf 1153058959936815292) (lf 675614712641273864) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12013723795) (lf 1116994971498381370) (lf 882806693175001126) (lf 12013723795)) (node (lf 860289795624386718) (lf 126450683117608) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 137998775828502) (lf 6913040483) (lf 6913040483)) (node (lf 3244321) (lf 855758700689211400) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 136349911810076) (lf 127555697705030) (lf 53330676293661)) (node (lf 40136939708425) (lf 119853479051316) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084331) (lf 1130511269615927332) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490125) (lf 101164465569804) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 1105960) (lf 828753600967917590) (lf 7158066364012550996100)) (node (lf 1062952877965025444) (lf 126458467762266) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14966972619) (lf 1008911876358930496) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 1103500669115629636) (lf 2007157) (lf 2007157))) (node (node (lf 7526974222789667537028) (lf 837764092583575563) (lf 104458302767136) (lf 7526974222789667537028)) (node (lf 9076653869361651925142) (lf 8634085118581622439964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 138002669043720) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 882780298318921736) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856606773254) (lf 981896874993221643) (lf 8781559997477323096102) (lf 10256632915856606773254)) (node (lf 1153027620231151792) (lf 837764095402262572) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029942616135) (lf 138002669158422) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391789) (lf 972891877848842248) (lf 3391789) (lf 3391789))) (node (node (lf 15235080355) (lf 100067101294636) (lf 1044946171204288582) (lf 15235080355)) (node (lf 128107668971721) (lf 8486340043499488362550) (lf 128107668971721) (lf 128107668971721)) (node (lf 1126030764498763978) (lf 1103489671985922086) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3211615) (lf 972858889278275604) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074117765) (lf 13691314252) (lf 1044949472826425366) (lf 11074117765)) (node (lf 16040452263) (lf 85768618180636) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1008922871475208276) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 138003609157726) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 109955995041803) (lf 882802294994272292) (lf 1302673)) (node (lf 1414164371814629402) (lf 1116987273641295912) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 137998104870924) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 8781388844198808289288) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 1053962166686400519) (lf 122058140155998) (lf 85232590957989897410068490)) (node (lf 1017928978064244931) (lf 837769590141796404) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365787996326) (lf 16846028826) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3391803) (lf 7453151215494289850380) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 14630469684) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 8634085132875273601078) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 138001460477994) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 738671707447132180) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9740061023700435124228) (lf 16643981323) (lf 107756703268890) (lf 9740061023700435124228)) (node (lf 3959840803) (lf 819740900799725596) (lf 3959840803) (lf 3959840803)) (node (lf 102762974708232082422267924) (lf 9150639029324633423974) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445854497302812360888) (lf 936825697433911304) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214731785) (lf 1116992772206690358) (lf 936856485638996004) (lf 2214731785)) (node (lf 35738356244527) (lf 954868679756480552) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070879) (lf 1130493676355878932) (lf 14967070879) (lf 14967070879)) (node (lf 3227927) (lf 855780695350951944) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 1117021358502264843) (lf 1071984266475061352) (lf 1302559)) (node (lf 117111747289221) (lf 105559827677236) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 16844898336) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227973) (lf 738667307118886924) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981061849222) (lf 109963645616186) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 8043681238323460374586) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522370664) (lf 16443375792) (lf 202317522370664) (lf 202317522370664)) (node (lf 3391859) (lf 882806691967041556) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1071971070456479764) (lf 1335429)) (node (lf 11068532857727317475340) (lf 136352864600136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062962225558880396) (lf 900825485301841984) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 1130511271360757822) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 112155286634507) (lf 91264163037216) (lf 80999653353768227677749252)) (node (lf 105015777091763) (lf 8486421093999130017820) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830153878) (lf 137997836435464) (lf 135254830153878) (lf 135254830153878)) (node (lf 7449862207) (lf 828744803935240200) (lf 7449862207) (lf 7449862207))) (node (node (lf 46732801187861) (lf 1008911876090232843) (lf 972878685722574886) (lf 46732801187861)) (node (lf 175926223028256) (lf 1117021358502264872) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 1130494776001740822) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 8781505937789120135176) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 12482723880) (lf 127557308973160) (lf 1335331)) (node (lf 57730333745221) (lf 1053965465221333044) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076801067) (lf 134704134389796) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490133) (lf 972854491232124940) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 425991) (lf 972874286602321942) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 128657893703776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858317001) (lf 1035933474257403968) (lf 114912858317001) (lf 114912858317001)) (node (lf 958517) (lf 1130534361507938372) (lf 958517) (lf 958517))) (node (node (lf 139275) (lf 981879282806915083) (lf 118753161953312) (lf 139275)) (node (lf 136902151184567) (lf 1116978477548732444) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 1103509461182251016) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 882780298318970888) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 1053954470104891403) (lf 8781695105466144456742) (lf 100615985488019)) (node (lf 4765294659) (lf 8633995055385167888428) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1130534358420930582) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522861) (lf 8781695088973470040072) (lf 3522861) (lf 3522861))) (node (node (lf 55528088969251) (lf 116559775957036) (lf 1044949476316086346) (lf 55528088969251)) (node (lf 972891882211803272) (lf 7527136373262611120182) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315742797) (lf 1130514568285077542) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 101165002129428) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221798021) (lf 14630838362) (lf 2818834458) (lf 13221798021)) (node (lf 106114751766673) (lf 6862963500321660567580) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 1117009263874310228) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 1130534362850115672) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 6711312395) (lf 972874287541846052) (lf 1433739)) (node (lf 1126004373065261234) (lf 119852807651368) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1126021967331868874) (lf 1130507969470382092) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260685) (lf 7010510420318724866056) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 1117012563684425818) (lf 1044939578966605886) (lf 15944730714125)) (node (lf 55530505183301) (lf 100062269456436) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 137999715434528) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522875) (lf 8559955859918876213260) (lf 3522875) (lf 3522875))) (node (node (lf 30239724199971) (lf 15704342580) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410282221763) (lf 1116992771199893558) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449927759) (lf 16846028842) (lf 7449927759) (lf 7449927759)) (node (lf 3457387) (lf 8781388850795878055956) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205152083120300038) (lf 918820090991050763) (lf 13960085530) (lf 9740205152083120300038)) (node (lf 12550824099) (lf 7527109337371195686940) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530389) (lf 137999716098084) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 6051198663690790535176) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 864793392365174842) (lf 1044925280483328036) (lf 11879456905)) (node (lf 4228341807) (lf 1053947873035026472) (lf 4228341807) (lf 4228341807)) (node (lf 193520556818520) (lf 138000521658388) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162395) (lf 972874285662797832) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 10469408796) (lf 972881985465417790) (lf 6375612447)) (node (lf 954873085387358340) (lf 981894675969933364) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121032745) (lf 134704670638112) (lf 8121032745) (lf 8121032745)) (node (lf 3260743) (lf 76970511826956) (lf 3260743) (lf 3260743))) (node (node (lf 57727112241189) (lf 123157785346106) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124496039062568972) (lf 8265060181606887161914) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 24696946792) (lf 138003608895582) (lf 24696946792) (lf 24696946792)) (node (lf 3408249) (lf 1044936278552674324) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 8191237155624174780436) (lf 286725)) (node (lf 25841543503907) (lf 116561118134336) (lf 25841543503907) (lf 25841543503907)) (node (lf 130306155323595) (lf 8265096210403906191418) (lf 130306155323595) (lf 130306155323595)) (node (lf 974947) (lf 134702926594110) (lf 974947) (lf 974947))) (node (node (lf 109960827576454) (lf 1053928081825431563) (lf 999903577189629978) (lf 109960827576454)) (node (lf 11363716796102272647188) (lf 8633913981795782049820) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9002984002601856041108) (lf 138003608412254) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056381) (lf 7010429355525432049672) (lf 2056381) (lf 2056381))) (node (node (lf 1812111379) (lf 102261292744715) (lf 101166210170918) (lf 1812111379)) (node (lf 106115691405471) (lf 981901273039798312) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490641) (lf 134700107087892) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391773) (lf 101164197134344) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 112160655638556) (lf 972885284000301124) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 1008918473160097844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644907238) (lf 1130494776941264932) (lf 16644907238) (lf 16644907238)) (node (lf 3195211) (lf 7969732107153134878732) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 3539327) (lf 972859988789903382) (lf 1597575)) (node (lf 97318390243469) (lf 123159530176596) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 8265096213702441074752) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 1103500668712976446) (lf 2056419) (lf 2056419))) (node (node (lf 112710479126669) (lf 9328951336) (lf 118759067680800) (lf 112710479126669)) (node (lf 101717107859607) (lf 954848889621086236) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 1130507969201946632) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018081) (lf 7969669054559328321544) (lf 17249018081) (lf 17249018081))) (node (node (lf 85771907383428) (lf 1053947873035026443) (lf 936856485773213734) (lf 85771907383428)) (node (lf 141300197744825) (lf 1008900880973856812) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139018789) (lf 1103486372377247766) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522857) (lf 8560172030501967134728) (lf 3522857) (lf 3522857))) (node (node (lf 6644097059) (lf 14630469672) (lf 114361960546366) (lf 6644097059)) (node (lf 12101532535098123517960) (lf 1117019159478976564) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13355938164705535279146) (lf 134701986922534) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3359067) (lf 675621312663830548) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 12483354682) (lf 936856484699471894) (lf 4630683653)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 1008916274405441608) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 134705744511046) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 1053936877918584843) (lf 828753601907441700) (lf 385035)) (node (lf 136352328261814) (lf 864785690750451752) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454554312) (lf 1103463281961631756) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3547567) (lf 6125057697579801018376) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 1053958868151468043) (lf 13960151082) (lf 50029725442067)) (node (lf 5570650179) (lf 9150566939844758159404) (lf 5570650179) (lf 5570650179)) (node (lf 131407277777063) (lf 16845766682) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506485) (lf 6124985642184786214924) (lf 3506485) (lf 3506485))) (node (node (lf 55528894341157) (lf 136350985551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 8043735279319965663286) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1103503965637296166) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 1044916484389994516) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 1138788) (lf 13958905882) (lf 581639)) (node (lf 105564995960976) (lf 837755296490618908) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 1035951066443448416) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 5534653800828964536328) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433759) (lf 136347495333899) (lf 101166076182564) (lf 1433759)) (node (lf 12685107373) (lf 100062269456424) (lf 12685107373) (lf 12685107373)) (node (lf 6510338139) (lf 138002669076492) (lf 6510338139) (lf 6510338139)) (node (lf 3293455) (lf 7969741112153366380552) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305586188) (lf 126453166162020) (lf 118759067680838) (lf 1279039888305586188)) (node (lf 97926681115941660810297348) (lf 1008908577555300404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274537) (lf 16845766688) (lf 7047274537) (lf 7047274537)) (node (lf 3408193) (lf 747674506507796492) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120685952352403462) (lf 116560447045686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 7822284280641524072506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994799) (lf 16845832368) (lf 131407411994799) (lf 131407411994799)) (node (lf 3408241) (lf 747678906701889556) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 972858889278636052) (lf 286739)) (node (lf 90068884478223274941366282) (lf 128655746220096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 1008908577824047162) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 138002266783818) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 94567328481320) (lf 118753161953306) (lf 352267)) (node (lf 34638307680295) (lf 8043645193033766928412) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564352151) (lf 1130484879457419272) (lf 14564352151) (lf 14564352151)) (node (lf 2007277) (lf 7969660047360073564168) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 1053944574500093963) (lf 972874287676063782) (lf 10134659219)) (node (lf 864796144299327646) (lf 1117012562409111592) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 140752589668560) (lf 1103509461987557396) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522845) (lf 999900281473581064) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 10469802012) (lf 13960151110) (lf 14966841503)) (node (lf 1646665) (lf 1008922871206674484) (lf 1646665) (lf 1646665)) (node (lf 16644907208) (lf 134702523777060) (lf 16644907208) (lf 16644907208)) (node (lf 3391821) (lf 96766419058700) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 10470088732) (lf 1044917583901622294) (lf 1335443)) (node (lf 103915460010125) (lf 136353669906516) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 981890278594658368) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 134703328313412) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835717) (lf 136348770959400) (lf 118759604551712) (lf 112711552835717)) (node (lf 105015642742935) (lf 8634058096983858167836) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248486494280) (lf 137997836664840) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3187075) (lf 738665108095582216) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 1117002667811340360) (lf 972868784883286054) (lf 954848892909928580)) (node (lf 869299194305118384) (lf 819749696892747820) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076771388835266596) (lf 134700241305622) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260715) (lf 972852292208869384) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 15704342568) (lf 1044942872669372484) (lf 12013838499)) (node (lf 128107668906181) (lf 7527109351664846848054) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764565946594) (lf 138001058676774) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3490139) (lf 855765297221812244) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 114359276191766) (lf 11074084997)) (node (lf 12819243183) (lf 864776894657396764) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 954875277900152908) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 1130522267282505802) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 105557411659787) (lf 114360215486500) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 94564711235624) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 137998104739852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 7010501413119470108680) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 1008926169741606923) (lf 12349472838) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 1053936877919043628) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365787996386) (lf 16442245146) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3424567) (lf 7010429357724455305228) (lf 3424567) (lf 3424567))) (node (node (lf 11074289796) (lf 13422362676) (lf 11074289796) (lf 11074289796)) (node (lf 58829979607107) (lf 8634058111277509328950) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 16443113514) (lf 15906726061) (lf 15906726061)) (node (lf 3506533) (lf 792723704303091732) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 15704342539) (lf 114360215437338) (lf 1122313)) (node (lf 3959857203) (lf 85768618278940) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1053968763756265572) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956054201) (lf 828739306377019400) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187857) (lf 100062269456395) (lf 1044936279626416164) (lf 1187857)) (node (lf 12684992669) (lf 1053944574500093992) (lf 12684992669) (lf 12684992669)) (node (lf 15101321435) (lf 137998641610772) (lf 15101321435) (lf 15101321435)) (node (lf 3227925) (lf 74771488653320) (lf 3227925) (lf 3227925))) (node (node (lf 12617752716) (lf 1053968765970890854) (lf 127557308907624) (lf 12617752716)) (node (lf 117111747322053) (lf 918839882200645684) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121032805) (lf 138001460477984) (lf 8121032805) (lf 8121032805)) (node (lf 3547567) (lf 909804095509053452) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 128655075131446) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 8486367067296275890234) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344681134) (lf 16443113542) (lf 131407344681134) (lf 131407344681134)) (node (lf 3506545) (lf 96766955929620) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 972891878654148628) (lf 1106053)) (node (lf 24741897609229) (lf 123158724870216) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 1053944574500438074) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056437) (lf 138003608961118) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 102263909990440) (lf 90164651393056) (lf 1155085)) (node (lf 65424633159703) (lf 9150449837458353291292) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060287918230) (lf 137997836353544) (lf 122060287918230) (lf 122060287918230)) (node (lf 7986864223) (lf 675614713043927048) (lf 7986864223) (lf 7986864223))) (node (node (lf 14161207443) (lf 918839882200645643) (lf 101166210400294) (lf 14161207443)) (node (lf 1581121) (lf 136347495727144) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 134700240994326) (lf 7181475939) (lf 7181475939)) (node (lf 3277089) (lf 7453340364479616499720) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808796176) (lf 11543085096) (lf 130854232637510) (lf 10625612834976808796176)) (node (lf 57730333745223) (lf 1053962166686400564) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930565173291) (lf 134701180829732) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375445) (lf 114361558466572) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 1138728) (lf 7231871356900223533078) (lf 1089541)) (node (lf 1062946280693858444) (lf 128657491050586) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 8486511185782886891584) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 1130522266879852612) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 864785690750451723) (lf 107756837699616) (lf 7527046280383705464964)) (node (lf 9076626847213796245654) (lf 9150593952646429409308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 1103500665089097736) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 74771488522248) (lf 3260675) (lf 3260675))) (node (node (lf 1252017190627065862) (lf 1008918473160097803) (lf 972891879862108198) (lf 1252017190627065862)) (node (lf 1153027620231119024) (lf 864785693166534700) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616103) (lf 1130525562327777302) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440941) (lf 1044949471886901256) (lf 3440941) (lf 3440941))) (node (node (lf 1017911383462019235) (lf 102266124582956) (lf 1071967769371164742) (lf 1017911383462019235)) (node (lf 119311039013001) (lf 8633913996089433210934) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 1130511269750145062) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 738671705165398036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 13690830859) (lf 8560289131788860375062) (lf 13221601413)) (node (lf 16040583343) (lf 1053928081825529884) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 9150593983432754987092) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 134705745363048) (lf 2023655) (lf 2023655))) (node (node (lf 1433745) (lf 112155286732811) (lf 96768029671460) (lf 1433745)) (node (lf 1414164371814563866) (lf 100059182432296) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 134701986709516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 747672307753074696) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1053962166686400523) (lf 127555698294888) (lf 1286173)) (node (lf 1613893) (lf 864791188308672564) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 118755108257818) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440955) (lf 936830095748923404) (lf 3440955) (lf 3440955))) (node (node (lf 30239321546787) (lf 15033172020) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291233317385788735498) (lf 9150593966940080570422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909419) (lf 138001863180330) (lf 909419) (lf 909419)) (node (lf 3359083) (lf 7453223277486374420500) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205138888510980100) (lf 774704900767711243) (lf 4697964570) (lf 9740205138888510980100)) (node (lf 12550856883) (lf 8486322014807327686684) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 137998105485324) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445854497302812229816) (lf 7969624018563054534664) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731940489) (lf 1116992771199516683) (lf 8560172045895129923620) (lf 9731940489)) (node (lf 4362592315) (lf 981890277923356712) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926708908190) (lf 1103473178103300116) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 882802293115224072) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 1117021359777448042) (lf 882809992917844030) (lf 2214846491)) (node (lf 954875284611965122) (lf 1035933474257109044) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66527500738601) (lf 138002265882656) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162439) (lf 747674506507845644) (lf 3162439) (lf 3162439))) (node (node (lf 1035927981531652230) (lf 112162668904506) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928551710733) (lf 8265042167208377647162) (lf 59928551710733) (lf 59928551710733)) (node (lf 202317522370664) (lf 16846028976) (lf 202317522370664) (lf 202317522370664)) (node (lf 3424627) (lf 101165002440724) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 8560262109091584475156) (lf 1597573)) (node (lf 1351139264859291660) (lf 116561923440716) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1062963875027648652) (lf 918839883811356736) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056439) (lf 138001460543550) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 116553870016523) (lf 114360349671456) (lf 81000833945388945089052676)) (node (lf 101717107957927) (lf 8633995046589074866204) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830104726) (lf 134701986676744) (lf 135254830104726) (lf 135254830104726)) (node (lf 210014640652382) (lf 7231799291609604079624) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10182836931262867980292) (lf 105562176782400) (lf 999900283486847014) (lf 10182836931262867980292)) (node (lf 21475368992) (lf 819749693805723692) (lf 21475368992) (lf 21475368992)) (node (lf 15504007331) (lf 137998775959574) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 882780298453483528) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 12885426216) (lf 130855843856494) (lf 2617548835)) (node (lf 48933166948361) (lf 1117015860944044084) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 1103500666968145956) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539285) (lf 1044912086343794700) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 1105972) (lf 882806692101259286) (lf 4630585349)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 1053947873035321408) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040053) (lf 138002265882694) (lf 2040053) (lf 2040053))) (node (node (lf 385041) (lf 1008900880973791243) (lf 127550328717344) (lf 385041)) (node (lf 12886417590) (lf 8634112140179386712092) (lf 12886417590) (lf 12886417590)) (node (lf 123709622493385) (lf 1130531058946473992) (lf 123709622493385) (lf 123709622493385)) (node (lf 3416479) (lf 74771488571400) (lf 3416479) (lf 3416479))) (node (node (lf 12282159251) (lf 1117004865827602443) (lf 12349472810) (lf 12282159251)) (node (lf 5033730115) (lf 9150503889449974857772) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 16844587034) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 5534689831825006821388) (lf 3375413) (lf 3375413))) (node (node (lf 29140078338083) (lf 123156845821996) (lf 8781695125257353756746) (lf 29140078338083)) (node (lf 1044949476249731208) (lf 864791190724673590) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742765) (lf 114360350318630) (lf 7315742765) (lf 7315742765)) (node (lf 3440993) (lf 855765297221861396) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 14630469643) (lf 12348293146) (lf 1105927)) (node (lf 864788446912544912) (lf 7822194192156302082076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 1008926170010091610) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 1130534363252768862) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695883) (lf 9328951348) (lf 1044931881579905060) (lf 1695883)) (node (lf 137451705696443) (lf 123151745187880) (lf 137451705696443) (lf 137451705696443)) (node (lf 137453853434066) (lf 1130511268005314572) (lf 137453853434066) (lf 137453853434066)) (node (lf 3162383) (lf 7231871349203642138632) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 123152013983755) (lf 107763951255620) (lf 18143888187405)) (node (lf 55531042054213) (lf 1053942375476805684) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 134701314785312) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244351) (lf 8781316788803793485836) (lf 3244351) (lf 3244351))) (node (node (lf 88858040197222780681601030) (lf 16643981364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 8634112154473037873206) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 138003205521450) (lf 7449960551) (lf 7449960551)) (node (lf 3506539) (lf 747678904822841364) (lf 3506539) (lf 3506539)))) (node (node (node (lf 79174032212100) (lf 981870486713761803) (lf 118759067680794) (lf 79174032212100)) (node (lf 12550824083) (lf 7822257242551085383708) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 16845283370) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056379) (lf 6124985639985762959368) (lf 2056379) (lf 2056379))) (node (node (lf 14026940553) (lf 918836583665713163) (lf 972891879727890468) (lf 14026940553)) (node (lf 4228341791) (lf 109957874253864) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457315872) (lf 134702523645972) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195163) (lf 1044931879700856840) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 100066027552796) (lf 1044939579503476798) (lf 2080595991)) (node (lf 954875284410613892) (lf 1008916274136809524) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047028777) (lf 138003608223776) (lf 7047028777) (lf 7047028777)) (node (lf 3293511) (lf 114358604791820) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241161) (lf 12483067962) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495254455082893324) (lf 918836585276473402) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 974965) (lf 134705745100904) (lf 974965) (lf 974965)) (node (lf 3424633) (lf 936853186030321684) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 8560172037099036901396) (lf 548869)) (node (lf 32438747504683) (lf 119859653066816) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 954865382295502906) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 134703329247300) (lf 974931) (lf 974931))) (node (node (lf 1138699) (lf 1116978477548142603) (lf 107756837699610) (lf 1138699)) (node (lf 11363716796102272647188) (lf 9150422815860589019164) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098995421161226388) (lf 138004682154094) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105589) (lf 7231790284410349322248) (lf 2105589) (lf 2105589))) (node (node (lf 1812127763) (lf 102263910334522) (lf 101166882275366) (lf 1812127763)) (node (lf 105015911309487) (lf 1008922871206674472) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345441489) (lf 137998641971220) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 909828288926007304) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 116558702215196) (lf 999906881764573252) (lf 6375858207)) (node (lf 12027736542807803314182) (lf 112156897542196) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638249672) (lf 137999715483684) (lf 15638249672) (lf 15638249672)) (node (lf 3244363) (lf 828753600296828940) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 1105931) (lf 101165136347158) (lf 1204363)) (node (lf 130304007577765) (lf 14227898452) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 954868680830386240) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 1130525565012131902) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 126453166161960) (lf 107764488110112) (lf 112711552868493)) (node (lf 135802102669479) (lf 8486457122796149047324) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 1103489669972656136) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018049) (lf 8191029983444245594120) (lf 17249018049) (lf 17249018049))) (node (node (lf 954848892909928580) (lf 1116998270033264704) (lf 8191237165519779430438) (lf 954848892909928580)) (node (lf 141300197744817) (lf 94564711301164) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304280644) (lf 1130507970141470742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162411) (lf 8781532959386884407304) (lf 3162411) (lf 3162411))) (node (node (lf 3422904355) (lf 15033172008) (lf 1044949475510779966) (lf 3422904355)) (node (lf 119311039013061) (lf 1117021358502264884) (lf 119311039013061) (lf 119311039013061)) (node (lf 13355929156955920744490) (lf 138000521805862) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391835) (lf 738671705165348884) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 12482723851) (lf 7969876227838769135638) (lf 4630814725)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 1117002666804543560) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147447) (lf 138004279394374) (lf 8121147447) (lf 8121147447))) (node (node (lf 385031) (lf 1116987273641295883) (lf 936839992964333604) (lf 385031)) (node (lf 16644571321) (lf 954857684640038952) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 1130484879725854732) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 738665108498317320) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 1117009264881107028) (lf 1071961172301299754) (lf 50031738724379)) (node (lf 6644392003) (lf 1008900881242652716) (lf 6644392003) (lf 6644392003)) (node (lf 135805324288167) (lf 16845832218) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522869) (lf 666609713483513868) (lf 3522869) (lf 3522869))) (node (node (lf 94569074278532) (lf 12214255668) (lf 94569074278532) (lf 94569074278532)) (node (lf 50032947060803) (lf 954863183272247350) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693613) (lf 1130525563401519142) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 1071938082556870676) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 15436144742) (lf 118753161642010) (lf 1122439)) (node (lf 105564995944592) (lf 900805692213329948) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 1053965465221365856) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 630578716367486984) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695903) (lf 837769590141796363) (lf 114361558663204) (lf 1695903)) (node (lf 12685107357) (lf 864793387331960872) (lf 12685107357) (lf 12685107357)) (node (lf 6376087631) (lf 1130525561656688652) (lf 6376087631) (lf 6376087631)) (node (lf 3326223) (lf 8781397851398063046664) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 128649974808587) (lf 122057602613318) (lf 103914386137229)) (node (lf 112713432342723) (lf 102261292744756) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755017) (lf 16443179040) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440961) (lf 101164465209356) (lf 3440961) (lf 3440961))) (node (node (lf 100617059360931) (lf 119858981978166) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634004080183119200394) (lf 8043645209526441345082) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344877774) (lf 138001461411902) (lf 131407344877774) (lf 131407344877774)) (node (lf 3441009) (lf 936839991890591764) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 999880487445512212) (lf 548883)) (node (lf 90068884532267570048622602) (lf 136352327729216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 8486511182484352008250) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 16443375800) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 3489988619) (lf 972888576092618778) (lf 614411)) (node (lf 30239992635415) (lf 8265006121918684200988) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967054487) (lf 1103464381204840456) (lf 14967054487) (lf 14967054487)) (node (lf 2007229) (lf 8191020976244990836744) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 1053944576715079738) (lf 1044931881714122790) (lf 12013707411)) (node (lf 864796144299262110) (lf 123152013983784) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140752589619408) (lf 1130531059751780372) (lf 140752589619408) (lf 140752589619408)) (node (lf 3178785) (lf 1044936277747367944) (lf 3178785) (lf 3178785))) (node (node (lf 122058542669974) (lf 126454307012636) (lf 118759604551750) (lf 122058542669974)) (node (lf 48933166964805) (lf 116554944118836) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 138001058660388) (lf 1925227) (lf 1925227)) (node (lf 3440973) (lf 972874285931233292) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 10469212171) (lf 792723704437309462) (lf 1597587)) (node (lf 130303739076749) (lf 123159932829786) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 8486484164185122619456) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 138001863196740) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 94561490010123) (lf 122058139484192) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 9150566931048665137180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956297288) (lf 1130514566271811592) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195139) (lf 747672307484540936) (lf 3195139) (lf 3195139))) (node (node (lf 116558702747780) (lf 1117002668079775816) (lf 1044926379994955814) (lf 116558702747780)) (node (lf 9445602264933595545776) (lf 8633895976193365557292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076773038304034852) (lf 137998776188950) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309867) (lf 1071931485487415304) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 16643981352) (lf 972891881875374148) (lf 15235063971)) (node (lf 119310502109321) (lf 8043618185729653817398) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764565946570) (lf 1103486373450989606) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3539291) (lf 81368558288916) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 12885426187) (lf 972859988790263830) (lf 13221568645)) (node (lf 16040468655) (lf 954848888546983964) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229187940496) (lf 1053954470105088076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130791) (lf 1130525565817438282) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 105562444922932) (lf 101166882258980) (lf 1187979)) (node (lf 32439015923739) (lf 1035922479140667432) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275530) (lf 137998104789004) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 738665110377365512) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 119853479051275) (lf 13960151216) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 1116987273641754668) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 16844898330) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3522871) (lf 7231790286609372577804) (lf 3522871) (lf 3522871))) (node (node (lf 94569074278532) (lf 13690830900) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 9150566945342316298294) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 16845766698) (lf 15906480301) (lf 15906480301)) (node (lf 3539301) (lf 828752501322055700) (lf 3539301) (lf 3539301)))) (node (node (node (lf 40134925950981) (lf 15704612970) (lf 101166210138138) (lf 40134925950981)) (node (lf 3557187619) (lf 1035913683047710748) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623812) (lf 1117019159478976612) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136904835801273) (lf 7231754255613330292744) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 100064887078966) (lf 1071957877390688292) (lf 1140957193)) (node (lf 1564735) (lf 900825483422728232) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 137998641659924) (lf 15101321423) (lf 15101321423)) (node (lf 3162391) (lf 972852292208640008) (lf 3162391) (lf 3162391))) (node (node (lf 103364630315148) (lf 1117019160485757030) (lf 999917876343980120) (lf 103364630315148)) (node (lf 112713432342661) (lf 954868679756480564) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258185) (lf 138001863180320) (lf 7047258185) (lf 7047258185)) (node (lf 3178821) (lf 114358604742668) (lf 3178821) (lf 3178821))) (node (node (lf 819750800901554310) (lf 136351656640566) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 8633941019886220738618) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 16845766726) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539313) (lf 114361021661204) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 999913476418420756) (lf 1138821)) (node (lf 1351104630041640972) (lf 13422592072) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 936861435992506508) (lf 1116994970223149114) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 134705745166440) (lf 2007267) (lf 2007267))) (node (node (lf 42334217707533) (lf 105557411561483) (lf 114360215437344) (lf 42334217707533)) (node (lf 11437512784544503578662) (lf 8043681221830785957916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568621060246) (lf 1130493675550572552) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 7986864191) (lf 6124994647185017716744) (lf 7986864191) (lf 7986864191))) (node (node (lf 945853788350218387) (lf 954868679756480523) (lf 909828290939273254) (lf 945853788350218387)) (node (lf 21475369022) (lf 1053968763756265512) (lf 21475369022) (lf 21475369022)) (node (lf 6913024035) (lf 137998775877654) (lf 6913024035) (lf 6913024035)) (node (lf 3162407) (lf 936853185225015304) (lf 3162407) (lf 3162407))) (node (node (lf 10625756950164884652048) (lf 426024) (lf 972888582535184458) (lf 10625756950164884652048)) (node (lf 48933166964745) (lf 1117012562409111604) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930564976683) (lf 137999715713060) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391829) (lf 972878683977744396) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 11543085067) (lf 747680006213517334) (lf 872488965)) (node (lf 1062952877965025420) (lf 136354072559706) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040845519) (lf 8634085138372831739968) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 1130525565414785092) (lf 958565) (lf 958565))) (node (node (lf 7527046286980976582794) (lf 918828887084204043) (lf 1044942872669356064) (lf 7527046286980976582794)) (node (lf 9076653869361651826838) (lf 1035913683048103964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 1130522262853320712) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 972852292208508936) (lf 3293443) (lf 3293443))) (node (node (lf 1252030385236402182) (lf 112156897542155) (lf 999913477626380326) (lf 1252030385236402182)) (node (lf 1153027620096901296) (lf 9150449846254446313516) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731273252903) (lf 1103509462121775126) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 1071971069651173384) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 109962706092076) (lf 118761215164486) (lf 1351717)) (node (lf 128107132035209) (lf 9150422830154240180278) (lf 128107132035209) (lf 128107132035209)) (node (lf 893035) (lf 134701315047462) (lf 893035) (lf 893035)) (node (lf 3342687) (lf 747678904554356756) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074183301) (lf 14228185172) (lf 90162369658906) (lf 11074183301)) (node (lf 1071961176731410598) (lf 1116978477548240924) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1745107) (lf 1035944469373681748) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 138004682899566) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 116553870114827) (lf 909823892758544420) (lf 1695889)) (node (lf 1414162721943142426) (lf 105557411659816) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 138000521592844) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 792724803009429512) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 1053962168901124186) (lf 114361961414718) (lf 18143888236565)) (node (lf 42336097181763) (lf 981884780365135924) (lf 42336097181763) (lf 42336097181763)) (node (lf 1908841) (lf 138003608223770) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 7969660049559096819724) (lf 3473723) (lf 3473723))) (node (node (lf 30239724216359) (lf 819252) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455107) (lf 1035927976699265078) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960527) (lf 16844898346) (lf 7449960527) (lf 7449960527)) (node (lf 3391851) (lf 936838892378947604) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605864921497911300) (lf 837755296490422283) (lf 13958987802) (lf 79791760605864921497911300)) (node (lf 12282388643) (lf 9150404801462079504412) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486509076) (lf 137998776573974) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9187586568371679461560) (lf 666607513386516488) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 114360215715876) (lf 11879456909)) (node (lf 4362592311) (lf 1008911876090232872) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 96766150623240) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 10469310492) (lf 104465953243198) (lf 2214846487)) (node (lf 7822338331541218279556) (lf 1116998268757737524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139051561) (lf 16443375648) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211591) (lf 101164465258508) (lf 3211591) (lf 3211591))) (node (node (lf 8486322024707295297670) (lf 116560715481146) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 900822186766958650) (lf 59928551661581) (lf 59928551661581)) (node (lf 24696963180) (lf 134704671359064) (lf 24696963180) (lf 24696963180)) (node (lf 3252619) (lf 909828289731313684) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 82466190868502) (lf 1138823)) (node (lf 11068532857727317475340) (lf 13691027532) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 8486421113790339317824) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1130514569895690302) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 119852807553035) (lf 972868784883023904) (lf 81000834017446539126980612)) (node (lf 101717107957911) (lf 9150503880653881835548) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 138000521560072) (lf 1777753) (lf 1777753)) (node (lf 210014640652350) (lf 675614715594063880) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10182981046450943836164) (lf 105559827677195) (lf 1044936279760633894) (lf 10182981046450943836164)) (node (lf 106115691421881) (lf 864785690750517292) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442819) (lf 138000521674774) (lf 15772442819) (lf 15772442819)) (node (lf 3309863) (lf 7453367386077380771848) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 13422362664) (lf 1044953873154637912) (lf 2885984291)) (node (lf 57729259970569) (lf 126450683117620) (lf 57729259970569) (lf 57729259970569)) (node (lf 58830516477995) (lf 1130525563267301412) (lf 58830516477995) (lf 58830516477995)) (node (lf 3178841) (lf 1044949472155336716) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409392645) (lf 1138740) (lf 114361558548502) (lf 1409392645)) (node (lf 3154468903) (lf 15435874404) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 1116998268758032448) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 16846028870) (lf 2007253) (lf 2007253))) (node (node (lf 647185) (lf 94564711235595) (lf 118761215164448) (lf 647185)) (node (lf 136352328261814) (lf 9150620974244193681436) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 1103512759717183496) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 114358336356360) (lf 3449251) (lf 3449251))) (node (node (lf 12282224791) (lf 1117004867103031372) (lf 11811733546) (lf 12282224791)) (node (lf 5033746499) (lf 954857685714108460) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 137999715434522) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391797) (lf 666609712409772044) (lf 3391797) (lf 3391797))) (node (node (lf 29140078370853) (lf 11543543852) (lf 999917878491463768) (lf 29140078370853)) (node (lf 1044953874296242312) (lf 8633941017687197483062) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 893029) (lf 138002669289510) (lf 893029) (lf 893029)) (node (lf 3490145) (lf 81368558338068) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 15033491552) (lf 104457765650458) (lf 73735)) (node (lf 105564995961004) (lf 8043555121041219354652) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 1053962166686482522) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 1103512766159634536) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302663) (lf 126453166161972) (lf 1071953479344177188) (lf 1302663)) (node (lf 137451571470514) (lf 6711312424) (lf 137451571470514) (lf 137451571470514)) (node (lf 137453853434058) (lf 134699570216972) (lf 137453853434058) (lf 137453853434058)) (node (lf 3211535) (lf 747672309632122888) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635348) (lf 1053965465221333003) (lf 972885283463430212) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 1116992771199516724) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 137999849668640) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277119) (lf 7231799293808627335180) (lf 3277119) (lf 3277119))) (node (node (lf 88859811084653856798556166) (lf 102266795671606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 9150639002936354357302) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960527) (lf 138003608223786) (lf 7449960527) (lf 7449960527)) (node (lf 3539307) (lf 792724803814735892) (lf 3539307) (lf 3539307)))) (node (node (node (lf 900799099506311300) (lf 981870490002604060) (lf 107764488110106) (lf 900799099506311300)) (node (lf 837769598262853778) (lf 8043618171436002656284) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307415701) (lf 138001460928574) (lf 119311307415701) (lf 119311307415701)) (node (lf 25502318700) (lf 666607514460258312) (lf 25502318700) (lf 25502318700))) (node (node (lf 14027202705) (lf 954865381221548043) (lf 999913477492162596) (lf 14027202705)) (node (lf 96111964126363120197550110) (lf 1035937872303685672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818464) (lf 138001058529300) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244315) (lf 1071953477465128968) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 102265050841116) (lf 107764488126532) (lf 4228112411)) (node (lf 954875284611965060) (lf 109957874253876) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66527500509225) (lf 134705744511008) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342663) (lf 972854491231813644) (lf 3342663) (lf 3342663))) (node (node (lf 57727112224777) (lf 126456320278586) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124496039062568972) (lf 8486421110491804434490) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958563) (lf 138004279984232) (lf 958563) (lf 958563)) (node (lf 3449251) (lf 882786895523250196) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p34345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c2f6530f84da4c3a983d3071a2605d468b53258266041c0818cec8bc3018c371871d019a17840f252af841a033495787288e4f201c3934b178baa2c5a991c67b0cf20fa498483ef264300dc04e531f834214ec0f2531d8fee1c6a98dc71326331fdc3665317811a368a98ac06102694c4e2148db8a623018496b530f8502491c169530d90361d42723c5350a76391a985c0e706254c2633d867901260fa467084071c7d4c1e0bb817d1a794c166dd853b1c791b5e40486d6a607350429d8d4ea3c3184433f91e10fe14c0636386a0a5ff18d43639258a52b14a430892950f894bf602980b0a5f71c6497cc8090e514b2e965871aa5ef018c97352f582ea0564066809d25e71b7440386d4a5e3024402480b0a5ab19f433c85d518314a4e3428049009605ba38bc42d25251aee21284291c791ae63bf80cd0d761b9a356c7170e3e1ab435c86c90efa4b52359c6b325df1b8406652ed819a1b7437086ad0d661b243bc92d5a5aa01da975c7f70ef14ba638f87b50ef94b9e0d081dea527024433d867925254b9619f838aa5c710a46f752e18b3a0cfc26583d4a5bf041c6a152c180e6000c0994de580fa012c0268cf29b174b046c58de4a5bb012c03e52b7812610b40754d8ba56e094403586850cfa19ec33c82a1062607bc06c80e7031a00c40d5816d07da35946a28cd71b16373c6fd8df102b2132c10a8a5ea5b34b6406652db8fee1bca96cc6f325971fdc37052c1a5824b2a96bc0cd0dc21acc3798138a5ab001c1c252d3811602346a152cd900e1bba965d2cb04a201ac96681eea54f01849535281819a4a0436452cf84a201ac15081eea5971a1434180910466386433d8679003600c496780d301ce05cc0c680b501620fb41f781551b9e02349658d451bf637c4083842b099616741e98789029d4b463f08700a59f094433e8313259b0a846f252cb84a219f4965831305420ab469152cb8312347a6c9cd93192e0e4c6cb52c98cfa0c8c150830aa58f0c54145830aa52f4a5c38b52c582fa04ca961c25105694b0602992bf8356073295ec6ad0dde04d295dc8070e2d4ae640486fca56f1a143418236a56b101c72b52b3900e1dd2958c6fd255f202436f47898e021f843c452ad8e1e065a952c10700c24a92935c6850d0219f49354d119a2205640488ce8a5570c4c1268336a55318a430e806900d60ad493d52a7820e0334952c6e125471acc3798134a54303d403e529f821a050294ec6f50fc21c7294dc13300e64a663779297900e1b22947c711251b20243754e199c324a3c33e928ca52b206c3f85293880e0fa2905c09324154a4635c871ea51f189c30e818d03121272946c30f049a380a945c04900f94a2635185a1103a4a1e40787d69c3338641918e02a50b0a8c0a041d18e3e033435c86e48393072400d81d0875f0ebc937528383420772940c8070db934460aa815702b23444674927f80a202c293ec4271c9149ee33e80df01c20c4a93cc67d24ef034c93ac0d5062549ce035825124e306ac0f7526f80ce020a936c47f02551fa62fa86c18d821fa2935c0d501f60cdc18752698c861a7c933d1d10cb9499601881c680ff013c03f46c790321b1c405c80b0cfd498e07d8260a3ab190c8ea430d8c4e187424c430b861a039418547bd894e15e43de474f8c7e0db424046c58d8a1d3a35ec2d30ea21d4c36386bd0e7a1fe43a582810cbe07ec14b5247a48e1d42930c63f096a19d292fc1b1036618c291bc2eb246d497631e84c10b0219c2361c6c31005496e0a3815ea4b3190c35052578ff64956407873e8e8319fc27f87411019494e329863d0d4e0aec33a52518ed20c62927d20d0065072e02981caa49b192c350524b86320a643b1874990361d223a0c80f0f751afe3a083190d7e1d9a924c819248f206c39e52458506483e33f920f0e81198631a86608feb1fd430847998ffe1e62921c057039549063d687c10eb148fe3ca87a590361e9291ec6bf0e9a0a6216ec67d05b91c1e383923b8ffe1d0291cc02d005e148a91bc0a502d948d61758692a4671a74918c5f31032206c3f147bd8cba113e27d87fd0ffe1ef2222c44501ae113a917c1ad244548b603380fb00f948ae086812498072ff42b68c02a4533ccc79a83951e55489e092802d03994896352858c85bf19f417282dea44719f416f522181a6035c27a521f8ca219da90ec2e90d25486e3bd92198fc21bd290bc0dd01c600ca90ac5bf242718dc29792118cfe1f24907c7ff102148360d681af0c61482e21983eca413194433852078cde1312902c43701d5480e3278676a403019c03e47b1900e1ec28ffc10d024d47f659b82e517e147ee217844ca3f3019c07d8080a3ef0ec404051f5849e17ba24dc49b0c4212528f9c6810a1d47c62828692a3df10bc22680d309e947b665784cb197147ae049834923d501fe03380fd075601fa8f5c403085a0f928f4c67f062e20344078764a3cf173c313861923cb0bb434951e3899e19fc3d291e19036202a8efc6350cbe14a48eec7fb0f8f203c3e342198432476e33f87370fd6204a8ecc6270c32475e2e7869289af139c26b84250d39110e1e484d4887b10f422180eaa3ab197c8e9c69f23a31fe48e7c81b1031473631a86470cc1117622d845d0065472e2e185faa39309c417882d0a38f17041fc51c58b86086232ec6350cb9) (ReplayFast.packedGroup 6 0x39402f82f3264a350404593710dde1bd440387e10daa1b8c98980cd26d2361401d8da71b5a09749c282131b3233429b4cd4101160c5407980d301ca369c97e825d19a2084c01b8d98a6274c4c6d3532581a6039499282651a894c960b980f300be022c9b886f50fc21b8c38e93951b25499629885f09b33056404d4d9382e6039c07286791b9e068411f80cd03ca4b8c2988bbf8be2380a179c3150d0a05b41798d9301161a140b6805f02e6364c9b886ef100e1b2437a87e10e3a36640fc86f30fee1bfc0838155177e053c0a684cb1b3e37ec0c6937c9b3f03949928d9f1b0e06349c68d909b3303cc0b980e701ca017c33c86d100e608fc123800503c214c42f88de09b2703cc0b98d930da208fc6a14d9381ca07e46cc4bbf82e6017c5df87e10dea04da5dfc0f30d9e364c5df4d99a6d235126c9c68502da039c06c867b0cf200f46c983e90e2e10247184d93807603946c94bbf8d0a05b40b580e500be01b4039807503f22efc6c9cd99264a37c25dfc05101ce036433d867907d20fb42048d93015e4992179c68502da0554079813102e6017c6a0808b020e4dc437a86f30fc21fdc37186ff029a053c1798dbb0e2e36fa179c08b02e618a430e84cb1b8e063415c8db1177e0bcc1e580cca74b09046f353a38bda372a9d0c05f007a0e7c03a539f849237829cec61d0c4e1272938c0e501be49c29cdc39307094e6629881f0a5830c54132529b81ce039433c85450be14a0e9418d608da3017c36887b50e3e0774006800525351b4602f86d10dee4b029cbd29d02654b2e215927c83c74b2c0f1536581a6039407980ef1ab64d94667539581a603941325393862a084c12e5391884e34ba9c7cde70522347a9c6c10702fa02341668291029a4dc496d86fe8e5f1ed4397538b9ab20b346f0538987da37c23b9c7f70ee54e1e08692848eff1d843bf5385847a03dc6d182411b624e0e1918264a62719e420f93131b964e0612785eca5e74bcc066537f8dbe0332958c2cd019a4ac40a6537d9b9e0b346f3537b8e7e0c729bcc15502b24bf466c52cf83564b3a9bbc2cd02994dd602f80ef013601d49b9d3190db14dc60838132a6df0b34105535380d64d4a9b6c24d061d4d9e046820aa69b08043918800a68f18d49a6534585ea0c5a95fc81d0ea7203c3a94c9380be03cc0bb819502664b6c389472d8fc21cb251ac05703991af60698264837306e46a2428780ae4afa0dcc1b919da0a1c17ec06726890a1e6498a35268628d40dc8c790d7a4d1c314861d0cf219f414382b30576280452389db04da0a0c3a3876d100a0bf2143ca3526ce092c33e8679140206e463c86bd268e18a430e82b11a820aec0fc81fd148e276c9a6826d24ae0a1a9b3c1b919da04349a3868526ce35040fc8d3f00ae04940b6936b81ee4d929b3c6bd054a351a51ac67d26ce09341878189031a355c6a38a35058d4d9e6a486790cfa4d9a9b4cd3f264b03dc112825ca61f092c13252fd812203dc11292fc8e7f1ff43b341b98e7e4c940dc86790cfa280450682f5261d4c960dc93470cf219f439f8d47058e4c9464981f91a8a35049648d4926cf280417a8a0ca64b046430a86790c4e019c9928a2b0906121c260804f01054c96033868502de4a4c950473f8cf2276a0dcc67913b606e464986790cfa28049928d3f261e0bbc39f5325a68e19e40e18a408e7f1a143409367245a0cca0dcc6bd1a8e0aec08c8c79268e19e433e8a0110da276c52381b9101e1fec17ec57b269906e6136805f18f21af414593470e7e1d4c14082d305ae06e40df81f905f60bf41068d410e560a943fb8d130de64c929b3c1190d0a185433c862700b6014c243816f13b628ae515811b13211ade39780130f6a1ada9b2c22504c14d8e12581eea6c3197c9afc67f0ff6203c406535d832a4d6e9518712a6b31d0c391c7eb0e454d4630e8627092d1af69a886bd0cf20be44f6535781a6037c96e53558bda34ea361c6c30f354d4e12592708d7b1af49a8c6790cfa28029a7c67d06460c2a35ec6790d7a27b29a6c6430cbd28ee016801903991e9e951872a8ea320743a5c80f0f4d1af63258271268e19e435e874b0c760b4c3a887550eb6206c3ff876d0e7a1d3441282810532070c0988c71249a138c33d861d0cf2189c62f84e5269a319a3a5c6bd0cf22e9c51d934f0e9528ee138864b053204c451d924d269e207251dc67b0cf22e5430e862709c613949a68b9a8d7b192c9a386350d7a28ec32f87fb269f203c3a9933a947719e42ba8ba08d7b18d413886bc946b138c33d861d0cf2189c51a84e514764d3625c84968ffb1ffc3fe534b8dca03323cbc80f0f2d4d2631d826d05054d1e33c89aca68b03ec96e534187da387a5dfc3150cf219f45df934097df19e433e8bbf17dd4d0e1918d46977f0be433c82f5177d4d0617b8bb4a67f14c42f3533d84da0a0299dc27105f20b4a99cc67904aa4cde21885ec9033206c40c92588dd71bac40486ca9aa3350c2ce8d50a4d7034c93551eda3da324a99ac679266710dc2f65331886203aa96fc43709e904e60308ddf25be061409c5327a64e0c4a997c4271b714cb633e818905460c4a978c0f525e14cae12a93298cf217b293fc0d301b249fa677ccef2652331c0ab8ccca65305740ac8cec99df33bc69e815b199d4c3e31d930ea50b01a40c49284a64f)) (q (ReplayFast.packedGroup 6 0x349a179c6dd0199075638b8e1e8007039c07286790bda07540c4800300df01bc12382491b6101be6e582451c55000e2eb81d503120bcc0378dcb1b0638ac72e8de11ab2022c0b9805f24fa033436f88090e521bf407380d301b219ec33c82cd0342082c1098d11029a054400184cb1ca20fa41f792f5068b33a438b8e5680df175c0ea818905e601bc6e38e271aae377c16683450852390a1a2cddf0342355c045817301ce036402f867b0cf2033436f86e110121fdc39487790422167472783ed1c860ce41a4853b273638da037c42b0bae05cc07380d900be19ec33c806f03724b4c6a880cd07da1b849818d4f06720d243fb8d4b0ef24e6a037c06f03aa0624167c69b1ba501be21585d702e6017c04580cd0dc21fdc38d87790dbe20243c287290dba201c36a81d50312039c06c867b0cf20b3c1f483ed07de0ce41a283490e2e1a54366806f19c2056499146cd811636d4668803d02b20272037c08b00be14ec973838500de0e4c97a8cdc8d2b017c6af8d731ade0f4e29d939a868b07540c4869b1c450b3e045842b0cf619e433e869b1b624da463f8e1f09961674605820d07a60f54167869506890d1e33d86790cfa0d1c6b645d783aa0624179867b0cf219f407980ef1a7a35b46be8d83199e35e438b8d61068f35d4166859d0996302a0eac1d5068e34720e8c1d103bd0d1e0ea80e701ca19e49aa81d51a3608fc1798d352722175c689808b18ee05cc02f867b0cf219f43668d31099616746058695059e345c07980cd0dbe20243948785041a0f4c1ea83458b920d141a391e08d9b344c045817301ce036402f867b0cf20fb46978339069214ec6958393070a1de43fb86e1019a03cc68b42f383aa18a430e86790cfa06340c582b91a4e344c68d82f31a3a0b349c28d3b0d9a07642ee8bb48d9b07540c593851a2606346938d1d059a1b34372c6250c3a19e433e855518311b360c581d5270a175469d45df8c4a18742aa42f383aa062c68d85d7031a349c12280e701ca017c33c82f303be14c42f88d3b0a7634ba2ebc1a11a390bce0c581d51a2e03cc689808b1a360634693824502e6017c38f87b50dca033438d87f70e56039c07286791a3a068416682110bbe4d520eac1d505e6175c38e824505221d743668d3c8ebb34f40fc8291048a05cc07380e500be19e40458d6526ca35840d082cd05fe1d743af87f70fc21c6c2f081e524ca360a38ec1d50e3a35b23f9c0e50bd91e9e2ce8dd28e3b075406980e51ad24e0c6b246ef901e1fcc30846cd80be041c0b993972505175e18a81d50bad1ac6109820a8baf034c07282651ac90bce6af81d585e6175c0ea86b10d9a0a2c9a78dac8d9b0bcc2eb81d5031a371c99793171a8203cc0b980e701ca017c33c93710dea1f8437180cd1b46090c9d146b18bae0bcc6d381d5831a03cc0b980e701b2017c33d86790e3a1e9c37787130e2a1fdc3f086b10d9a1bcc3718cd900e6075c0ea8d451bf6022c08380cd0026108c19c938899b305cc02f800302691bbe3d3871d01e605cc02f819502aa336437786f5100e1f8436486e319da01cc01a8037007a034c06c8cd71bd64d6c6fa4ced81e605cc02f81d71a8a022c0668df525c64ce47014cd982e603cc0ca815519ee017c66c8d3f026a04040818ced00ae049267bc7a701e6017c5f786c9100e1bbc6a28cd982e6041c09a47a78e3a0a2c0c680f302e6017c9a78d471c2a041c3d38d8f257a2fba3d3cd47011603cc0b980e701b2017c9bc8dd1032a4a9411f8715019a1f8421184270db64c8c706471d8e3a35146a3832326491c760b980f300be022c083937119261bbc37a815502b2201c3f093250d921b8c38e8bef1b260c8c3d34bef80be07e401d80728f4f336497e8d8e8baf0bcc079817300be1e9c2eb8d491bce041c9b88c930dde05540ac88072642336c364807525fa00ec6c845d797de1e9c09886290c3a0ae417980e701ca19e42eb81b90bda17546ac45d782e603cc12280e701ca017c33d86790116041c9b88c930dea1bcc3f087f70dc61d7406682ff0bda0b340a38de10bae2f325f7c7a705e605cc02f8d411b624dc437987f70eba368c12082cd05fd1e9e09886290c3a0ae4179817300be367c6a08db10116041c9ae8cd1262605540ab8cf724fe084c6d18241059a2fbc97e8d85033e1e9c1054bef9b621a14340833317de4e142ea8dcaa70b039c0729328a62735040b9805f26254d766a0817300be0564989d2a3059a368a951c10701164a8a6cfc0f302e6017c1488d49020e367c0aa935c9b3f0a449c242f38cfa0c54179828b06164c4c1488d9f270b388c9908d49020e03cc0b9805f270a01d495ed2bd0d914e1606980d9006a00dc01e8cdb26b6386a9b4c1a11ba54c861c68e232642386c1c98e1ca6433524083808b01e605cc07380d300be04d437788070daa1c3c9b4819709ee111c1f7840f2642336a9b4c0d301b2055c0ac8d0119b601449adc40f0165367e33e828b06160a446a4810701e605cc02f81551b3e4d6c0cb4d9f8d0a05b433e828b06160a446a4810702e6039c069805f09ee04d437788070d92367c1c68e1d0726386c711840f088d367e342816d02aa19f4145830b05223524098818f09c603cc02f80750076367c9c75313862a19f4179828b06160bdc6d852a3829a366695186fe85e70c54079817301a6) (ReplayFast.packedGroup 6 0x6ac11281ca8297017c01d819f0d6e084209ac1350296353a0c7c2cd02a5052e0a58695270a04d4073818f037735cc2eb81592611063e0c7813502960634358872b25a605cc02f80cd0dbe20243948e1d059a06ea373c6e701991bd6166859d099613341e6820f04220f4464286970eb91a560c5818d026a4b4c0b9805f1a5e1a540838d988d63375c1208e1c8d2b34bc6eb8e1d020e4dda215cced19c906ee0aa8d7302ae05646838ce125fa49fc3588d96831f04d46eb414b82961cac001818f259204d4705414b826a06249c28e431c3a050e34d8e48826b4b4c0b9805f270a31dc09a8d591a8606ec12180cc826b04d49c2867b0cf219f40a1814b181610ac0c68dd31c5633242ce8e1e885733749ce414b8286337409a817300be052c215818d2546349a215ccdd18ee4e14969817300be063c70c842b019a090c37a81071a3910ae668814b99ba31dc9c281450d2a063437a875e8287050c66e813518ee4e14969817300be052c21580cd19d24e72215ccdd026a1cac00192d302e61b7c40486fd029e041c5df8d268297050c66e813518ee4e14969817300be052c21580cd0dea33a60c68ce59ba6090c71546f582e6039c06c805f0cf619e40c78e19048634746ef84cb1a22376437a83ed0fc20ce41a4877b07060e4c6ea442b826a05cc37087f70de63344271818d1a2210aa668c6e10fee1bcc36e88070e1e3374395800302e6017c33e818f259235a46688195258e4dc2668ccdd18ee000c07380e501be036433d86791a6a132c69883ed19a20d246954cdd826a31dc9c292d302e6017c09881890856374c7158243019a1b7c404878519924b8470f4cc980064b4c63b817300be04d49c28e2b1ba6090c06680e701ca037c06c867b0cf20fb466883491c35050e0a18695031a1a540c4939c8ebf1a540c4872b00064b2463b92d302e6017c06686e10fee1bcc6888d228d2b055409a8c77270a1cac969817300be374c7158d6d0486055c0ac80cd1a02336c36f92fd24fe20246c882130d5e1ca434a4135a70a4b4c63b817300be33b40668135037731dc9c2800301ce039406f80d90cf619e468f83ed19a20d246a541358376376c09a92d318ee05cc02f938519da033436f88090e521bf439580d301ca0b340a6800d0416084c13042ff88fe131209ac00325a631dc0b9805f270a33b406686df10121ca437e872b01a6039406f80d902aa04d417f8cef0ebe0b3469e8153001a04141058d0304260154058475f9ac2055c67c42ff826a05540dd92d318ee05cc02f938519da033437187e10ebe1b7c40487290dfa1cac06980d919920b3417f81531a16003466e820b042602c46724cc98376376a09ad2d3270a33b463b817300be033436f88090e52051c39586e10fee1b8c3f0875f05fe342c0a281550de633a40c58cc919d604d468b4ceb82ae34446754cc9a5a605cc6888d1d1992346493f86b1833e1ac2688c05f0269342e0ac8d611ab6067c10a820a99d306ec0a3815505de063c674815702b2342c086812519bb000c9c28ced18ee1cac969817301a6039406f805900a2334c69e8cdc99d3000c9c28ced05de31dc39592d302e6039c06980e501be036433d86791b0635846be8d3d068e35bc1a483ec85ff000c676817301a6039406f81ab05fd06ee9698c7702e6017c9c28ced019a1b843fb86f30dba201c3878ce91a3e351c6f08dd91ac2344c0dd8d1119ed06ee19f86df10121e1435786dd100e1dbc3648c770e564b4c06980d900be05540ab92fd19f2361c028803b1a3602cc6ea83ef07260f3c1b18077028a06ec0094d47a70a33a468f92d318ee05cc02f8ced019a1b7c4048729059a361410582131a8d36169c28ce91a3e0b3400192d318ee05cc02f8ced019a1b8c3f0875f0e56034c07280df033633b417fc1ef05164b0417f4d478e5634fe06980e504c134f602f80cd0dc61f843af86e10fee1de436f88090e520e4c19d83850a6207c40fa819b0516082c9c982fe9a3f06e46a88d5887ab16741ea4d1b81a603649ad4d119a8605cc02f8d109a2735846a1817300be334c0ac869b1bbe34460c58d1d26e24a8c178819499ef1a6c6ef4ced84824e7a674cc77270a000c969817301ce039406f80d900be19ec33c83e907da100c38b83ef19d237846ea824919a20332674cc7700064b4c0b980e501be017c12080cd19a2352c66e803725ea35ba66cc4e32739334637087f70ef20ce4018805f07264e641c24c7f851607ba63bd38502e6017c21484270bae35646f08e191cba395c38b8e2b031633a41668d831a7605649514bbfa592348a395c00302e6039c072805f0cf235143958de7031206346c58d1f1bf617c494d81070a6237fc6f78399084e04d490d83888e57039c07286790e564b8c2f68e0294f3056453c472b8e5637ba3aec1a9034e17248f043cd84820b34007801102a60f34108472ba5a6373c120817300be033437087f70ef2039c06c867b0cf21cac6ff83990eba0e1419c833f27111d7607380e50cf214c42998bbe8e571b843fb86f31a8a000c6e782cd02e6017c34286832536380c6b2869b1bf6062c68f810702664a8c145815502ae056467d8cd724e208cc93f471d80be4bb235dc383072638ea34acdd325a6039c06c805f0cf619e401d819f0026083419c859d2681175e35d8e4908423942215ce270316))) (q (q (ReplayFast.packedGroup 6 0x1d76049867b0cf20fb41a4802507d21a0c1258ce901d603dc20e414584ae024c33d8679026a10cc1f68349000613d419c8c770482022c0bf805f019a1b7440386e10fee1de41e68e2f007a1b7c40486af0daa0684009814526450f3602f8383072e0e4c71a85031c61095e12b83cd083e37bc34ac1390bad0f3621085d71c961d7434a425798ee09040bf808b00be033436f88090dfa1ca43c28257079a06a471e43cd84ae0f3263dc6791a01243e1259328879b04d47248def049e0f349948e48879b10dc724425798ee0904045817f00be033437087f70ef21b7c40487850e521bf4166813509c6000c33d8257035232041e684f518ea243c1c14c75872e39342818e4a921f1ca40458011068208442c991e2879b31dc120808b02fe017c06686df10121bf4394878504ae06a409a842f1c95083e06b80e904c106a6166824102fe022c33c867d099a0f342ce83d10422243c10783ef0b9200340cf81a9034e084c34b814d02aa02648f08c7518f6014c05c4257826a19e412b8d191ca210dc6804d1998ee0904045817f00be033437087f70ef21b7c40487290dfa04d4001867b079a348c07482531a3213d212bcd1b04ae37c23ebc7d7101e207434e425798ee0904045817f00be033437087f70ef21b7c40487290dfa0bbc09a8679079a33246768257267e0e2a691cc770482022c0bf805f019a1b843fb87790dbe202439486fd026a0f346764d1b826a19e468d8e51086e4e0268dcc770482022c0bf805f019a1b843fb87790dbe202439486fd026a000c33d83cd199233b427a824f1a33395c1c185031a170e5c72d4ced8006017c33d8679199213d41c1838b072e14c42f88e570a06396a664c42f086e395a63bc17f026a022c6648c77190b375c2148de1190a093c6e74c778cf610cc049867907da0ce402f8dd718ee1de43fb86e1019a08f46428cec999304d466485d71a1609240bf81350116017c06686e10fee1de46ec8dd71a2f0cfc68b8c778006017c33d8c7709e9345e2178dda9a27370c2818dbe9a1704d46648de09a0710bc28184f4999319e421b8cc91a03094c2f64cc987a633ac6808cc88da30a443684d019bae33e62108dd899d709146d34cc982fe022c02f80cd0dc21fdc3bc8dd70cf6000c21b84f500be376419f8c7787060e5c6ed85031bb90f4e21b81398cf24e0209ac13502720f4c66481d50d76389a0eac1d5011605fc63b41d581de075263bcdfb18ee397472184290486017c06686e10fee1de46758003049633a47294ceb9cba390c214805f1b8e14ec1c44cc98272377a63bc67b1c860e4c71b91eb1ca50f4e09c83d301e635f2600c53318312efe6e38e5d0c4a187433c867d1c861d7e2aa86f58a7630621e9c1391c9e0f4c71381390d7737ec001867d049a31dc18743d3826a04e472e84250116017c0bf8249019a1b7c40486fd0e521e1437a8dde827304d4664813907a61aec38dcd8b1bcd1aee09a8cc902720f4c001824b19d2388c9648e1087a733ac12581cb8d36380a09cccc9026a04e435d83d301de072c1268bbe87a704d466481390d76052c049867b0cf203a41f68349067208f496581810116017c06686e10fee1de41e9824d1bde300429d8da687a704d40a5805f1c3a36c41e98e1a8d77024c33d867901d20fb41a48339047a4b2c0c0808b00be1aec06680ef0d360d1235dc69b0dc21fdc3bc92cb00be1aec72441399992000c09c80f3177e1b366748d78827304e409a8cf90296090c33c867b1992024c96581810116017c06686dd0dc2201c3fb86d50e36340c6f78d010e2e47ac21683e907da0fbc19c875f0a761b346af4d03826a4b2c0458181027233e40a5824300be033437087f70e3633240018ce91a05341e18783231c15340e6808e3e99d3024c33d867919d13406121800300be19f46df8e23034214ec189828b03c933e609a8cc919d71a6c70186790cf6024c0018e5719d310b407f8347868e0fb209cc0030c3a19f43138ce90272374c1288313055a1272359c6790baa176496a81471579052e70c8e2a827333a409a92cb0302022c02f8de11b46374c1238ceb02961acc09c4ceb99d2374c1268dce82731bcc001867d06260a2c09c8d1d265a37425dfcbbf0e2e37d20a5c0ef029533a609a8ce58d36378266ec037013d33262658cc919ba387c1268df099bb04d42658cd0999304d426580030cfa334470f8cc9061d334634d8e50999b035c1324cc99c1a0c8c6f84c85886a4ca209ac135190a093c6fd4c858d2a04d47294c7786463852395c5310bd104d63958135049e08f407480db09960604045867b0cf21d741f4871708060fb419c8bbf0cf2179c2988def1803017c21386b30ebd2efe0778cd68ebf017c3bc8385072637aa3aec24f1be11cae09a824f1be904d633c93370cf204d42658e4a8d6f003c1c146b184aa379a34ac43126510d1e01280ea826b10d42f640038cf20394073813501de000c6668d530e2e17b468f41d599ce1c5c72941cb9c4e388c66d84cb03a9052e6ef8cd31bb6132c38b8dd8800704d407980031aca052c9648d68829704d407980ef199e35e438b8d751ac24e146c1859d0cf619e433e8d6d02960b3419e8c0b1ade0f1c2078c00829704d407980ef199e35e438b8d75000635849c28d830b3a359405e92d31ada0d1c1668d7d0316345c083814b1ab6) (ReplayFast.packedGroup 6 0x35f2366c6cd1c3d29e609a80030cf619e433e8e490eba375c1668c0b0b3a38f20c7c6e10fee1de436f88090f0a1bf40a181350116000c02f81d50eba0e0c2eb800f031d075609a808b1cba377c0ea83d51c9d25469b88d2e87ab0cfc1ea472b886e127236ecddf0866175e37087f70ef2345c6ec4597859a090460580cd0b2e167c34c86df10121bf46c2815283c705fc0c08e268287000c0a181e3083e04e41268e19085238fc67485d683c7050c33e824d00060c3c19192a9026a19ec33c81e30dba36fc07f8ce9027203ac6dd8e1912ae16746d146dd828619f41268003061e0c8c70581e3028619f41268003061e0c8c95481350cf6189430e81391c32155429d8e1112a203fc07541e383c6050c33e824d0006341a1a2c003049a19f418783231ad1078e0a18003049a19f4187832303c605d46b441e3868a050c70c867d049a000c18783231b5a000c0a1824d0cfa0c4c145830f06460c54045805f048e14ec06681e30dba07e44038d691b1e1c3c9bc8194868b000c0a1824d0cfa0c3c19184311c21078e0f180cc8287050c09a8345027214e470e46cd8cf619e43d389568a73052c6c18db0868b050c7118db1026a19ec312861d0cf210c470e855519ee052a0a1c345083e050c09c8539037719ec20f800309ea04d434286790bae38fc04983e90e2e47ac281843f02da38bc0dd8e41073a2a5a29cc67b083e000c27a81350cf219f421485d71cae024c1f491eb0a0610fc53c938b17e5050e29c92cb1cba10a40a14539883e04e21a2c17f0116017c29c86cd027201bc06686e10fee1de41a28d131b7214e4366817f0116017c001813900de033437087f70ef20d1468986dd100e1c3c364867b09ea13dc6b9819717de05540ac8d9725fa33821a2c67b000613d402f8e571c92140c68583448d9b04d433d86250c3a19e42178437199232046b78dbe8a731cac09c86cd02fe022c02f872b027201bc066806f026a19ec312861d0cf215540a1853919ef14ec69545398dbe202439486fd02fe04d4045867b0cf219f472e8c871bc20b340d08c0b02a6082c6048699021604242de853923c11cae395806f0286189430e85550d9a04d433d867d1b0e14ec60482cd19ed361e0bf808b00be033436f88090dfa04d433d86790cfa39746438e571bc210b466882cd1816054c2cb859f0d323616085810923c11cae074817f0116017c21a84311c9636fc71f833f048a033437087f70ef20e2c33c872a9b0719ec312861d0cf235be29d85551a5717546314d238eee333e40487848e37024c1f446b78d6e054a366cdc70d36372a0a1c1431c850d161c1838906720cfc6ad93051ca105161228da2826b000c33e8135028a0d1407680f301de35b46b28ccf049a0c3c0488d79064610bc6954345826a1c6c1a286cd04a24cd46c543458e360d140018d230d0a19f471f80ff18ee0244424816d028e20c238dc3451bde1b341a281350006348c342867d0e36093407f830f06464aa407580911ae633840b68159106134d6995814a8e3719ec27a86290c3a1a0433e824d061e0c4c2878323091e0ad2366c345028a38721a2cd23028a1b341a28c7b0e351ac606686dd0dc2201c3fb86c90ef201d40038382868b1b346918145026a022c02f86b1029610a468983450ef21fdc37080cd02ea3592487c53b25a91ac669186cd028a1ac499446cd8cf604d40018d2309ea0514045805f0c3a19f431386cd0eba092c487814b0bae357c1218d7d019a35bc70f8d351c9535be2ce8d6e9afb19f40ba93071ada0ab41894d6f867e092c035800300be1a0436f86e110121fdc3c2877907a20e0c1c583ef071a0e4c29881f1003600a40188c7701fe143c71884b106ed357e33d84f50c3a19f43138ddb1ba634d62818313055a12623afc0f718ed1b366918145026a022c001805f0272052c2148d351a261de43fb86e1019a05d43af8d751ada0934366475f828a348c09c814b0852022c69a805f026a344c3bc87f70dc203340a48175078a1d7c6b04d13885219ec00184f500be344c19c833f1ab64c1463a83889ab719ec33c8d4781260fb269ac243048e368a695d2a901d5344e214867b000613d402f838307160e5c29d8d129a4f14ec6d14d23826a10bc6fa800301d219f40a28135085e388c18783231c21346e2ec92d4868b091c6d34145828a03cc1a28d729a330a44680c59d176932062178e3e868b051407980ef199e02446b28d61059a03b4001834518ee1d7c38b8d7898ef01ac12580ea868b04d421983448ebf189430e86790cfa04e42aa8d751b06357c2ce86f484af392c72b859d04ad0d160a280bf026a017c2178cc91c960cfc6ed82cd0b3a06a44048777070619e433e807115d906a637e87290f0a06a212bc6250c3a19e433e875f1b7d051609a800304ae10cc0a28c81026a10cc1a281391bdd0d1621986850c4a18747248555261202540b686b2828b051409a825718ee0b342148345079b024c33d867908660fb41a4800309ea0fa416681391bea1c5c21f83cc94f30e5c1c98e34879b1a140b6867d1bd6335c6b2839314f10d16049867b0cf204d421983ed0692000c27a83e90d0a19f471d92b5068a395c1c9843f1b0605b453c41458cf604d40018257086613d4049867907da0d2419c8c77048205fc045805f019a1b843fb8779079a05146dc8c819bde)) (q (ReplayFast.packedGroup 6 0x38c30e86250aaa1a0c33c867d176a2ecc2ce83c91b9639245d6853708321054730804923ed0b2e00186790cfa32646488d191981082e0c78d1f0c5218740a182b91ba637646d18d1d0522072e6f08c7d0cf6189430e86790cfa375c2aa81cb17662f2c5ee82cb099a1a5c2cc859123c1063e0a1861d0c4e0f4c24e41438286082c68f818f0c3a18942aa83ed01f601a433c867d0872387c6d88e1d029614e629c853b0b3a30640a38abd252601f221cc61d0c4a155416684391b7638f44878e5088730b3430e86250aaa19ec34086790cfa095c27a848f0a1e165c21c859d1832391c6dc85331b9110e630e86250aaa19ec33c867d1b96392472d8e61072a14dc6048c1917f20f2421f8bfe84af0b3412b859d0d362efa12bc61d0c4a15547248e5d0996167c2cb8e56831f082c0a183ed031e10bc71182cd04ae38fa0c7c6250c3a155421c8597031e387c6688e4e831f063c7138e5d059a16745df418f8c3a18942aa84cb031e167c1e6859d0295167e33d867d059a1a6c6048dcb0a6e39822cbc3b70b0d0fb600186250c3a19e433e8c99194a32bc66082cd0b3a155437a8cac8417049c6a98139024e050c7118e4b04160b3433d867d099627e21f4c0031965050e6ec83e91bc210946d180630006326c07d806902864b4c6b083ed019a03c49458cd287db37842128da300c61b843fb87791bae0cfc0e5838a87d3049c6ed414580924a820a1c143048208fc6d84143828a374a084c4cb1c2901be12782648007050c0378109000619f41269343061d0d8e02f80cd00be1b843fb86f318fe04ca1a2c3451a7501be037814382123512037c1091a92050c037824b0d2901be2cb814300de175c084805f0cf619e42cf809307d20fb41f783390692352c6ac8d41260600f41c9842907161dd43bb877d100e20243da876f0d5e1c7c1b18361021206e42dc851518f2017c9698d4303424b9c98f801303fa07e4149828d08aa4a5234ac1090372000c6a98d5919d235422ebc0e90212000c2cf8ce91aa5167e0a181091a3d165e0848d4e868b167468e41cb9a4e37820a1c1270212354a09ad2b30d91049e21881388217061c6ab4109821203cc6b2810b021203cc1a2410b821203cc6b281cb000604d40a1810b0cf619e42cb824b19d2049c0a58e1f0b3a2c2c0458135021202fc0e58143024e052c0018597049638740858ce91c3e0f543c387f70ef20cfc02f80710705165e0e58003026a042407781430216049c66d814b0e2e387c2ce83cd9b62052c33d86250c3a19e42aa8e1d0a76318a0eac7ef0eda1dac18e4127824e072e08480f31ac1042e33d86250c3a19e433e8df51c46395c6ed82cd0d36302c729859d0bba392c6048433021615520a1c143086204e46e781271bcd06ee95c87768287388c6ed8127859a04d433d867d13f1042608481270396050c0938109039604246f381bb1bde049c0848421084e37c41e68dfa83974b8c70141bb824e375c6428cf882a30fbc2244127821204d46fa812702a237bc6c58da71c061a1433d86250c3a1a0c33c867d0a7615546318c091b9e16741048df116821c5c11b4151824e050e17781091bea174c2188d34824f04246f781091bce05fc045805f024e380c12480cd0dbe20243c28df5000619ec6e781bb02860e5c0ea8d031bf1049e0848df5086231ec0848de702fe022c02f8ceb019a1b7c40486fd1bde04246f3817f026a022c6e7937d0376054c0a883970726040408281551bf237ac67d805908fe049a0ddc08b00be04249d280cd0dc21fdc3bc86df10121bf409a937d0d6d050e0e58de68213000c0a1824b0212107c2cb9329259606ec7214597883e092c210810b19d21a52085c75d1c9504260a1824b00062a5c0a1824b00d604d4045800300be1a1433d86790cfa04242cb830f06260c5414582ad02164ca470c85d70486033437087f70de6167c07f8ce901d602444ab816d0b3a21fc6ba815919c5175e0018ddb1ac2347407f810701d6324c048815919a5042e045805f1bae042c12180cd0dc21fdc37989508b3f017c9b88d328b2f04240a1824b00d604d4001818f265229e4711814b01fe33a436680ea859f0b3c6f0418f9902042c70e869b1c85042e72484311c7d04260a1824b0116000c33e810905de0c4c14582ad021604e470c8597020e336435d8d5f04864c42085c1090286000c125867d06260ab409a808b00be042c70c8cd90d7610bc2198ddb1c96090c0c745978212050c001824b0cfa0c4c15681350116017c6998d1d19d2090c698818f819a0f5466786de82171874313872a8213050c12581350116000c02f867b02124ca421580cd0dbe1b8440487f70f0a1de40858597031e075427a875d0bae31d419f83d519d9165e0a1824b02124ca40358135000619ec33e8ce5059a240c34d80eb01fe395a084c08b00be0424105842b019a165c711842f1c4d165e36f88090f0a082c09a808b0dba0754217843319920f54725420b886e10c472941098286092c09a808b0006017c2cb842b019a1b7c40487850212042e6e98e23029633a41ea8e1e8213022c02f80cd0dbe202439486fd01ae050c125806b026a19ec33c867d19ca0b346058d3d02a61a6c34c8e3b001a042c0848c871cae47ac1058cd10b7a167c8f04597811619ec33c867d086a10c47258e231906165c6ed4a9782fe) (q (ReplayFast.packedGroup 6 0x5360ba814c8dbf01ac9b146dd8c764cf2366c64f24b91af632892608d7718f490143e581260f9205cc091017102d604880b483df01ac0f743e781260f9a1f5c09307d516b633c85ac83ef01ac0fb41f380d607ca0f8c06b03e107d603581f48ce318f433844838c7e120a26ec67b09b916c633c85b089bf19ec26f44e18cf6138226dc67b09b505060348140810b019c04240b3812202ca058c091016102de04880b6891318fc24444858c7e1212240c63f0901121e31f84868b5f19e42d745b38cf216ca2d5c6790b55020603380808ce718f433946778c7a19da33ac63d0ce90b8633e82e085b719f416d407d878a01f235bc04d23f11ace0018cc08d2f000c65b4695800632ba2efc0031959175e0018ca88b3f000c64b4599800632422cbc003191916460018ca48a73000c65e443984aa4cc21f6d20d039d0f4e034929e829b022c082815702990cd628f8032865b103c22442cb8e86078e3f587368373173c119414b89764822085c08d02fe0b340a6810b0421051627a845f09c1042e396870082130cd4345832c80fb01f40a281090216020c9a7824d0cfa0c4c0c4867b0cf22f340d48049031a49ec93c80811616052c2ef8c6303b24d441da8dbe821705140dc8083049a19f403e810a821305140dc8083049a19f403e8313031a4d3c342867b0cf205b40f1810905962ab2084c0830cfa0c4c0c6810883c7000c8f684388297020c126867d02960c4a0a2c07d01064d3c126867d0626039c33c8dd10b3a17b470c410b862606349a7810880fb1644041861d0a724aa4312810b00fa05141e985551c3206e4342816d01f619ec33c92dd19de1acc556414583721a140b680fb255219ec33c92dd19de0424556410b81064aa40a2407d810618743148539056a0624954824d0d0a19ec312868302da01f41e985551c32347c2ce8da31ac2334c6eb81590a76220c555820b0792106454d407d8216020c2c8824d0a724aa403e868502da03ec33d81e309960fb443f41e381ba19e42f681e280fb020c03e8d610b3a38640938d7880fb020c2c8861d0c5214e415a8189255201f404185392552164407d868502da19ec341867d1ba24b746778a7f0412297c0e5823880fb093407d80eb083e023c26583c91b8e377c6738063047e03c497a803500f916460d48539810619f412683230d7a0c3a21cc003192a06e4342867b0cf205b46448159155910ae40386fa884b040c09943d58472095e07b826483c710e46ef41a98006328a0c7c1c323bd052e07381388107020c6a280830217347c0938d52819b092c1304083819a379c0668df1021603341a2814b0106373c166818f059a03f403586250c3a02041db854d1a36380a041c10b019a0d140a58ddb059a063c0d4806b00fa19ec34080d301ae13d428784b7010506a612b8dfa8297042c33c8253266e052a0c7c67b0d0619e433e804b00924a4c0278cef083629fc54283c914f5052e6fa80cd819a042c0018539194903360668003195e14e408540cd8216033429c80030cf619e433e8cc1193610942ce82cd181606a44048777195a109419f867d0cf2242c2ec838a819b0334085824b2669033608592d300d6000c33d867903c6063c6528e1f1ba635b471380fb0846132c2c8814b085616744a98e1d07aa1e1440486df019a03c49458cda8b23049c711418f8216164429c818e8b23042c09383e90a731a140e580fb049601ac3418261251608e20e5c04d2459042e0e5810b1a89072e0e5810b1bcd1336033804d010110e62ce8e5c87db4b7467743cb81ce1fca0e5c10b1be2042c6d3810b039633ac1e58003059e327a1e5c6850d0608dc0b68dcf059a018c04580030cf619e433e8c9f1aca335c03380fd01e2056452d8a8514fe08541e483cb25ea00fc6f243cd8dc603321a2c003193d0b3e02480672541072e6fa810b8216072c9c28d1e85974d5c67742578d36395a0e5c10b01ce04e40e58e1f02961e9c30e8db101ce04e40a58e1d0a76000c65286250aaa1a1433c867d079a30640a38abd26ae05aa0e5c61d0216039c09c86250aaa18a433c81cb1b76394498283ed01ce04e4728818b0d36393a0e5c3450216039c09c861d0c52095c15c84390c3a18942aa86790cfa0b2c0e58597059e36e46d18dc9059a167460044398c3a18942aa80030cfa33046e58d3b1c92165c1488e610a6e4e2c5d94345868a392a1f6c2b91a620a442ea8bdc868b042c07381390c3a18942aa862904ae0ae472b81cb1b7e0b3e1488345059a34720e5c6790cfa072c1668d008597000c64d82cd0595095e08580e70272062c0c78257059e377a105c0ff085e03aa0c7c00319821a6c65c41498046006c03e4143a5e6027a085c6250c3a19e433e81430216347c0bf8e1f1b62374c0a5859d0aaa38741e6853b02923062085c18f1a920f4c085418f87a6078a0a1c20b031e347c30e80030c4a19e433e85550286329470f8db11c3a052c03380fb0a71050e30e818f0c4a15541058d1f0c52050c15c867d059a0fb46dd8d311ca24c141488bb287db082c0c78d1f059a18a430e814305724e741658439085e0fb221cc0fb00ce19ec30e862709ea126425b8084868b19e433e82911a5e34ec1a286f487db0b3433d86790cfa0fb46058baf0b3a10e46e543ed859a0b2c1f68dbf08730a446978d3b068a14ec37243ed81ae) (ReplayFast.packedGroup 6 0x11b437580749beb040c0838f3e9be3093418846eb8dd6047a6f7c765063137ae02d81cc9bcf016c0194de5833e08549b34de18a36195c3184ddf81ae03542f640a784b60ba42e780a7046d377621485330709376e0bb92d9026d37663b888230f561cdc2ea85a10c0a1a726ebc4b1096e0dda6eac22b04cf03dc05a425f84ce035412f4dd3a4761d9a104c2090baa451a6e8c30104ea0b6a6e7c0af02e137266e483369b9717642b285f49b93318c2874dc78a2614a238bc7170f89370e3ba8822825f1a9c3494129825e00640944dbf8baa1a7a6ddc35507fd36e62df880a9b6b1cdc2d24db188b212026d3c4bf1b09368e07c844a9b3f1c340b14d998b0e19c21bfc63b0dc50dd61ba801d06fd365e37186c10bf5364e07c80b49b2309ac3a382809b1f1d843794d8b8d4a361e276850a9b0b11642414d838b72341a6bec60d0a4d35e63cb87c70a4e182c2374d7586be0ffa6b9c4570962120a2d2c5b70b4935be22c84869adb0bd416a4d698b82345a6b2c6590939358632c82b29abf1b8c39b85a69ab3115c2414d5787be33226a9d23b269116962ea85a49aa30bbc16d44db87be136a6a7c71f0f15352e3dd84fa9a9313942694d458116023c68184530f52350e3cc84709a83190c3304d3d8ff619821fec5c107f934ee1aa85269a6b048c2434d3388be1372698c2e50d2534be39f83189a5712c42854d278236058a68fc7370dc534763b884d485af202c136930d05ad346e9af865c9a3309b416b4d17811e02241fe4d07811e02346834d138ffa1f62688d35f0cc10586045808903260582685c7fd0cc1341e28a85a685b309c417c82d89a07114c26a4d018e5a1c22004c0630efa4bac94892ef0012077a67dd23705d603ac67cc09102d933de02a80b299df1c6c6a38349083933b619f839919d70e14674c13500ed339e03087b5243604ca672c15d0135338e01e8393070a338609a807499bb336c8b2839d22b9336e1c9839722bd336602480b299af13c426f4cd38b9e106a668c5190bd92f2e04d8bcb032d333e0c182910265332622f84ed09b5330613080e9089132f61da80848f930ecc3e44cb981fe098265bc03b00ed0cd629083349967148c3184caf887e0202656c08d04824ac2654c24d0646326a652c42f076a1132651c4570901204e1158812993f4bf4112816b05d6099a0eed29703b92ed65da81e0993703fc1324c9980d206240754c97805a049264ac3290d2532469b9809c991b062c0a04c898b9616c2643d2cd25593216187831119070b9c63c4c81849e097263fc24f04c131f612192ee98f703a42234c7984ea488a63ac30501d5318e126818d041530660c68bbe981717bc2f68c098a3216c2600c4b308ae1d3a5ffc33b07051e6e033879a97f3173411c4439831201a421c4bdd832e02745e5c6d70e21220e21b8882977f09549024bb5a5d20e225d7c6ed0db12eb698d819696830ec49374b0b88fe0dea55ed2cd04692ab601881cc95570a0454bd25514ff1d9418b4a79a41a073252fc66f0b1908be117822d0d250c9619282c694b70c943494953a61a202a3ffc7ff0d9125460188378921f0bcc956490b8a061132481c46d023d220e12a85ee90ff008c0e3481b85920c2240bc47f06fd205606983129027104405a48118b9a08ca407c18907a508d60be8107262908c611a8691046120362df86e49013172c3494807a53a1b823ffd2cd0f251fde07c840f01691fd6397820c8fe71b643f8d2db26291fae33f876b06310d2e1a6834b0c611f8612a83108fb70a5c3a4873c8fab1b1c34e47d3809648023e8c77509f51f2e3ae86f28f9319bc2c547c18cb20ae215bc65905610abe1578623056d0d8e0358362828702240a141d180c607422f0c2470bc11efe07892f48d5b0194356410b8482042a3dbc08d26dd1ed621192e48f5b02249ba47a78c7a487a3d1c55724511e8602b9226884b05dc212479b81f64a2a3c9c1771a211e460448cdc8f1b000c8f6407780be01da039c05f00e501e602f807880eb017c03a407b80be01ea295c6370a5514b631b852c83bb018c0ee409f8112027a106c08d0419053e045814e82a7022c0a9438780ca0e1a1c2c0650709026e044809a87a3023c1e8438380ca0e0a1c5c06507150e26032838883c3018c0f041e580c607920efc06303bd04de03081368267018409943cf811e0f3a04ec08901390a1631d8284850718ec14142898c760a22239c63908e511de31c847688eb18e423a44718c7211c2140c63b0501084604682108cbf18d432f46638c6a198a237c63908dd14be31b852e8a4f18dc29345298c6e14a20a5c63d02951e1e03492dc8f0b1ffc3fa47838ffe1f4a3a6c7ff0e991e063ff87c88dcb203c3724779901e1e32399c80f0e651c1640787048ddb1fdc37642f3900e0bca3b6c8070f051dae3b6876a8eb71db43ad47478eda1d1a39dc76d0e751c963b687248e1b1db438647758f821efa3b8c7c10f591d863e0879a8ebb1f043c9470b8f821c2a39bc7eb0fb51cb63f587908e571fac3c047298fd61f2a308c81b0c211c7e40d87d48e2f206c3e847158ec21eda380c7610f451bf63f087a08df71f8438a46af90121aba37ac8090ee119fe40b867e8de7205433f46e5901a19fa371c8130cfd1ad6408867e8c231fc430840138d6a004a357c6af00251b8608380612589))))) (q (q (q (ReplayFast.packedGroup 6 0x3449d593b107420e7c9d993b5889a46da9d9c2af01c6034417f844d23554ec61c680e301a211348dc53ab871a038c068839307324eac22691b0a7570e5c1cc8553071a0abc07180d105fe11348e04553871a038c06893ab0aa60e649d7c44d20314eb692a8288a72f4e5c1c54553871a038c06893ac8a9f154c30f854ea75b113480553ab871a0abc2c653a9889e198a9d2d3a507424e9e1cb9192a74b463c1cc919ea74746349d0c39323054d461c69340a0c34d3c9a841d782ce02c2099c089006e027436c86d526324b6c179807303ae04ca5d7c15d175d3dae7b5906102b63dea7b5c15d02ae3daa9cfc6430d394e76114825ca7370a441228ddaa733173c057841ca72f348c1e7539385ea49629c8c33f079d4a9e0be92a69057017414882451056376a755c7fb1cd349541404e6799d639e473181591ced33ae6758e6902b63aaa675c15d02ae399a5d7c09d175e047a002c011000a33aa9c7c6c925660e0a9c6c025002a0dea9c5c65305764ab29c4c6510ce54e1623785bf1b1d2aae1358aaa99c70cec6714e2380d644223f6ce2324ba0a023e8c7d10fd94df6328936580d24b6622b8498a2df326c8b74cd18aa233442a942af855e387407180df00d213d4328845f093121363538e4c9083019c75c47b98042005409542af855e127c42f86490f710abe15786690cde127c43385810d7a4b62157d365055e210432892ac9083210442f849f109a0bdc9be924c855f038406f806b00d20abc32982b5255a09d418747b989f61ee49c0d1cf26f3176434e536590be199c336849f26ca4de442682bb1082192c9c0937d0d394e0603585d30aa61764433537d8fa2208a9bcc31526cd4dde17b924d26eb0c5c3b58824a6cb20cc41e9375109a0aec420826b0c96019c9b2924d103a207c92a874d05020a5c0fc81fb1df94d9617782f926ca21129bac06b00d20c5415e937505de0bd415c827510894dd603583170ec6473c35086a30c92174c2a98866a6e3005401185cf039d373e1768dcea6df49541415369896a0dea9b3c0e101a209929b2c2e306654d768af9348a6af01ac033935726ba4d8e86381fd1da14d76035806726b707ec0ff8ee2a6af01ac03393559e6a44e40fc9100a6a301ac883534f83f2433a96cc85110be218c96c8856a1cb019c78281f921c94d0e00a802303994b6696c8d4aa683038c068844ca67f0ee4042533da402006c0f746ad8d5a077a99cc275266f0b9416d533586760e3c1c1532f890204aa065c3850196077a996c04926110ebe02783aea65710241a483e4a653497c0f7532585ce1a4a991c4cb02a54c8623083510c614c7e00d8124a62f08fc0f2531380b20de41be847f07814c2607a8080a60f0bb40b653058dc61cdc2d053038e6e1eaa6e8c2e31ba14bd64eb898d25e7046c51352ed8ff61f1c29352e98cfa0b8c34952e788ae196431852dd8b8a4b7290ec6a924394b96025926ea5c7183414252e18a2a149a8f0c6070c12478296ec35b0ae6149a3ebc5b709ca4b7430586070fae168296ec4e50b6e376496a52d98b7e12842b7835d1af11006371872d080135f691d87811afa0a0a96ac4e5099d471e3e591c6a5970bb42e780af046d4b262e381c1044130260498c08a43f18ec90f52c79db24b16889839322294b063c087e6a57b1a9c0a552b5915a15c44b552b18c9e4ab63538672a5531ad4952d23b05014a8e2ae8526a54312ec726529f81b64a7601481ee9c17382c27e529b8972393294ac43f0a1d4a4e8e7869ea4f7024c048802b002e172c93d528b8ec211ba941c091004e005c095816ea4ff3eec7d581591e9549f692a9348a4f7106c20c843f06f549e61b6844ca4e30a0c3a388050cc14996048905f802e00a482f526181223de411844bd897a120292ec7290e85492e2b68864a47b09ac1415237823205ba916c655093148a67da81591e85489e31a82f923a9367e6cf867ea43f483c36e52098ff6495436e51eda3da06fc0e288a4a3db47b444852038c6a480a902c5150a51480e9af91f98af6197a418c83123ef0bac67c51ed838223728f1c5710a5138fe22984709087024c8ae4831908620c44248027002e049406d80d906260be471f51e188e20a0c8afc7470f39457622c84e0a28f0994118453f8a7e18c282fc1cd04711fa63f486e29f7b1b8c39485269f5b036c067826499db10846764f79802e00a40e64e419a3e168a2fbc6e30d8217da71fc0911c7e390214cc647053138fe71f8fbd02b63de27cbd23d103d3906720905e9eff17043794e43844e0982362c7471c850a6614c86610d8a20127b7c44d08313da613692449cc3024c72ec45f09c1396e01b807526e61e4272bc0911ca71a440b64e518c8e09c4178924a9c9f009c06c81409c9b194433a4e4b82ba055c7b74d439a861ad2724cd8f08dd391e7cb81592159390e402865e9c833eb40ae8f689c7f055c0ac8f4c9c7b056c7bf4e3ba7424a640994e37849638d60d581f09c63364c17680b29c5f03fc2254e2b8a760e22713c6490d3d388e2df8dc6903320643fc4e1f88a6134270ec0690935386e28a852c9c3317d4670c6c110011c066708382895f12bc38086d29c2b1a9432884b9057a19d2674cce90711383602b812a9c171dd43794903808a240a701c5cb0b5937fe8f58f529bf709440f74df9873a11b425546eb873a) (ReplayFast.packedGroup 6 0x3cc0bd8125107a05549a48197108a1c4c17393190d262fbc9b8903090570e4c099838d1056038c0688449200120ae0d284e3200e0e4c0998cdb071a01a47fb91830cde4594262847b093a19548d2428f80ba03cc413887110560a3a8d2c66f234945968d18cda9fef038c0688ff6a00f0e641c9813319b60e3407180d1200e46c47fbd1a3088d3a3624e8659058504ce66d8021002a49b4099455380d2019c0bd81851d2904ce2a981331fee0e3466d8e8d073244b48b25167a6ce32561958c94a2cb038c06893ae9d1b019c07180d11d193ebe8968cda826704cc7d7900aa25b19bc807500986464d9a7d7d3b119b53e9603488a18c56187c24e413399b606941c693512762019c2ef93bd22d6141c34980d1002a3efc0998e31114104ce0338e8900d23e940c2806b1fca01741f78403081e40247a884231f5e03cc09951098e8e0a227fbcff7225a1ee27fbd109071a009400a912d06ee100c0d280e301a23fdc2268cc910b6132c7d5512da2120e3466d847f01c603446b9844ca213336c9d88ff89d1f18bc311849c9c670e5c1c78f028d871b0c2374133820e04ca66dc1a50d2b138c70e45058cbe0c3692b8282851f0a3c93442ff8d52142a131c397073247020d2c1a51d1e4ed418685050d2a0bfc287838d07260e5c7198505000603840688021002a336c8b586931f1e4eac1314cdb9c66038c07080d1230a326c8b3844885ff0c3474793b50a0a143c9da830d0d2a0bfc66d50db8342074217fd3b5061a1a541cb806905fe40ea7c7c021002a4f0217fc1a5276a0c3434a839705fe0e340358025002a008c88690a5146a03cc0bb90db17de1b3c37d819720fa0de40ac840f1f1d379611f8de4a1f3171c0e28289209f49742974e33a77a38ca34ac1a5276a0c348278fff071a1a5285dc23f25ed088e1119242a09f0c349da9109034a42ec079806b225a0bfc011904f17de28d487c504f80d2413c85d817701e6038436786fb03320c5464d9164a21306949da830d071a442434a93a4a2d7038c06893baa2130c341ce8e8f276a1414001838d01c603840688449221238b466e8c9b22cf0ca48eb8260a21303441c680e308920fbc74781a5276a0c342828023277a28d4206840f221144fe0108015024944260018693004200549d5806b26ce44248518f8d21aa03cc5f786cb0dae1e4410a913e8a0b0384354916b237e141464d9166a37f4d9c8b1516b8d5203841cb916f0a0a4d9c8b5516fa2de46fa186d3b5034a0c3403387a3071a1a5479a4ef590324d1a34ad3bf0f710c3674793b51c3a01ac0338505061a3c1476c8f0b072a4a6c4388643268e12943fc8857239e4ecc34e853b10cd0c361c680e301a2112474781a5276a387434a8ef50619075e068801503ad4f1e1848f129deb019c65a8cab071e329a186c505061a038406880671dea4f1c34985cf04c23bea9e3c06701c24f1477d53c185da049277ac505061a03840338ef5278247c477b93c58652326a9e0c06701c20344792c5cf04c23bda77ac38d01c20344033838f072a3c949e086930b9e098477a53c180ce0384068858d27820bb417582631de94f06010801526fa04b234ad3c11d1e4ed470e840d071a4ef434a938d26fa0b1a186c06906191a56033869523e20ca477e8ef7072a3bea34ac0670d2a0d129e1c6c524794f061c693b5271a4efe9d9937d0b054ef601280150c7e0dea9ddc40d08914ede0108015276d4ee607080d104c14ede31f812a8d2b038c0358067004a356c03ec07d0d294ed60d291a31d1d4ec623f87b8a34712c43dc5161a34632a48b051a5871a162a807c38d0b1940363048282a00b1fec92a923ca0070a448d24fffa36e0e848dc4e8f85fe217a0d2c1a52016019c0d28e89201e0e349a88503201a0e747478ffe91433ebc4508fbe9d1f3efc01280151ae60ddc2078faf114305a47478f50834b069417f838d20064d0445093431fad22860358fe703f22282801c38d034a0e4c1cb90028267056409950039ae6400c9c69004a00735cc801938d2001400e281938d20053a3e0ac882c834b019c74782ff03493a362268e8a834b019c0d2838f1d0e217c2a9c38d052b35cc9c641a580ce3a340d285031d15069603393b0834706940d18610851f14ec12392ef25d60e2c007834306824c4414a828f0cba18443fc42ff80ce13dc2a982ff27634d4474542ff89ee154c1c680e301a2019c17f844d1e554eae1758124a1ef0e44790496fa7561a4a479c5150b7214a2454c8710cc615cc43142ff8aa60e3407180d1089a0bfa320c62b0c3e126217fc2af01c6038403580671dc60bfc79984a7276a25bc29d85ef1e6d0bfe033838d055e0bfc79083910b1a3cd22a9c38d055e01ac2a9864105fe22a487b8393268223cc89247bf81161efa9d5c12527030bac16350f781c60344035844d225623ce0fc88329153154c1c6802311520e4c51a80e301a2113487b48a98aa619041c682af05fe038c06888a90aa6008c51a48a9889a43ca320d3ab0aae19041cb93a91151238e28985268da3091436848a98c820e5c2a9838d055e038c068806b0046113489a8a3521fa07e44544641855e4edc9d884a7094225bc4a3936511c6190432c88f3247a4e0439e53b1871a4ec29dbc38d055e4ec49dac4a70942251c9d9c65526c94ec607180d127694eae2a9838d01c6)) (q (ReplayFast.packedGroup 6 0xd5c37c93510a062114786435780ce01c409980691d36040c75c817726290cb619683ef0266019c038838d03b639b401f80691d36040c75c81770fe61b9a196c13302320e3407180d1004a00541ab41db81c60344196407183b601c441941db80d6076c420911917de4d0c873484183b608ac1c9806703520e3407180e101a201ac4208e0722262fbc871914b04c2326c113921d08992106099803903b601cc03381a9071a1ffc9a190608fff45ac9de80e301c2034464d844d243a09820edc8410d924b343658133007208ac1cb8119071a01ac034805d104e2f743ff90ad2082446c415842502ee040c8cb8421067e076a5eec13300d21b2496690ab207e2ebe0bb8bad82064c520edc1db0d5d1ffe1c680e301a2113436786fb026601a427b85030ffe409c821817b032e055c81047ff82661b2496681030ffe42bc43fc18526291ffe3ff813283b7076c17948418d924b341158393026601a481e81030f26429a415c025002a100c8f58d8506ed0d5e2238d7306ed0c268d5839f237108b61cf8e2c84570c24099822d2152428c1ab93b9045635c403385df22cd0d5e034902b020601ac84d8039071a017401280151ef602240778f6b10561b6404d809d04260fbc43f909517de067436586af251a0d5c08f90b508ce0dda415c0692056040c035909b25b6333c8598ca9217111ee2df867e845b08b48b1847b045a0c24099806b00d24634895904d02064d9c18a83232006324a3ffc1030ffd11ee116813302ae422a116c069045a05dc0ba9022845b0e3407180d1089a0c2409980f30232034400a88410e264c6423d822d105638c441680e101a200540118dcf04c2071c5d6482ba63201ac034882b206e1fc608187f0905708b407980670bbe04641c680e301a22fbc4158e91105a112407080d11b9e103c1308cdc9057005401181cd1b2911ee0998119105605c423d882c90570c2409980f300721c4436b838d01c603447b5882b02a202725d6ce2317de435243fc01510fd251e07080d11283325412e482b8d1e1a4403385df01c23e4c4158f8c908313dc184813301e6065c1168f6a88f704cc184822d02ba3e4c1c6847b22d63e641ce839f1f36297c7ce447b99be019c2ef91f10d26141c70e422d82ae055406880150166103c203822d00ce177c1c68d4d210e3a441ce908c845b03440aa80150162055c079803900d601a402e822d211241ac83a908720e2408c19e8bef02061ee4365430980ce177c099838d01c203440348cab1e0a3a7c081847b1e5a3af40bb931525b61c4c4208f2b061203c47388ef71d223a1c64a939c861313dc03380691d3e05dc65585df032e0c240ae8e911ce12106033838d26823caa373c15d0dcd1ee604681a10d5d1b9e078809c88f711ec233806708da3c741c6938c88f7127c08c8d5910ad11ce4a084a7128d0c2603380691d3e05dc081806b1dbe038406f805d08e6065c389871125b64ae42128ccf05163c4c18f83090592053475a447380ce055c75a43a382ba2f720ebc03f01e22eba099c38d01c603440eb844d0265069622b848682670e8c0338f0902660e8c0d280671e56115687b8f34834b069427180690746341466d81d7071a19bc903847b1d19075e1d1813319b6069403381d708aa3af40338ebb00ce39e41c884731d8511560eb83a31081075e22a83a30266336c0d2838d00ce05ec3dc81a919423a0c7828f03084e0cec78488450dce39b40eb8e908dcf019c02e808901e21b9c11f8ee8908b019c782842701c603843bf838b0a6214ec2f78f108f730e8c66d8067175a1ee44228e889d23141c743869283af3e3c0eb484580ce3cac28385df071a3a4442286929d23038c07080d100ce3c9422447b999b612c43dc4e8781c6034420884488f73336c09983a3071a019c3dc8e8707223a4425c858c9c8701ac704c6550aa134160338e8a975b019c01080150c7e04ac645496f871a01a40338e9d0722297c7544845a27e34143dc482b992a326a22ac3a319b601ac03391a31cf90e8e66d81a509c60e34035845507460e7c41591151fca2114897482b874600f41cf84550006336c0d284e3071a20ac7218fa309ee141c7d7817b12de3fd47048693227e03cc00a802302aa0bb45d681c721c925be2838003004200544b78e4520221a4c3dc81251a0b12fc9c0496f8a0e03844b78fbf1a0a000c64a8fec9f7f326c7f6496f8cde000c0108015276e25ba7d7cfbf2152211485e4fa3a6a2390e1d1839f08aa336c0d284e3071a4634805884523712eb65d68072908b19bc0348021002a04ac23d858b0caa1272415c82b08aa04cc1c680e301c203449d184490b9e09848a6482b87460e7c22a8faf01c2034441981f922d2390c87d43a3826611540359123074607f441943a38266115466d917f093e46b41d1866f0e5621c4400866288ab20ac1cc8393034a04cc66d838d01c603444228fa32746113421384549f4706941c68cdb02660e4c1cc882b108a109c07180d108aa1134800813307260e6407180d1071a069466d84271056211422a844d236211ce2718fa3234911560c2849f09ee12e4258887110ae198c3fd879708e61154229931509d61c5437c4fa380d2195424e847b0f712116001849f01c6034403580690042005481e8d29208a3e8c81a904b0cde21c4226866309ee141c3fd902924aa) (q (ReplayFast.packedGroup 6 0x16d4044808d1151086e42d857b0b6a023c044808d0b4a23842e688af11b6070410d873b0fde17ea454c5cd115e236c42fc1c10435216e2bd87d910af1ff49a347318b6a023c044808d043a1cc438f85a490a716d42e688db11c2341c2b88845a50e1f942fa48418abe07042e38dc68e03092c0fa46b18d6200040058700905b043400c802f1ab20dea415c29d03e5209e0d581f28d5b18b42a8438786760e1a002c0050d59200e21b87ff831a13d23f9c1a1262d1e8e2db85c10b7e313a239c4731c7a419a2f3c56f0bcd158e2b785630af231ba3c4c5d90baa3122395c72b0ac215ec57f472b96021594625426384c61e8a38ac0fb04c9199e79a826384c63ffa2f4c5e7188e15ec57e45e78afa15e458a4599a58217d22b3c06701ea2efa2a9c049076e4c22283c3b52659115607a8cd8879f116426e43a58c620d2c1d1c51d00650e0632192670d390d5e1898311052b0b8c911422b84560a5452c81c314c10a560df81c114d908ae5248a53038a292a0edc01d06924cba0d1c10d053e05020a8c6550a9904ce2f380e90bd1038e2ec869f103e1d343c182970c1a14f2068c61f0c2e1894315925f00e3092c0f8405d81f64cfa012c5c50a4d008e322851325da197a00ac069002a008c1158025072e0e34033859920a20e4c82387ff2075009603480670b320e34752838f1d463a743ff8e98802b0054034802300e208ac1c6802507324d0452f9052804b019c0118069002a4d447514015804601c41158133071a01740d18393004a1a4400a4025804a00e4281850709ee01a4033859901c603443498e9122d640a48248f5f01e605ec0a883a2804b01a49de8d28802b0e64281838d00d20054012817b14be4152012c069004900561cc8069071a0054012ca5f205900561cc8393071a01a400a802514be412a012c06903b6297c7b0401581e61a3c01c84f700d2019c2cc815d07462f2c1f78213128e0e4c0348025002a375c81c41a380ba140c034806700461664038822b02660e346478e951d4e154c0d1842506ae0a547324357884e01a403380d1002a076c7188e9d07de101c749833b1d4204140ab84cb079e1e240a7429580d2019c011805d045601c40d185031d4e154c74a84f7026600fc078815d052a084c5e5429580ce008c0348c8f0b3201c407080d112823a620d1c38d22d625ba02ec0690046019c751822b004601a4038839920a619bc011822b073201a4807905280470174038822b052a0e4c1cc8023034644b48d841a3871a038c068844d02660a5411583990726008c02e810300e20e34070806b09ee141c28183a502ee03cc0d1912707020d5a0d1c4f702660a5411583990726017424f81030232109c43f8d730df212e442b871510e2068c27543a594be42da14ac02300ba01c41158133071a0a5422a83a50989115608c81a4874b0e34033866f2682115214ac05d052a12e4438429580ba127c2bc866310021cac09981191ae6215c1d2835d10c5008e02e8071225a008a147c45308dd008e02e828f096a01c402e828f0cce008c1aa849f00d2215c25c885f055e138c24e845108de1e5c3dd8500851f0e34012801506f6008c02e849f0fe6217c45488030eea1402011c35500ba127c0998103071a038c0688015004605dc14a84f7104e131443888a910024c5439592190d9e0a3c4318573074a00e40798073039a49e49ab428f852a017424f88271152200c3ba88010e5621c431a84f7071a131423c817706aa08ac07180d100d601a422384fb09c6109c7d2849d1c8619644338567074a0a3c89c4827871a0174012801526d10a5614a885e8fe71b0c09947b98d3a474433046c3823235ca34acc95058d145e30c861309391096283869286af05dc081835725b61c4c0cb819902ba0c5464d8f8a870313dc0bb80f300060384068801503b60d5c96d92190e261b3c0cb819917de055418a80b104ca37a411790d286af21fc66791608347198c22986c280bb0e04099835704560e4c01c839702060464035805d104e1a542128d7309da215c42d863908a611bc3ca87a5099e1344210833f02fa4c5437886f925721abc3bf838b0c92145c0d18611213e09cc0a6447382ba055c7b8442585fe08ac1cb80e122dd0e061c680e301a21134099835704560e4c1cb8119071a46bc9c680690936038c06f847286af04cc08c835707021092239cd8509e90e061158357071e019c1c082951e410e060998357070208aa212c0690936356427182af08e61284252896287030e3c081838d00ce1ee475d8177262a1bc437c92db0dae1dfc389838108491ee60ed811900ce33ac0b4882c884b0e3c1c680e301c201ac0338edd084a219c29d85ef1e4d109607180d100ce14c41c58449000e0cfc1f786e71e3e101c7374381871e0e340338025002a02fc1c088672766215c250819702ae0dec75943578266040c1158119071a019c760817706ae0e042108f3310ce4c5479893b30de220ac42b86d71e460d6402288530dce101c73a435780ce04cc760806b1dca01c4115842505220d5a212c82702ee019c0358ee502060e3402e84250de21fcc96b80f11e6639d40ed8f23067601143dc8eee8fe701ac0338ee5048a0d5e77d90091e310cb618e85010eea1da214ac133071a046414a407180e2019c784806700e201ac76c822b065a38cc7818f0b0676) (ReplayFast.packedGroup 6 0x18c2921c4a3094a285291fc5d50fd1481e272923281c7192c0714f6f947a286c2508a2c90a3024404980cf01ba3dba00ac01510a1480e8df82daa3c7036406d831105b9477e03f8418a3af13945ca51d58c6a1b928e8c5d50c9648ca8e0c635199d46fe13d827d006546b631d92449e3b1c6c78e849c9ec33d8420d51a5823e4a3c0cb444390161e9422151a386920f9a8b7c64324e145861e491609c330f243eb46639c32198a59dc5b716753c46228860f1e2145ae1348280a2d34dd434f5167837e0a028b2c3c90dc6202c39b91cf05b60bbc89751639c324d1a857c457215d458640587a509ca4b54303913fa10e4c02788cf11090d44be2ea85a10c0a1a7a896c45f1d0d44ae0df8ffe9b1f191c6c751278dca448e3b2831ca21319f4019827b074943ee0e292129433129c50c50f7a1a62d2463390e5838a15b485ec6432179438e1a483ea9d77115c75d50d38b8616fc5a64aab838a2aaa85ed34723be1fec3068e68a16f139498044fd832613f285ac1c5208d42ce0e281c315953aee25a8ebaa15f12d424050a3a4764b8a84fcbcf05ee30c284dc1c51b2142560e281c315a5423607b80b09b3f18d46cf4d118c6a3442577c57315dd422e0e28ac8a11304649b74d1b8c6a346a843c2ef05b941d631682daa08f1ad491d8781050a411c2965071831e2b0a835c11902c5418622c84811b0a41561a4905180b20de26cfcd8f0d6a18246cf504d837e2c3a825d021149541260e08adca08f0d5408c8486a08b1c2c928430784ea0c1c16d504388b2410602d8057090d364631d8d90a07f0bdc8f4503d84ea0b82777ceef092540ee94587cc958b07140e18ac4a0734844970503783de154281ac67d264917762ee86490d3940c61348d509a7b1bbc69e502d8382477a7edcfc91fb614ec7e9502b8c26185c2a65029837e2c22624c0fb1891409e32982bb0561408e1778316a043497414450118c86363a806d3751dc9392631c8e48a0130a24141860f0c1211d4292865ea00f064c4ea455b8c8a156a802c4a31b1d400e0e28fff84d60a027fbd1090cfd3fb6171812e9b23364433f4b3b9fda171c2e28b3a9fdb2d342e48c4e9fcb128c08d8ea49f7f064c3f54faf85ee1faa7d2d25d05093e763e687cf0e8e1d847ce82849f47128c752d1e11d490c6e3b5819305ca0b6c177831a9f3b183c23a4f9b8c8a15a49e1455b8ab6197a011c5c50045363e31d8d1088ef363c23b4f998cfa09d46f04f938a2a16e47c7d2110a513e3628a85b926093e2e32a86309a6319f46984f7b885a11327b5c19314713da6049845d0902120c1a4812100653d866a3842d08393d7e51c8f31894e285a796c6070d4126460c989909e4f35f435a4d3586e634d2685c7550c86342a792c2e9025d3c7e31a8637174524b600a892c9e3b039c0a04e998b7e3a6278cc02f003a04aa788c11905053bee2be85f2888311040754ef58c7a1a943494eef8c561532774d37b0cc13b9632582f70d3d3b7632a84929d8719542aa4ebd89723aee32884929d6718ec7b44eaba692357e92b934691a7234c2ff86010b4e4c0c26a48d39016357c3d288d290af215c40f4ea98c56187c2494ea58cc2337e3fd92550f2e337a74fc60f08e13a6e75586629d3315b46674e958dca1ad43fd923b201a197a748cd8f08e93a3632493789d0f194425d84929cdf48ec1444e6d806609f4333c4630c61098e13186669c87114c681923f08dd38f6315849c9c67118c09e8d649c63046c4c04e2d8c5604f408b4e2b827a118c08b4e2789ca3bd20c7c575031d388e00e81cc9c37096c11d412f8c7a04ba68ccd19248e1b7240cc8190cc10e062ea856d0701381e2db8d969bb70dbc20e4dd9a00a4732186c26b02360c348e64dd78b4a175439b88210d3d371e69791cc9b3f48ec1414b918c6a18e45c84d958bb2389a6a6c56d1a531b943fd93469a3f01846ed4d178236262a468c01511a1311e25084a3188d344e2df86432405341e2d285b71a3d34163fd865c99d7344c2d24cdd8c6e3372673c19302bd33969a491fc99bb16e466e4cdf88e2183c1414cdd8a2a357a66dc6390236367a66cc6431a21333e9af8662995b128c4ee47ed8ab21fb25e5c0f1179532860bf8cac993f03dc64f40238ab6008a649c0f3032d312e0c28ce68e6316fc39845678122159a624c24b26792fbe1cc90f68faf17543eb4bdd83024c8a5dfc63f25cd2bfe2db8dd895fb10a47154a59807e33923dbc2410f6d1ed603287b48f5b00dc3d64a538c6a4752415c1b110551b9e01f86e6949716e470d40cd81f60332524c2f7249925be0c687e092c703e4718481381f2204a3c8c0ef0f2103462a080d0928f12d49be49418d4a4a6a470c71b07ce11641a4848691a7182c26a48a98c5e488a44dc4b31945222e045808d1a311f6610d87d90b6a345c396863b0b6a1b8a10fc1c5043d214e0d581ee8fb31f6431d85b5126e172c4b38d1f011e02342d247d98b6a222c42985cd0b9e24ec68385150fb21e04398889a911716d40468089038a087c42dc73b0c7619fa429c5b5116e172c4628d070a2a1f643c0873111151fbe13a82b08e63070c8f1421b8d1216d4447821b11ca1cc447085cd0b961fbc45788db11aa1cd40e085710f02371c297885b10d11cc644785d510a61cc4457485b86b60d7c46986cd11ad086e10d888e8fdf)))) (q (q (ReplayFast.packedGroup 6 0x1104317826904ea2f6c0b78c6109ca1f520b7c18f07b62e4c17384dd17421384278881d211205ba1c0cd51062d063e0c7838117360f6c6354381831e1104134862f17262b6424f8483090204641aa8381149626f21c0c9d5031f110431783db031e2e4c1c0849f090612040918a4714320da4435886f237d0e06220818f070220e413a826921a618dc33f874705020714597483987022e4c0c784410c5e0f6c5c58e5716a10e060c7863707b62e9c59485c719b1063e220827504fa09ec31182690c5e23841c0818f158e127c25393650906120408c812306aa292c41c9049136d292e0e28fa514952b1e8168b20831f0e0447085150b722b6c2518b230c86063c5634b238b72439256dc38111c2110413a826915b62c866c7907095b716e4823438191c2110413e827b0c4618bc1c08ad9107e422a56cce9f11c10e06470838109462f4c59043819ed22384220826915b20e045914ad98a2a18dc3218b4315b62b642298d3c9e3b4bb478e4f6991c2110413d86230c5e0b9c69984e109e22e4c0b78123210e127c9b28f68a10f34cc27182e7210d41c628a85b90c8641c2843c643210e19825e9c64317a5421e3fc91cf210e49626c7c5b91b1d425624f840b09053a7e2dc8e9ea117127c2539365090612044e6812320930da401950478c6e4cfa816c5150b7218dc85a48e197261104134862f07b6238484a85150b7218dc82348e187b627720b7c48702de10244704c6ba1ee31aa806c6550c620e8e28d83a29f330dac2434f938c1e134262fc11918bd2cbe6c78b2e97a72f4c56c4b438b7207045a1438189ca0e025e9c5150b722f4a77dc6371d31206632188189d3f18dc66c4e578c6e071435a8c718f0248ec1448281023218349af848698bf0d542444c37896635625e9c57520592e865ed8c7109ba138c933478584d6192c3c24b9388820b9c13e93169717171c2dc8b50970f18b40a84b5d974e31045558bde96931e9470f4b438aea19748ee920495bf457c23a4947a51e1cf21edc3db128e319c5a385bd15be37445e88b990c7609ac35a923b22ce2c3a59dc11915912b7e1ed894715be320c5e847e3a5261f8a56fc94707b630cc6338acb85ee1754806494787b6251c5cd8acb1ba22f4c5a481c50b8e09ac31b92a895970f6c4a38c3716922e6c17381c50b8e18dc6c8937d17a5279e2ea8f8c928f0f6c4f38b250a2a16e431b894693cf0f6c2fb81c5209117de2ea85b90c6e17dc7c649478dc61ca43988aca923b02ac0b8434781260d1a1edc91d07b62902205c11923590f6e48e83db1ba21a9c31e8b870816251c56f89e6928f1a9c31e894725d22cec2e84adf8c761b9440e82e7146213945a19267178d279e5c984e515bd270e18182dc923b0f6c6e886a70c7a102c48e89e7170e18dc6e886b52476270a4f3c5b90c6e0b9c35a937117424a9413589e6923b102c31b83db1ba21a9c31e82e7123a475c5ae8b870c9644fa48ec5b9081618dc1ed86a705ce3a7c371872926e21a9c5918b8b123a070456d491d8a2a16e431b8f930a5a155c1ae814b16f5102e1ed8dd10d4e18f41738d3308be4ba427884f309c2488c13e8141123a102c0b64ba18386422a5c3c5b520692b7e5d08b5b0d4e175493388210d822b7c77d85f516fe155c0a54b3b8c7a40d43288c0108ae12d48578d350ce235641b585870242395c8844ac9896a3562524c5810295247632883e70932007425a926887b70b9c1ed891d16762b247cc8c5f09ca2e1c70c8ba10c761b9440e8a4918f22f625c3c4e5170e18ec372881d149231e45e14c5f9676317c5c9863b24ad3e661738c3d183a30b48b0863b16e53a7e3288637096a42bc33883550aae40e25cac60709a12d0e2ea8b42923b2b2417390d307b633e448e8a311d3e2e8431d8b949d3f0f6c1738ac919f20b9c8698a310baa2d0c51384b52686356248ec6510c7a0b9c61e8c2d123a2dcc27285d50c761b945a1881d184e499c7468457096a42bc6ac812102462ef461d8f9922112d0e31c936895932b249bc863705ce434c372881d16862e5627290d30dca2074524844104ea27b25a1c4e50baa4d9a564c63721a60f6c5ca8b231686145437187290e622b225e6c6b5235a1e6474f4b95a6f218dc17390d307b64dec5ca81c51b222f349bec27505b60bbc8f4537b8c6e1b943f285d51f1a17d42fb8571038a2b6a9bcca0d07b60b9c8698a0726e318dc2ea93688cef12ec33b536989ca1b9440e9367a10e1a8a2fbc6370cfe1cec8e2859d0bed4d0e17390af128e048c9a19222a1a716dc869535f86aa14b22d1c5150b454d5e31d93010c1246b21edc2e707b634cc22f84f109c2488c1f3827d003a0d240b590af02550f6e1738e611a66117c27184e1055e0f6c91191bf015605b29a8c1c1132d4d0e1b591be83ab07542fd53419ba60a0a29ec1d90a7911061739222887710ec220533f838a4aa2943d2871c3d4c961aa90ae9387270c80189eca64718dc7c9531782d605b4984c0510255474e8e98660a60b039c22353038b8615842ec9162a5ef18d466c52ed88661c6a973c4610c614b5e216871aa5374a343bb528f8f4a1342945c01b005a04aa943c7a90f320a3a93cc05502dd49b62ea8ee4a4d304ac0b552678baa192c34e47d58c9617543ea52578baa17da928c43307cd491e13591ac889f113c33052458922) (ReplayFast.packedGroup 6 0xb4282ec64723f13d9e31c863b13a13d967b2905d1ecd44be2ac85d90c9248ca842c17502f605e48424f6582ba3d9a363c15d02ae3d922d0c5b7237a1cdc2d0912f0bfe1b1a8dec8210dc617f434f4b9589ca473c3d28b950d3946d61ad8024a36718e437251338d4a12fc3385131a25244c48d9853b237944a68da91290a6644ca8dac5370a6a46d27dbcf771e893ece7ab8fb302b23f0a7bbcfa902b23eda7b3cf7702ae3d9a82ec15b20b915862b093db162a156458c4ce199c217ea2b0c57b0ada15845894b1d963a2d6c0df8b2c963b070c0e08b1ca7b715c42b28c6ea53b4a7407553d9807601d29ebc1f503e20a9c92f53d580560de29e9d20d14694f466b9810d00b2025409293cf85d605b29e6c17725514f2e1bc802f02494f0e9e186cea793091417953c38dfa12aa9e0c03700e94efe06980e70891468e21691a2a77700649dd53bd84e20b4a9ddc02f06f12e26018802f171132f607e8cbca77301340e653b781fa0edc226932d088a10b420d53b581aa48020e8d37103ea045407281408017012c095400980120e14005801103a14ece0ff8e7ca7634dd46ca53af849e33348fa5251869249429d6c3df09c14eae12981f4a74b016c0e751d38d4a474a33bc6510ced0d4631584dd09c20d4492853a38c5e188c24b47b389d6053c95c87b2a73b19e42e5812ea737303417c8bd0a7231174240538d88c61262694c6351a51211642285a0a703482c2494da3880e368a261c6a5098619c28aac06d166f2cdc8aa537d8a7614d48c94f978c963e5c926537b8b9e097a9bcc33d008e004a9b8d25f03e541ee01c810502ae03cc0a7907b00e92eb60c28baca66b109c99a536988420cfc1c15367820a05d40a74c9389f205ec64946eb80721baa9afc33b071e11b41b0534f876a03f42818bdaa60b4c143b247ed83861fb29a1c51924ad471e2e091c6a2df09b48b75249a4924d229a0c2e705b54cfe1e285aaa60b1d4c97052e7823648f2970c26d05a54aa60798195263601d2952c39323614a5624f92f699c3338432f52938c5a187c15a528f89763872934c5bf2461499e83a9256a2c715ec2e19162a4af17342d651d38ca2474a669c0af19a5168e2dc85a2a40b16e49704567831a159a8f1c2e5102129660788a589e3f18ec78f41db869e076a8eec27b05c1475e031939a88ef18e423b425b84b6096407551d3897219c28cbc04b0101459608d93488e0f1c1c9a44d2f9a5e197a8b0d34119dd457e272924c9c37028c70d513f809e49ba87bc0910126106a874c09309c1439609e8640a1c304f415a50b58846132c9c84bf197be2fc284fc62f1ac1422e3108623022d422617380d901b6321416e508781ea02d283dd2b90d9541c62a58630a09f0bac0b8504b89c6142a4efc2f513bd41261f58082a08f1964973502d84da3cc27d2c69b21c1199e32a866699b30bd466c4f698d1605c26a8c0931aa13cc617a82d29dcb033c06d825c9d3f0b1c1584e57828a137a6c7c24f0b59359606993049aa30d240194d4d8b3a0832377cd5b01051afe35f828089931d4c37784c905a52e4631d8b909a7b09440f84cef85ea0c6266cc3171ba61b72667c46509ba49442704ba38cae2f7c3184b5196a22e8a5d5c2f5175531e60df820098eb063424d4c6b81aa034c1874c61853e12625f8c6590ccd2f7e13b8bde8fef01543fb448d891a18c25efc27900652f6e217844697a7094c0f84a159426128c50a4bc18c86474a3dcc6430f712e9e16381a897472fc417c8bc09743196423182790c61200e22e80330242120a3e0c80309ea062c3e04b9b84da3a6a5c9c0af08310b5e31d82d69717441c9a78ef0971309fc1a546b180ca1ac25aec05902552d4617b82f5176d2d1609f8d64968730c42728c38903f1d3440f4b3d821e04443184b37a20e07f47784b2fa4124d1a594c63102261262591c2cd20f52c86337918295b70bd46ca4ad98b8219fa563c0a302d92aae9d687e493cf17046cb485790ae4e7a496c30318e920e62e6867924391d3e17680a304b608da220c5d52465063e0b7874f093e063c354850f05ce110430d9035082205b20c7cc83031d0f5e20c8cef07ae482a0c7c18f21a617de31b8d4c831f434c31b8839155617dc59b818f166117de5558637125a07142fb492d96ee2d7c0c7c5d5031d1d3e0b782e70cfa2e4c31f874f0d521a4c49685d0936f413c140492d82de2e4c3a784b10cfa05bc31f82e70d521a4c287840d194521be24c8c8d09251d3e3a7863721a6333c2b6874f85ce31e456c8ac7172605bc1738aab0e9e35cc22b886b0232048c0908481058224b4311827b1e3a073c8cb90e910de0f244db8b96925b0d5455590d30c6e24b44db904b10de0f244f3492d972e45945c4474f88820b9c31784810e9e34d41b5892d23c646fa56cc16f05ce19f477a85d10d4a2b1c5c990af081a143a563cb93096205ba555cbdf18820bdc5ae8b5094970b1c15a486f90de2cf250cc56f17010d1e21a8346937b0bdc18b49b798622d145e7909f1555238615e867290df0704581486b89da34ca41cce1502dd1f5632786a50986160433845bd8d4a130c94a418f8d8e3b920b7c18f1472063c52084410c4618bc0b7818f172616f424f8f311ab212049b2886502460da48df45bda1a64bdc0b743db8946289a0b7c18f07b62d3c5d1863b0b7a)) (q (ReplayFast.packedGroup 6 0x155c1cc8308803f025c06d80cf256a15dc00f826524c1007e41a801f0aee033c06d825d03fe017c0498091010e005c01481c7028a433c86b906921aa3e0486581f1054a0a84210833f073203bc298902f21a20e140be82410d7117c69148fa683ef3dcc82b815b1f69007e2bb82bd003d051606d80cf002e00a412e81c70921007e00f80d901ba033c06d929d0aee155c18893890aae000c06e80db01b2033c04980910d121a2c3528c0b05ba051413285af09be08dc8aa80cf01b6099444c889503ee22322bbc557271620c400f80d901ba033c06d855727164a7400b80290f6a0d5c31192ad064649840e38835092307f40ff90c28627064c89342c9a5d64da214ac27505bd08260ad8f7483ef0bd4104915912c213944ab41cf8c461ab204bc097019e005c9004097812e0b2406d80d90aae073c0fb897112124e2c187892305ea036c00b802903e2229c0e68edb03f63b320fbc1cf012e0b2414a85570a6e07dc2af88ad01b60364014938b061e07c444a88cf1db507de06d80d9005225ac483938b061e248417a81f11db5073e04b82c9052a036c00b802904ea0b7c0e781f70a6e0c4c46091ed03e23b12189c2950a6e005c01481cf0592157c06d802903e2224444681c51d8907de00b802904ea0b7c0e78dd101b6033c4b288df1186071412e8ec8812f0b2414a80db01b2025c29b896512e223c40fb85f112da16e4189849106221a9c2bb449191be229484d88c28627036c06c8313092117c604985af0d1215da0fbc0db01ba17ba04bc0db01ba17bc06d802903ee024c7708421012239ac7578ed500ca03643cf8ee70a6625b42d785b30b9a172c31688c312720d5c2f88099012e328476d45778a6e25942ab814b125215dc45345f19d5e0364013810702823a5a248ce4f01b600a40fb80dd0b1e17c424886210f3e14dc47882f912111e7e76a859d1dcd1886775859d1e35124606d802903ee024c78a8ea11dc244a414888f08593036c06c88490592188c32b83568593188424882c90262155c3cf8e3d0a991e7e2ab88891092036c014910f0f3d222606e80db19a1188642480930aae1384310862b0c5e15342a8879f9dbe037406d80930aae302c344867325690b261648e610923124414a80dd01b200ac00b855709ea244c32a84a90f3e12dc281837b17de24ba3cfc96b129624fa254c45709621262248c849052a037406d80d9012200ac00b85570922123c73084f5122613dc4b5894b127e119c2408d5906f24e1c1c684a91cea3b0475b93d102b2321444444a9812612a43cf92b326d23c1a4adc159032d252e2ab856f125e10fc1e0493f929625ac14a802b002e155c1be893f077e0d7c49783951e450b26164855710920364013814101ba036c32b82ad19a10b26298829501263a4c7538ea10996109c19f93971d4e024c7508e9309963a8c6f282c912b537960498ea10122399406e80cf0056005c1f783f31d3a0de43ea844a9093212495a491381ba03648e984f49093155c424864f01ba036c94f8cd0909340f42ab938b1bca2124467c0170052073417a8921119e22640e189129bcb036c06782651de5244e75682cd1d8d229617282dc8f6b0b8c16e41bb8f6a06ec5ee42c98126137a14ac557114a0a547828de521d2256c75a8eed0caa0b244898e71059a3c4a164c0db00520b243168275206d0b2665585df0c62488c28c8691059225d26f2c0db01b21884315862f0aa23b3c75a8eed1e260b846f24edf81b60364767c2a106ad39c606d80d912260c3c0a391f711113796166891285933bb40498f290b3a3cbc06e80db18150a5604880db019e005c0148557052a4e2c0e691471dca3bda14ac64f0a62036c014855703de154431682c9052a20c2164c0db005207bc76f80171d9e3bb40fd82c925f642ea164ceed03423ad40488e7101b6036410a8de50f6e0b249e348a5a7ee15642b288a4a7ef229c06d8017005207c476f81fb1d9f07347674efd8aea3bf29b0c2ed26c14fd617291e301ef08e407b80b2a7e716dc688530581a216b2859c2f5260a33ba4f2c9c713ca046c4be4b259cd2183429541e1833a07e40f046c58c8e1b147ff4add95ba2e640e08b24955b016c556837aa09b42cc8268b4694af070c52b53f18c1a0a029f7c63d0b094f0e9e18074a7db18f42c653eba5661e7a319d3e30c6618f44ee863f145a11b452189af03864852689c9971a26275a9b0c25b066518ce9f193eb0c664d829f5c1190d1e18fc0b592f4a7d3184c30c8492a6c3190c2df9360826b04d49b453e7880e03e42168448a0731b5c3734079826a01e2697c4f7089533de2078cf698d316e481c4c5b8c8e34ba623cc5b188e31a2622c4a527cd310e6228c4718854f9e2538c52a7cb27740e28a42a7c74f8c9f2856d13514f969f1863d135d4f8e2b8863d0af6290a9afc63d0ac14d66022935ea37b195c15c51b18a3216b26bcc1c3165d14f6326853c98f34d6463c44d98c7e47921a7c34f09b2351a590c56f23622c848d74d059af234124a8c01b12a1443e15481ee8173014405c50bda37a356277ec1c321792fc65f880328cdb3bf488781f921b909be1378282864b19b419253e18c7e4f7e33d8692a73f13949cf51a5820605dc8d250878092421a9eec6ef0692020a915c4571ab2120402c922aa7b735cc25891bd80b21202168c2f904e2) (q (ReplayFast.packedGroup 6 0x15262188f548a8f08f40108027000e3abc07544798a9241c21cdc5850ac23d6a1c3ce751e990ca636492b3071a0ea47a88f4f06763d1c0d08329049e3d74214853b07090ca67a38ca91e9a1b243938cb90426077e3db8f3e83630edc07f80848337093c99841499e82037e079807481b3090c6a640cd81fa0212003c0071ea9002674e8f44800f001c7a280091cc605247ad8f491c7a3d0406f86f903363cf40038f451272033406c419b9e920024731819b02923d6c0038f450312072c7a68f43048a06740b981de83371c8406fc77f01be05247ad80091cc6001c7a2838d07563d447a78537070d05ce29b8f5081bf002406f8e628293002473183b701bf034c04240099ea200247a68f3f01163d04079818d1eb2062479e80071e8a109c74e92a6801300247ad80071e8a05cc07380d301ca091406f8f3d03163cfc7ac8f41011603cc7a481b102921c3c0cd4149800e3d140318173029106c618a8c9a8337066427b84f9089a0ecc7ab414987120bca06fc0071e8a0a440b98137000e3d14148817301ce1bdc90c92911e923d047a380f3011a06843f985e10a6247d47ae4009801201ee0798f408013037c0038f4503fa05cc7a88537073200241228f4d019a4a6403d40df800e3d140fe80de8277100c22440df817e037c1c48f5881bf001c7a281730316063479e86d11e9903661488f4c819b05cc0c481b11e79001e0a480071cc639c4066400781b205247a080f31e7e06247a6800701a6039403986c90e4e066c738814881b3052407280df01b2331c662803b007a3d0c7a781ab03e207bc32b82ab0276379a0a4c3290a9603340a4839a869f39947a6414981a60522194c4791e7906c66fa9314819b034c072933c800f034c0728007267a3a4c06681b1000d0336003834f1e963d247aa80e503de06ac0738c9b019a0ca411c85cd0bd90d3e07281ef0036034c003808103660d3c0fa41b18362151c2a5c0d31bb9151e0f5813107370e6c7a441b181a603940a481f0800f039473180071c6a07d47a18e971e7a3d2c15081b0800f001c7ad8e6300be05cc06980e50a6215142a38f5d1ea210a423c8f3d03123d3479f8f410492022c0798ce326fe3d3c97c854b033707bc0cd8f470f6e084c1308f488a97037c06c8cc7198a07ac74b82ab0276379c7a1447981a603947a482651e963d2419181b183623d02003ce6301ca07fc7a18f4b10a60a941508f3d000e3d02232c18918e90e262138f5086c71be43bf8388869f3d541db8150865710a47a841b1800e3d6c73180f31e9a05cc06980e500be331c662834f0516214c0f781f51e963d0c00d8031036606c47a385310a8e15143188f511eba3d242148ea119c64c647a793d9071a0e5c7ab8f5508f2326c9e2837706564764130434f800e3d6c73180f31e9a0d3c7a484651eba0d8c7a8446581ce034c072854518fe09942f582e917f10d8e12484291cb6347a1a7c0071eb6398c07980e5035638d47a885310a8a3d742148ce31bd63d3a003ce6301e605cc07280df01b2331c66283631eba3d241a781ff1e863d2c0d588531c6e0a9c14e828b0a6215247a8863107323cfc6fa86e11c761be490c8f4f0efe1b3c6f3807508ca001c1c28f55084237fa1a7cf4906c63d7473180f31e9a05cc07380e500be331c6628ec705164d4c7a1803b275607bc03985310a96066c7a386c92632497c7a882411d421c9c67684271ea63d641a7858f12ae3cfa763ce6301e63d441cc807b0d924b343708f3e86c7398c0798f3f1d8e05cc731808b1ea214cc21483990e3a0d8c0ff81ab1e850d8e083808b02e603941b14ec784863d1a762c28b03dd01e6299839900f20e22760c01f1e8e090c7a48f5d01fe10c463b439b81f6092c0f892011e7a3d540278f4f0a623d047ad828b197a3d5c1cd8f511272486c1c34807847a092c1268f451e9a0684148880703c93ad679e82ad1e993abe7538f489d5b4a5c03b4ea781fe3d52751c06701f603aa750c08d04824bba74ec23f1e8d3a5e0fc8f4b054a3d126f3c34b1bcd3a4e7a582a51e7939d60bc8f409ce30a947a54e6b88660d3a732c2a11e95398604690da9cb702347a34e578806468a6f2cde51eb638f60fd81cb1e85379607d8ddd810a0edc7aa4dd38a760cec214838a8a8708943fb453f8a8614fa668c3171ba6459a650d1af07263cca50acf6f142a490c615c4a7144930264c3898b0946264a5d5cf6524fd2b5e61382f5180d27864ef8bbd05f22faa4efc2f705ea2ec24b8c0f3032925b62518b710946046c547496b98562a5408d8b7692cb2f7c6b04961a0260fcc7aa4957859a08424a5c33b1bb924fe343863d0c7e143426249099212384a49cc177026d24be0778e5a925301640964923838625da489c9971346046c4bb49098c6633f2478c2c71ac1237e46f90ed223e07e478748df91be07f40fd8eca91bf43140ff8ed8919f277c4f0489583f607f4769466d934e26740c98976892319b444a84911d91230e07e9196915b0bdc5d548a795ae2b1457c48998ca212d433848958cda07fc0fd8ed6912303ec042488d803600c41bd44438b76110a444c19324b5212622b8f8a8f3f046c8d646b98792418a239c4731f65007e925801e8d5b19ec06e80d90126395a310c68b19f115de2e68c08861318dc7c6425d8b9e47920e3c5c323d105161369160812f) (ReplayFast.packedGroup 6 0x1072108c6a905d60cc2068c63d0ca61a9c9c59253204e0acc19780d1091907862e7844883bf16fc2ac85130be64b0429341bb81fe47ea0cdc21705960a020bfc36d091105ce907912a82a74d0c2e985f4829317342d8413b87be3222058c0f90161045e2e78b9281db18b430f82b081c3233c17b82f913e102de175833280ef450c10a90dc80e301546a84069826617bc21a85b080cf0b9c16e4021880e02da002ceaf0009002621680e0800b3d2400480051eb63d440348f5500e23d7403b80ed0892045c1f7842900ce398c7a38021080a10347a98f4f0b3a0e4c1e88d230709045e19f833b1ea603847a740ed87523d3c19d80671cc60ea47a7803d071a10a41c2877f0da6052203dc449089a173c90e407780ee00147ad8f5500d23d440338e6300f63d4c0708f4f07263d440028f5b00d23d5403d8f5301c23d3c19d80711eba10a400480671cc6017c1c292eb02fe3d347a080f301d903861d4813a80f7019c731807b011e00147aa80711eba091c7a8842900ce398c02f817f04be084c1c38f47269616740d087f480ef4c3c7a2406ba6a608e2034c0e904c2107c07480671cc6017c109806904ca089c7a38f43011a067c7a583231e823d34079817904824d2c39781de80d303a41328021998e331464a8f4a801300140048f451eaa01c47ae853b1ea1002629880051eb6092c3808f551936161c1cd83b324a500160338e63003e0014298819b00123d1408b8e3704223d0c01d8f510a660e647ae8077086a1b240108f52801305cc002400783c200ec75640059e96001400380e12705001e0338e6300d63d140fe806900f63cf47a681830da1001600f80671cc600240038cc7198a00140fe81ff1e8a3d0c7a58c7726a606ac153841f053a01ec6f38f4f19c63d42002c1bb0aae00142a7801f00ce398c0038c77083e3d447aa842d085e3b047a98f5902a64d4c7a1807b0519054e0338e63011e0e640a9807b0e39001600f80051e8a045c71b8f4304220a347a84291a4be07c2146c0671cc60e6401d841f19d100160dd8f5d00ce398c123832b1ea210a41cc80048423019c19541bb803e08420cdc0671cc607f40ff8f451c6e3d0a033cf4903763d740cd8f5b003e019c108c00700223d52105c04f240106ee0cd8f5b037614cc7a841bb9eaa3d44214819b1eb601fc7a7839106760e143be929103763d147a48f471bca42ea0ddc20b1e9238dc0dd420b83363d6c2e9801f00ce00242a7820b009a06ac019851b02a1082e2e9819b0a9e06ee0cd8f5b1eaa01fc7a18f5108523d3c1c8833b070a1ddc97c80fd003e001c7a38f49033e31dc125842d1ea6098410980d8836306ac9dc419b9eaa06161db80cc82fb013c5a04153830a061c75a4117800e3a9c63b40ed9e8e05e475040719e923d6c2188cc7198a03fc127807101da11247a580ff193632542e7826081db15147a281b11cc60e341d48f4f007a3d2c7a0832901bd01c621891f480434acc9b4401181fe066a004cf3f1e9200247ae8021004e001c12780111d4e03aa008c0090a923d72004cf4900123d440388f450a76004479e88071e8d00267a880711e8a14ec0088f3d0202008401380070012054c076811701d63d547a48291085e10b47a68f4b1eb23d4c191881b0375054e7a480111e7a01c47a281531e960a447a68009000e0a4a0a9c20b1ea100267a8842900e23d1429d80111e7a05f4045800902020a2c98881179ea2004479e81010042009c00380ed01d63d54217842d1eb2312c7a94071805a045c0388f48822f045c7ad81531eaa3d240d8832a82a7045c7ad854502a63d447ae820b8852004479e808b02fa0404004931082a708447a441178022008401380070aae045c129820b0022155c08b8253051a3cf40be808b00c200241e6921902a61b8208bd08b170e1534315811685270c8c18842118496054e0168ec4802300440a98f5d049e3d220a9c29300223cfc04580091e92092c7a38f4502a61c641088531217637947318f511e8a018c214807b26fd08460088f4904963d1479f824d1e9a3d1c166811305c23d4429d89fe82a73cfc0088f49049a3d347a382cd04963d140d0829301d20024080802f25f24ae410881530b1e16742638d471ea50a4e79f81751e8100460088f4d05263d52195c07b1cc50a4e7a4817f99523d2a008cf3f0202004414992d102fe10dc21a8f591ea62f741668f4682ff0a4c9688011051a3cfc1a78f45022a044c0138cc7198a0cac298853f1ea23d6c1a08f4702fe0024080802f03420b3473090bb02a6108438c84c71ea64be46a3858f04210d0600381fd1e923a8c731432b8bde0042149c0111e7e05fc0458009069e3d14031828d079a009c010800704170e247ac8f5504163d22146c021004e001c076854901d500460108027000e3d7400880ed01d63d54217854a80233d7479f817f069e3d14031808b0012330c2a3832b26964bbc94892eb1ea214ec6e98afd07163d3c1c6801106860d040f28293051a44fc7a586111cc61fe41cb83990cba3d5c7ad866f1489151e32a8f5d1e7e05fc1a78f4500c6022c08a8113001204040178cc7198a18c428c8f4703420b342a382110b3a3d4c19583cd25a2054c263920b0a971a6c7ac45478116002497c832b26fd0d3e738802d03dd0026004823d005a07bc00485471eba09241a745478a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e445f6489997221ad491d8c55173a30448b28ab4908b48ec351481b88be13742718e9d0c6a21143728d4b05d2206c44c88450946281244cc81b05d20b944f88e9d1132046494a8d849133206c17489cb04da3a748d6484585d2282440dc81b08be137427182e51d3a272417a92fe9037117c26e84e305ca3a7497f8d2905ea206c2bd8aea9037117c17284dd1d3a404469484e30c6a075437286e30e5a1fec97f86431cba0f143709005093e0bd422f881b13ee3004240835507f2300a40dc2f513e51fae9c992bf20591e7e17a880b26024c343048f30861330448fe8a8716d2064c18446a392d64d245bb409f81e2027a23bc95326750a9e2b68a1883ab21ac17282ed03aa211474e82e90d460a9c5b08a6516c62d948d9819322450a9e17482e505da3a740ea86a312fe0a9c31d82ed05ca211474e867f0ed60ba45f287eb18090a9e34588450d4625fc31d82a717c62fa433f86e308ee1d1c3608be11492052c54985570bb232a2153c68b0d4625fc08d863b0ca21b8c379879f0e521d84306860f08e2127c338855710362fec1538c0c903718ec18947eb83260c72351c68b108a1a8c4bd881b0fd646cc3b2900719dd1fae5c682f5032633bc3f587630bfa473c75a86a090372db45b88b6f0c721b8c394847716d629240a58b7316ea155c40d4477a3661eec31c8359094211dc280815d08011a8e351884588be3aba351c26d0c761a8c3cf88448d472a144c341d58ca23a7417682e505d21a2c0ea88990ce2474c24f86a313222954542c26d0f3e18e490f867f235a1dac4c092f519de070c3364a55a3661d944bd89d50e7e272a4c8c9d10c76211633f876b130e2814512873f832633ba351c9f7139218e47608bcc861318ec70541d585d20b941768e9d08be4eb46998e5d078a21ac27185570d46276c42283090e7e0752184c5d5061121164228b728d47155c31d86a3247e30f43978afa8d47155c31d89910d4629541898c6694ab18ec2ab8e068d472a0c55c85d505ea1a8a4c8caed1322211628a85d51089264652a8a851566070c13682f513221afa576c63b18522c440c9872f0fd60bd45764b118e5e2c42614c51518521cbc57582f50baa4a22614c63b17db064c3a04a9397da30a48b28a929d5b16fc5214e9d9d5a2e62685c45f27592e662e08e9c8ce7161c3394a6d9a1640b239fcb9914da064c5b947078e7e35020afc70702bd3b064bf811b13ed04c627181311f2d3ad62718d329d5f12d474b4ead88be4eb47504ea785d20b1a750c5bf0b6e290274ec5bf143d3a5e328922b09310906122824122093a4e92493929ceb055c677481985ea2062738ca910236309a732c1930289398e2478d32982f2d9c6038c0d15063f9460b4e6185f249324adc17512b533b63fa8cec9cb705d483d439b807a0e6a424c63f1091395e2df912e9af315d46bc497182ee25c270dc2eb1c350f4e07f83d2869f19e41a74c8181fe32023afc0910ebd38f60d793a49c7703bc9e04da3885a368a6ffc15726cd37d61da88c29bcf115c9ed4cf781f233da3e0c4370f81379631c920e9bbb1a140b64dd38d16361a3c2c63b0f09087e2e3821e9b93015c927495b81e2256a6e1c125025201646d84d4d80aa0d24204837886430c84193869292970e444a54ca19a9a32841cb838f1e4135368db91ab073a3caa6a3c12302420e8a691c25103e926464c88a0c890b18d437186e50e521fec32f86050c12149c8d6835502321212682c35f0946341268dc6350d6a346c3c0860525b90cb60c9832c9a3f12d40d186bc99db33240b74ce99b8613f2664c5cf2069331e2ec87e8998b17643f14cc38b024ac2654c5c10be507b60f69332992717649348e8c98eb12fc24142118d520bac6e4821098e719547774c4b8caa115c2494bdd8b9e34c229ec5130a792e4e2e186b48abb18dc2ae85130b8a48448da473f8e7e33ba0afc11b02bd14a6294925d119d2d062ea85d918e50f4e218844c8313062415683d2961716fc5484afd89e61372522c5bf0baa166490247e38fc617ca0efc5d903bd28a623f8548936f0234957495780b22c2a276c4b109da332472b850892731264086886e902f016440b48cf84da0a1244ac1c320421cc2159c2b3056a09441484853a20a0b348884841896a494a40dc513054d201e31c8d428347115c6ac848100b20de4017834d0692124c24c818b250a05040d18083177d1fd62e590348f6f191c670477d838616fc31c86e30d6a4854394923b08da4b8c398472f83861c82395c45f09b51c8631d86e30cfe1ca43a393f10a511c7613690948e3330045f146f7a4123502375c8250d411b862538d408d4748c435146d182ee065a34dc2610a4648e498f45ed84da26da2f5c5452755178692c854b903a0b4e3a9874b1f260b4a132c43304c9152602c8f1906f5151e4c78a2902362762246c6a925d1101621384f907064fac25543d1877610b41f2439b873a324c98d80de87170414375438982da01440b5438789de126a1a7c5cd1e490d0e2d88239086a4caa1a0c5630e550cbe026926e865715c42e185d90b322102194c5cd05ca08e2188c63b23d10b86170913b220607e479d42e1912a3b9c0ff90c885974d549ad9362854f0d7c012429386e6121a146c5bf1df909961a48d4684c300bc00e8124844f10b4203871a80ef01dc7c84217887e) (ReplayFast.packedGroup 6 0xa644b68e991a220bc408d8b7285e30bb41748b0a8533075417482ed04e2046431a82e505e23a6414c8a9085e30ba431a849f1ab20bc43fd905d15e50bc637282c18b7e309a14cc6470cc21fec3a9828b053203849de4299828e281a138c2710c8e084c17882c1239a371c14c87fb0ff22ebc3a987490de2472414b92f9047e06849f9820c85830bc41388647023218d402082ed0426127c6ac82c124aa1d4c37291c9277a1e4c62d83191ca21d9c3b182350e9a1bc414b92f9047e068410685950c2211ac3ce81fb1ffe27423cec1d50f3a051c582479d85da293a3c9c2f105821d4c9de865b02ae3022160c2f114fd08a621a83e4832349542c940418582010411481908d431dac4de42298d42138c9bb419180821a2c24f850b058208a417282ed03aa01043c98191176e138c3ce881b0fd61fea40dc2e50c8647e457147eb85ca2d4c31d86e50b7e277a3ced37524b11d563b5831683230bd435084e303221e747498a77179e051c3aa902c8f3b0bd40c881191ae61e720c8cb5714c606445af479d9036046c3ce8bc902ae1faa40dc27314ed1e7608d8bc5028e42ca3c9c22905d238523bec39d071e3a223aac7590eb61dc44128f2d09a112a60f8824b046108a617682c104521d54254877d09fa1e4c271827385ea496413988248f270104350c49f0d411df611482c105da07540208755093e1a2c825877d0c763a4c51b8ead1326051c3cf477d85ea27744bd819113a512a66f38d73024a043432c84a88eab010424f82ed099e0bb40ea868b0082127c28584e323a608a416082f50aae3d9c3aa89d70b7e47a23aac755130e26343be89768eab3d9c3aa8a31134a1df4511475584da051c3cf8f310b7e1d5497a8d528e3b0bd49d893450a8e276493e876484530b944e4822923a6010424f82ed099e0b944cd855713ee1df44fe47198ada17a22f0c62d1c5915fe2df85c117f908a67538041093e0bb434786850452379c6b9812521ca1e52114c2ed05ca04a424a8fab05ca0bb44bf849502523eec0ac800504523faa160c68505d20b9416085e10e3a1c6434782ed03aa010424f84cf1ae604646f382130afe0a0c39e8747261a20143c9881b0f3a2a5240dcd5f05051e4e9a391fc8e3309a4135826d0f2515fe38e85e105820b9417486850afe1c64134826b0f272efc5d4471985d20b941768041093e0b0426782130afe47f46b981190bc246b45f585730b8a1c645f0457f85d20b9417681d50082127c1608d7302321a1434784cf0bc21c746f3826d26921cf498687930afe1e76618814725c22d443cacba1024915fe1608d7302320ba42f0826d235a15fc60087950aea171457847958b8230722bfc7950aea15fc60d479595de2be23c9c2ed05d22a548d68a910ae617145448c0115151c762f082e905ca0bb4020849f0582133c6b9871d0232007c47d8eab124d1c7638e85210582010424f861f26ca328c1a68d731bce00cc08686408e3b1c7416082ed0d3635ca38ec2c10082127c65185110bc20ba417282ed099e0d546b982130a32046438e8beb187a09b42db91ac8e3b18ec08c85bf0dc619fc39487470a4e15b467245e185d20bb4020849f0582133c5bb85e10ada2dca2f0cd290b7e2dca239cc2715e60f1e2df872e8583010424f82c10d41057e0a3811b02bd0b060ea82ed05ca0ba42718a07140a26044f88453028e13443d4923b22ca272a137c147128e4d220c8c1470bc1027e06d8bdf0cb24b0c4b2404189ee075417682e50d16084c02084731bce35cc65181250232040408681911aaa4094030850f07e247ac03f8cf709c6423c75b8f7120ce023c07980370f2605dc37892db0dae1c4c04f819907ea1e7c33f89c913f21d1c1e3826f0d5d064623982ed0082064417482c08d47115c91642c18d16328c2878cf71ae6379c092810d08ae3a5c25486590582391a274ca230236274a239c191008211ca24acec1139111ce176812908e608a47f8907d02ae42920c8c2ed12f601040ea82ed05ca0ba4345819087e3115c24a4191931225fc4c0819107e2133e22b8e9687e318ec4c384530a16143c27185930f2e1d2c37284e9051e133c4c183f1087e26122c9c765268913a64c38797051e0d744c641919302264c82588188083075417682e5097212c4020819109d2164c3218661100a09cc4bf4593955e13f45548143150d13a65388a6509af190c330880504e71dac9a24191808212e425881d505da0b9410984d713a627244ee82f5028e178427484e70c860bd441d870725ee19845e081910ff61d4c79882d504e6090c2c989b689af135c27e811b1d8229b40a38a2289af135c516916f13ed135e7528a37140638fc13681470f2a4c3479842fb8af247020a1d35d1c7d010625884b903aa0ba417682e50426272c50789811722190c503884b140a27c40a38453023611c46a187950f3a473c3d2930d0e1a1d1c26a84d109ae4b8492d8d27119e13a417d83f5008203c40a146a18d16142a0eac86b03a913f6516899302362772184c4b11b0d07560ea82e905ca3a7440d86a3141e0c2422f8a030e3a2772184c45f09ba138c0ea82e905ca0bb474e821306120bd427e85fd0c761a845ce8ce914e113f651e86e50f7613f44c946a388be13740ea82e905da3a741098b910d6a48ec44c86a323f9226617282ed1d3a075427188991326)) (q (ReplayFast.packedGroup 6 0x1040ea82c1065a2e745cb84e500460b04172832d16d20a3c0ea8b97028e0ba45bb8041173a064c23982d31bdd11ce5b482f516ed0cb617480230582084c19691fd051e07546188147008230e423985bf187d133e9208d4888e70ba410991fd0c760b5c379880b0ee22e546a485d30b3a4d0c620432d851e075401182c1146e0b945018147008211cc51e42c1851e195402081d505da0ba434586910ab6133c2b9832d093e19c42ab82c109ae046408d8ac909a2314c1e38b0689a30ba41768041051e156c26785730d160cb434881d50582125e0a38473832642ca160c655093e19c42ab814704da292423993490e7a1d143d2870b24b6058c04a82c115ee0f1c61942c1893e13e48d68e1f09a2134c22883c5058248ac68f849723de1062239c11902362b24239432d8ae6133c147855b05da0ba419685750232046c5648a048aeb050c2ba8a04865b156c1478573099e135c14784cf0082046408d8ac9144a0cb41474573899e0a3c02082e505d21a2c2b98595065a27ea2caca4917c218ec5f5856f0b2915ce267865505ca0ba4345849f0ce2155c2b98beb078e2b9a2b9c68b0caa127c3388557099e0104172857315d60f1c60645738d16195424f86710aae133c1478a4905da0b943428193093e18ec18e8d970ed216fc2db877517ee30542508519180e13fc424922b09c64e8a267c28f0caa010417282e90d16133c5b28573093e19c42ab8b670bc318dc2cac5bf1b2d15ce1968b60899f1a2c52489cd05d20bb4020828f0ab6275c2b984cf0c6e16fc2bfc2f523d1133e24f8b710942133c5b74573828e15cc5b8848516de0d7427292868ae715cc2bac4b524561a8a2b9c637065a2e34229835d2709156e0ea82e9140e01040ea828f13a628bc4d2819314620b944fc826d03860bd435f428f83aa0bb44c4804105da262c34582e505da008c4bd828f14922a1c55d85bf14ae487a147c2ed0046264c176828f130e0bb4242c4571d5d0a3e233855b090a1eec3cb828f1c7e260c1ae92f4890b12142adc4a11305121627284fa86332934585872f152109c6323850480470c6401182711d5615e418c802304da09c417684850ab615cc7328983180246b44c285c5131915ce18c82710046156c9a487450e1612140ea82ed0aea22242b9457584e20c6424282ed1f46008c13691ad0b7e2a922b9cfa3269249543b2873f1541156e2428319004609b413882e9235a3e8c2b9855b058115ce2df8c1a8ab70c64138802326921d1c40281d505d20bb413691ad0d1e1a1444d8371186e30042ba8573141617142dc855b1842307c28c87948aeb4d243a2870b0e7a1e9413691ad05da0ba432392710b7e2a446168c1d028e496c0b184f907ea134a2b9cbbd0b8a2eea242c319004609c402081d505da0ba42428c331562317426bc1472692129e39e930d205912162df8319004609c47594023894e115c18c82e50082008c26b8bf50af2121460644e98c6a3a52242c6351d3216fc24f848489af115c2598c010afe30342b68484894f0c641728041004609c460284a70b7e3032253c6350dca1ad43fd923b0f324024606402385ca008c138831905da010426b84a70946196c574828d182d129e17682e51d4a29f40c984a689af008c172831904e20ba47d18be480470ba417289f105ca0bb44bf831904e2064c01184a7863a3ba43b2860926dd008e24f82e505da129c22b848106aa356402c89f3024a300408689f513fa008c91689fe86330a9c02081d505d209c417289c913a627544e5814719ce1c2c3b4873e8627128c71f42a785da25ea14cc4b3025109ce03f93b684e309c413981d505da0a9c14c84e914d50a9e139827113a10a66020827313aa0a6432d82e9195a0c644e5427180820754139829904e204641748d59093e0a9c5ac8b5706322d52153c6850082196c08c8273186e234422b848706aa18d4348831309ae15cc4ed8b7f054e31a22b9c457090e30dc46883550d0a1a4426b857313b5135e22b8293090e0dac61b885117be12542f08bbe892b2f7c0198521177d0c4e17481d50082046414c827308ae121c6ac849f186e135c24a837900aa15d41898b8306322e12189c31313ad15d632d82ed05d2299c1638f64892b0ba414c8273008207541768119186e356424f84d708ae121c1aa8349092a276c2b98b7d16f6299c5bc8193028e1ae22b9c9d70c6a15cc63444d796d62db41898b72892b1a4408c8457090e0d241a685b0862715cc2e28d1a85e3005c9ea427384e60a6402082ed05d20bc4233896d023639c4526857503862e6a178c27305d20bc450581191ab2127c77d42f185d209cc61385bf1dfa2bca139c1190c6a01041788c3704e6046c24a831304e604641788c370b7e4bca24acc53051a2c1a235c6450ad2197a139c46b0232127c6ac829903aa0bb424a84a304e613945504495853201041768a511af22ac2235c4d705310c66272881885e3046432d804105e2127c6ac8a1485e30bb4178829904da263417689830ae6248c74d42f185e20a640c9870685e30a6402081d505da28bc4c5814714d90a6617282990c6a3a644fe429985ca0bb408c849f1ab2010414c8ec116c50a662518a8102362d92138c2e505da09c44bf82e905ca0bb413889f105160464020849513f635640c9849f01c2371a138c6470c6a010417682e904e2) (q (ReplayFast.packedGroup 6 0x2a262e693f4950f023c9bc4a858b7e16dc5ec4a07803a02b402c8f6087cf457450383e6950301641be4a1d86ba0d6c50e4a7f8caa115c259886e84cb020c132849c94fb1a24345823284cf08941334a778d520c22538cc5918ce3f9455c46458c8e19145eb42099f6e1b1c104905894db1954259845714d724e461b4a67805e1184437484585c62112196c5cf065929963618dd8812f025c5f78f2a94b73c241cc918c94af12945134a558d5248d2528c11116b9293e08682b8949b07c41258232946f0354074844a863f0c7c52d4a33827a0ae2517c0d5016528b612593d687b70f6c51c4a1b86d2200a50cc5c50dc928465938b3f1fca2d1a504c4570939281e1e7843322b927ee22f8afc89e7117c2798b4493f312cc62549f38c7e19ec22c863093e301f41a249dfa17a00ca4c8d3130779262e31782ab093926261678983804608e24bfc62b1106120a11fc233047e08da227c64309ca113a4b6cde709620de465144978ada25b224ac6790929105609e849686cf0d9c20a496d8af626a24b5c57b161d2596172926690e3118443849538586467a4a3c5d51951211641d88448a970be48af84e5028e152a496c4b11945249e1768923815e05b247dcd5709d911de0a3847691a31aa405b48cf9436285c2b68a17115b16fc6944211a3ee084417f45e38bc6179407547c5915a2ee445682f917c11c7e31b8fbc8b471f1438f85a288bb11742414413882642ba44cd06122b91e4e176879287ab0f541194595a41a37aa00ac0150b29125e00a8496892b005424a4889802a37220b2c01502c9027e00a809e830b00540c24883802a351a108c01504210e8e00a83a290e30054806486b802a4ada038c01500e1004600a801090cf00549b04863802a2e8a428c0151cd9212e00a9390908b0054901425b802a096a41ec0151aa120ee00a892c900700544014833802a2f7a21dc0150875209600a91be9037005488443a5802a0e9240cc01519f5203600a8c189017005463140eb802a03aa21ec015087900ce00a803288bb005422e47eb86be28423f0c6b5247648f43ddc1191b9d1e765ee87f5031d18262b883c68c0f173c792402586be18243028607207600923cac2eb27391e4e2e780af04711d3617483368bcf0b942f34749a0ea052239fc5cb07be04ec2d7851911051cf69d683788e3b18c419ac01506691c662e68692855f0dac240428d81fe31da00ac28d055e12e470e84e323a6155c00a87d510ce324c43142af851a0abc271928f00291c1e19d8360851b0a3441946bf8b1a237a071c1d90aca038a35cc03b27990a364318871051a20f2351cfdf1d0207e47e6466182d6258c0b4427184d609c2308c2ed015e173c11d46098b8a34122f8c47f16b917a602c92788bcf0b7c16e862d04ea06343f092568b673cd495291b88b432d048d4459d9bca0a0c3078e908b2b18fc59e847d1b9115d60b88691083915ce8268adc83ef07dc2f8456b8ad6056c0ac8fc08ad700140ab8f7c83ef07dc0ae81571ec5156e38c85e70bd215c45804529804608ea1b1c363026d135e044808f1ed913462ea85a0894f0fbc1f344978cb2126432086270c5e411c5f8448588da10121b2c46d008a0d9210bc5cf042d0d8e214836288e7326c0748142886b052421a9256847f014c0e6420d834208fc106440b8a0611121fbc63b02363fda037c0ff18fe10c403d806e81cf034c073844c865b18fc34942c185c60b6a153c04f06f90a3e1a08583233d07568d0937d223d061618591bf2445059606e83e309be138460c862b0b65057e12f914e828703fc22640418ae21cba011c2ed05ca008c14782a702860104543826d02be2aa40b285bf1575059655d863b0d6a1e0455f840b0a26115c61b848715320d54951415f8286008c176846709fa008c176814300820a9c1728a87058205160c89348808301040118143147a008c0a182e51406050c01181d5146e0a9c24b82c082870b0415382ed05ca1a2c3488213090a050c0a2832d02be27dc15382c10286051424b832c82bf064c0af811b08a6064c328863b08e61d143a3870b0ec219fc0b28e3f08ea025424f84a106aa0fdc338892f025227d473c8185083911ce08d82891336070c4fe432d85820b94176828f090a1c744bf414583aa0bb44c482ed090a075451181430582075417682e5051e0a9c08d8193090a04a47dd832d028a12847e1866f1f8a28cc2b589a4865b1a2c0a58557134a0f1c51841458236064c0a28bf28287075402082ed05ca0a3c16082a7145e12140a18c0f1502301408d8aeb181a0c6628988948287194434583191546345c0a1855715620f1c5284319944a051c253916485830a9c147802300820bb417282e905822fa45478c39186a1214612811b063230ca0a1c671093e050a18cc51306322bda160c1d505d20bb4153828f00460b941608c31151a30bc5f384851846046c6168af50a260c660e1855f0b7e14a2160c2e90046283c17482ed0582121450242c185d20bb415382e50d160b0424f832d0ca219c42ab89f10632051c0af916509f22d2439e432d88ce008c02081d505da0ba410991fd152a051c5a18e1f108a1ea2160c2e905ca0bb415389f11c62050a153c2e913960b94147804105820a9a18ec9cd13aa12844e842d38c6e2032160c9c913aa27640c9831d0ec6473c56d428f8046) (ReplayFast.packedGroup 6 0xac690081b124d60ac2631d2a10ce515ae2b590650ad6392c7d84bf58cb220cc5fa803298bb19ec3034c5b89c648ca61fc659187d315613c8e2a98a3170c5954c4b89ca4ea250cc6371431311e84f84988e3f171c5bf45a38baa168a305ce490c161c7a068c67d01a12b464ed81c315a1212e317827704f242f4241884b02492e565ca844495a3276c0e28ad0988b26841af89a2986330c44ca81c31361310e0a392e0988311148d74c3f84f243825abcb571d15034613a830105c6034261ed32107d530e63448691066d30d62598c33109517a609185e9090d30ce0918371090d200e157880306e6048c2444aed8b7e2bb2618c1c526a12dfe0e2863716fd30be2e390fa980b19e46024c2d8cae30dc2598123110615440f5884a963f03f420e47198b7e17ea1b7c6790e31085e056836f042d0dee00b802b06f643da50dd32313b5212e50d884a923b0dec58f891c815702ac6ed4c2987ba00ca5bfc6b521462dfa612d2ab0661308e0db87929843160c04b4c1f915222222f1c5e31c0522a60188e228e9f1d3c41d44dd9152137260ed38702d514ae1aa852a8e7b2a5422c8d6f05261cf2194c3290bde02440568c1b904a0b7a607c269181d30661948c0f015a209209dc5190275029e33c85cf24f6487430d8617014d2fa62e993428e934e7c5f492d4824f0f7c0938748814f4cdc21a80a71075305e2e98e0298231fec40292550ea61dac57340f781ee08e25d4c92d17522efa23ac35f08e9303e81193369813125c4564c058a32218a601c5d90a792a3e31a8a8f0c0a3ef25e4c5cd07f12ee60e280991f05287650f8a2706b2285a3f5ca1d0fd5157e24190bd2796120229ec55f0a790f8601583e0855f116c157473f8d062f22093c73f0e5501be093806e82cb035c0b2465d894a1972544c497173234a21eaca8907aa2ee400e8d6f17fa18b416f4bfd829210d41f24bfb8c7e20e240ac0d5102a0cca5f7c5cd17dd2fde17593de97eb04f415941e783ce29321fccca907f22fa62e9933e81ef014407b443da3ee10f45f44bf381060c8c0d443e787ce35ba5f8c659248a35825f7c9fb05da0f8c12d82328cbb046c8f08cdf0cb92a762db85c115392b7e08d8adf25cd2fb607d823a87cf09841f343d59512015419441e783ce0f525f5c6590c621264151808297d312dc5284be78d524f7a5f2cfe31d0a07e47e8471d8cf21c725f1c1fd22192f8621d841c972f4bc45cb40cf8122033c06d9146805300a4015852297bf0b3c0e58236946f28dc64d48f3a5f608322d1c5a311e52d3e2b88b4e97b34834659426780a6099a5e6c5c10b7e3072566c5c30b7e2b325e4d1df08352bb62b78aec978b170c3f44ab5a326462455a919a977725441a5852297732a2402883289753144469d4b7d866a2df40194ba3876212025d0c5bf0b862cca5cec5c30b7e2cd20a8c51902a1283e2ea8a469327283c4c947eb94261fac50b45a98a4216a25cdc5c30b7e26fa5b4cb690a152e5e348841d0836039c07e886a972b3dec20d45a98b5216ba5c8d0e324a20f3a5c1ceb91706429a2f7c51f16f916a609983350b52036c2f74b859886311462340f781ee08ca2d0c5830682168251ec5c10b7e3142507ca3d0326283a404c67910112e0e1c990a886a72c6c1a94b7f8c6e3e3a324c649198917be28f85af242e17ba5bec3dd1911203e4078af50ffe12721f1c3e319ad0f864fd83e11cb92dee2e185c10b7e2ce238dc67b0d0619e404193dd0e352db62c68b6c96f3083c0a1418d831a2bd427a4b7582661e248d045358b1a14d25b8c655074615525b6c55b0a712dae287850b01fe2da6217844896c721bc017938096373c7401783ea841308247334af795ee2c6a5b0c655127121c633c851910e12d660ec898e90e3199c438803296af40041c9900a92c325848004b558cf214644244b53805e0dea29bc537135908260fb81f904112be657c919887c30f840754537934e268470c89a48a6b2bbc46745338a6614d429b91948a6744542999120969301a42d645af8b5a16bc0498334968b07641044b438dbe37ec1994b1f80b20dea588c37515f52c368a6914b07263bc238dc41d0e352c2e57a80e724ea1132582c255264d16ce01c8037000906660798198812f025c2d94b01a74e3c3a57ec0ff1981296e52d919a8fc717543f14afba31a4e847844af99e120e5c8c64af796060f245864af581d24c2a3e8c7d10bf52bc669e82b495df466c784839f23052bb631c86e30e520d74293860b1c9113b6276892c89c311641f3834909c12ba66f083a310c52b9e8168e7526912a1624b8635268e1ff454286b4951f197c3fe8a8e95c7182c23a4add8b8217ea56dc091047128369968ed891f723ec49649ed958e27b456384970c8e283432f86a110092b1e24b85b71a512b162db86e495332a6498b4abfa5ea3eea55dd32d25ca05c23dbd0d30f6d045e9cc883d022d070656288a703822c7a55ac8c307263c3a559d00712f52aa64c68f6b1415262e311898a804b128c0124aa385d22b1a550c4b91b150fc625883f094a31aa4287447d88fa29423a4c2e50e912a660178cce89af022c26b4a9588b63e62549c68515231a0c11c4343868616b2068c2bb01a12a3e31b86b490a319f442841db805e076a546c6511a3d01e621480788f6706043d94a8b8ae2324a003c1f9000d)))) (q (q (ReplayFast.packedGroup 6 0x100c6c282a6820f00dc7f0803f0112109c03284f70302056c84c80f112b62f2c487871125720534103910481d700dc7f08105084e1ecc26391eb2226027699a929b120500de04e803701d624b4094403d807a037a04ed119222a027488d807f1db20e5c88c807f1db200dc67b8f8700b238ec36486cf259a1bf40838467025a043467d9032820f027488d80eb09ee12aa04ec0eb190e00de88c809d22264264837817501d6055427b80371db200f407981970e264c6405ad2c700e900de01b8f8700a203ac5d29115195e0274889833b1bea446c03280371f0e41bc045816700a203ac5d28dab1b5a02d48838813044a47c48629105223a011c0cf93350eee1abc3c38106813b00dc7c3909920de05d40b3805102aa03ac88c809d042301fc76c409da22a13dc6d58dad01e6065c3899319013a43149ec8397220e446c4098424813b150c8834037806e41ba021c80b220d00de84c82111db200dc077804322260254075815509ee2e944ad816d0e261c4434593190dae38ec04e838d07de446440b8b688423446402180c980fe444a021cc9101d6010c88d80c9206608446fa911884230d540aa84f71db24264368871326324b1c71d40c98086446c075815509ee2e94247911d0f0e3b6484c817b032e1c4c98c85f11c75010e5d280432066032483780eb09ee0e7471d86cf0df6256c84c40c98f0e3b62021c0eb093e08440aa80c90ef6010c88a40c982aa03ac27b86fb0da24262021c33b071e010c27b838322320324214912121322f2c1098c81220d03ae5d284af071a446450a911301d61c1c0aa833f07de101c7c3804318f63b643c39033192e027436c92db19f5325e88c833f01d6101c7c38c9181e2426263dce3b01de324219fd119194603ae64b80eb2236123c88e9117223212bc88a84210766447c5d287871db22854889909920de137c07984cb19c615944d240eb974a325c3c38ed9222e12bc1c6911518f6445c2579119222a108450a9113174a325c3c38ed9007a017c047838d01220cfc0aa909920de03cc06f839b02ea1b2488e82f3085e062c11e80ea867f014419f91ff192f40cc88b84af071a33a488a4a15a23212bc1c683a70756445450a9033192e445c674d3690ef6486467d4c979db2445488d8ce9194531ee64b8f86942b0cfc02c810d0255003e95992cd0706003c98a476d89c6126a257d099095e1c1e19f8128895f44642578ba51bea3b64079906f18f61c1c364876d23f611146d1911d222e44541f790b48e0f1c1c88984af1bea3b6401e8a1500e931ee3839113095e37d476c803d02aa3e1c63d809d0db24c6450a8e3a98f72e941f783f31aca31ec4359116942b1c1c96344af867e12bc50a911a895f12bc5d291fb223112be32d8ba5095e465c76c44afa23a446c3839113007a0e7484c84f9095e037a383ccef0e0d33a620784031f0e33a488b4cef867e2d4a383cb5d067f44643838445067e226a651cba519450cfe3838ba5067e328e216844a867f328c1c68707174a445423f911b08ce445c19f911d085e112a19fc33f080a4262256d3eb0959328e2228707a22a1c1c65187072236103c2018f87222e01fc6774cfb846a41ba677cce91db11c1e1f7846708fe444c6fa8ed90e0e4262674c397192f0cfc210938f1c751c1e96380f3007a01d488a86cb0dea1c1a643c4b10251307e7bc8c1e8be304342f892c498fb019488a4107820e40ca5d2cba5223131e60ae8c87175d31be89f9112974b03fc8834b6b872e4452512ca250326261a5a1c6371b712c666878d0d0d252c162db8e40856f20cc15b49f1810627c496781a892c731bc4b18ba495ef179c6994a979b9e046454b934895c702bc9a2876524aa48dc9a4459d8c72167208bc2e905b902ae2e7843b0156045a220c5b70c961394220452d8c960be485b4285850a3e743a2852d0ec22b8a4b1c609163123462c2856123411b6e4f491d114810fd697a8c0909f908665a88c0913c10816024881323e2258c21f932c837b1b6c1fa8423011e03c452c83cd037a081410c47c983be275a3e2c01b192d1c6e0468c7c8d671acc86046dfa1723afc1cb90be8d6742e41cc8ebe8d2f07244e28da08b232a2457b4347803a1c6c0d4801d0e3619ec33c867d0b222c141e58ddf01060d1c12783448b231acc2c8801d0e36189430e802f00621b7c03e883d0bbe15541f485d707221a5a36fc01d0e360d1234bc38f0a721f2434b46b3803a1c6c01886df0689164600e871b0d0a1a0433e80310d6637ec2c88b430f891ace342867b0d0219e433e86b3160a0f2c6ef859101060d1c3e2824f06651ace312861d0cf21acc2aa87888e3719f4996808101ae03f493b871a903f2dac46842978c960a5c40f924c8f0315940ec8c7922551cd60e191c50e6a48ec3c091670c1a1cc2573c76b0e8e1d6c5734b73857a194c1634b358b6601d2453c065011e108497741c18382229c5b981bf1669339e24c849b08be4882672cb3f20522e3a66fc05b00aa08e266bc63f1a6a3012667cf071e1a132c7584ccd892e34a260bcc171789331616f8cc18c5a0522659c30b010532b631d8ff68287008c0a1823a99531fec3fc874b239e1d22649c0e919992d665ac897c98ff1c041184b5380322d4a63dc0d518f52e8e1dc8ba2938b4f944e24c77886e1552634d115084e4472633c5d90a8d) (ReplayFast.packedGroup 6 0x4452009c0bd006e3f8401e9113008a002488b80131db24454963811e8027002488b803d22260cf400680371fc2004c1c683b5222a121488d4013806e3f8408280132066441c35b90c5018e02f401e9113001a05ec0049117006e3f845d291050482090c0cf911122422a1c21c83d30df6024427b86c7032d004e0049117007a444c01b8fe1001a2ebc01f8ed900263e1c99680371fc2040c004911708460e340399114807f486436780bd006e3f8401e9113008a01b405a403d80fe41bc76c80f3006e3f8402f803d0012445c006842302f6023c2658dff25a210ac1e6870f047a065418a8c9b220d00f601b8fe102aa057467b8f86801b002488b800d08424452006d11900c2446c0068b6b1db20324030911b001a00e61c79114801b010c88881790012445c04780371fc2003476c803901e6090404e400d801a44840219111007e31f4120803c807f447421b8061223600dc7f08dab1b5a03c488c8f87220e154c88f8c9f00fe0814862932d222638bc292817f08da289a01ec00d2242010c888817900c2446c0049117011e00dc7f08ba525de4dfc17987730dae1c3c01e8f87009200fc0aa80b307de020488c83ab222a4d64889403f82f2002488b808f26fe1b5c179870f007a3e1c9778773121e13dc883911907a6154c1d5911f01d6444a01ec179006e3f840ae911914b206541099107062a3202006c043222205e40049117011e00dc7f08249001a444c01e8f87007e03c488c81070422027602f809c820f018488d810716d63b62083c38d001a31ba01ec061223600f45b58106807b010c888824902f2002488b808f006e3f8401e8ed900be00e4079809da502037a01ec00d222644745d28dab1b5a446421787f719ee103c1d582ed03c247c4223400d98fa002488b808f00c2446c021911102f2092401e8ed9006e3f84006809d1f0e03c41f9903926fd00360049117011e018488d8043222205e4124803d1db2003407891191f0e441c2a9911f01d61dbc959894b222903ae0049117067a00dc7f0846d008a0d941b0852507de099c862400d8012445c0478179049200f476c833d006e3f84236804525de4dfc376877325f20d841f783f31f0e115484381550426240c00680d9220900f602f839d01e64a0401e404380c2446c88e8009222e00dc7f08ba5220a010c889804508da0cf40758ed900be0e74079803d0d964c6437a836107e63e1c048880d22421c6c0ba906e81d700dc7f080612236010c889846d223a002488b80eb2242159c7c383f303ae0416082906e81d700dc7f080432226011488e9119220a002488b8243220e202c048906f02d22eac7c3882907e61efa021d1190422018488d8b6b01e600dc7f08039223a446406f86cb0dae010c7c3815d0136084c883824d1971010e048804280c3446488e8061174a10bc485407981e203cc5068f8680c344540049117006e3f841c6848f26d203ac819400980f23e1c84c80371fc2057488c806122260114004814f07de32f476c92c718f5041e76c809d871a4cb203cc079013a4462075d21b175d027684c814f001101ce43f86f90efe2ffa030c061001300247c380eb00922e940398079016501ce039911d2236445401b8fe120de04140048f8702aa027408e911281d701cc88e906f00123e1c88d8ba51db244642168407222a0e5c08381551a5e03aa083c0371fc233dc544911308da12b499a407380e600247c38079880e4462039c0371fc201cc889843320de00247c3911b00f2007402483e51db2131c1ce8e5b213101e6039911300123e1c5d280b302aa426401b8fe1223641bc08289030dda44640a6818b040d01ce004811d1f0d002683790990012447401b8fe102ba446488d820703160534376818080130f1400480371fc2446c078817b02ba13e488c8197025a1c4c88992eb266a4452004ced901de445c88c911b1db22e942168009089600dc7f0803907de101c2018f8722260e7463d815d2131002688d80371fc23b64004843f08061224889839d08da284a004c4f7223600dc7f08ed90072041c03986c90d9e4b343d886fd175a40cc0048df92225002627b8ed923d6131c2718093006e3f8401c8ba50012447c88a8c6900f213ac890818708724442083ced9174a04d40048b3711be099c88a8f87020e41ba09ac4f7223600dc7f0803922260e7423693c2823f04d403a411d823a00dc6ac8409069201541be411d823a4f9c88c411d80aa10241a484b306f9018688c8403029e4262009c177006e3f84081806102ba03c401f808f174a36a45d78c790de2486427b86d7251a1b9c08f811d07de0fcc2339113009e0eac1bb8bdb067244740de8012829f445401b8fe120de04140ab8175067e3b6401c80f3046a1c4c3889319257201d40a782a7258d08d688a833f1db203cc01b8fe1007241bc0ba8157085a2e940cb84f7088e0e341d3807522261b2498c92b3259a053411a8bff2066062c634433fa0de10b401b8ba5076a4d3c223911d020e3e1c02486610165060601b8fe102ae041488d833f1206060476c414d974a21ac01b8fe10dfe0534883824d10a50cfe01b8fe1223203cc1c5911323d6445426383971cb5081e0ba80371fc2041481982071db203cc3f8838b0dfe444c0a782a7898e47aa103c03720663f84082807f2226240c55e86e88303444c096c34923d6)) (q (ReplayFast.packedGroup 6 0x19b410843f9a0a2310205cc64f0b8a18dc3ea83e5133e0d6c793409982521e844bb89a1006e26a44ca8065017202647c284b308fe267c1ad8bb881a303441f9c3f9135d063e77d89a881a303444ce8037135218dc31e818f134e1a941f98bdd13360bd454b897715ce11ea1f9c18f134e1a9431e8037135218dc4ca80650b8e364490f87210d6a26644cd85572476194c3ce913312260a220c7c0d1133a00dc4d4818f12ee0fcc0aec15d13290fce06884f7031e19b44bb8211933a26a431b85bf1f7e3ebc17782f513324ce44cd418f935216fc068899d006e26a431b86b52476063c4cd82e7001e084418881031331003e01b89a90c6e019400790310501063e01b82f5062103461fc89af006e26a431b818f132a01942e3867f0e8e0344801899881a300dc06883f2831f0fe44d786a7031e25dc01b89a90c6e0ba462e89a5080a26b42dc85150cfe1ad43a3840913320344929899b269212d44894409806e26a431b84770f0a266c229867d065a268a202c3f9135e0ba49ce43f9981226a20c7c18f13521e5460489ae831f00dc4d489ad0b72249c032818f07e7487c4cd43e58aae15bc261899e87a715642e28637198d0f3601b83c980ca487a1e2c82718fd0e2e31f921c804303e401043838cfa3fb21bbc1330b4106d628e81b486cb0e3455a4361a1ee2f821a1c5cd06850d5e2308498868f170c10e433f8a3216a219ec5b70fc50bee2e182fa86731a9c25c881e863b27ec69984f110cd0c2644880b685e719e433d834720910b2631d8b93037e39ba153c497268d090e32e80c684831704360872d0e5246d41ad851107f108f661682bc846b174c5e2422188ae30d20d3c67f0eb61e7c7988d6d09ce183c0d38443136d084631d87e0840f18ec2e186f282bb081c2e381c5044218ec907828902ba449a103c5c710b5055e8d08157162d08161838c9a83c34cb4042913f163d075e7fc866f202907566068b650c122baa0deca4513f9067e2ea85f4832f32ec72283931c7106561638af08193302497a40b38c7600de06480b3006e275a059c0b3032a273a0a8cc5b05fd02ce7b380c90ca206f424f81d5032e275c2df89970ae216f44ea819f0166342c4e984e5151627642c081510d7614642a885d3057a0a845e293391361065e4cb89d70ae2065a0eac9d7019206f418e91d30aae17820dec9d113ae06f457689cc837b275c2df80c9132e15c40cb85bd13aa342c4e984e50fa1067e3538a4913b22a2c2728d0b13a5065e4ed85d5032d00de01b89d5125a067c1aa87d50f92276201bc03713a6115c25a883f09ca395c4ec81d5090604840de8a7f0b0230b20eac03713a613942df8637096a19444bd81d513961a9c9298671138e155c2a589c905c606544e78441273a276a0eac4f715661d020dec19f13aa27342b784b50ca242bc1aa8a4513b606f42228a8d03461a2c55d8af8837b115c25a90bd09060484857803713a6139472b89d90ca218f441f82af03aa1e5466b881b01c1067e4e6856f08ae12d4328863d107e1a9463a8941125a379c5468355055e1f2452289d913b619e428c8c05167a0af43ca8124806f00dc0eb819f13a900de25a8d850c7a194433d8db106aa1f244ec8037139a15bc52289db0a322cf46e182ef00ce27240de82f5151a1a9c4e541d7896a18f401b81d5113100de22b883f0cf636c485e83550f922764536803710962ba20eac5bf0c6e115c25a863d107e0abc6008481217a27341aa856f0f9229144ec89db16aa301441289c71392075429689d283ab16fc60489dd0c92276425a81bd9b620d54522813b13b5067e60489dd0d4a0c220cbc9db0c6e16dc3f44195932e275c2b8818b8b8a17ec50c87e4830f14f438b88e2830349cc119417f823616720bdcac1155e0f2454f4175a2f645dc1cb8f0082e73e9487541578a6607520a7cb1d15aa2b0c0e28ae4829b27146c64065986201920a3c2af13bd04d6347861b244504b625a87a6823f05b41c4804381f2010a08ed08702d9041e17189c2820b114c654410385de4ce2075c5b70baa198a059c9cb01662722064cd1313b902ce7b3857e814f029c2df89d6814f2e6c2df8b99014e27f4059916f25ea308c37b40b38b7e029c4fe8ea10cf22e6c2da83db0166282c90e8633092e3aaa059c5bf014e27f417a80b2814f3a845cd85bf173203241ed80a714160b9416e82ef016503265cd85bf1732289c75281191b9e4bd2059c4970165031e5c680bd98a6182458340b5828e4cea059d347013b1d5440240798c7605ca039c2f722d10186039804900c222b2039c1c904be0b1c8678065937e275c0df89a880c3125c024405f969e2b4a024c25f0392271416390ce808b1c8450d403f8c5e0d5a01ec863265100e68b98eff03fe437a01bc027005a1052009ca9d14d2487c53d400f932a071c4ce400980124262006c39700ea003c3644009a23200340bd8009222e00dc7f0803d222601140098039007e0e341da8ed9222a03cc03a9319114d00fe01e91130012445c01b8fe100923e1c1f986e70dae00fc88a4049807200f488a80490a0e4b1a024c013001a05ec004911700f20b244534043882207846c9403f8026002488b800d084605ec047806500f24dfa01cc03d222600dc7f0911b08da00fc2448039142500fe0049117007a444c00680371fc211b419e838d080a) (q (ReplayFast.packedGroup 6 0x1a9c050814b0ca2494c16783b70932189c0dc81c905fe08ac7eb41b9878a3f9c2b5830303b2298c18c8a7282d31a8c0f981f5078a06e400d8a2e82a300b451d81f30d45045e021812b014205a4094828524a621340a886a70296194431e8a67020e045c191830524c20b6c8f186a3082a0b3c0be83b7250a21bc1798e6b09350c0e5538ab714ea29bc13580450c0e2a6a17fc1c900ca07da179c41712c22882142c6a70296155c01b8a3f0e3e27020b4c043025204ac0b4811700860284353814b025621340948169006e494c0a8865106460c14181828505b728ec01f886e850b1a8c8f183b702663f9c7ed81d9038627a20b4d253109a05440e4816906461a8c1678187800a07240c38fc903ee2d620c3c22b163a07647bb4169a4a60b8c32882db0c5e09f443741519056348c160412b8d4e02840a585570086494c08c812b0912151c4f292f50b7e319c60187830fce17ca095c6a70142052c2ab804324a60d5459d854713ca4bd42df8c67030d047e2318b28816f0be44be40a587f204a2022c1c30b8a0d7c1424043806e011402180a5109a0bac32886a714922aec1918c1d271a0d14179812e814b1a9c32880430f2a10bc869925305d60c7453380b7041e047c0a8801b05fe42bc0958171014a21140b442ff8ca2299c524863d123a115c40d816885e74c5c2098e5282d30f240ae4151823e200c98b411f88c62d840b540438086047c328938c823f1a9c52486a7151a0bac98b40438d4e2924546837505d6055442692530c7a010c60e830905e602dc19c842b023e11146469353194205440e18a16823f213492980430d4e194408f8a490c7a0c8c179842b02820f2c2aa4151888a0dd40a8909680871a9c5248a8d06ea494c31586251d522d840218169088a0b3c17f442b8226199a08fc6a71492047c22282eb0d4e2924546837515760bfe650815282a33b4487f90f3073643f208fc67905d60bfc52884ef023e3bd2022c151006e011451f925313d609ac0e186a70ca219c42ab8a211cd2108e3f28adc808b011401b432b859e05b2022c7950d4e19443388557147e070c2df804482a3054429880a18d4e19446cc404389de0bac5288ef5209e1124050804282a300dc95e815124a60cac2ab89b3084626fa195d2530f020cac4f44151909a4af43328557006e10ac2118150863b0b7441841518c9a1a9c2ec80e305de10bc5cc886502a20c7451c9207146110be35392530c7a09743ca91e718ba2d8c041442b8856494c4f4442b8a261cc43e387e50b7e10962ec85f28847076428981c30e621f3c3928200882b00b400c923910a1104651d8e0c881b103422244098b7e491a0efc1df12c5101686c910b03f645b2200c491001d0f961f2899e87f3115c49c43f3947e26345a289e887cb19b435943d5944a28121e9c6dd03a90d663978036869f24b422291c2848309ac3ed923c83171824007415d806e003c30489fc816708f405987d513fe27f42898037031616fc2ec800f0b321cc2059c9fd016600dc0a9818b047a05740e285c716fe484c08c835506ba27dc25f848882bb057411e40b393ea054c4fe835b0b8a0d3c01b80b303161b8c61789b50b9a09021a7c9f50166062c50085bb247d062e0c589fc847b27f42df85f7140508461ac8152831715c4007415d831605720c7c2bb0351062e31e86a50b9e194425c802306de3bd48ec93df0b9e003c0f081c30b3e22a49c089f082bb1a940a98b9b0ade30c40c5818f06aa0d740ae418f8c7a14bc2f687cf136a1d1c3ce897907ee0a2459d89ba8317054c618856f173626e41ad921282bb24b44dd40d181a200da03cc5c300f1054e0078a17025b182401b40d18386003a05cc7c703862c9204ccb8b001f26a406889a10b8a003c2fb89ae801f26a400780d103162682007c0d11352003c62289a31342171401b859d001e244c08c89a901a226842e286370132127c2ab8c450ca219c420080951ed1003e04c849f01a2268401b89a9001e25dc1f983d31356193c05c855707ca19c4353821102ba267205cc9a901a226842e28637001e0fcc33f80b900ca06dc4bb8037025a29144d6834f07aa2674573899a825b4c941f9400f8132127c4d480d11342171401b800f135e15b42748c5f151d003e0078065135203444d085c50c6e20d41e989ab025a267481f86e513321f940a985570ade30b44cf4153935217144a38153135904b64d480d113420f4c4d586a70d9a2a32007c099093e26a406889a10b8a00dc31b88350172155c2b6856f0ab226bc4cf89ab0c9e1b343ea86bb12fe1a2c353921f057a1ad44cd884b247631c44f9800f08b62ff429b40b9935203444d085c50e4200da04cc3f3135203444d085c50c6e1bcc3ba8651013215bc1f2899f134e13ec27184e5225a269204cc3f30132046456489a901a226842e289a3188a182a04cc0b9013226a406889a10b8a00dc6cf8ac9135d02664d480d11342171401b8835031e26bc04c80b907a626ac441812d133e0d6c2b790f9148a35f44ca89ad0f1e1f9c5e4412d935203444d083d3135620d436685810d4e08f409640b9935203444d085c5006e268c622859c813304a40c789af01a226844d48099097e12cc23f899f088a0d6c5904099831e26bc4d4812901a226841e989ab0132098401b80b904221b344cf835b07f108464d389770d4e) (ReplayFast.packedGroup 6 0x3c7c0c0418786aa00640118de7015a01641b8805519be047425a840d02e23c7c5c88a8922ba06062b58a9f02d305ec8e340ad8046115c2e780ad0526015c11c4151839e2e1c0f6898a82871634577411d88ae42f2066c3410b062dd2025c55b2335006600c80cd02a2012c13b8279012622a401940cd8096006413c80cd04ee054441e8093024a42bc33c85cd09b20884496862d028618fc2e686790046111408e881082a3330400c41438b9a16c40498c28809703342e6805900ae01446f3804b1802106c20e83d90285012e0668059215e033400c805900ae1734316805102d2008c11d804b003a005c22b815109660f442d5865909320eec09f801082a3033402b80511bce008c2e6823b0cf218fc349844502a105a62e680230476379c31f93e107c6226c857814302a3173433c811d8d56156c64a858d233503362e680190c5a033400e845705260474095c5ad045216c208ec0191592033400b8d7304f209dc2e6802322ba13cc6b793e107c6410c038823b04b61aaa066c01904f209dc31685cd034a20f42d84077a65a2fb4040402795f6054a00cc027096a006403b8d73004618fc01ec6ab06dd009e03b8d58803301dc6ac88410cf22efc28f852116aa173432c802308ae18fc259803d004e006409e8a3b149a162493780cd17e900f625980770cf22efc2908457023a06dc0e682931ba200f208ec84100ee35cc5aa8679177e173432c802308ae18fc56d871d052614842e68a4d0b120d045448963022e08ec9968491133e2c0c2ae8b14822f224422291011e6a44e40fc800e821700cc67c812480ef196433c80770b9a008c22b863f183e2b6c38e809f80a2260a03bc679177e04f43208b55096a18fc22b8679177e01dc09e85210b9a1964011809f05720a1c526409f8cf20c7c159403d82ba00dc5cc921e805b00b4080889a805b04f432c802d096a4e32016c019004e00bc016926f125a28ec09e84570c7e196403b82c7013e30fc0d4803d0a82042c5448993214e2e0c85890930a4a285a085c0230d560cb2016c023005a4eec2e7823e819b033415c4101807e3152066c323080100fe09e8659007e4e3203bc13d04f200b432c819511e100fe14c813d005e19644ab938c8037006c08580771892033400682cf007e05c4095403f89120db489f401b80ee047400d81ef01b6040200dc0771892045c066801b03d248040698109007e120a08ecc4903620b3c118800d019a042c03b811d02570fd47f5411f99fa33fc349411783e607d400d93b482170ba417592f100ee312406681b1175608ac86741018912013c22e407798920334084807705d6045a03bcc49019a042461c81811892033419b86a903a6042417781010216302403b83db22a101de0d8811f1802115c8438ba3092e01da08fcf5f22a1045e3e28dfa8217074c0668c4902120bbc19b86a90232003408b803702162f5208bcc49019a074c08482ef0202062408c800d022e2d7c2e1811f179e46b49ab826d09c613745db411f89ca4d5a08bc11903a60034325824118a21db49268297103a180c3724101823200340808b311656042e3258240820330244df40cd801a0b0a05bc5650ae228fa058c1fb27650256380823280870cac094400d801e00dc00686a70c9e19c42c08043012a02c405b889125ca03347f740b7816e040432792d8820302c409486a70c9e19c405b8581142e494c51389e9131a48f43a28761245a114456f877d08e102de05886a70c9e19c42ab92530c7a48ac0948597016e0404303850b09c6323401680270032044c43890d30db5040692986a70c9e19c4058922b0b0218f40948597142e04046468a3b16a610ac5ab854103761a8a080c129142e3b7451c84630282039c36f901509f2405a05bc581142e0dd405b8445194102de32785810c7a02dc2cb8c8d09de047c5ab8a3b0892150407f86a2816f14249df814108c63af2058c1191ab24bd204ac0950019028659e882504fd025632786a70ce2155c1e3400da4a6194400683f91591018e01b81c3143d011603193c8801b04ac328804324a618f4094800d008a0b3c05081c9012a02dc67981d081430284353814b008a0edc1679253022e010c094812b0372189c33d91f30162063474340b180461a9c05881cb066502de0c382ff131d02c61678129152606e204ac2ff045501164269253001a045c02181290256194431e859703a201140e486a3064634fc5f28141005a0064017810108c6044c31881510a4602c42c781a1012a042c8468208812b39dc0fc8fa6808b18f442692530ca2003409580430252165c0e881170d4e008c04a8323008a4bf45f28151016e00da0a8cfa91fba0b340ae40b7816e054417c860917ad054613681d90fda27a205bc0b7182610245d940b783b20c645d84045806e04a4929863d0ca2165c0e886090089025619981512509011609483f2801b494c08b8043025204ac0508651071a0c54142803702ba00341098095078a001424c849b07e6114422f84e3008a39f47338b58808b09b449787ad008a09bc51140958252165c353863d045e0254011884d006e4d243a2870b24a605a4191870117ca02dc0b182cd1fba02c673f81f91f9500360e480651cf63f647da8fa101e605dc0fb8fd7016200847e980351faa108400641f79f6a0e342d981f727990a1602181290256))))) (q (q (q (ReplayFast.packedGroup 6 0x120485e803e805b007461b8019002600e45df801d18020d4422b8659003a12cc24c863f003200e432c801d1802004c61e802d177e00a434d8221036602b455187870b0a300407b4039803a12cc00c865908ae1a0c2418481217a00fc0908e1b09321e1c091402d803a12cc60080130032115c31f922d13f204f401686250cf6120c9768beb010605ec9358786805b00742598457245a04f4009863f186e00b485e8ae8805b00742598457245a04fc09e89f9002e036c06e8843024a10f427a401d88ae00742438159007200746b980ad0026006432c84570c7e44fc025802d15122db45df84790ab6013c22282a52335013e45084990816283c8e1402d8072012c0f5802d227e008c00e80ad08ae18fc2e78293152a2b6c019813d00ee013c02a40778b9e004c011863f03523584196832114f9012e01c8159005a44fc0568023002600746b9865908ae18fc02585cf05262b6c03b81a9187e0e9203bc0230b9e2b6c32c8b6d063e28cc1d2405584762db464a404b888a156c08b916c805b0564056801d1ae6115c0168487081a0b1c025402d803a06940118adb0072004c056865908ae18fc03b823b265a015403e86811bc20e941bc8611005901f65d3869280ef008c56d863f13064cb46a680770d2606a403e82a1010501de01c80550026196422b863f0d0237841d28379009f02bc0804039815a162400e8d73015a004c00c802308ae18fc01c85cf034a0a4c54a8077009e2efc19685230366260c1198793081e027c64a832701d9027e16388df07c9013e00e80ad0682013a01cc01d015a0d0401c804f8046115c3418539090e013c03b40398026006432c863f177e2eec0d2801d815a004c00c865908ae18fc04f86830b9e2efc066925f02ae160c291801d069624b422285cf25ca12a45e980971baa1e2401c899e82af0334009809f0d062efc2e780ad08ae18fc6f0854120a225b4972855b088a025c50b899f15122e040e19100819b027c2e786830026006422b863f019a3784828896d088a05642a78ddf232e025c165899e82a304cc0ab40cd8032004c04f86830cb202b42e7858302a213b422292e5019a04cc1a08583034628a45448b41069d054631f8c3d0b064b9407bca8901ed033652d80cc81ef04cc4b18b4122620b842c8409f813e03dc01180ad0026006432c84570c7e05a40c08bbf02a2061c92f85230a82156c0c48d610d2a08ca0c4c2a106ca054a0c3c0f70cb2004c15c8181177e4a4c01184570c7e1264192869282a3004c0c08bbf01ee008c32c863f0062146c1ab8693030e4a4c32c8013004605420c3c0230302004c5df851b006229320c0c02300ee02b45b641698cb2115c23f849881ef008c00980190cb2115c31f813d01ee11fc02c807702460d2c1bc8793007d048e33d817b06924e0207bc123027a0064011845701ee12047318a070249048e0ac892d027a008c56d80ad0026006422b863f0902048c2478077079e05a40bd8ae90046334c03b8341088a025c0998789238505ee0d49285010505a601180770026006432c863f130602bc11383e918790566056858c82a3293419282b8823b06a49358080815b2b2425a8457217a42bc0098019007e02b434086250cf61af408e80af1bb9047622b863f21c62faa056c01308ae18fc32c90af096a42f4564803f015a00349e980cf0f260474344867109324e1c99b8bbf1d52138c2ab801902422ba4288811906aa05440de8a0082a31e8c75989db02a220840ac85270f8e1f940cf41598bba2e7a0a8c6c1033d0476011863f015a115c32c8ac927a642bc25a90bd002600fc1a5800d0f26414477a8693046619ac17e8a37078102b600986590c7e42bc1a58bbf159212d422b90bd004600fc090800d0d7a042c67c8689035e06cc15b82332526093409f8c84807f00fc09240138026047444d80ac823b004c13c8457096a04749978488815b02b40ac84570026121c13c863f0c52196460f8023157612040aa892d0032054414f82c71d1e0c54205858d0ab6025c86091011e6a1ae4829415984f2006400983e7125a115c5448487024a098402883eb0b1a156c22290c1237642447cf815902f502b60098279015a06944938124802709e413b8019030e20f4009809100660dac1b4932d02d2060442084450b1a05442ad829f053a0a6c79a91bb234e46e48609053227203cc047842123ad06060b4818704ee09e4009809100660da41b580190cb2115c0c084b51d76126409f82ab053e138496f8b710b0e1e9a0c0c18704ee09e40098091006605a41b4932d06d600641638151888a163452d8151019905a60c3827704f2004c048803306d24cb41b580190cb2115c25884930abe068c27780a3128211242878af9019a48940a84013830e09e40098d73260e0492009c6590026115c0c3827704f206040198499053e0aac0b48369088a0624454926f17162be44cf41898cb2004c22b818704ee09e40c0803309320a7c155816906d2111401188a9112208e457c8689133e1af435f418184ee09e40098169030e008c1788cf9024a30da0b4c02308ae173c82f8146802709dc13c8187107a006401184b3096a11fc0b8915d0302004c54a8f791065004e13b8279030e20f4011847f02e2457425984b5003206040db8355088a09d478f8a890ad605a4009418186aa08e42e7840d1512) (ReplayFast.packedGroup 6 0xb5c2e18076814b0034052888b0eae1cb46b484b511164c34045808d12620b5c5a18c5d0b8622fa052c00d096a235a050cdb50ead027e3ae8f7e812f023c044808d07fa353c2d2408191ca18ec04b88c7013e19fc39d8080813f170c46340978c76025c3c5872d261a1b8c4458911013e24f42e28968813f049c2db8972812f18ec0478089011a0ff449e80971a0e25ca04bc08b011a049c488809185ae16fc4b440818112023403ec21f12d101ee2a28bd280ef21ec62e887480ab196c015404f8cb6018201ec5c7199900e693b81088067170c5934031806e4d240ae402f805623ec2e7892d096200a40178d4d080600c41eb8508806300bc04984b100560abc47d8de71ae624b4009802308ae18fc33c80310caa14645aa8039014100c6496802b005e100c014809309620abc6f380130046160c1a08509030a179c162821922f900be01585cf1ae612c400a8013005e16c430f80a4805f004c015802f0962008c6f382af01220614452892d081e27b45a882c522f100be00980330056173c6f3892d096200a4011863f083247c41f88031105a00bc4f640338cfa32ca018c02b1bce24b4258802900260fc4285882d0d0200bc727802b055e173c014801308ae18fc0a38c1b06162d441bb8655241a260a017c5cf067e16c2015c013057e00ac0148013005e11fc8289055069a00cc51e803d0062233a01ec023029204649118f1f04d21b948d6881d16be276c9368b7680630c2c5a88030806705244f6403182ea230c8bc402f805e00544968030805f42ac8548029088a00ac01484b1215a230c75c8397119d00ae0098029002a35cc1628031088a42aa00fcaf902a5005600a802302d500560258013002a0b0c03b40158026007c015863f0052012c027802308ae17a402a8481005e1734090833f006620c432a803d171200545f740778052012c01184570bd2015400f88cf0ac60a3c2c18b00807b004c01184570c7e19545aa803904fd00ce01980e106160b1408c8f0122f6054c01b823d07423aaa019c30b058a2d440ba8152805f00ac00f80230052115c2f480550096004c01782c513da0c2c5a88f0122f6054c52389ef074200f2017c02b08ae007c2408023005217a402a804f0242012c009863f154600bc1578b890caa233c2c18263277e01ec2228141070d00be22b80230bd20484009801f005620c401984810052249c4a8402b88ae007c0908013004621bc3119222803f00bc25881210096115c01185e90c7e00ac493801e805717341b7833f029210d435580930f6a2a8c41d401f805e012c22b80230bd2004c03b802b05ba306c177801f12ea00f447b402b809600a42588077088a00bc23f802308ae17a402a8121002601f401581330b162d041a091c2805700ac32a83a306a501f603e82c5004d01f6551810707c101de01484b1088a004c014804b0046115c2f4805508fe302403b8a16805f11fc011802908ae17a402a804f0096004c31f802f061649dc57a807b00f900f6325833c805f11fc25880230052115c2f480550096004c01e802f0b9e111403ec8cf00ef0b0c0a1402f809e2a8c23f84b1004600a422b85e900aa0484025863f00fa111401780770102325429a4077a4ca0e8a017c029096211fc551807d00ee012c0098a89005d01de0278aa308fe12c4011802908ae17a402a81210096173419f807d088a233c03b8081184101de01484b108fe2a8c02785cd00fa18fc01184570bd2015464a80768103004c011884904fe06b4119407d815e2e549cc4077896200a42228afa807b11fc25880230052115c2f480550096004c31f803d058a27b45a891751e02054c1c9917680ab020407a816c809f004c22b804f096219ec30e86790cfa203c04189271635013e30e89388097004c22b84b50ca224e45644039a41a14841a14031932630245544029802629b4014402f968204cc16188d0805300bc604802f0052226c1aa81de805f00a460080131486287c32285c10ac23382014c4b30026115c3288a6a803b00c42e685210255004e22b8019002600740148c010966226c1b4802f0cf60fac04186590932016c32c813d02460a8c158402f803a18fc014889b0cb2115c2ca40298c7e115c32c80190026007401480ad005e0d042c4832f0a7100be4548bd88053007405684570052379c02d8057009a0a4c222858d005900a622b863f0052196453c801c805b025c0a94029803a02b400c865908ae1894014803900960a1c2434029803a115c19781a900520a1c15093dd090d00a600e84570032004c0568029005e0cbc018867b0c4a1a0c32c80230aaa04e451a82371ae6121c6a687c102f62822014c4572082189431f802d00961bbc6ad802909622fac08e404b8cf6189432c80d7099a06a401c82a1054a099201cc58d0aa100b6312865908ae24b424384810052035c8cb81a9050e297c2a840298cf619643778d5b0ffe38cc504832f02f5007600980190cb2115c31f804b003a02440148a930c61007600e803911360da422b8c33186e048401680ad0cb218fc019804f24be0b1c34189890351013e01680ad002619645258019003a226c025802d015a004c09f865900460b1c74f922318d64db41058b8b0b0a15840a8404b803a00e444d836908ae30cc61b81210026012c01981eb0369012e01680ce8073007461b84b308ae)) (q (ReplayFast.packedGroup 6 0x87204fc8d71a06236204bc0770ff60b4c3fd875311b6222c6e889048123259c000808f011a33ac153404b9b2a012a03ec2a7000101de48f801d9812000600e8001106d007601b863b019900060008861003a008c43986a50c7a0dba00ec8730d4a0074045808f011a01dc3ee877100fa02442db88d281230074047808d19ba253a03bc8730d4a0074047808d00ee169403ec08b011e255468184d3128a138c6954077811e02343d285a51686259a000c001105e022c047807702c21c0c3d28d490e1a007404b894e80ef01dc427401d803a342c03e8077122a35a42e0872d014501f6045808d00fa02440b08703261a35b4384872d0e1a0074047808907fa025c49b81271209025e31b847a81230004417407d803a1734439863d000201dc045808900fa21e448d86a51a6223e4466888b0eb21c2c693891720d6369a03ec01d0b9a21cc00092d300fa0b940938ef5126a25742e288810c6e022c04780890dc619fc396870d07fe058c1aa835f023235bc063407d90e601f455081d480fb022c0468d6d0ea6164a00ec07d0002023c046801d0122221405080968123022c047808d0122058438487030e6e4c342d28d6d1219024603b808b011a23e449285b701b5007603e801d0121025e00080770116023443b8d6d10f10076047808d0b4a1f7c3ad809700ee007204bc08f011a16943ef875b011635b405981d4812321cc550895e80fb21cc00092d305ca02440548097013e01f44af409f811e02342d287dd0eba35a442a4097815a16dc04b809f10f502b6442893b02c234046b4409f811e02340b087090e1a1cdc04f40a9812201dc49280971229024603b808f011a024449285b70b4a1cdc051c37f11990246439800125a60b942e78ef50152028c048888512be064c0b0870d0f8613fa051d2d305ca21cc2e78ef5011a17f430280a30baa2c12051c001110a257c0b0870d014502a600092d305ca21cc2e78ef5011e02a434c84d1110a257c0c9904502c102a6048886c814719fc2df89668123023c0468dd705de2292025cbe910d100064398077015a024405d8001009622f4475803705ee09ac66888a28097000405d804b012202a445d88e911b2028c1358cd1113d02a6060808b011e22c405488c881830bdc045808f1a921d448af40a385ee23a2048cc830145012e051800102de342c04888af116e18ec0254091811e022404680910b860d1c39c875d07fa0dfc46a40918112023404840bb8002028c0b788b50176246468589150b92233431d87cb1ad102ee48d8001116a2334045808f0153081c3b88d488147000405480a3106d02a600088b511f2022c04680a88147028c42340a9919a34640df889681470bd4045808d05aa1d5c0f18089068d027e2d385ff0cfd01c62038d9280030004983404b813e35a200ec8f911162332000c0af042602ec06080c3018a022c047808d01c2000400e891b126a25340ea85c11ada069c3ac86011a390076045808f0112023406b400181c202bc045808f011a033c49a894d0b820004025895e800302bc49a80a301520bb40aa80bb0002021c045808d05be1734662801d0c5a09d413e807112ba16bc16e9073086a23ac01b835f04aa326482d9247234a407a067c08b011a033c6628da320ed033e04780cf12661f5c49d40e181c2022c046907681c3368c72e40db85ae233206bc0d70f160ff448a88fd1266133c6b640d78116023498680d7123235b448040d78f4a022c0478d48809716943ee87711a06012c06340cf819e025c4aa40cf8116023c6a487ab0e5a35a2056c0ad05da4b4c03e40ada5a612e4056821b115e3bd406780d711ad02b603e82e70159035e6e986a5159224b40b3850f23d6135a067c639019b022404683470b86476a056c089011a20dc423888b0eae02460f1834680fb1f6477a407780ee01f4040c4b9001901f64b487d900fa25cc03b8d830fbe1f743ad8091118e02040668911129219f41c540919b061f7c39d85b911560224046885e80fb239404888c7011202343ec80ad05c62444445875703c601f2056c091118e02b433c80770d521a4a056c089011a18fc472894912d2033439c821e8123024403b86a905d22fec2e68949019a1d640408911015a04d49ef40ad910e022c047808912b2340c3d7870d0159033604888870116022438580ad9a4e2392048c077010e022c0468091015a23940668973107225a430b85bf019e0b5c48840cf886a17343a740cd91ca0244177808f011a25a46c187df0eb6222c488830111ea192c6eb40ad9156231c4b4808d0e6a2392048c8e500ee02340488911015a22ac4b48571038603342d18972819b20e430d9336815b02444888089011a231c45581bf033609a41604091811a022c04840819116239203bc07710c2020447289590116023c6a484e50f521ebc3b8923b0eb6208c4458911015a25cc6e888f50c96457c34e82ef0ba62594463912b115502b60478afe8103003442e8081096a2162052c4bb0019020601b808f0116340c3d7875b001a127c7218d450d4e18f408d888b108e20bc67680a480ef020403b87d90705029625d821110a901de00686a70c7a01dc05280ad096a23fa056c8cb0116022466d87d917ee21da052c5c30b8222cc62e88fc80ef1a9c31e80a50fb22fdc01b808b0112023444587570eb21cb43858d271ad2) (q (ReplayFast.packedGroup 6 0x4f409f86150c32366c7bc936b115201f402e841f210a388408f80f300021b2459a40bf802e004404a80ed0122184c06e80ab027a04fc1458315009214c430b863d0c7e1a3430c8ec31dba093c63b858d071a017407b8633017e33c49848b5d004a0d8454440bf8c6618fc01d80bf1aba33d46d7812902f2055495440bf833a07e400380bf01e62ed46b840f79af637047128d9d01e60914083405d9ef2096c0e440178122184c02486170aa1004604886130092185c2a8805d01da024430980ab027e012430b863d0c323b0c76e824f18ee163400880fb2402005c75140118122012407680ab027a04fc347863f196a18cc645812916ba4a0c00883ba80bb18f402e858d076632c206ec0ed012a0c8c055813d0122012430b861301ee03742a840f78c7e24240949309279d037607680ab027e0244024848f01ee037449f40f7812a0c8c1d98e0e8157024407680950092184c30d82b5064646f2048c0910aae012407681eb0496074c31e8115054a04fc09e8025006e003c08f81c300ca219407b8a890156163208ac04901221514076828b0a6218f430c922d022a04740918c8f197e32ac0bb8116824718f41dc858c822b02442ab81d30c7a045408fc025001e4d341534115822a047602480910a8a03b414580950a6218f46b38d711b0234541918d6b0306045e2c6838d06c5045602480910a8a025431e80f3022a34846968d39064610a46928179049216341c686b0822b03cc01d809101da0a2c31e8177026e4864367900f00e9024607681d30516025418a863d0c7e024419182a527c638a46bf8d3702f2009401b800f026e0a9c96d88010e261c8c1008203038606644b88fe5144d024631e80911c2d044e31e81c9029903b6076811318120454544863d0f260b0c07b4115812a302402486170c3606dc9a98ec30ba6045c529811505de2d6c16082f916cd045e30b85571c110456604861b14a62cbc17782c10d8a2ec2089c63d0049025608e8115022e1a3434793950c7a0afc02486170c26185430c824d1936095c0358ec3022625bc24e80950281047631e8115057e381408b861b266e086208bd3950c7a0afc0e48d8d0382053c6f882f71c090456309861b0c7a0454126824b1d3d045664d863d058e383a089c63d0b1a156c1638e1681bb18fc34680ff002203741bd84488023185c30980110aa9012631e8585009103de34786870c7e1a3497a8129023d012631e8561009203dc08a82590c2e1a345a48112822b18f434b40498c7a158407b80490c2e4ebc92b81138c7a04cc5a08e5e81ef185c07b868d1b1e2d22083c19d03f2077465b41018baa31b207bc4970266397c2ec85d5115a31b207ac9c519e103b631e81c9058601946c640e182e643ba06dc63b207d0076272801c81af0bb457140cf94e2276a066cfe502362f445878f9b18c9031601b82431561030e15387fb24aa00cc36e8ba08127024c64440c184f6488a05dc2d30b862cfa059c4a5185502b605391c080ef01dc7c440a98ae60f4c01b40a394ae35cc7af40a18cb6254a04fc8f30fe502260e28088812f309c579860916dd01168d6860f100d00ce2df8032800300040224095812a466c08a81131c1e14fa04ac5570cee024624b8024811f41e489e82cd2291023600984c48117209c04a40898b8e1c82043cd89042a373203ece0d0c7e222203bd13d042a433a02acbe322e1012e1d38444807b125c27e4025948600dc30489ae803b4cdc177831b0dd50006000801d0ff60a9a00ec07d006e00f43a9888b003a4954012804b116601547ff801911cd01563a9888b007a025c0e1889280971d4c3998089011a087c04b403d807a012c0008315009d00f602588050ed649540128087007a17bc60c81b7050209a416f403d803a012c000831500a9007601e801d128500f601e80910e964954382808b011e022468180a3036e02a404f80771a4e0a243dd887c813f06dc0508025024e0f7c3a992550f8e0004140809f012e183466984970a5502a6047808b0e96340c3a9802500960c5449988d511162bdc47e40a380022a24047808b0e96340c051801d129d028e01281270142027c05782ed17f1028616988da81231ccc0448091014222e4964889c814302443998089011a028410f92c9111d028645b808f01161d2c68188bb1a160092048c733011202341a388be807b0fbc5448000804b024405480ad127601f43fd8779004a02844a24025812202a4056893b0b8a023c04487791b761d2c01e8779004a024405480ad127617140478089097a24ac1ad83fa807b02b4045808f08a2116426a8954804b024405480ad12760004025831513da125c01e895f118a009405140ad815a0242054c091015202b6047808d19b902a6000804b062a196c0458089011a0a9c3fd87050e661d4c1a38d6d118a24342e780a912be1aac0b08885015e332c81a40a9812216fc000804b062a27b415387fb236625143e3808b011a1d4c6b6890d04ea125c9698ba88147004c4a2404b8002012c15340a1811e02242e28d74813f1d4c382808b0112222c051409791b6222c48240778116023c04f404b80ee025c3fd80a10152000460487f9239e1d4c47689670c8e02b4482804b05de1ed2025c04b0d3d02b6045808d05b102a62db91d50001028e69388768143000460488bf0b861fec3998089011a) (ReplayFast.packedGroup 6 0x9dc13a82a70ff2473c3fd874b24aa1ff408985190c6a2a2404985cb00aa02a46448b7d07be005c35a8749020a00cc05d83731e210156544801b022e004c0a9862f092e044c604865b170a01549d680c51896005a02ac65b0b1a044c33c807d0d56044c2e584970cf2003c32d808d03c2467c79c829d00e2015208bc497181230041ed80ac822b146404980d501ca178a00dc1130a3219e4424801a81db114c00b86ad01d9044e5638c091481041e6088c0681f7138c07bc72b002d03d621f83dd06cd03ce5088a608107020c34182eb0466020c1758a91015e0b3c33c80f30cf6005c33c878d044e0fa2041c083059e4f3a041c1a901ea020c07b82eb044a05b207bc67b0cf24b2c96b83e881eb0c8c1a240f38cf64bb45f940498102249c02440ed85d62a6457b87b51546059441d405f8b9e017a075caa1002d037e8c39181099641fa037c153197a01bc58640dd8c761fa2067cca10776054a003c0070521032e0038c1e817f001c1b740bd800e2fc205ac007101102ce003831e8157001c52a406f800e01ba053c0070fe9028e0038cec8143001c664409d800e123204ac0071459024600393d2810f001c0e8407d800e0972039c00726e101c60038c9480bf001c90e405b800e0d2a021c0070d2500be00386308057001c32c8c610c610056021801500222ef200ec00720820fb200ac0150086013a00ac0430cb6016c0a98015002229cc5ad801d17623044370802f17a10076008864311de29cc4f6865b0056115c0178329024e17bc8208bd1002e209400e4015802a016e021815314ae350440289e90d42282a021c1530086016c6048a570c862e6c688405b806e302432d815300b6028c4f481190ab609c202dc05b006e299460489e880b7054c604804300b6005c7af844f05f62d1a02dcc09006e29dc7af805b1bb227a202dca8902323024021873d13d2125c3db40439512017c604805b006e054c7af8a39089e005c6048643008611642bc87bd01d6138c26d8a408087302497a80731a821fec92a879700860c4c00b849700e101ce6048bd115620c3405e40718c8602cc22f87bd01d6138c26d80ce80bf016c604865b1ebe156c2c680a1002a131202dc05b00bb249c544405b800e016c24b86a905d200dc02e8a890b9e00845f3801700be4d1c3fd8753016a057202fc05b1509017624b8c0914e62ae413593470ff61fe48e78a89000e1d4c32186a905d218d42e7802117ce2a0c00b92271cc20be4168859b0991016e003883880872e3c91e8bc6807b19bc29c4017806e005c007403b86ba054a010c00717b9006e0538ccc802f182451840119812282c0088647137a4ddc03985d30ece1ff48e684e3093e155c32d8c730ac1004617b8647013a197a003c007002e127c30986190931001e0088617007600f402186130c7a001c34683b70b0a15540d88021002e127c34782cf083a08ec030801b15120a940894043802e00ec008868f0d0e18f431f868d008640ac2b0805c804300f401d80110c7a0ec41d5902b004100f631e93ed0ab6004401e88c3002e1a3c343868d00b900f601d863d27da40ac1a08e54802f18f402d858d00b600f401d80110c2e184c31e83b90b0a155400b8e1280b7001c02f8df700220ed472a803b00b5017e01d80110d1e1a1c31e863f0d1a017c996902b0682397c72a8df5163205c4633405f8c7a156c72c403d812a145c01d80110c7a00f4815802101fa140c652403d8246004201dc0110d1a1a3c01d8bdf039100ee02f803b0022001c347863d0d1a00f41da82cf047627146cd403d807a18cc01d8011000e1a3c31e868d1b3a2714167823a807b0044347863f00861a34003868f007a08ec01d863d01e9017e01d8011000e1a3c31e863f0d1a0cbc9968abb047613f402f80f4807700ec27185d3092e215a01dc03b00221a3c195403d859e004201dc0110c26186401d803d076a124a01ec05f007600449f483b91a1218f431f803d1ca9017e31f8128807700ec3098619092618f431f84c480770044343850d197a142a010c5611ca9005e15282c28023001c6f98011000e1a3c3468233002e01f4129843100221a3c3468c0b0076021c010838900e100ee01d84970c7a017c01d4087800e021c66a407d8076155c02dc6170c2618f42a68560802f00ec2ab86170c26005a024ca89004900ee003804900b600ea024c63d0b1a012202dc3b31bf900ee008803b000e362201dc007193a001c6f6807d00760ea4024403b80b601f400383bf1bd200ec1c68531000e0cec04881f91b4a15147008429070a1dfc36980aa812300ec1c68531000e02fc36492b325760e1404884291b4a151470040bf871a001c055c0df1ac502560038df681230674065407d8c7a01f42c68e5880fb001c64e8153000e0e5c6f6405d8c662c6202dd3ef0093001c6fe401180924f8c00840178aa24d7a008c0071bfa18f400b8585147600441d980070d1e1a1c163805b250a0cca02dc619245900460a993ed0021012602d80070d1e18fc34681c911520df42078236802f001c6f14011832e00441168caa80230e441cc8ca6800f0124298863d01da0a2c04880ab0022005c05f848f0b1a0e341d683b31aee03cc02e80071b6e37146d9842719c5017605f8017012a03b4048861301ba18f430b804901563b0c2c683b3071a093c24785570022)))) (q (q (ReplayFast.packedGroup 6 0x5e00880170d4e013a00cc03b25e9005e0078049002201540088cc300de005c01c801125620064006849f002604a40eb4039806e070c00c803880ef2504008406f80224ac42ab8011006e18ec6cb85b5070501566618019002604a47e78aad065e030a024c019006e182401cc01325e9005e008894100221a9c0738017184a2c2c1748b790211005e0088445002e00e40c786072716103c5bc80110aae0d5400c800d093e004c5a9888d12524e945d5807714c2015452e403980fe005e00880e7088a0064353801701fa11340748049066e309401c938a80930ba45cb4039802203f4226842d088a154c39f860716f1005e00880e7088a1a9c00b8b7905d2173c612818f025d005e00880170d4e1d3461c80112562155c00c803700260034094806f018646c403292f5264628aa00bc011002e039c35380490ca630943488b9501fe00e2024c0110d4e19ca00bcda301f247ec06080168033041c062801306ea00640248107018a044a00cc0110d4e0bac1988337049a498c0088107018a0bac353833715fa004c00c4113888a004c0649182818b004435382eb01060cc419b824d041e34fc40c408380221a9c041807c8163004c945401b8162006a059c0a500c101c6008803d2716004c05980710706041c007811313ca01840624113802200f4038801302523c9406f4107814a004206fc1c900ca3f3201ec011014a0044342867d2716037c29c803d01060fa42ef809d0bae1fdc6ee403d802604a401e40df80221a9c4488815010900f601e85968183030406f40af815e463207bc9b3038a27a2060cccf018203da082c1291f85040e78591850182463a080cedd026248b2021c2eb0085023e12f808f02b903ee11f81ab14f903de8c890810996462a057d19b015e3c22061c0c31fe500fe0c5803680573a2c80c80af201500767ca908302b63fe2009c0111592194425a83f9002603dc00890af096a003401f80fb003a23744608921211247b466c8906803b03ec07b8011215e00fc0908059096a00340098457003a04144418e3d066a097c099801500ca437a00ec037002212d40068013003a097c03281c921b9007600890af002600740e4817d00ca167a00ec1070cb2115c009801d01ee0044857803f020212d4006825f00ca433c335802b0086220c081410788ae004c07b8011215e00fc25a81190d161af401588830b0e30045bd80651959040e2c38c010ba103ee22b8011215e12d407b80fb0a22041401f8103006d041632c85570f4e19c4340802a820703ec30680f70232004425a801308ae144414187430e5214548578355020a1af408186790055041607d8515002242bc1aa80f7002618840808103a1a62b4429740fb81f600da080c12100b212d424a83350bde076c1b485b10d122a3207dc0f70232225400740f79592004207ac48b019d03ce13a80cd8ed60e02065c519182d03263f58a1c81873a0c0608ff481031b0c0618080818b456c17c815c810302041fa403d87ea244c00681a900c200f2061c11905d605aa03ac38d00e903061c9815281770e5c0a940af8732054a056c39d02a502ae1ca8152813b0e440a94093873e054a046c38f02a5019e250815280c315f40a9405f898e13d200bc4df002d017622f8016807f016401f40558b7e182a027c65118c500ce271804e8053040c7df4025a65a14a200dce7b03fa3f2200ccb1102a500460088024802b17640804011802201740194011806e00cc00d800f181200643228055002a00445de8bd7005215a475588050a0a2ec43b58c0e8053006c0078c0908d62f5a00ac1130066302400c8015005219e402a80370036196c2b0827109d229cc5e385c1019a017c5e14055981200cc00c80150052032200cca89022600cc00c84970036196c2c28055093e02b202acc0925ea04a401981130cf2196c80e8ffb07b6017c163404f89ca03da019c01b181200cc5939303173d00ce0278065001e15ec00d8c09165e1b140199303165a3744599403397ae3744609401b9512302400d80150066196c02a843f096e2944030405580aa044c2e580331812006c00a91b10ba630040078067011a128c4b5939b14a502366049163167d019e02a81130b96006c8d885d31a821fe48e78c090f722f04271939b0e564e7c00b40558066196c0308113022a015409d811280ab044c02a85cb013a302400d8033001e15ec0338bd1006e01e45a34067802e389c177806680ab302400d80151802044c2e5809d05c600cc28c8635018207bc0798e091d86155c11a40339512044c28c803302920b942bb8c09003600541ee8055042e20949114055822600cc09380170a32302400d93430ba60b94060808d1c12155c42b84e5147100ce089801b181201549a185d3001e15ec33c8a8900be4d1c3fc91cf00664e6c42b939f01f5023628c81ef0bca495a02ac01b18122784019c00f0066174c2bd8a5280674d0c089401b9512044c00d80550a32024c01980ab02a619e413c862f0cae023405782ed0f26032c0b840ab8b96085c07a8832811b0a9c00d8275011a015408986790066017c0558c09012e2e3c0838aa48157125c25280ac80673024089801b04ea015404685cb04d20a9c3fd92550cf2196c03080ab199a00cc061828319ca046c115408d80aa044c28c8093003609e413b862f0962051a02ac01b04f2) (ReplayFast.packedGroup 6 0x139402e807880af208436085f8809b003c096802b147d011e04f8018806b023405d8019229601fc778402d876e0062015c04f00e100562f5807b04a6016c0d980690d120052005c05919ce47ec24d400380063c14056917e8007023405d8f028003000400285490002000c00c801b000a4b940164003800a00049728549019d00060078013000a0064000800b015e043402b400180063be4000801900660a540254001809a0014001808308223b4401a804f003210447688f1902520fa401a806d1dc63be4019807d15023c840238213014a028c059819d02aa012c14591f5012e3cdc78b802b048e39cc75f80f102f2026c36c86d5263a00042ed81e481070134002801900961f4c02d800b021a043c04582b880af01bc9c6404d800a01343e980d50026002c945811103e20434037922c809b001400180131df2023c027805704960a1c02680830d121a2c01980ab0471013604782871da204a403282ed00320a7402783e9009a0ef2047c24b251607c2006c00d011d02ce0068fac8163003410240af801a2dca055c00d04ad02960068c9280231e9c00840a3801a4e5204fc00d08e502760068aa8812f00349b64095801a1c52049c00d275d024626180108117003463540838022003447040818faa004203cce87002101d6726801080e31aec008406f89760042036c66b0021018e352801080b7194c00840598ca2004202bc64f00210156006830e80a700345054051801a2602027c581002100ce006825e803719bc00840158cea0042001c00500da000c00a801b001e00cc006801100322dcc2088091098211f41e14033806a431c0fe91008057004402886531e324c244198a4e8037004400a800300da001400c802b0496006c04a81f108fa4a2c26083c2803700640028015005600cc15081eb0036004434582230d9a04a417682e700ca057483690f1059a433200dc015000a00ac0198019000601b4008829d00360136008800d0496095c12f81eb0ca6016402d810b147626449bd8238805745b400781ff050e436200ac011000a00642c08015006600ac143882b0542013486c914122ae019499b8b2302b9013612580b103e100ae00880190cde00ac89a806d08fa449400980f5025244dc84e8155073500ae008800d0032003c885825f1b7a19942ab80030122431c009812913ce249c0314015806e003c0fc80190006001455585570e32004400685570cd600542fd8b9d00562f3200ac0110aae17e42e9858123960a2492a8765062e0bbc00a85d9169633644b28c128057300403e8128803712ec1e140059fde013c00281cb1d150016027804d044a001401585b301de01d400680110056006c02788a90b024ebc80d8e371fce01347f481a1044a001464982130d921b2c39386d7041a03643c8858f094e404a027cfd7001e3fbc008800d0056006c02682130b0200dc9d781c3203600542c785cd260a3f9c0fc8e8b0e2a402c126853b1fd23ff461d82f7013d0136006825f1fdd006e008800d203200ac00c800f1fde2dcc2618fc102964e54649825f0ae22aa47b48dcf0f361d7c133801a80570044015901903ae402c05d8e8b02fa0044015901903ae4004046900a8057155c805802b0156027480a83af2001012e00682bc8093008c55240438046261a01dc67900f900e613a9340806b00d489c81ff1dc60bf4202403583f607e479a82fd22d900ce00682bd0031007600681e70115006600c8037001e00e401d803304260b9402181c321ce48bc0e6804d006a014c02b8f091f2a0074077809b26e601d2021c00d147e453c2ec93af233900ee00880190b0219da01cd08302ba453c006939526da45e41669144803300648cc918d01760234784913f230500660088941001a42ac00980391ff200ec1ea80430032460a021c013001a003c01b8aad1552070c873403b80760ebc01d80af0022004c7088669006601f41ba403b8022004c01c8e112306010c7848093233619a401d4043a65a15d4064403b806601f4064403994524b940134033801a057a017c06113cd008e006803f007600bc5e3802305de2b5c13a9337171e2cfc97a82c8804700340088f67171e025c18b87650ec61da43b591cf0eea00e462c86790622071c2da8b3f00463bd40638193006613fa01ccac50bfa36fa019c033189a3d9c56c402f801a025c17b937715960c5c62c87690eea00e40638193005d00e60068011012e0bdc18b87650ea61dac3528039171e3d9c03c8c4315b22cfc6038021189900be008800d0cf2025c17b80e318ae146432884e500ba00bc2808269093e040201dc03f161100e60758010802f008c05f400d801a004c01f8a26801b003401d80370072003c009811b130a4bd41af85710172108a006c011007600dc5cc800f001a287c1bf86c101662b72006c011002600ec00680a50fd5003600880370072004c040800f0386487c0ae8571002e00ec006849f0a5e1f343b080ed08dd005e008803b002e00dc01c800f0102003433781c900ca010c03c89bf137215c41af9101009643d2021c011002e003c15d80370c1227a201dc0390076010c008800f0026020401b86a700ca487c0ae80a30079010e01c8037001e004c041803d8c124bd201dc0130b7e2e6c04192f4807300e400885b5001a005c337803d0d4e010c03840398022003424f8045006d)) (q (ReplayFast.packedGroup 5 0x2004c5870001001e0278001806e00240068013000e00046e784110f25003600980011ece00dc5cd83cd02ba0b9c06d86b50cfe48ec07980f70031001e5cc8037001e001c0208052800f004c0068b9900023d9c01b83110afe0bbc01c815c8003004c00d80370022046c00381291ece003c304805310ca001404e8fc51f72449c03080b701463a8408a843b00010046008800e800f006c01b8b99000e007402880db12f900760098b991ece00dc00e817e800f004c5cc801b1ece00dc02d800f000e004408d817f1d6603240ae86090122014c51c8029137d00460088036803b046c02284690d6a491c3cc89e908ea278a00dc013008500668b580cc800701b400140158036000a008c609131900360258002800b04a400680030066012c01b801117323acc0ae82e501620012006c023001a003c01b8011173246cc1fb817f0fca034406480811b9628fa008c063004205740c88030801b04a406f4007800e003c1648036800f244c01e8036800701dc009800f006e000c304800c8007000c0238019088a4b2c0198006801b04a404e8abe801700dc004c00f0c12014a003c1c900ca433a001c06f00ea1a243458009004e000c00380fb014a1d7c03540078066001c00580352299002e0199150800f01d4340800300120164015807300ba01dc01381f31a4647740098f670d1200442f5862b0b5a434c35a923b015213940fa80e900be00cc8a94003804e002403a868b0d02004402c800d0006002c0158015000e38d4315862f005a0072005c003003e0724005401f8b0e0042005c003001201d4340801100ee15142a0801900160ab4155801d817a01940704003801a002403a868b0d12004400e804f000602540d88024803b38d400e400380ea1a243459265004e002400180a5051a007a001c003002601d43448aad06ea14a42078018801b002403a868b0d12092c07d80750d1600241838251001900b612882a924460152013c027005a01642328c46804f034c0728009002201dc009802703e900b606980e5001201d4340801100ee0164009813f010e009e0f7804f111a039c042802680130044026802d0012013401580110aae015c51f80370bb2037202bc00f001200442ab83588013002403a868b00ae01dc5cc89230b7e02748504057802601347b3802b001200442ab81c917162b3437287e5084a2b845898089159d013602680570007000c081405780ee01d4344801104e60062026d13f0012004c5568098801301dc023804d00263d9c00885570bb21fa4007804d002216fc02985bf0012076403b805927620bbc17a805717a21fbc0ea40578bb2155c02b8e8d09c6) (q (ReplayFast.packedGroup 3 0xdc31d89bf01962902005c1191b9e287a001c03f0002003c2ab8005006e002c31d802f0592004c31d8e070022000c627401185da004406b80151829004e31d8b391c0e2d3400981451665000e0018016802b000c05a40138006029a008c003014100160088013007e012400a80670026012401b811b000a002a00ac013006e002c01f8049023600540c98005800a28e200ac013006e012408d8001002a0412006c03f00a600fc00c898d006e14c4006800f0bb2000c05b80dd1d4200ec5cc4019802605540948023006e046c01f8531000a02747dc80930bb23f1a006c5d90002155c01f80370c762f144df40038006) (ReplayFast.packedGroup 1 0x4003800d001e04b451f4001800600fc004800f000a00dc31d802f0016000401b85570c76381c50f80010aae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34345 : (runProg 6 (evenMask 217) (s34345,get4 s34345 0) p34345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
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
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h40 h46 h56 h63 h64 h76 h77 h80 h84 h85 h90 h99 h107 h110 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34345 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R Z7147 u40 40),(R u1 Z4 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z4822 u12 12) u76 76),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5538,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2936 57),(R Z6530 u24 24),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4095,(R (R (R Z7355 u28 28) u77 77) u99 99),(R Z190 u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4972,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2183 u110 110),Z5930,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3195 126),(R Z6737 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z387,Z4391,(R Z7559 u40 40),Z387⟩,⟨Z1580,(R Z5136 u84 84),Z1580,Z1580⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6136,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3446,(R Z6839 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4738 u12 12) u76 76),(R Z7742 u28 28),(R u7 Z720 7)⟩,⟨Z1771,(R Z5361 u90 90),Z1771,Z1771⟩,⟨Z2700,(R Z6346 u80 80),Z2700,Z2700⟩,⟨Z3656,(R Z6948 u24 24),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3884,(R (R Z7178 u28 28) u77 77),(R u65 Z25 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4854 u12 12) u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u7 Z1990 7),Z5604,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z6582 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z284,(R Z4162 u84 84),(R (R (R Z7434 u24 24) u28 28) u80 80),Z284⟩,⟨Z1372,Z5013,Z1372,Z1372⟩,⟨Z2253,(R Z5990 u28 28),Z2253,Z2253⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6758,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,(R Z4448 u114 114),(R Z7596 u28 28),Z473⟩,⟨Z1634,(R Z5198 u90 90),Z1634,Z1634⟩,⟨(R u121 Z2551 121),(R Z6194 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3506,(R Z6858 u40 40),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z7768 u28 28),(R u1 Z823 1)⟩,⟨Z1838,(R (R Z5404 u90 90) u114 114),Z1838,Z1838⟩,⟨(R Z2740 u61 61),Z6394,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3729,Z7039,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3990 u12 12) u76 76),(R Z7253 u28 28),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,Z5648,Z2069,Z2069⟩,⟨Z3018,(R Z6640 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z307 7),(R Z4232 u114 114),(R (R Z7481 u40 40) u80 80),(R u7 Z307 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5052,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2282,Z6028,Z2282,Z2282⟩,⟨Z3335,(R Z6789 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z540 u76 76),Z4562,(R (R (R Z7638 u24 24) u40 40) u85 85),(R Z540 u76 76)⟩,⟨(R u1 Z1674 1),Z5287,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2643,(R Z6244 u77 77),Z2643,Z2643⟩,⟨Z3566,(R Z6886 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z877,(R (R Z4779 u12 12) u76 76),(R Z7844 u40 40),Z877⟩,⟨(R Z1869 u99 99),Z5441,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6434,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3763,(R (R Z7077 u40 40) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4023 u12 12) u76 76),(R (R (R Z7300 u77 77) u80 80) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4931 u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5826 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6712,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4299 u90 90),(R Z7522 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z5083 u84 84) u90 90),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6076 u99 99),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3385,Z6812,Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4660,(R Z7709 u24 24),(R (R Z676 u30 30) u46 46)⟩,⟨Z1734,(R Z5327 u90 90),Z1734,Z1734⟩,⟨(R u56 Z2671 56),(R (R Z6304 u80 80) u85 85),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3613,Z6915,Z3613,Z3613⟩⟩,⟨⟨Z941,(R (R Z4800 u12 12) u76 76),Z941,Z941⟩,⟨Z1908,Z5509,Z1908,Z1908⟩,⟨(R u63 Z2842 63),(R Z6492 u85 85),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3823,(R Z7097 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R Z7152 u99 99),(R u1 Z13 1)⟩,⟨Z1032,(R (R Z4831 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1957,Z5561,Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,(R (R Z7377 u77 77) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4979,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2188 u110 110),Z5956,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3201 126),(R Z6741 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4404,(R (R Z7581 u24 24) u99 99),(R u1 Z404 1)⟩,⟨Z1600,(R (R Z5151 u84 84) u114 114),Z1600,Z1600⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6150 u40 40),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3455,(R (R Z6843 u28 28) u40 40),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4743 u12 12) u76 76),(R Z7746 u28 28),(R u71 Z748 71)⟩,⟨(R Z1790 u43 43),(R Z5371 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6358 u24 24),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3666,(R (R Z6982 u24 24) u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3898,(R Z7194 u80 80),(R u65 Z29 65)⟩,⟨Z1116,(R (R Z4863 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u7 Z1996 7),Z5612,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),Z6594,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,(R Z4182 u84 84),(R (R (R Z7446 u28 28) u80 80) u99 99),Z290⟩,⟨Z1378,Z5019,Z1378,Z1378⟩,⟨(R Z2263 u43 43),Z6000,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨(R u126 Z3306 126),Z6762,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4496,(R Z7612 u99 99),(R (R Z489 u76 76) u90 90)⟩,⟨Z1643,(R Z5204 u90 90),Z1643,Z1643⟩,⟨Z2582,Z6202,Z2582,Z2582⟩,⟨Z3519,(R Z6863 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),Z7796,(R u1 Z830 1)⟩,⟨Z1856,Z5418,Z1856,Z1856⟩,⟨Z2746,(R Z6409 u28 28),Z2746,Z2746⟩,⟨Z3737,(R Z7055 u77 77),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3996 u12 12) u76 76),Z7269,(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),(R Z4904 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),Z5698,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6652 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4255 u90 90),Z7500,(R u7 Z315 7)⟩,⟨Z1447,(R Z5065 u84 84),Z1447,Z1447⟩,⟨Z2308,Z6036,Z2308,Z2308⟩,⟨Z3351,(R Z6795 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z615,Z4583,(R (R Z7688 u24 24) u28 28),Z615⟩,⟨(R u65 Z1692 65),Z5294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R Z6260 u77 77),Z2652,Z2652⟩,⟨Z3572,(R Z6890 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4785 u12 12) u76 76) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1879,Z5471,Z1879,Z1879⟩,⟨(R u62 Z2792 62),Z6444,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3778,Z7082,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4031 u12 12) u76 76),(R (R Z7309 u24 24) u77 77),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,(R Z4941 u90 90),Z1235,Z1235⟩,⟨Z2138,(R Z5841 u114 114),Z2138,Z2138⟩,⟨Z3114,(R Z6716 u80 80),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z332 71),Z4339,(R Z7527 u28 28),(R u71 Z332 71)⟩,⟨(R u126 Z1541 126),(R Z5105 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2417 63),Z6100,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3412,(R (R Z6819 u28 28) u85 85),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z700 u77 77) u80 80) u110 110),(R Z4687 u114 114),(R (R Z7716 u24 24) u99 99),(R (R (R Z700 u77 77) u80 80) u110 110)⟩,⟨Z1740,(R Z5338 u90 90),Z1740,Z1740⟩,⟨Z2675,(R (R Z6312 u28 28) u80 80),Z2675,Z2675⟩,⟨Z3618,(R Z6923 u77 77),Z3618,Z3618⟩⟩,⟨⟨Z956,(R (R (R Z4807 u12 12) u76 76) u114 114),Z956,Z956⟩,⟨Z1921,Z5514,Z1921,Z1921⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6502 u24 24),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z3829,(R (R Z7113 u40 40) u85 85),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R Z7156 u99 99),(R u1 Z17 1)⟩,⟨Z1049,(R (R Z4838 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1966,Z5570,Z1966,Z1966⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6552 u28 28) u40 40),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4128 u84 84) u90 90),(R (R Z7390 u40 40) u77 77),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,(R Z4985 u114 114),Z1358,Z1358⟩,⟨(R u107 Z2228 107),Z5964,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3208 126),Z6746,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4415,(R Z7588 u28 28),(R u65 Z422 65)⟩,⟨(R Z1604 u127 127),(R Z5174 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2507,Z6168,Z2507,Z2507⟩,⟨Z3470,(R Z6847 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z772,(R (R Z4747 u12 12) u76 76),(R (R Z7751 u28 28) u99 99),Z772⟩,⟨Z1821,(R Z5380 u90 90),Z1821,Z1821⟩,⟨Z2722,Z6368,Z2722,Z2722⟩,⟨Z3675,(R Z6990 u24 24),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3976 u12 12) u76 76),Z7207,(R u65 Z33 65)⟩,⟨(R Z1123 u85 85),(R (R (R Z4877 u12 12) u76 76) u114 114),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u71 Z2013 71),Z5630,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),(R Z6612 u40 40),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z294,Z4195,(R (R Z7451 u28 28) u80 80),Z294⟩,⟨Z1389,(R Z5036 u114 114),Z1389,Z1389⟩,⟨(R u107 Z2269 107),(R Z6010 u40 40),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3321,(R (R Z6769 u28 28) u77 77),Z3321,Z3321⟩⟩,⟨⟨Z493,Z4515,Z7621,Z493⟩,⟨(R Z1655 u80 80),Z5220,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2613,Z6212,Z2613,Z2613⟩,⟨Z3527,Z6870,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z7810 u40 40),(R u65 Z851 65)⟩,⟨Z1860,(R Z5425 u114 114),Z1860,Z1860⟩,⟨(R Z2770 u85 85),Z6416,(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3750,(R (R Z7063 u40 40) u77 77),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4002 u12 12) u76 76),(R Z7283 u40 40),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R Z4914 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z5741 u114 114),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6672,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4266 u90 90),(R Z7513 u24 24),(R u71 Z319 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5069 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6052,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,(R Z6801 u40 40),Z3357,Z3357⟩⟩,⟨⟨Z623,Z4632,(R (R Z7693 u24 24) u28 28),Z623⟩,⟨(R u65 Z1704 65),Z5308,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u99 99),(R Z6272 u77 77),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3589,(R Z6894 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1894,(R Z5488 u114 114),Z1894,Z1894⟩,⟨(R (R Z2821 u114 114) u120 120),(R (R Z6456 u28 28) u85 85),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3784,Z7086,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4042 u12 12) u76 76),(R (R Z7325 u77 77) u99 99),Z160⟩,⟨(R u57 Z1248 57),(R Z4950 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),(R Z5858 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3118,(R Z6724 u99 99),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z336 7),Z4352,(R Z7534 u40 40),(R u7 Z336 7)⟩,⟨Z1554,(R Z5116 u84 84),Z1554,Z1554⟩,⟨(R u107 Z2438 107),Z6114,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3424,(R (R Z6829 u24 24) u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4704,(R Z7728 u24 24),(R (R Z704 u80 80) u110 110)⟩,⟨Z1753,(R Z5345 u90 90),Z1753,Z1753⟩,⟨(R u56 Z2679 56),(R (R Z6322 u80 80) u99 99),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3633,(R Z6928 u77 77),Z3633,Z3633⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4813 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1930,Z5519,Z1930,Z1930⟩,⟨(R Z2877 u127 127),(R Z6512 u24 24),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3833,(R Z7124 u24 24),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R Z7165 u40 40),(R u65 Z21 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4845 u12 12) u76 76),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z1974 u110 110),Z5577,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2952 121),(R Z6568 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z267,(R Z4140 u84 84),(R (R Z7413 u28 28) u80 80),Z267⟩,⟨(R Z1364 u28 28),Z5000,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5980,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u63 Z3230 63),(R Z6753 u24 24),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z440,Z4439,(R (R Z7592 u28 28) u40 40),Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5185 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6180,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,Z6852,Z3500,Z3500⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z7759 u28 28) u40 40),(R Z783 u12 12)⟩,⟨Z1828,(R (R Z5397 u90 90) u114 114),Z1828,Z1828⟩,⟨Z2731,Z6380,Z2731,Z2731⟩,⟨Z3710,(R Z7009 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3984 u12 12) u76 76),(R Z7240 u24 24),(R u1 Z37 1)⟩,⟨(R Z1127 u85 85),(R (R (R Z4883 u12 12) u76 76) u114 114),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R Z2024 u99 99),Z5636,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6622,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z298,Z4215,(R (R (R Z7469 u40 40) u80 80) u99 99),Z298⟩,⟨Z1393,(R Z5043 u114 114),Z1393,Z1393⟩,⟨(R u107 Z2274 107),Z6020,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3326,(R (R Z6783 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z519 u43 43),Z4536,(R Z7625 u40 40),(R Z519 u43 43)⟩,⟨Z1659,(R Z5262 u114 114),Z1659,Z1659⟩,⟨Z2629,Z6230,Z2629,Z2629⟩,⟨Z3533,Z6879,Z3533,Z3533⟩⟩,⟨⟨Z866,(R (R Z4773 u12 12) u76 76),(R (R Z7825 u40 40) u99 99),Z866⟩,⟨Z1864,Z5431,Z1864,Z1864⟩,⟨(R u62 Z2777 62),(R Z6424 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3758,(R (R Z7071 u24 24) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4011 u12 12) u76 76),(R (R Z7294 u77 77) u80 80),(R u65 Z70 65)⟩,⟨Z1210,(R Z4921 u90 90),Z1210,Z1210⟩,⟨(R u121 Z2115 121),(R Z5775 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6694,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4283 u90 90),(R (R Z7517 u24 24) u40 40),(R u71 Z324 71)⟩,⟨(R Z1473 u61 61),(R (R Z5078 u84 84) u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2332,(R Z6064 u28 28),Z2332,Z2332⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z654,Z4643,(R Z7702 u24 24),Z654⟩,⟨Z1723,(R Z5320 u90 90),Z1723,Z1723⟩,⟨(R u56 Z2667 56),(R Z6292 u77 77),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3595,Z6898,Z3595,Z3595⟩⟩,⟨⟨Z926,(R (R (R Z4794 u12 12) u76 76) u90 90),Z926,Z926⟩,⟨Z1900,(R Z5495 u114 114),Z1900,Z1900⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6472 u85 85),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3805,Z7091,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4071,(R (R (R Z7343 u24 24) u28 28) u77 77),(R Z165 u12 12)⟩,⟨(R u121 Z1277 121),Z4967,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,(R Z5890 u77 77),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6733 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4371,(R Z7548 u99 99),(R u71 Z364 71)⟩,⟨(R u63 Z1566 63),(R (R Z5121 u84 84) u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2461,(R Z6124 u85 85),Z2461,Z2461⟩,⟨Z3430,(R (R Z6834 u24 24) u40 40),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4734 u12 12) u76 76),(R (R Z7736 u28 28) u40 40),(R u7 Z713 7)⟩,⟨(R Z1761 u114 114),(R Z5352 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2683 56),(R (R Z6332 u40 40) u80 80),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3645,(R Z6937 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z973,(R (R Z4818 u12 12) u76 76),Z973,Z973⟩,⟨(R (R Z1945 u40 40) u46 46),Z5527,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64),(R Z6520 u24 24),(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64)⟩,⟨Z3858,(R (R Z7132 u28 28) u40 40),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,Z7148,(R u1 Z5 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z4824 u12 12) u76 76),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z1951,Z5540,Z1951,Z1951⟩,⟨(R u57 Z2937 57),(R Z6532 u24 24),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4104,(R (R (R Z7357 u28 28) u40 40) u77 77),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4973 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2185 u110 110),(R Z5934 u40 40),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3197 126),(R Z6738 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4392,Z7566,(R u1 Z389 1)⟩,⟨Z1581,(R Z5146 u84 84),Z1581,Z1581⟩,⟨Z2485,Z6140,Z2485,Z2485⟩,⟨Z3451,(R Z6840 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4739 u12 12) u76 76),(R (R Z7743 u28 28) u40 40),(R u7 Z722 7)⟩,⟨(R Z1787 u43 43),(R Z5365 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6348 u80 80),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3661,Z6951,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3885,(R (R Z7181 u77 77) u99 99),(R u65 Z26 65)⟩,⟨Z1113,(R (R Z4860 u12 12) u76 76),Z1113,Z1113⟩,⟨(R u7 Z1992 7),Z5609,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z6584 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,(R Z4163 u84 84),(R (R (R Z7437 u24 24) u80 80) u99 99),Z287⟩,⟨Z1373,Z5014,Z1373,Z1373⟩,⟨Z2254,(R Z5992 u28 28),Z2254,Z2254⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6759 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z484,Z4452,(R Z7605 u99 99),Z484⟩,⟨Z1637,(R Z5200 u90 90),Z1637,Z1637⟩,⟨(R Z2556 u114 114),(R Z6196 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3512,Z6859,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4758 u12 12) u76 76) u84 84),Z7773,(R u1 Z825 1)⟩,⟨(R Z1839 u40 40),(R (R Z5406 u90 90) u114 114),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2741 u61 61),(R Z6404 u85 85),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3732,Z7045,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3992 u12 12) u76 76),(R Z7254 u28 28),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R Z5666 u114 114),Z2074,Z2074⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6644 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4236,(R Z7490 u24 24),(R u7 Z308 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5058 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2285,Z6029,Z2285,Z2285⟩,⟨Z3337,(R Z6791 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z605,(R Z4567 u114 114),(R (R Z7641 u24 24) u85 85),Z605⟩,⟨(R u1 Z1675 1),Z5288,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2644,(R (R Z6248 u77 77) u85 85),Z2644,Z2644⟩,⟨Z3568,Z6887,Z3568,Z3568⟩⟩,⟨⟨Z879,(R (R Z4780 u12 12) u76 76),(R Z7848 u40 40),Z879⟩,⟨Z1870,(R Z5458 u114 114),Z1870,Z1870⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6436,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3764,(R Z7078 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4026 u12 12) u76 76) u114 114),(R (R Z7301 u77 77) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1232 u120 120),(R Z4937 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5828,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6713,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4306 u90 90),(R Z7523 u28 28),(R u71 Z329 71)⟩,⟨(R u126 Z1530 126),(R Z5088 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨Z3386,(R Z6813 u40 40),Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4666,(R (R (R Z7713 u24 24) u40 40) u99 99),(R (R Z677 u30 30) u46 46)⟩,⟨Z1735,(R Z5330 u90 90),Z1735,Z1735⟩,⟨(R u56 Z2672 56),(R (R Z6306 u24 24) u80 80),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3614,(R Z6918 u77 77),Z3614,Z3614⟩⟩,⟨⟨Z942,(R (R Z4802 u12 12) u76 76),Z942,Z942⟩,⟨Z1911,Z5510,Z1911,Z1911⟩,⟨Z2863,(R (R Z6494 u24 24) u28 28),Z2863,Z2863⟩,⟨Z3826,Z7098,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R (R Z7153 u40 40) u99 99),(R u1 Z14 1)⟩,⟨Z1044,(R (R (R Z4832 u12 12) u76 76) u114 114),Z1044,Z1044⟩,⟨Z1960,Z5562,Z1960,Z1960⟩,⟨(R u57 Z2945 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4123 u84 84),(R (R (R Z7378 u40 40) u77 77) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,Z4980,Z1341,Z1341⟩,⟨(R u107 Z2216 107),Z5958,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3203 126),(R Z6743 u40 40),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4405,(R (R Z7583 u24 24) u40 40),(R u1 Z405 1)⟩,⟨(R Z1601 u127 127),(R Z5168 u84 84),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6152 u40 40),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3456,(R Z6844 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4744 u12 12) u76 76),(R (R Z7748 u28 28) u99 99),(R u71 Z749 71)⟩,⟨(R Z1791 u43 43),(R Z5374 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6360 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3671,(R Z6984 u24 24),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3915,(R (R Z7195 u80 80) u99 99),(R u65 Z30 65)⟩,⟨Z1118,(R (R Z4864 u12 12) u76 76),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z5615,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6600,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,(R Z4183 u84 84),(R (R (R Z7448 u28 28) u40 40) u80 80),Z291⟩,⟨Z1381,Z5031,Z1381,Z1381⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6002 u99 99),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6764 u77 77) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4499,(R (R Z7613 u40 40) u99 99),(R (R Z490 u76 76) u90 90)⟩,⟨Z1650,(R Z5206 u90 90),Z1650,Z1650⟩,⟨Z2584,Z6204,Z2584,Z2584⟩,⟨Z3521,(R (R Z6864 u40 40) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z7798 u40 40) u99 99),(R u65 Z840 65)⟩,⟨Z1857,Z5419,Z1857,Z1857⟩,⟨Z2766,(R Z6410 u28 28),Z2766,Z2766⟩,⟨Z3738,(R (R Z7058 u28 28) u77 77),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3997 u12 12) u76 76),Z7270,(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R (R Z4905 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),Z5700,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6656 u40 40),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4259 u90 90),(R (R Z7501 u24 24) u85 85),(R u7 Z316 7)⟩,⟨Z1459,(R Z5066 u84 84),Z1459,Z1459⟩,⟨Z2310,(R Z6038 u77 77),Z2310,Z2310⟩,⟨Z3352,(R Z6796 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z618,Z4584,(R (R Z7689 u24 24) u28 28),Z618⟩,⟨(R u65 Z1694 65),(R Z5298 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,(R Z6264 u77 77),Z2657,Z2657⟩,⟨Z3574,(R Z6891 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R (R Z4786 u12 12) u76 76) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1885,Z5483,Z1885,Z1885⟩,⟨(R u126 Z2806 126),Z6448,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3780,(R Z7083 u85 85),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4034 u12 12) u76 76),(R (R Z7313 u77 77) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1239 57),(R Z4944 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,Z5848,Z2140,Z2140⟩,⟨Z3115,Z6718,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z333 71),Z4343,(R Z7528 u28 28),(R u71 Z333 71)⟩,⟨(R u126 Z1542 126),(R Z5108 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2423 u43 43),Z6104,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3413,(R Z6820 u85 85),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u110 110),(R Z4688 u114 114),(R (R Z7723 u24 24) u40 40),(R (R (R Z701 u77 77) u80 80) u110 110)⟩,⟨Z1743,(R Z5340 u90 90),Z1743,Z1743⟩,⟨Z2676,(R Z6314 u80 80),Z2676,Z2676⟩,⟨Z3619,(R (R Z6925 u77 77) u99 99),Z3619,Z3619⟩⟩,⟨⟨Z958,(R (R Z4808 u12 12) u76 76),Z958,Z958⟩,⟨Z1922,(R Z5515 u114 114),Z1922,Z1922⟩,⟨(R Z2874 u120 120),(R Z6504 u24 24),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z3830,(R (R Z7118 u24 24) u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R Z7158 u40 40),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z4839 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1969,(R Z5572 u114 114),Z1969,Z1969⟩,⟨(R u121 Z2949 121),(R Z6554 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4135 u84 84),(R (R Z7401 u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1359,Z4986,Z1359,Z1359⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5968 u77 77),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6748 u77 77),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4416,(R Z7589 u28 28),(R u65 Z427 65)⟩,⟨(R Z1605 u127 127),(R (R Z5178 u84 84) u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2509 57),(R Z6172 u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3471,(R Z6849 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z774,(R (R Z4749 u12 12) u76 76),(R (R Z7752 u28 28) u99 99),Z774⟩,⟨Z1822,(R (R Z5391 u90 90) u114 114),Z1822,Z1822⟩,⟨Z2723,Z6372,Z2723,Z2723⟩,⟨Z3677,(R (R Z6994 u28 28) u99 99),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7217 u28 28),(R u65 Z34 65)⟩,⟨(R Z1124 u85 85),(R (R Z4878 u12 12) u76 76),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u71 Z2018 71),(R Z5632 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,Z6614,Z2965,Z2965⟩⟩,⟨⟨Z295,Z4199,(R (R Z7454 u80 80) u99 99),Z295⟩,⟨Z1390,Z5038,Z1390,Z1390⟩,⟨(R u107 Z2270 107),(R Z6012 u40 40),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,(R Z6771 u77 77),Z3322,Z3322⟩⟩,⟨⟨(R Z514 u12 12),Z4523,Z7622,(R Z514 u12 12)⟩,⟨(R Z1656 u80 80),(R Z5229 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2619,(R Z6216 u40 40),Z2619,Z2619⟩,⟨Z3528,(R Z6874 u40 40),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4769 u12 12) u76 76),(R Z7821 u99 99),(R u65 Z853 65)⟩,⟨Z1861,Z5426,Z1861,Z1861⟩,⟨(R Z2771 u85 85),Z6418,(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3752,(R Z7064 u77 77),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4006 u12 12) u76 76),(R Z7285 u40 40),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R (R Z4915 u84 84) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5768 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z6680 u40 40),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4267 u90 90),(R Z7514 u24 24),(R u71 Z320 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5071 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6056 u85 85),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,Z6805,Z3359,Z3359⟩⟩,⟨⟨Z625,Z4633,(R (R Z7694 u24 24) u28 28),Z625⟩,⟨(R Z1706 u99 99),(R Z5313 u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2664 u99 99),(R (R Z6276 u40 40) u77 77),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3591,Z6895,Z3591,Z3591⟩⟩,⟨⟨Z917,(R (R (R Z4791 u12 12) u76 76) u90 90),Z917,Z917⟩,⟨Z1895,Z5490,Z1895,Z1895⟩,⟨Z2825,(R Z6460 u85 85),Z2825,Z2825⟩,⟨Z3787,(R Z7088 u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4043 u12 12) u76 76),(R (R Z7335 u77 77) u85 85),(R Z162 u12 12)⟩,⟨(R u57 Z1253 57),(R Z4960 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2160,Z5864,Z2160,Z2160⟩,⟨Z3119,(R Z6726 u40 40),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z339 7),Z4362,(R Z7541 u40 40),(R u7 Z339 7)⟩,⟨Z1555,(R Z5117 u84 84),Z1555,Z1555⟩,⟨(R u107 Z2440 107),Z6116,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3425,(R Z6830 u24 24),Z3425,Z3425⟩⟩,⟨⟨Z705,Z4715,(R Z7732 u24 24),Z705⟩,⟨Z1756,(R (R Z5346 u90 90) u114 114),Z1756,Z1756⟩,⟨Z2680,(R (R Z6324 u80 80) u99 99),Z2680,Z2680⟩,⟨Z3635,(R Z6932 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4814 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z5524,Z1931,Z1931⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z6514 u24 24) u40 40),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3835,(R Z7129 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7166 u40 40),(R u65 Z22 65)⟩,⟨(R Z1099 u24 24),(R (R Z4847 u12 12) u76 76),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R Z1975 u110 110),(R Z5592 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2953 121),Z6572,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,(R Z4147 u84 84),(R (R Z7416 u80 80) u99 99),Z268⟩,⟨Z1368,Z5007,Z1368,Z1368⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z5984 u85 85),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u63 Z3231 63),(R Z6754 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z459,Z4443,(R Z7593 u28 28),Z459⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5188 u84 84),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6184,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,Z6855,Z3501,Z3501⟩⟩,⟨⟨Z811,(R (R (R Z4754 u12 12) u76 76) u84 84),(R (R Z7761 u28 28) u40 40),Z811⟩,⟨Z1832,(R Z5399 u90 90),Z1832,Z1832⟩,⟨Z2732,(R Z6382 u40 40),Z2732,Z2732⟩,⟨Z3713,(R Z7018 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z7244 u24 24),(R u1 Z38 1)⟩,⟨Z1128,(R (R Z4885 u12 12) u76 76),Z1128,Z1128⟩,⟨Z2057,(R Z5638 u114 114),Z2057,Z2057⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6628,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4223,(R (R Z7470 u80 80) u99 99),(R u7 Z302 7)⟩,⟨Z1427,(R Z5045 u114 114),Z1427,Z1427⟩,⟨(R u107 Z2276 107),Z6022,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3328,(R Z6785 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z531,Z4539,Z7632,Z531⟩,⟨(R u1 Z1663 1),Z5264,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6232,Z2632,Z2632⟩,⟨Z3534,Z6883,Z3534,Z3534⟩⟩,⟨⟨Z868,(R (R Z4774 u12 12) u76 76),(R Z7835 u40 40),Z868⟩,⟨(R Z1866 u99 99),Z5432,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u62 Z2780 62),Z6428,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3759,(R (R Z7072 u28 28) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4018 u12 12) u76 76),(R (R (R Z7295 u77 77) u80 80) u85 85),(R u65 Z71 65)⟩,⟨Z1222,Z4923,Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R Z5777 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6700,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4291 u90 90) u114 114),(R Z7518 u24 24),(R u71 Z325 71)⟩,⟨(R Z1495 u85 85),(R (R Z5080 u84 84) u90 90),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2342 u110 110),Z6068,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3376,Z6809,Z3376,Z3376⟩⟩,⟨⟨Z657,Z4644,(R Z7703 u24 24),Z657⟩,⟨Z1724,(R (R Z5321 u90 90) u114 114),Z1724,Z1724⟩,⟨Z2668,(R Z6296 u80 80),Z2668,Z2668⟩,⟨Z3596,Z6899,Z3596,Z3596⟩⟩,⟨⟨Z928,(R (R (R Z4795 u12 12) u76 76) u90 90),Z928,Z928⟩,⟨Z1902,(R Z5497 u114 114),Z1902,Z1902⟩,⟨(R u56 Z2831 56),(R (R Z6476 u40 40) u85 85),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3806,Z7094,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4079,(R (R (R Z7348 u24 24) u40 40) u77 77),(R Z166 u12 12)⟩,⟨(R u121 Z1279 121),Z4968,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2166,Z5898,Z2166,Z2166⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6734,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4372,(R Z7550 u99 99),(R u71 Z366 71)⟩,⟨(R u63 Z1568 63),(R Z5123 u84 84),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6128 u24 24),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3441,(R Z6835 u24 24),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R Z7737 u28 28),(R u7 Z714 7)⟩,⟨(R Z1762 u114 114),(R Z5355 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 Z2684 56),(R Z6334 u80 80),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3647,(R (R Z6939 u80 80) u99 99),Z3647,Z3647⟩⟩,⟨⟨Z974,(R (R Z4819 u12 12) u76 76),Z974,Z974⟩,⟨(R Z1947 u40 40),Z5535,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),(R Z6524 u24 24),(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64)⟩,⟨Z3859,(R Z7135 u28 28),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7149,(R u1 Z6 1)⟩,⟨Z1024,(R (R Z4828 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1953,Z5544,Z1953,Z1953⟩,⟨(R u57 Z2939 57),(R Z6534 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4107,(R Z7367 u77 77),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1312 u28 28),Z4975,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2186,Z5942,Z2186,Z2186⟩,⟨(R u126 Z3199 126),Z6739,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4399 u114 114),(R (R Z7568 u28 28) u85 85),(R u1 Z392 1)⟩,⟨Z1582,(R Z5149 u84 84),Z1582,Z1582⟩,⟨Z2488,(R Z6142 u99 99),Z2488,Z2488⟩,⟨Z3452,(R (R Z6841 u28 28) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4740 u12 12) u76 76),(R Z7744 u28 28),(R u7 Z723 7)⟩,⟨Z1788,(R Z5366 u90 90),Z1788,Z1788⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6352,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3663,Z6955,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R Z7184 u77 77),(R u65 Z27 65)⟩,⟨Z1114,(R (R Z4861 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5610,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z6586,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z288,(R (R Z4168 u84 84) u114 114),(R (R Z7440 u24 24) u80 80),Z288⟩,⟨Z1375,(R Z5015 u114 114),Z1375,Z1375⟩,⟨Z2256,Z5996,Z2256,Z2256⟩,⟨(R u126 Z3302 126),Z6760,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4455,(R Z7607 u40 40),(R (R Z487 u76 76) u90 90)⟩,⟨Z1639,(R Z5201 u90 90),Z1639,Z1639⟩,⟨Z2576,Z6198,Z2576,Z2576⟩,⟨Z3515,Z6861,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R Z7777 u40 40) u99 99),(R u1 Z827 1)⟩,⟨(R Z1844 u40 40),(R Z5410 u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2743 u61 61),(R Z6406 u24 24),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3733,(R Z7046 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3994 u12 12) u76 76),(R Z7267 u40 40),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R (R Z4896 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),(R Z5687 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6646 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4239,(R Z7491 u28 28),(R u7 Z309 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5060 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2294 u76 76),Z6030,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3339,Z6793,Z3339,Z3339⟩⟩,⟨⟨Z606,Z4575,(R (R (R Z7647 u28 28) u40 40) u85 85),Z606⟩,⟨(R u1 Z1677 1),Z5290,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2646,(R (R Z6252 u24 24) u77 77),Z2646,Z2646⟩,⟨Z3569,Z6888,Z3569,Z3569⟩⟩,⟨⟨Z882,(R (R Z4782 u12 12) u76 76),Z882,Z882⟩,⟨Z1871,Z5465,Z1871,Z1871⟩,⟨(R u62 Z2789 62),Z6438,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3775,(R Z7080 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4028 u12 12) u76 76) u114 114),(R (R (R Z7302 u40 40) u77 77) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4938 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z5838 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3106,Z6714,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z330 71),(R Z4307 u90 90),(R (R Z7524 u28 28) u99 99),(R u71 Z330 71)⟩,⟨(R u126 Z1535 126),(R (R Z5096 u84 84) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u63 Z2404 63),(R Z6084 u40 40),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3388,Z6814,Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4676 u114 114),(R (R Z7714 u24 24) u99 99),(R (R Z678 u30 30) u46 46)⟩,⟨Z1736,(R Z5333 u90 90),Z1736,Z1736⟩,⟨(R u56 Z2673 56),(R (R Z6308 u24 24) u80 80),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3615,(R Z6919 u77 77),Z3615,Z3615⟩⟩,⟨⟨Z943,(R (R Z4803 u12 12) u76 76),Z943,Z943⟩,⟨Z1919,Z5511,Z1919,Z1919⟩,⟨Z2864,(R (R Z6496 u24 24) u28 28),Z2864,Z2864⟩,⟨Z3827,(R Z7100 u99 99),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R Z7154 u99 99),(R u1 Z15 1)⟩,⟨Z1046,(R (R Z4834 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1962,(R Z5566 u114 114),Z1962,Z1962⟩,⟨(R u57 Z2946 57),(R Z6548 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4124 u84 84),(R (R Z7379 u77 77) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1352,Z4983,Z1352,Z1352⟩,⟨(R u107 Z2219 107),Z5960,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3204 126),Z6744,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4407,(R Z7584 u24 24),(R u65 Z415 65)⟩,⟨(R Z1602 u127 127),(R Z5170 u84 84),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6162,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3458,(R Z6845 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4745 u12 12) u76 76) u114 114),(R (R (R Z7749 u28 28) u40 40) u99 99),(R u71 Z751 71)⟩,⟨Z1818,(R Z5375 u90 90),Z1818,Z1818⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6362 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3672,(R (R Z6985 u24 24) u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3974 u12 12) u76 76),(R Z7200 u80 80),(R u65 Z31 65)⟩,⟨Z1119,(R (R Z4866 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R Z5626 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z6602 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z292,(R Z4184 u84 84),(R (R Z7449 u28 28) u80 80),Z292⟩,⟨Z1384,Z5032,Z1384,Z1384⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6004 u99 99),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3318,(R Z6765 u77 77),Z3318,Z3318⟩⟩,⟨⟨(R Z491 u90 90),Z4506,(R Z7614 u99 99),(R Z491 u90 90)⟩,⟨(R Z1653 u80 80),(R Z5216 u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2585,(R Z6206 u99 99),Z2585,Z2585⟩,⟨Z3522,(R Z6865 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R Z7801 u99 99),(R u65 Z845 65)⟩,⟨Z1858,Z5420,Z1858,Z1858⟩,⟨(R Z2767 u85 85),(R Z6412 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3739,(R Z7059 u77 77),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3998 u12 12) u76 76),(R (R Z7273 u40 40) u99 99),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R Z4908 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u120 120),(R Z5711 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3033 57),Z6660,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4263 u90 90),(R (R Z7507 u40 40) u85 85),(R u7 Z317 7)⟩,⟨Z1461,(R (R Z5067 u84 84) u114 114),Z1461,Z1461⟩,⟨Z2313,(R Z6040 u77 77),Z2313,Z2313⟩,⟨Z3353,Z6797,Z3353,Z3353⟩⟩,⟨⟨Z620,Z4623,(R (R (R Z7690 u24 24) u28 28) u99 99),Z620⟩,⟨(R u65 Z1695 65),(R Z5299 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u99 99),(R (R Z6266 u77 77) u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3575,Z6892,Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4787 u12 12) u76 76) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1888,Z5484,Z1888,Z1888⟩,⟨(R u126 Z2807 126),(R (R Z6450 u24 24) u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3782,(R Z7084 u24 24),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4035 u12 12) u76 76),(R (R Z7315 u40 40) u77 77),Z141⟩,⟨(R u57 Z1242 57),(R (R Z4946 u90 90) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z5853 u114 114),Z2151,Z2151⟩,⟨Z3116,(R Z6721 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z334,(R Z4347 u114 114),(R Z7529 u28 28),Z334⟩,⟨(R u126 Z1546 126),(R Z5111 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2428 107),(R Z6108 u77 77),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3415,(R (R Z6822 u85 85) u99 99),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u110 110),Z4696,(R (R Z7725 u24 24) u40 40),(R (R (R Z702 u77 77) u80 80) u110 110)⟩,⟨Z1749,(R Z5341 u90 90),Z1749,Z1749⟩,⟨(R u56 Z2677 56),(R Z6316 u80 80),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3620,(R Z6926 u77 77),Z3620,Z3620⟩⟩,⟨⟨Z961,(R (R Z4809 u12 12) u76 76),Z961,Z961⟩,⟨Z1923,Z5516,Z1923,Z1923⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6506 u24 24) u99 99),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z3831,(R (R Z7121 u24 24) u99 99),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7163 u40 40),(R u65 Z19 65)⟩,⟨Z1082,(R (R Z4842 u12 12) u76 76),Z1082,Z1082⟩,⟨(R Z1971 u110 110),(R Z5573 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2950 121),(R Z6560 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z247,(R Z4136 u84 84),(R (R Z7404 u80 80) u99 99),Z247⟩,⟨Z1361,Z4989,Z1361,Z1361⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z5972 u80 80),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u63 Z3228 63),(R Z6749 u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4427,(R (R Z7590 u28 28) u99 99),(R u65 Z428 65)⟩,⟨Z1606,(R (R Z5181 u84 84) u114 114),Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R Z6174 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3472,Z6850,Z3472,Z3472⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R Z7753 u28 28) u99 99),(R Z779 u12 12)⟩,⟨Z1826,(R Z5393 u90 90),Z1826,Z1826⟩,⟨Z2726,(R Z6374 u99 99),Z2726,Z2726⟩,⟨Z3707,(R (R Z6996 u28 28) u40 40),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3980 u12 12) u76 76) u84 84),Z7219,Z35⟩,⟨(R Z1125 u85 85),(R (R Z4879 u12 12) u76 76),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2019 71),Z5633,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6616,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,Z4203,(R (R Z7461 u80 80) u99 99),Z296⟩,⟨Z1391,Z5040,Z1391,Z1391⟩,⟨(R u107 Z2271 107),Z6014,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3323,(R (R Z6772 u77 77) u99 99),Z3323,Z3323⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4527,(R Z7623 u40 40),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1657 u80 80),(R Z5241 u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2620,Z6224,Z2620,Z2620⟩,⟨Z3530,(R Z6876 u40 40),Z3530,Z3530⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z4770 u12 12) u76 76),(R Z7822 u99 99),(R Z859 u85 85)⟩,⟨Z1862,Z5427,Z1862,Z1862⟩,⟨Z2772,Z6420,Z2772,Z2772⟩,⟨Z3756,(R Z7068 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4007 u12 12) u76 76),Z7290,(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),(R Z4917 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),Z5772,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6682 u40 40),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4271 u90 90),(R (R Z7515 u24 24) u99 99),(R u71 Z321 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5073 u84 84) u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6058 u24 24),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,(R Z6806 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z652,Z4635,(R (R Z7695 u24 24) u28 28),Z652⟩,⟨Z1712,(R Z5314 u90 90),Z1712,Z1712⟩,⟨(R Z2665 u99 99),(R Z6277 u77 77),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3593,(R Z6896 u40 40),Z3593,Z3593⟩⟩,⟨⟨Z919,(R (R (R Z4792 u12 12) u76 76) u90 90),Z919,Z919⟩,⟨Z1897,Z5492,Z1897,Z1897⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6464 u85 85),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3801,Z7089,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4055,(R (R (R Z7336 u77 77) u85 85) u99 99),(R Z163 u12 12)⟩,⟨(R u121 Z1274 121),Z4961,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),Z5878,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3120,Z6727,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z361 71),Z4363,Z7544,(R u71 Z361 71)⟩,⟨(R u63 Z1557 63),(R Z5119 u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2451 u127 127),Z6118,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,(R Z6831 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z4716,(R Z7733 u28 28),(R u7 Z707 7)⟩,⟨(R Z1759 u114 114),(R Z5347 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2681,(R Z6328 u80 80),Z2681,Z2681⟩,⟨Z3642,(R Z6933 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4815 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1934,Z5525,Z1934,Z1934⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R Z6516 u24 24) u40 40),(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩,⟨Z3837,(R (R Z7130 u28 28) u99 99),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,Z7168,(R u65 Z23 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z4849 u12 12) u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z1976 u110 110),(R Z5602 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2954 121),(R Z6576 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,(R Z4151 u84 84),(R (R Z7418 u40 40) u80 80),Z269⟩,⟨Z1369,Z5008,Z1369,Z1369⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5986 u24 24),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6756,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4446 u114 114),(R Z7594 u28 28),(R Z461 u12 12)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5193 u90 90),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6188 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,(R Z6856 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z7762 u28 28) u40 40),(R u1 Z814 1)⟩,⟨Z1833,(R Z5401 u90 90),Z1833,Z1833⟩,⟨Z2735,Z6386,Z2735,Z2735⟩,⟨Z3715,(R Z7020 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7249 u28 28),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z4887 u12 12) u76 76),Z1129,Z1129⟩,⟨Z2061,(R Z5639 u114 114),Z2061,Z2061⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6632 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4227,(R (R Z7472 u80 80) u99 99),(R u7 Z305 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5047,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2279,Z6024,Z2279,Z2279⟩,⟨Z3331,(R (R Z6786 u80 80) u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u107 Z535 107),Z4547,(R (R (R Z7633 u24 24) u28 28) u85 85),(R u107 Z535 107)⟩,⟨(R u1 Z1666 1),Z5266,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,(R (R Z6236 u77 77) u80 80),Z2635,Z2635⟩,⟨Z3563,Z6884,Z3563,Z3563⟩⟩,⟨⟨Z869,(R (R Z4777 u12 12) u76 76),Z7842,Z869⟩,⟨(R Z1867 u99 99),(R Z5437 u114 114),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 Z2781 62),(R Z6429 u40 40),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3760,(R Z7073 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4019 u12 12) u76 76),(R (R (R Z7297 u28 28) u77 77) u80 80),Z88⟩,⟨(R Z1229 u84 84),Z4927,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5817 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3092 u64 64),Z6708,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4292 u90 90) u114 114),(R Z7520 u24 24),(R u71 Z326 71)⟩,⟨(R (R Z1497 u77 77) u85 85),(R (R Z5081 u84 84) u90 90),(R (R Z1497 u77 77) u85 85),(R (R Z1497 u77 77) u85 85)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6072,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3382,Z6810,Z3382,Z3382⟩⟩,⟨⟨Z663,(R Z4651 u114 114),(R (R Z7705 u24 24) u99 99),Z663⟩,⟨Z1726,(R Z5323 u90 90),Z1726,Z1726⟩,⟨Z2669,(R Z6298 u80 80),Z2669,Z2669⟩,⟨Z3609,Z6900,Z3609,Z3609⟩⟩,⟨⟨Z938,(R (R (R Z4797 u12 12) u76 76) u90 90),Z938,Z938⟩,⟨Z1903,Z5499,Z1903,Z1903⟩,⟨(R u63 Z2836 63),(R Z6480 u85 85),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3808,(R Z7095 u85 85),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4091,(R (R Z7349 u24 24) u77 77),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1280 121),Z4969,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z5906 u85 85),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6735,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4379,(R Z7557 u40 40),(R u71 Z367 71)⟩,⟨(R u63 Z1569 63),(R (R Z5132 u84 84) u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6130 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3443,(R Z6837 u24 24),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4736 u12 12) u76 76),(R Z7739 u28 28),(R u7 Z716 7)⟩,⟨(R Z1763 u114 114),(R Z5356 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 Z2685 56),(R Z6340 u80 80),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3649,(R (R Z6941 u40 40) u80 80),Z3649,Z3649⟩⟩,⟨⟨Z980,(R (R (R Z4820 u12 12) u76 76) u114 114),Z980,Z980⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5536 u114 114),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2933 57),(R Z6526 u24 24),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3860,(R Z7140 u40 40),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7150,(R u1 Z7 1)⟩,⟨Z1025,(R (R Z4830 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1954,(R Z5545 u114 114),Z1954,Z1954⟩,⟨(R u57 Z2940 57),(R Z6538 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z194,Z4115,(R (R Z7370 u77 77) u99 99),Z194⟩,⟨(R Z1313 u30 30),Z4977,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2187 u110 110),Z5950,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3200 126),Z6740,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4400 u114 114),(R (R Z7578 u24 24) u28 28),(R u1 Z398 1)⟩,⟨Z1590,(R Z5150 u84 84),Z1590,Z1590⟩,⟨Z2497,(R Z6144 u99 99),Z2497,Z2497⟩,⟨Z3454,(R Z6842 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4741 u12 12) u76 76),(R Z7745 u28 28),(R u7 Z725 7)⟩,⟨(R Z1789 u43 43),(R (R Z5367 u90 90) u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6356 u85 85),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3665,(R Z6961 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3895 u12 12) u76 76),(R (R Z7192 u28 28) u80 80),(R u65 Z28 65)⟩,⟨Z1115,(R (R (R Z4862 u12 12) u76 76) u114 114),Z1115,Z1115⟩,⟨(R u7 Z1995 7),(R Z5611 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),Z6592,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,(R Z4172 u84 84),(R (R Z7445 u28 28) u80 80),Z289⟩,⟨Z1376,Z5016,Z1376,Z1376⟩,⟨Z2259,Z5998,Z2259,Z2259⟩,⟨(R u126 Z3303 126),Z6761,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4464,Z7609,(R Z488 u76 76)⟩,⟨Z1641,(R (R Z5202 u90 90) u114 114),Z1641,Z1641⟩,⟨Z2581,Z6200,Z2581,Z2581⟩,⟨Z3517,Z6862,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z7789 u40 40),(R u1 Z828 1)⟩,⟨Z1855,(R Z5413 u90 90),Z1855,Z1855⟩,⟨(R Z2744 u61 61),(R Z6408 u24 24),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3735,(R Z7054 u77 77),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3995 u12 12) u76 76),Z7268,(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),(R (R Z4899 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,(R Z5696 u114 114),Z2078,Z2078⟩,⟨(R u57 Z3022 57),(R Z6648 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4247,(R Z7496 u40 40),(R u7 Z312 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5063 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨Z3341,(R Z6794 u85 85),Z3341,Z3341⟩⟩,⟨⟨Z609,Z4582,(R Z7659 u85 85),Z609⟩,⟨(R u1 Z1678 1),(R Z5292 u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2648,(R (R Z6256 u28 28) u77 77),Z2648,Z2648⟩,⟨Z3570,(R Z6889 u85 85),Z3570,Z3570⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4784 u12 12) u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1876,(R Z5467 u114 114),Z1876,Z1876⟩,⟨(R u62 Z2790 62),Z6440,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3776,(R Z7081 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4030 u12 12) u76 76),(R (R Z7303 u77 77) u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4940 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2136,(R Z5839 u114 114),Z2136,Z2136⟩,⟨Z3107,(R Z6715 u77 77),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z331 71),Z4315,(R (R Z7526 u28 28) u40 40),(R u71 Z331 71)⟩,⟨(R u126 Z1536 126),(R Z5102 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u63 Z2415 63),Z6092,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3390,Z6817,Z3390,Z3390⟩⟩,⟨⟨Z695,(R Z4679 u114 114),(R (R Z7715 u24 24) u99 99),Z695⟩,⟨Z1739,(R (R Z5334 u90 90) u114 114),Z1739,Z1739⟩,⟨Z2674,(R (R Z6310 u28 28) u80 80),Z2674,Z2674⟩,⟨Z3616,(R (R Z6922 u28 28) u77 77),Z3616,Z3616⟩⟩,⟨⟨Z954,(R (R Z4805 u12 12) u76 76),Z954,Z954⟩,⟨Z1920,Z5513,Z1920,Z1920⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6500 u24 24),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z3828,(R Z7102 u40 40),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R Z7155 u99 99),(R u1 Z16 1)⟩,⟨Z1047,(R (R Z4836 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1963,Z5567,Z1963,Z1963⟩,⟨(R u57 Z2947 57),(R (R Z6550 u28 28) u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4127 u84 84) u90 90),(R Z7384 u77 77),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1355,Z4984,Z1355,Z1355⟩,⟨(R u107 Z2222 107),Z5962,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3206 126),Z6745,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4408,(R Z7586 u24 24),(R u65 Z421 65)⟩,⟨(R Z1603 u127 127),(R (R Z5172 u84 84) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6164,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3469,(R Z6846 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R (R Z4746 u12 12) u76 76),(R (R Z7750 u28 28) u99 99),(R (R Z754 u77 77) u80 80)⟩,⟨Z1820,(R (R Z5376 u90 90) u114 114),Z1820,Z1820⟩,⟨Z2719,(R Z6364 u28 28),Z2719,Z2719⟩,⟨Z3674,(R Z6988 u24 24),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3975 u12 12) u76 76),(R Z7204 u24 24),(R u65 Z32 65)⟩,⟨Z1121,(R (R Z4876 u12 12) u76 76),Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z5627,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z6604 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,(R Z4191 u90 90),(R (R Z7450 u28 28) u80 80),Z293⟩,⟨Z1388,Z5034,Z1388,Z1388⟩,⟨(R (R Z2267 u12 12) u43 43),Z6008,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3319,(R Z6766 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4508,(R Z7616 u99 99),(R (R Z492 u76 76) u90 90)⟩,⟨Z1654,Z5218,Z1654,Z1654⟩,⟨Z2586,(R Z6208 u99 99),Z2586,Z2586⟩,⟨Z3524,(R Z6868 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z7808 u40 40),(R u65 Z847 65)⟩,⟨Z1859,Z5423,Z1859,Z1859⟩,⟨(R Z2769 u85 85),Z6414,(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3741,(R (R Z7061 u77 77) u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3999 u12 12) u76 76),(R Z7274 u99 99),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R Z4911 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u120 120),(R Z5739 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3046 121),Z6664,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4264 u90 90),(R (R Z7512 u24 24) u28 28),(R u71 Z318 71)⟩,⟨Z1464,(R Z5068 u84 84),Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6044 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,(R Z6799 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z621,(R Z4627 u114 114),(R (R (R Z7692 u24 24) u28 28) u40 40),Z621⟩,⟨(R u65 Z1703 65),(R Z5301 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u99 99),(R (R Z6268 u77 77) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3579,Z6893,Z3579,Z3579⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1893,Z5486,Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R (R Z6452 u24 24) u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3783,(R Z7085 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4036 u12 12) u76 76),(R (R Z7322 u28 28) u77 77),Z157⟩,⟨(R u57 Z1244 57),(R Z4947 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2157 u46 46),(R Z5855 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3117,Z6723,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),(R Z4348 u114 114),(R Z7530 u28 28),(R u7 Z335 7)⟩,⟨Z1553,(R Z5115 u84 84),Z1553,Z1553⟩,⟨(R u107 Z2432 107),(R Z6112 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3422,(R Z6825 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),Z4702,(R Z7727 u24 24),(R (R Z703 u77 77) u110 110)⟩,⟨Z1751,(R Z5342 u90 90),Z1751,Z1751⟩,⟨(R u56 Z2678 56),(R Z6320 u80 80),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3632,(R (R Z6927 u40 40) u77 77),Z3632,Z3632⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4811 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,Z5517,Z1924,Z1924⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6508 u24 24) u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3832,(R (R Z7123 u24 24) u40 40),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7164 u40 40),(R u65 Z20 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z4843 u12 12) u76 76) u114 114),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z1972 u110 110),(R Z5575 u114 114),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2951 121),(R Z6562 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z263,(R Z4139 u84 84),(R (R Z7406 u40 40) u80 80),Z263⟩,⟨(R Z1363 u28 28),Z4994,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2238 107),Z5976,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u63 Z3229 63),Z6751,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z436 u77 77),Z4431,(R Z7591 u28 28),(R Z436 u77 77)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5183 u84 84),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R Z6176 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3498,(R Z6851 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z7755 u28 28),(R Z780 u12 12)⟩,⟨Z1827,(R Z5395 u90 90),Z1827,Z1827⟩,⟨Z2729,(R Z6376 u99 99),Z2729,Z2729⟩,⟨Z3708,(R Z6997 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3983 u12 12) u76 76),(R Z7220 u99 99),(R u1 Z36 1)⟩,⟨(R Z1126 u85 85),(R (R Z4881 u12 12) u76 76),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u71 Z2023 71),Z5634,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6620,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z297,Z4211,(R Z7466 u80 80),Z297⟩,⟨Z1392,(R Z5042 u114 114),Z1392,Z1392⟩,⟨(R u107 Z2273 107),Z6016,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3325,(R Z6775 u77 77),Z3325,Z3325⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4531 u114 114),(R Z7624 u40 40),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1658 u80 80),Z5245,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2623,Z6226,Z2623,Z2623⟩,⟨Z3531,(R Z6877 u40 40),Z3531,Z3531⟩⟩,⟨⟨Z864,(R (R Z4772 u12 12) u76 76),(R (R Z7823 u40 40) u99 99),Z864⟩,⟨Z1863,Z5429,Z1863,Z1863⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6422 u99 99),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3757,(R Z7069 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4010 u12 12) u76 76),(R (R Z7293 u77 77) u80 80),(R u65 Z69 65)⟩,⟨(R Z1177 u85 85),(R Z4919 u84 84),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5774 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),(R Z6688 u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4275 u90 90),(R Z7516 u24 24),(R u71 Z322 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5075 u84 84) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R Z6060 u24 24),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,(R Z6807 u24 24),Z3373,Z3373⟩⟩,⟨⟨Z653,Z4636,(R (R Z7700 u24 24) u40 40),Z653⟩,⟨Z1713,(R Z5319 u90 90),Z1713,Z1713⟩,⟨Z2666,(R Z6284 u77 77),Z2666,Z2666⟩,⟨Z3594,Z6897,Z3594,Z3594⟩⟩,⟨⟨Z922,(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),Z922,Z922⟩,⟨Z1898,(R Z5494 u114 114),Z1898,Z1898⟩,⟨(R u56 Z2828 56),(R (R Z6468 u85 85) u99 99),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3803,(R Z7090 u40 40),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z164,Z4067,(R (R (R Z7338 u40 40) u77 77) u85 85),Z164⟩,⟨(R u121 Z1276 121),Z4964,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u46 46),Z5886,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3121,(R Z6732 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z363 71),Z4364,(R (R Z7547 u40 40) u99 99),(R u71 Z363 71)⟩,⟨(R u63 Z1560 63),(R Z5120 u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,⟨Z3428,(R (R Z6832 u24 24) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z7734 u28 28) u99 99),(R u7 Z710 7)⟩,⟨Z1760,(R Z5350 u90 90),Z1760,Z1760⟩,⟨Z2682,(R (R Z6330 u40 40) u80 80),Z2682,Z2682⟩,⟨Z3644,(R (R Z6936 u28 28) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z969,(R (R Z4816 u12 12) u76 76),Z969,Z969⟩,⟨Z1943,(R Z5526 u114 114),Z1943,Z1943⟩,⟨(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R Z6518 u24 24),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64)⟩,⟨Z3854,(R Z7131 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R (R Z7176 u77 77) u85 85),(R u65 Z24 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z4853 u12 12) u76 76) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,Z5603,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6580,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R Z4159 u84 84),(R Z7419 u80 80),Z270⟩,⟨Z1370,Z5010,Z1370,Z1370⟩,⟨Z2242,(R Z5988 u24 24),Z2242,Z2242⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6757 u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4447 u114 114),(R Z7595 u28 28),(R Z462 u12 12)⟩,⟨Z1633,(R Z5195 u90 90),Z1633,Z1633⟩,⟨(R u121 Z2550 121),(R Z6192 u24 24),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3505,Z6857,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z7764 u28 28),(R u1 Z817 1)⟩,⟨Z1834,(R (R Z5403 u90 90) u114 114),Z1834,Z1834⟩,⟨Z2738,Z6392,Z2738,Z2738⟩,⟨Z3725,(R Z7029 u40 40),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R Z7252 u28 28) u40 40),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,(R Z5641 u114 114),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6636 u40 40) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4231 u114 114),(R (R Z7479 u40 40) u80 80),(R u7 Z306 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5049,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2280,Z6026,Z2280,Z2280⟩,⟨Z3333,(R (R Z6788 u40 40) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u107 Z538 107),Z4548,(R (R (R Z7636 u24 24) u85 85) u99 99),(R u107 Z538 107)⟩,⟨(R u1 Z1672 1),(R Z5271 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z6240 u77 77),Z2640,Z2640⟩,⟨Z3564,(R Z6885 u77 77),Z3564,Z3564⟩⟩,⟨⟨Z875,(R (R (R Z4778 u12 12) u76 76) u114 114),(R Z7843 u40 40),Z875⟩,⟨(R Z1868 u99 99),Z5439,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6432 u40 40),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3762,(R (R Z7075 u80 80) u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4022 u12 12) u76 76),(R (R Z7298 u77 77) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4929,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5824 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6710,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4296 u90 90),(R Z7521 u24 24),(R u71 Z327 71)⟩,⟨(R (R Z1498 u77 77) u85 85),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6074 u99 99),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3384,(R Z6811 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4659,(R Z7708 u24 24),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,(R Z5325 u90 90),Z1729,Z1729⟩,⟨Z2670,(R Z6300 u80 80),Z2670,Z2670⟩,⟨Z3610,Z6909,Z3610,Z3610⟩⟩,⟨⟨Z940,(R (R Z4799 u12 12) u76 76),Z940,Z940⟩,⟨Z1905,Z5504,Z1905,Z1905⟩,⟨(R u63 Z2839 63),(R Z6484 u85 85),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3809,(R Z7096 u24 24),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4092,(R (R Z7354 u28 28) u77 77),(R Z189 u76 76)⟩,⟨(R Z1282 u90 90),Z4971,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2177,Z5918,Z2177,Z2177⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6736 u85 85),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4383,(R Z7558 u40 40),(R u71 Z370 71)⟩,⟨Z1574,(R Z5133 u84 84),Z1574,Z1574⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6132 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3445,(R Z6838 u24 24),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4737 u12 12) u76 76),(R (R Z7741 u28 28) u99 99),(R u7 Z719 7)⟩,⟨(R Z1764 u114 114),(R (R Z5357 u90 90) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2686,(R Z6342 u80 80),Z2686,Z2686⟩,⟨Z3651,(R Z6942 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z986,(R (R Z4821 u12 12) u76 76),Z986,Z986⟩,⟨(R Z1949 u46 46),Z5537,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2935 57),(R Z6528 u24 24),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3861,(R Z7145 u99 99),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34345 ok34345)
