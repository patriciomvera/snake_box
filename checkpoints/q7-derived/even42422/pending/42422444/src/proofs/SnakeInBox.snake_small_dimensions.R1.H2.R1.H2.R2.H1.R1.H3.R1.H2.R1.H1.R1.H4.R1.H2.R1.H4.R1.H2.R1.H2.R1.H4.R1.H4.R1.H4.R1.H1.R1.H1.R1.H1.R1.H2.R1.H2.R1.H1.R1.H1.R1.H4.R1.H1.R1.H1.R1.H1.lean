import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s31789 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457393) (lf 104465953243198) (lf 155653)) (node (lf 59926403964941) (lf 13690830876) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301387) (lf 9150503904843137646664) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315726385) (lf 138003608223814) (lf 7315726385) (lf 7315726385))) (node (node (lf 900799099506311300) (lf 123151744991243) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638307581975) (lf 126455380754476) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 1130514566271811592) (lf 1728659) (lf 1728659)) (node (lf 2056379) (lf 882780299661443080) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 1008906378532012043) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 128657491050586) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 1130534358420930582) (lf 6510338079) (lf 6510338079)) (node (lf 3227927) (lf 693635712381304852) (lf 3227927) (lf 3227927))) (node (node (lf 156132597465100) (lf 229400) (lf 156132597465100) (lf 156132597465100)) (node (lf 12027736546106338197510) (lf 136347495727156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032805) (lf 111058526748714) (lf 8121032805) (lf 8121032805)) (node (lf 3440961) (lf 855768597501820954) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138823) (lf 3375485) (lf 909831583300108350) (lf 1138823)) (node (lf 8707709976289488437388) (lf 116553870114844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 1053954470105088076) (lf 5436465227) (lf 5436465227)) (node (lf 13651122103079349665842) (lf 1103512764549021776) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81000833945388945089052676) (lf 13422911560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802505322647) (lf 109963377180726) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716375) (lf 1130494775330652172) (lf 16577716375) (lf 16577716375)) (node (lf 9445858999802391134396) (lf 7010429357724455305228) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 15944596496403) (lf 1116994971498381370) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953526449) (lf 8633913990591875072044) (lf 12953526449) (lf 12953526449)) (node (lf 141302345490641) (lf 1130494776941264932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490077) (lf 101165002440724) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 13690830872) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 9150539923744552026166) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164705535475786) (lf 1103492971191943216) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3244363) (lf 101166076330020) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 9328361496) (lf 8560226109981379395658) (lf 1409392645)) (node (lf 16040452263) (lf 954868679756480540) (lf 16040452263) (lf 16040452263)) (node (lf 1071978771065200842) (lf 1117021358502264932) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9224480056518695862450) (lf 666607516339306504) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385055) (lf 16643981319) (lf 385055) (lf 385055)) (node (lf 1414164371814629418) (lf 126456320278586) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426767385) (lf 1103512759985618956) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 7453223273088327909388) (lf 3252619) (lf 3252619))) (node (node (lf 14228299908) (lf 112159514984524) (lf 14228299908) (lf 14228299908)) (node (lf 15235375299) (lf 1053936877919043628) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 1103512761596231716) (lf 15772442787) (lf 15772442787)) (node (lf 3375405) (lf 828747003898052630) (lf 3375405) (lf 3375405))) (node (node (lf 94569074278532) (lf 119852807651352) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 8633941019886220738618) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 134704134553680) (lf 7315742765) (lf 7315742765)) (node (lf 3359067) (lf 999900283486847014) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 94560953008139) (lf 1105927) (lf 1105927)) (node (lf 3557187619) (lf 123152013983772) (lf 3557187619) (lf 3557187619)) (node (lf 8265082710607389065360) (lf 1103472077786349576) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040055) (lf 7674593206973476683784) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 94564711235595) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244511) (lf 136352864600136) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066907) (lf 1130517865612050452) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 76971720097804) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 1008926172627337306) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853765) (lf 105559827677236) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643239) (lf 1130514568285077542) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359031) (lf 7674755344256643710998) (lf 3359031) (lf 3359031))) (node (node (lf 819750800901554310) (lf 1008922871206674456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 8633977051981774651456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 909359) (lf 1130534361105285182) (lf 909359) (lf 909359)) (node (lf 3391845) (lf 12348751914) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 1044939579503476798) (lf 155659)) (node (lf 11068532859376786292748) (lf 819228) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 112713566560397) (lf 981894676641169480) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260479536) (lf 936859781019861066) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 106507) (lf 128649974218763) (lf 106507) (lf 106507)) (node (lf 11437512780695877238806) (lf 12482723892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063486623812) (lf 137997836812296) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056413) (lf 1044909887320539144) (lf 2056413) (lf 2056413))) (node (node (lf 5570256915) (lf 1116992772206690358) (lf 5570256915) (lf 5570256915)) (node (lf 21475369008) (lf 15435874404) (lf 21475369008) (lf 21475369008)) (node (lf 15101321435) (lf 137999044395034) (lf 15101321435) (lf 15101321435)) (node (lf 3408153) (lf 828753600833699860) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 116553869918232) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 837769592960401462) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 16845045802) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 909811793030365210) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3473789) (lf 936856480001867844) (lf 1204363)) (node (lf 4228259887) (lf 136347495333916) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 8634058127770183745620) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 138004682096728) (lf 2007251) (lf 2007251))) (node (node (lf 112711552868493) (lf 14227767307) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16510501014) (lf 138001058463756) (lf 16510501014) (lf 16510501014)) (node (lf 210014640652382) (lf 7674512144379207122956) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 46732801155093) (lf 1008911876090232843) (lf 46732801155093) (lf 46732801155093)) (node (lf 9445602264933595545776) (lf 9150449846254446313516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821457) (lf 1130500274499485732) (lf 17248821457) (lf 17248821457)) (node (lf 3309861) (lf 7453340371076686266388) (lf 3309861) (lf 3309861))) (node (node (lf 6644129827) (lf 819224) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874249) (lf 9150566945342316298294) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407546245347) (lf 134701986283568) (lf 131407546245347) (lf 131407546245347)) (node (lf 3490125) (lf 90165859631140) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 9328558104) (lf 1071971067906162768) (lf 4630683653)) (node (lf 4362477613) (lf 109957874253852) (lf 4362477613) (lf 4362477613)) (node (lf 5436465225) (lf 16845283398) (lf 5436465225) (lf 5436465225)) (node (lf 958549) (lf 675614715594063880) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 94567328546860) (lf 1187979) (lf 1187979)) (node (lf 105016045559963) (lf 112163071557696) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297449857048) (lf 134700106858516) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3350935) (lf 101164465340428) (lf 3350935) (lf 3350935))) (node (node (lf 10256632912558071889926) (lf 981901276059746388) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 46734412161093) (lf 981884780365135924) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 1103478676869480486) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506477) (lf 828753600967917590) (lf 3506477) (lf 3506477))) (node (node (lf 94569074278532) (lf 100062269456408) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 8486403096093294919738) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 134705745166440) (lf 7315693645) (lf 7315693645)) (node (lf 3490139) (lf 909818389160575014) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 9328558108) (lf 581639) (lf 581639)) (node (lf 3959840787) (lf 136347495727132) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229187940496) (lf 137997836435464) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023607) (lf 792708307113869320) (lf 2023607) (lf 2023607))) (node (node (lf 5436219409) (lf 105557411659787) (lf 5436219409) (lf 5436219409)) (node (lf 4362592287) (lf 13691027532) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956933029675162) (lf 1130534358286712852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 936825694213242892) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 1053962168901124186) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 918844288368394372) (lf 1117002666804314164) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1108016365787996386) (lf 137999850078246) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391803) (lf 7453223280784909303834) (lf 3391803) (lf 3391803))) (node (node (lf 8486322024707295297670) (lf 1117009263874179096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 954868680830386240) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 1130517868833275972) (lf 131407411994799) (lf 131407411994799)) (node (lf 3539301) (lf 936859778536783914) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 130854232637510) (lf 548883)) (node (lf 130304007577741) (lf 837764092583575580) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 9150593976835685220424) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 138002265997386) (lf 958563) (lf 958563))) (node (node (lf 1155211) (lf 11543830572) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 14227767348) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 1130531058946473992) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 1044909887320686600) (lf 2105565) (lf 2105565))) (node (node (lf 14161191059) (lf 954865384644313146) (lf 14161191059) (lf 14161191059)) (node (lf 12953575609) (lf 136354877866086) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 1130511268944838682) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 909808493555695636) (lf 3195163) (lf 3195163))) (node (node (lf 1573008) (lf 128649974218776) (lf 1573008) (lf 1573008)) (node (lf 44535120453641) (lf 900819987743703094) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093896) (lf 138004682096682) (lf 136355080093896) (lf 136355080093896)) (node (lf 3162439) (lf 7453232293481722200100) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3383707) (lf 8560226106682844512324) (lf 1597587)) (node (lf 7449468971) (lf 1116992771199516700) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1008926170010091610) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 1130534363923857512) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 1106020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136352328261814) (lf 136351656640566) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 1103492968776024076) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 8781316788803793485836) (lf 17249018081) (lf 17249018081))) (node (node (lf 83418980732527781374738436) (lf 1116998270033264704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5570601027) (lf 9150503889449974857772) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 1103489671851704356) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 936830091722801172) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 900814488306286616) (lf 12013854883) (lf 12013854883)) (node (lf 128106595131529) (lf 1035927976699265078) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764565946594) (lf 1103512762401538096) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3391829) (lf 828759099599880230) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 116557561364504) (lf 11074084997) (lf 11074084997)) (node (lf 864788446912544912) (lf 981901273039798300) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 138004682154094) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 828747002958528520) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 900814492802809900) (lf 1433739) (lf 1433739)) (node (lf 1126003273486450842) (lf 126456722931776) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 50033349713947) (lf 134702523645972) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 792710506137124876) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 1008922874092453972) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926090784102505085681668) (lf 954865381221548084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 138001058676774) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 792716003695263766) (lf 3244337) (lf 3244337))) (node (node (lf 10846928735012479320070) (lf 105559827677208) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206509478091) (lf 8043735281518988918842) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726061) (lf 138001460543550) (lf 15906726061) (lf 15906726061)) (node (lf 3318163) (lf 909818390100131878) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 105557411463179) (lf 1122313) (lf 1122313)) (node (lf 12550824099) (lf 102266124582956) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 138001058430984) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583256) (lf 909828288926007304) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14026940557) (lf 119856096297012) (lf 14026940557) (lf 14026940557)) (node (lf 106115691405495) (lf 119860995244116) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305051) (lf 138001058545686) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 6051207677487115059220) (lf 3260687) (lf 3260687))) (node (node (lf 119859250946186) (lf 1053965465221333003) (lf 119859250946186) (lf 119859250946186)) (node (lf 43435608825923) (lf 1008922871206674484) (lf 43435608825923) (lf 43435608825923)) (node (lf 1108016365787996326) (lf 134701985955882) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3522875) (lf 101165404864538) (lf 3522875) (lf 3522875))) (node (node (lf 90067113590792198824411146) (lf 126450683117592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162629) (lf 8486484164185122619456) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344681134) (lf 1103509465208782916) (lf 131407344681134) (lf 131407344681134)) (node (lf 3359083) (lf 7453340386469849055280) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1044949475108126800) (lf 1138821)) (node (lf 1062952877965025444) (lf 100059182432284) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8707854109071898132620) (lf 981896875664425036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 1130534361910591562) (lf 974899) (lf 974899))) (node (node (lf 24740957921293) (lf 12214919222) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669479) (lf 15435874356) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 1130484879725854732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007229) (lf 6124985642184786214924) (lf 2007229) (lf 2007229))) (node (node (lf 12013756563) (lf 1053944574500093959) (lf 12013756563) (lf 12013756563)) (node (lf 17248559295) (lf 819749696892747820) (lf 17248559295) (lf 17248559295)) (node (lf 193520556818512) (lf 137999044771866) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375389) (lf 7674638249566820237332) (lf 3375389) (lf 3375389))) (node (node (lf 15033958544) (lf 12214255640) (lf 15033958544) (lf 15033958544)) (node (lf 48933703852101) (lf 8633995060882726027318) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930564976683) (lf 1130511270421233712) (lf 59930564976683) (lf 59930564976683)) (node (lf 3293511) (lf 792723699068698660) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3506559) (lf 114355115524166) (lf 872488965)) (node (lf 11879702695) (lf 102261292744732) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 1035951066443448416) (lf 16040730831) (lf 16040730831)) (node (lf 2056371) (lf 6051198663690790535176) (lf 2056371) (lf 2056371))) (node (node (lf 139271) (lf 15435874315) (lf 139271) (lf 139271)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 134699570364428) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 693631311247785996) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 954875280517398604) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624713411) (lf 981879283478380588) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 1103496268921569316) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 909808494495481876) (lf 3195179) (lf 3195179))) (node (node (lf 55528894341157) (lf 100059182432280) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044949476249731208) (lf 7379562422871689527354) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 16845832262) (lf 1941613) (lf 1941613)) (node (lf 3178841) (lf 101166210400294) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 128652189450264) (lf 13221601413) (lf 13221601413)) (node (lf 105564995944592) (lf 1117009263874179100) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556937) (lf 1130484879457419272) (lf 123709085556937) (lf 123709085556937)) (node (lf 974951) (lf 6493992579054663139336) (lf 974951) (lf 974951))) (node (node (lf 1695919) (lf 981879282806915083) (lf 1695919) (lf 1695919)) (node (lf 12953559213) (lf 116561655005256) (lf 12953559213) (lf 12953559213)) (node (lf 1558295504352788506) (lf 134700107087892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 7453340366678639755276) (lf 3227913) (lf 3227913))) (node (node (lf 1261056275853262868) (lf 1053958870366240852) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 117111478853827) (lf 1116994970222805044) (lf 117111478853827) (lf 117111478853827)) (node (lf 56631493189671) (lf 134701315047462) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424565) (lf 855766398478565398) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120685952352403462) (lf 109957874253848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 8634058113476532584506) (lf 129207314800843) (lf 129207314800843)) (node (lf 909419) (lf 138001460691006) (lf 909419) (lf 909419)) (node (lf 3490145) (lf 8560226090190170095654) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205143286557491204) (lf 116553869918219) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1387172460461703188) (lf 116559775957036) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14295916739) (lf 1130511267736879112) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360888) (lf 7453340364479616499720) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1450129) (lf 837769595577647158) (lf 1450129) (lf 1450129)) (node (lf 105565935583414) (lf 128657088397396) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305037) (lf 1103496267982045206) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 675621313871790100) (lf 3195157) (lf 3195157))) (node (node (lf 1279038238836817932) (lf 136348770959460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027628456416746422278) (lf 119853479051316) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755045) (lf 134703328297002) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309887) (lf 909828290133966874) (lf 3309887) (lf 3309887))) (node (node (lf 1417261) (lf 12214255644) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 8634085138372831739968) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449976913) (lf 134704133701702) (lf 7449976913) (lf 7449976913)) (node (lf 3539307) (lf 909823887658270768) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 909831590682116158) (lf 286725)) (node (lf 26941055082509) (lf 14227767324) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 8265096218100487585864) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315529777) (lf 134705744511046) (lf 7315529777) (lf 7315529777))) (node (node (lf 109960827576454) (lf 123154631229468) (lf 109960827576454) (lf 109960827576454)) (node (lf 65425170161703) (lf 128654404042796) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 1103496267042521096) (lf 1744981) (lf 1744981)) (node (lf 25502318700) (lf 8560172030501967134728) (lf 25502318700) (lf 25502318700))) (node (node (lf 1812111379) (lf 1008906381418037302) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028272) (lf 136354072559706) (lf 175926223028272) (lf 175926223028272)) (node (lf 6376087631) (lf 1130493676758532122) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 6493992585651732906004) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 3489890328) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 1117019159478976564) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 134703730999338) (lf 7047258185) (lf 7047258185)) (node (lf 3473729) (lf 909811792090808346) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204359) (lf 3391869) (lf 909831584239665214) (lf 1204359)) (node (lf 1433647) (lf 119852807651356) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1117004865827799116) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1130534362313244752) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017446539126980612) (lf 13690830855) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 112162400469046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16510599378) (lf 137998104870924) (lf 16510599378) (lf 16510599378)) (node (lf 7986864191) (lf 7231790286609372577804) (lf 7986864191) (lf 7986864191))) (node (node (lf 29139004465171) (lf 918839882200645643) (lf 29139004465171) (lf 29139004465171)) (node (lf 141300197695665) (lf 9150422824656682041388) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321425) (lf 134701180600356) (lf 15101321425) (lf 15101321425)) (node (lf 3522845) (lf 909828289731313684) (lf 3522845) (lf 3522845))) (node (node (lf 3422871587) (lf 14227767320) (lf 3422871587) (lf 3422871587)) (node (lf 57729259970569) (lf 981884781036519478) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164705535475754) (lf 1130514568956166192) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3293515) (lf 1044936279626416164) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 1105944) (lf 1071967769371279434) (lf 2483134469)) (node (lf 16040583343) (lf 981890277923356700) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 9150639029324633423974) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 7453151213295266594824) (lf 2007157) (lf 2007157))) (node (node (lf 647199) (lf 16644104312) (lf 647199) (lf 647199)) (node (lf 1414164371814629402) (lf 128655343566906) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691792317210304249880) (lf 1130534357749841932) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260675) (lf 828753600296828940) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1053954470104891403) (lf 1237015) (lf 1237015)) (node (lf 1017928978064244931) (lf 1116987273641754668) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1053968771877191842) (lf 1130534359360454692) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3391789) (lf 7453178242589612261398) (lf 3391789) (lf 3391789))) (node (node (lf 11544076450) (lf 6711312408) (lf 11544076450) (lf 11544076450)) (node (lf 58829979639883) (lf 9150449853951027707962) (lf 58829979639883) (lf 58829979639883)) (node (lf 893029) (lf 138002669437008) (lf 893029) (lf 893029)) (node (lf 3391835) (lf 1044936279760633894) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 94567328481308) (lf 73735) (lf 73735)) (node (lf 3557187603) (lf 1117015860944044060) (lf 3557187603) (lf 3557187603)) (node (lf 941365585509941392) (lf 1130493675550572552) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 909801896485928968) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 1053936880133685292) (lf 5435957261) (lf 5435957261)) (node (lf 4362592315) (lf 116561923440716) (lf 4362592315) (lf 4362592315)) (node (lf 122610245001371) (lf 1130525562193559572) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 999876089399001100) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 119853479051275) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289221) (lf 1035933474257109044) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 1103496269055787046) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424567) (lf 909809594007109654) (lf 3424567) (lf 3424567))) (node (node (lf 1035923583015338118) (lf 116554944118808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456714) (lf 8043699256020504772672) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449960551) (lf 134703328313412) (lf 7449960551) (lf 7449960551)) (node (lf 3424613) (lf 909831583300042794) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 114361557975110) (lf 286731)) (node (lf 11068532857727317475340) (lf 15435874332) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793849485) (lf 8486484168583169130568) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657385143260282928) (lf 1103496271471706186) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 221195) (lf 128652189450268) (lf 221195) (lf 221195)) (node (lf 105015777091763) (lf 12885426228) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308436063486623764) (lf 1103503963624030216) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056381) (lf 936823495189987336) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 1116992772475125814) (lf 10134659219) (lf 10134659219)) (node (lf 106115691421881) (lf 15704342628) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195727) (lf 1130500273828397082) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490073) (lf 7453232284685629177876) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 119852807454744) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 9150422830154240180278) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 138003608223786) (lf 136355080093896) (lf 136355080093896)) (node (lf 3178821) (lf 936833390794637338) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3506557) (lf 107758045675588) (lf 1335435)) (node (lf 7449485359) (lf 837769590141796380) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 9150566961834990714964) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 1103509466953613406) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 14630469643) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 12214632502) (lf 136902151184567) (lf 136902151184567)) (node (lf 16510599318) (lf 1130507969470382092) (lf 16510599318) (lf 16510599318)) (node (lf 210014640652350) (lf 666609716570521612) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 29139004465157) (lf 105559827677195) (lf 29139004465157) (lf 29139004465157)) (node (lf 1597507) (lf 7822320301741961707564) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 134702523777060) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 855765298966937620) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 15435874328) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745161) (lf 1008906378800791606) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407546245323) (lf 138000521166896) (lf 131407546245323) (lf 131407546245323)) (node (lf 3178833) (lf 8560226089090658467876) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 105557411430411) (lf 8781695128555888640080) (lf 4630814725)) (node (lf 11215908654132681342992) (lf 1117002666804314140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 138002266234954) (lf 53331750395977) (lf 53331750395977)) (node (lf 958517) (lf 7453160220494521352200) (lf 958517) (lf 958517))) (node (node (lf 1187975) (lf 819749699509993516) (lf 1187975) (lf 1187975)) (node (lf 1126004373065261234) (lf 116561118134336) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1794139) (lf 137998641741844) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 909804095509184524) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 981901276328181844) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55530505183301) (lf 100062269456436) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 1130500274633703462) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 7453232285785140805654) (lf 3522861) (lf 3522861))) (node (node (lf 11544076420) (lf 1053942375476805656) (lf 11544076420) (lf 11544076420)) (node (lf 99740291233317385855918090) (lf 9150485882748046737466) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693613) (lf 138004682702958) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 936839987327451174) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 100059182235659) (lf 1122439) (lf 1122439)) (node (lf 12550856883) (lf 1117021358502264860) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 1103478674856214536) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 8781442887394336833544) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 112155286732811) (lf 9731940489) (lf 9731940489)) (node (lf 4228341815) (lf 126457528238156) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 1130488178931875862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 8560226075896518934540) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 1117012563684425818) (lf 120409073868947) (lf 120409073868947)) (node (lf 954873085387358340) (lf 112156897542196) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266394278) (lf 1130525563401519142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 8560027925209495666714) (lf 3440955) (lf 3440955))) (node (node (lf 58827831877675) (lf 119853479051288) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 8634031095177303195712) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877774) (lf 134703328460868) (lf 131407344877774) (lf 131407344877774)) (node (lf 3359079) (lf 111056580591658) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 936859785516154954) (lf 548899)) (node (lf 103915460010125) (lf 918828887084204060) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 1117002666804543560) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 1130525565817438282) (lf 958547) (lf 958547))) (node (node (lf 1269899) (lf 11543085067) (lf 1269899) (lf 1269899)) (node (lf 105015777091735) (lf 14630469684) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 1103512759717183496) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105533) (lf 5534689831825006821388) (lf 2105533) (lf 2105533))) (node (node (lf 10403111059) (lf 981886982408585274) (lf 10403111059) (lf 10403111059)) (node (lf 141300197744825) (lf 136355146301546) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018385) (lf 137999044624410) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 828759098391920660) (lf 3244315) (lf 3244315))) (node (node (lf 1835152) (lf 136347495137304) (lf 1835152) (lf 1835152)) (node (lf 57730333745223) (lf 8633977046484216512566) (lf 57730333745223) (lf 57730333745223)) (node (lf 16644907208) (lf 138001058758704) (lf 16644907208) (lf 16644907208)) (node (lf 3211591) (lf 90164651442212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3408255) (lf 1044942872669519940) (lf 1597603)) (node (lf 4228243495) (lf 864793387331960860) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1035947767908565082) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603))) (node (node (lf 918828891648401546) (lf 819211) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16644513974) (lf 105565599039546) (lf 16644513974) (lf 16644513974)) (node (lf 53332287332377) (lf 1130514566540247052) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018049) (lf 675616914617319436) (lf 17249018049) (lf 17249018049))) (node (node (lf 83418980840614172431630340) (lf 1053952271081603083) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 5033746499) (lf 8043735273822407524396) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 134701180829732) (lf 6778806339) (lf 6778806339)) (node (lf 3309863) (lf 81369766608916) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 954857684640038936) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 1053942375477182518) (lf 128107132035209) (lf 128107132035209)) (node (lf 1126030764565946570) (lf 1130534360165761072) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3424597) (lf 7453277330577507614758) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 119856096296984) (lf 13221568645) (lf 13221568645)) (node (lf 105564995961004) (lf 116554944118812) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553310987325458780586000) (lf 1103458883646619656) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991351) (lf 693629114103578632) (lf 991351) (lf 991351))) (node (node (lf 1695883) (lf 918828891312324652) (lf 1695883) (lf 1695883)) (node (lf 1126004372998078618) (lf 128655746220096) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558297154224275530) (lf 138001058529300) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 882806691430170636) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 116554944118795) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681079912863791333380) (lf 981886979388424244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 1130507971215212582) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 909828289865531414) (lf 3309873) (lf 3309873))) (node (node (lf 10847144907794593103878) (lf 1053947873035026456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 9150539925943575281722) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 1130514569895690302) (lf 15906480301) (lf 15906480301)) (node (lf 3342687) (lf 8191264187117543702566) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9739988966106397196292) (lf 112155286536203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550824083) (lf 105564659515436) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 1103486371437723656) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988130267224) (lf 936849886690279432) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187977) (lf 123154631229492) (lf 1187977) (lf 1187977)) (node (lf 106115691405487) (lf 123159530176596) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 1130507970141470742) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 675621310784782356) (lf 3293455) (lf 3293455))) (node (node (lf 981886983751221386) (lf 1053965467436007520) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56629748359235) (lf 116554944118836) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720846502) (lf 138000520839210) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211583) (lf 909811792090578970) (lf 3211583) (lf 3211583))) (node (node (lf 90068884478223274941366282) (lf 136347495727128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 8634058116775067467840) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 1103512763743715396) (lf 131407076245678) (lf 131407076245678)) (node (lf 3391851) (lf 855780692129726512) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 127555697705048) (lf 1204357)) (node (lf 1062946280693858444) (lf 102258474123292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 9150566957436944203852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 134704133767248) (lf 811091) (lf 811091))) (node (node (lf 24740957888517) (lf 12482723847) (lf 24740957888517) (lf 24740957888517)) (node (lf 135802102669463) (lf 15704342580) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 1130488178260787212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 666609713483513868) (lf 1941725) (lf 1941725))) (node (node (lf 14161240211) (lf 1053944574500093963) (lf 14161240211) (lf 14161240211)) (node (lf 106115557171377) (lf 9150404810258172526636) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556769360) (lf 1130525562596212762) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391773) (lf 792714904183635988) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 12482723864) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 8043735279319965663286) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076801067) (lf 134701986136112) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342663) (lf 7674638258362913259556) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1044949469739221062) (lf 1409359877)) (node (lf 12819243183) (lf 1116994970222805020) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1117015860944076896) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 828743704423596040) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 15436177510) (lf 253969) (lf 253969)) (node (lf 34638576115739) (lf 119859250413626) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769417) (lf 137998105247756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 828747003226963980) (lf 3187075) (lf 3187075))) (node (node (lf 14228299922) (lf 981896878281670732) (lf 14228299922) (lf 14228299922)) (node (lf 14161584323) (lf 9150566939844758159404) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1130517866685792292) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 936830092259754004) (lf 3244331) (lf 3244331))) (node (node (lf 55528894275589) (lf 102258474123288) (lf 55528894275589) (lf 55528894275589)) (node (lf 127556839309448) (lf 7527136375461634375738) (lf 127556839309448) (lf 127556839309448)) (node (lf 893035) (lf 111063023394890) (lf 893035) (lf 893035)) (node (lf 3227993) (lf 909828290939273254) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074183301) (lf 229383) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 119853479051292) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 1103464381204840456) (lf 114912724066449) (lf 114912724066449)) (node (lf 974903) (lf 828753600028393480) (lf 974903) (lf 974903))) (node (node (lf 927837190414745734) (lf 981879286095626284) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105565801365676) (lf 13422592072) (lf 105565801365676) (lf 105565801365676)) (node (lf 122610379350219) (lf 137998641971220) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 855760900920426508) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 900825483422728244) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 137999849930790) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473717) (lf 882787995034877974) (lf 3473717) (lf 3473717))) (node (node (lf 127005338427555) (lf 1117002666804314136) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314768067) (lf 9150566947541339553850) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960527) (lf 1130525565012131902) (lf 7449960527) (lf 7449960527)) (node (lf 3514795) (lf 96761721258026) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143287027277830) (lf 116557561364508) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11363716796102272647188) (lf 119858310889516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14295916691) (lf 134699301781512) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 8781505937789120135176) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1712273) (lf 918834388870463542) (lf 1712273) (lf 1712273)) (node (lf 105565935583406) (lf 136353669906516) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832804045) (lf 1130517865746268182) (lf 14832804045) (lf 14832804045)) (node (lf 3326229) (lf 6125012668180596998164) (lf 3326229) (lf 3326229))) (node (node (lf 156132597514260) (lf 1117019160485757030) (lf 156132597514260) (lf 156132597514260)) (node (lf 98531217785703672605851654) (lf 1035947767908483124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 138001863180330) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 936849887898239002) (lf 3350935) (lf 3350935))) (node (node (lf 26941055131685) (lf 12482723868) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386380) (lf 1053947873035321408) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449976881) (lf 138002668585030) (lf 7449976881) (lf 7449976881)) (node (lf 3285391) (lf 936845485422542896) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 936853188446388286) (lf 548869)) (node (lf 59926672416781) (lf 14630469660) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 954873078876897352) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047094321) (lf 134706147213382) (lf 7047094321) (lf 7047094321))) (node (node (lf 109960827576452) (lf 6711115787) (lf 109960827576452) (lf 109960827576452)) (node (lf 11437512784544503578662) (lf 136350985551916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972369477) (lf 1130517864806744072) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105595) (lf 936823494653034504) (lf 2105595) (lf 2105595))) (node (node (lf 1812127763) (lf 100064887078966) (lf 1812127763) (lf 1812127763)) (node (lf 21475369022) (lf 15033204832) (lf 21475369022) (lf 21475369022)) (node (lf 6376087583) (lf 1130494776270176282) (lf 6376087583) (lf 6376087583)) (node (lf 3293463) (lf 828752501322055700) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 102258473926680) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 7084387493895012302902) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 138002265882666) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506497) (lf 84668301492250) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335431) (lf 3416479) (lf 936853182003937342) (lf 1335431)) (node (lf 3288719403) (lf 6711312412) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 9150621000632472748108) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 134705744511064) (lf 2056437) (lf 2056437))) (node (node (lf 95117487743109) (lf 13690830859) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653869361651925142) (lf 116560447045686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14899888278) (lf 1103478675124649996) (lf 14899888278) (lf 14899888278)) (node (lf 7986733119) (lf 666609715362562060) (lf 7986733119) (lf 7986733119))) (node (node (lf 29139004497941) (lf 954868679756480523) (lf 29139004497941) (lf 29139004497941)) (node (lf 17248559289) (lf 8043645201829859950636) (lf 17248559289) (lf 17248559289)) (node (lf 17248821471) (lf 137999715483684) (lf 17248821471) (lf 17248821471)) (node (lf 3195173) (lf 936849887495585812) (lf 3195173) (lf 3195173))) (node (node (lf 6644097059) (lf 14630469656) (lf 6644097059) (lf 6644097059)) (node (lf 57730333810761) (lf 8486484158687564480566) (lf 57730333810761) (lf 57730333810761)) (node (lf 13355938164705535279146) (lf 1103496269726875696) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3375437) (lf 7453340379872779288612) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630618117) (lf 94567328481304) (lf 8781695125257353756746) (lf 4630618117)) (node (lf 1071961176731410598) (lf 105559827677212) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 44535523156041) (lf 137998105485324) (lf 44535523156041) (lf 44535523156041)) (node (lf 991349) (lf 666607517547266056) (lf 991349) (lf 991349))) (node (node (lf 647215) (lf 16643981323) (lf 647215) (lf 647215)) (node (lf 1414164371814563866) (lf 136351925076026) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12691900403601361141784) (lf 1103472078591655956) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293443) (lf 747674508655378444) (lf 3293443) (lf 3293443))) (node (node (lf 84022336846697872777953286) (lf 1053954472319729740) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 900819985864507444) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 134701314818086) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 693636811892932630) (lf 3440941) (lf 3440941))) (node (node (lf 94569074278532) (lf 126450682724376) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 8043681238323460374586) (lf 58829979607107) (lf 58829979607107)) (node (lf 893005) (lf 16443179096) (lf 893005) (lf 893005)) (node (lf 3440987) (lf 1071957877524906022) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 9060122652) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 126450683117596) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 1103473177297993736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 7010555456314998652936) (lf 2023655) (lf 2023655))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 3288473609) (lf 3288473609)) (node (lf 4362592311) (lf 119860458373196) (lf 4362592311) (lf 4362592311)) (node (lf 120410684874907) (lf 1103509461987557396) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 7674755338759085572108) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 119856096378970) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 954875284611965122) (lf 1116998268757737524) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407143526567) (lf 1130517866820010022) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522871) (lf 936831191771381782) (lf 3522871) (lf 3522871))) (node (node (lf 1035927981061849222) (lf 1035944469373550616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 918839883811356736) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449927759) (lf 138001863196740) (lf 7449927759) (lf 7449927759)) (node (lf 3457381) (lf 1071961172301299754) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 12348751942) (lf 548875)) (node (lf 97318390243469) (lf 15704342556) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 9150566955237920948296) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657384043480219696) (lf 1130517869235929162) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 352267) (lf 136348770959388) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 13422362676) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308434414017740820) (lf 1130525561388253192) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105589) (lf 8560226073697495678984) (lf 2105589) (lf 2105589))) (node (node (lf 10403094675) (lf 864793387331960843) (lf 10403094675) (lf 10403094675)) (node (lf 12953575613) (lf 16643981412) (lf 12953575613) (lf 12953575613)) (node (lf 15101321423) (lf 138001058578458) (lf 15101321423) (lf 15101321423)) (node (lf 3522841) (lf 747678907909849108) (lf 3522841) (lf 3522841))) (node (node (lf 6375858207) (lf 6711115800) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 864791190724673590) (lf 48933703852103) (lf 48933703852103)) (node (lf 16644907238) (lf 134705744511018) (lf 16644907238) (lf 16644907238)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1044942872669372484) (lf 1597579)) (node (lf 3154468903) (lf 981884780365135900) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 9150593983432754987092) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 1130534363252768862) (lf 2056439) (lf 2056439))) (node (node (lf 774698310208405636) (lf 15033491552) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12886417590) (lf 126456051843126) (lf 12886417590) (lf 12886417590)) (node (lf 135254830104726) (lf 134699570216972) (lf 135254830104726) (lf 135254830104726)) (node (lf 210014640521278) (lf 8191020978444014092300) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 46732801187861) (lf 105562445217856) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 8043699245025388494892) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 138001058660388) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 882786896731209748) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 15704342552) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 8634085132875273601078) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411962059) (lf 1130525564072607792) (lf 131407411962059) (lf 131407411962059)) (node (lf 3244369) (lf 101166210170918) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 116557292929048) (lf 1071984262045827160) (lf 9463472261)) (node (lf 106114751783085) (lf 112156897542172) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436448841) (lf 138002668888144) (lf 5436448841) (lf 5436448841)) (node (lf 2040053) (lf 7674521149379438624776) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 837764092583575559) (lf 1433745) (lf 1433745)) (node (lf 9224227824150620029082) (lf 119859653066816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905947) (lf 1103478675661520916) (lf 52232909905947) (lf 52232909905947)) (node (lf 3482023) (lf 792710504929165324) (lf 3482023) (lf 3482023))) (node (node (lf 12282159251) (lf 1008922873824018516) (lf 12282159251) (lf 12282159251)) (node (lf 55531042054213) (lf 1116992771199516724) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 101166210785318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 909809593067323414) (lf 3178801) (lf 3178801))) (node (node (lf 1368103) (lf 954865381221548056) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 8043699252721969889338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 1130511271360757822) (lf 7315497005) (lf 7315497005)) (node (lf 3162463) (lf 91265371258918) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1237127) (lf 100064886702108) (lf 1237127) (lf 1237127)) (node (lf 12282388643) (lf 11543150636) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 1130500272620437512) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 855785093397463048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187981) (lf 116557292929076) (lf 1187981) (lf 1187981)) (node (lf 4228309039) (lf 128656551526476) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 1130494776001740822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 1044912086343942156) (lf 3211535) (lf 3211535))) (node (node (lf 102264984453258) (lf 123152013983755) (lf 102264984453258) (lf 102264984453258)) (node (lf 954875284410613892) (lf 1117004865827602484) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071984270166999206) (lf 1103509463195516966) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473723) (lf 828753601236353050) (lf 3473723) (lf 3473723))) (node (node (lf 58827831894059) (lf 123152013983768) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 9150539929242110165056) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877742) (lf 138001863344196) (lf 131407344877742) (lf 131407344877742)) (node (lf 3424615) (lf 909828291610361904) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 111063023157322) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 981879282806915100) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 8634112164368642523208) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 1103509465611436106) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 1105972) (lf 1663115) (lf 1663115)) (node (lf 135802505339063) (lf 15033172020) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364932) (lf 1130534357481406472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007277) (lf 5682263784414951669772) (lf 2007277) (lf 2007277))) (node (node (lf 12013723795) (lf 981886982677020730) (lf 12013723795) (lf 12013723795)) (node (lf 12953575601) (lf 1116987273641361452) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 1130514567479771162) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277083) (lf 7010555462912068419604) (lf 3277083) (lf 3277083))) (node (node (lf 1835200) (lf 11543085080) (lf 1835200) (lf 1835200)) (node (lf 48933166964745) (lf 9150485880549023481910) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 1130507971886301232) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 909817289648717860) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 1044946171204288582) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 954865381221548060) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1117012562409193562) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 630578719320277000) (lf 2056419) (lf 2056419))) (node (node (lf 918828891447050372) (lf 1138788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136352328261814) (lf 109963645616186) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 1103496267310956556) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 7453160222693544607756) (lf 17248821441) (lf 17248821441))) (node (node (lf 83418980840616371454885892) (lf 1117002668079775816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 5570617411) (lf 954857685714108460) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 1103492970386636836) (lf 7181492323) (lf 7181492323)) (node (lf 3326247) (lf 999880487445512212) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 94564711235608) (lf 1351717) (lf 1351717)) (node (lf 127557309112516) (lf 1116992771199893558) (lf 127557309112516) (lf 127557309112516)) (node (lf 1126029664987136202) (lf 134702926594110) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3490133) (lf 855785095410728998) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 123154362794008) (lf 10000375941) (lf 10000375941)) (node (lf 97318457409680) (lf 1035944469373550620) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 1130480481410842632) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 7453178234893030866952) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 954857684640038923) (lf 1433735) (lf 1433735)) (node (lf 12953559227) (lf 136352327729216) (lf 12953559227) (lf 12953559227)) (node (lf 1558297154224275482) (lf 1130507970007253012) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 909828289194442764) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 116557561495636) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681115941660810297348) (lf 102261292744756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616103) (lf 1103489671985922086) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375413) (lf 936849887629803542) (lf 3375413) (lf 3375413))) (node (node (lf 10847144912192639614982) (lf 954873077803057176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206375243971) (lf 981886980059775034) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 1103496270666399806) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 8560199068592405823526) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760533807327459983364) (lf 112159514787868) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837769598262853778) (lf 109962706092076) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 1130507969201946632) (lf 1745107) (lf 1745107)) (node (lf 141303956185273) (lf 101164197281800) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456905) (lf 136348502523956) (lf 11879456905) (lf 11879456905)) (node (lf 105015911309487) (lf 14227898452) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853197) (lf 137998776188950) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 7010438369321756573716) (lf 3326223) (lf 3326223))) (node (node (lf 981886983751221386) (lf 1117015861950873696) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630151028807) (lf 1035944469373550644) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 16845832234) (lf 1908841) (lf 1908841)) (node (lf 3244351) (lf 7453277323980437848090) (lf 3244351) (lf 3244351))) (node (node (lf 90068884532267570048622602) (lf 11543085084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928820162573) (lf 9150566950839874437184) (lf 59928820162573) (lf 59928820162573)) (node (lf 1076488969238724782) (lf 1130534361507938372) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3457387) (lf 936845484885590064) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 130854232637528) (lf 1335429)) (node (lf 1062952877965025420) (lf 105557411659804) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854109071898083468) (lf 9150593979034708475980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 1130525566220091472) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 12483387450) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841239) (lf 16643981364) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653250196) (lf 1103472078054785036) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1941693) (lf 6493920523659648335884) (lf 1941693) (lf 1941693))) (node (node (lf 7748434236364146507923) (lf 1053944576715079738) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559225) (lf 7527109346167288709164) (lf 12953559225) (lf 12953559225)) (node (lf 123710025212113) (lf 1130534358689366042) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440925) (lf 8781442893991406600212) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 12885426200) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 954863183272247350) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 138000521019440) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162443) (lf 792723700276658212) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 100064886702087) (lf 127550328864838) (lf 2483101701)) (node (lf 16040468655) (lf 900825483422728220) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1053968763756265572) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7010429355525432049672) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 15704580202) (lf 385041) (lf 385041)) (node (lf 34638576050203) (lf 123157785346106) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287234073) (lf 1130525561656688652) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 7453178237092054122508) (lf 3195139) (lf 3195139))) (node (node (lf 116558232961156) (lf 1008918476045942860) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235326147) (lf 1008900881242652716) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 134701180977188) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 8781587009179482718228) (lf 3260715) (lf 3260715))) (node (node (lf 10773132750418740527108) (lf 105557411659800) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127557309112456) (lf 7822284280641524072506) (lf 127557309112456) (lf 127557309112456)) (node (lf 7315742821) (lf 134703731900490) (lf 7315742821) (lf 7315742821)) (node (lf 3277145) (lf 936849888703545382) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 229387) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 1035947767908483100) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 1103466580228128776) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798647) (lf 747672309632122888) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 1008900880973791243) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 126457259802696) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1103492969312894996) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 909804095509413900) (lf 3293449) (lf 3293449))) (node (node (lf 32437673631771) (lf 1117009265149542484) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747322053) (lf 954868679756480564) (lf 117111747322053) (lf 117111747322053)) (node (lf 65427854647335) (lf 909818392046288934) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506485) (lf 936831191234428950) (lf 3506485) (lf 3506485))) (node (node (lf 127005875298467) (lf 112156897542168) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456770) (lf 1116994970223149114) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449960495) (lf 1103509464806129726) (lf 7449960495) (lf 7449960495)) (node (lf 3539297) (lf 909823886718533674) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79174032212100) (lf 119852807454731) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387172460461588500) (lf 123156845821996) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794259) (lf 137997836664840) (lf 1794259) (lf 1794259)) (node (lf 2056427) (lf 882780298453483528) (lf 2056427) (lf 2056427))) (node (node (lf 14027202705) (lf 954863185889493046) (lf 14027202705) (lf 14027202705)) (node (lf 105565935550638) (lf 123159932829786) (lf 105565935550638) (lf 105565935550638)) (node (lf 1826911) (lf 1130525562327777302) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 828747003763834900) (lf 3162391) (lf 3162391))) (node (node (lf 156132597514252) (lf 1117019160754192486) (lf 156132597514252) (lf 156132597514252)) (node (lf 12027736542807803314182) (lf 1117012562409111604) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121032807) (lf 16442245162) (lf 8121032807) (lf 8121032807)) (node (lf 3375425) (lf 101165405241370) (lf 3375425) (lf 3375425))) (node (node (lf 26941055131661) (lf 12885426204) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124496039062568972) (lf 1116998268758032448) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449944113) (lf 16442392646) (lf 7449944113) (lf 7449944113)) (node (lf 3408241) (lf 8560226095687728234544) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 104465953390654) (lf 155655)) (node (lf 59926403915789) (lf 15033171996) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 9150539933640156676168) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657385143260479568) (lf 138004682096710) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1138699) (lf 9328951324) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578646) (lf 12214255668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972254741) (lf 134699301928968) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 74772696842248) (lf 2056429) (lf 2056429))) (node (node (lf 3422773267) (lf 1053942377691824182) (lf 3422773267) (lf 3422773267)) (node (lf 175926223028272) (lf 136354475212896) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 84670247419930) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326231) (lf 738671708655091732) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 105557411463192) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 7379535399074901999670) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032777) (lf 138002668585002) (lf 8121032777) (lf 8121032777)) (node (lf 3522881) (lf 7674755346455666966554) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1044939574134636606) (lf 1597575)) (node (lf 3288719399) (lf 126450682724380) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 981901273710936148) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 134706147213400) (lf 2007267) (lf 2007267))) (node (node (lf 112709673787525) (lf 14227767303) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076626847213796245654) (lf 119858981978166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254830104726) (lf 1130500272888872972) (lf 135254830104726) (lf 135254830104726)) (node (lf 7449862207) (lf 7453151215494289850380) (lf 7449862207) (lf 7449862207))) (node (node (lf 46731190542357) (lf 981890281211904064) (lf 46731190542357) (lf 46731190542357)) (node (lf 17248559281) (lf 864785693166534700) (lf 17248559281) (lf 17248559281)) (node (lf 15101305041) (lf 1103478676735262756) (lf 15101305041) (lf 15101305041)) (node (lf 3227941) (lf 101165002588180) (lf 3227941) (lf 3227941))) (node (node (lf 3422904355) (lf 15033171992) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852041) (lf 8634058111277509328950) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355929156955920744490) (lf 1130517867491098672) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457357) (lf 936838887815823396) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 9060122648) (lf 1044949469739286608) (lf 2483200005)) (node (lf 1450033) (lf 1116998268757737500) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 137999716098084) (lf 5436465229) (lf 5436465229)) (node (lf 958565) (lf 7231799291609604079624) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 16644137080) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414162721943142426) (lf 109964048269376) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691900407449987383320) (lf 1103473178103300116) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3318163) (lf 7453232280287582666764) (lf 3318163) (lf 3318163))) (node (node (lf 10256524826167014998022) (lf 1117004867103031372) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55530505150531) (lf 954863182198259764) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930162274341) (lf 137999849701414) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457325) (lf 738672806958759958) (lf 3457325) (lf 3457325))) (node (node (lf 11074289796) (lf 136347495333912) (lf 11074289796) (lf 11074289796)) (node (lf 99739700883462732043010058) (lf 900822186766958650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 892973) (lf 138003608961118) (lf 892973) (lf 892973)) (node (lf 3473755) (lf 7453340380972290916390) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 3489890315) (lf 319495) (lf 319495)) (node (lf 3959840803) (lf 128649974808604) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322158224) (lf 1130494775062216712) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 7453277314084833198088) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 100064886702132) (lf 5435957257) (lf 5435957257)) (node (lf 4362592303) (lf 123158993305676) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956933029675210) (lf 1130531059751780372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 909804096448970764) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 1053962166686400523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7822338331541218279556) (lf 109957874253876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 134701315194918) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359035) (lf 828752501724708890) (lf 3359035) (lf 3359035))) (node (node (lf 1035927981531652230) (lf 1053958868151468056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478159274122) (lf 8633995066380284166208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 1103496271069052996) (lf 131407411994831) (lf 131407411994831)) (node (lf 3506533) (lf 111055641034794) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 127555697705030) (lf 286739)) (node (lf 103915728511117) (lf 16643981340) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 1008916274405441608) (lf 130306155323589) (lf 130306155323589)) (node (lf 974965) (lf 134703731114058) (lf 974965) (lf 974965))) (node (node (lf 614411) (lf 11543085063) (lf 614411) (lf 614411)) (node (lf 101717107957911) (lf 13690830900) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308436063486509076) (lf 1103509461182251016) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105581) (lf 8781587002582412951560) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 864793392365174842) (lf 12013707411) (lf 12013707411)) (node (lf 106115691389105) (lf 128658296356966) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269373646) (lf 1130507970409906202) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162395) (lf 101165002211348) (lf 3162395) (lf 3162395))) (node (node (lf 15101075601) (lf 126450682527768) (lf 15101075601) (lf 15101075601)) (node (lf 57729796874311) (lf 9150449851752004452406) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638249672) (lf 138004279394346) (lf 15638249672) (lf 15638249672)) (node (lf 3227973) (lf 747687702794911780) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3359103) (lf 936856480538820676) (lf 1335443)) (node (lf 4228243499) (lf 100062269456412) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1035944469373681748) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 1103512766159634536) (lf 2023651) (lf 2023651))) (node (node (lf 918813498284261508) (lf 15033171979) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 136352328261814) (lf 128655075131446) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332425) (lf 137998105100300) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014103650366) (lf 8559955859918876213260) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 83417800140907063963435012) (lf 1053947873035026443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5033730115) (lf 918828888695078956) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1130507971080994852) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 909808493555925012) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 16643981336) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 9150593966940080570422) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234498250) (lf 1103509463866605616) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342673) (lf 909818389160345638) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 116553869885451) (lf 10000343173) (lf 10000343173)) (node (lf 106114751766673) (lf 1117004865827602460) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223437) (lf 138003608412254) (lf 6510223437) (lf 6510223437)) (node (lf 2007253) (lf 675614716802023432) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 864785690750451723) (lf 1695889) (lf 1695889)) (node (lf 1126004373065261210) (lf 12885721152) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909840411) (lf 1130500273425743892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7453277316283856453644) (lf 3514795) (lf 3514795))) (node (node (lf 100065692762246) (lf 1008922871206674443) (lf 100065692762246) (lf 100065692762246)) (node (lf 55531042086981) (lf 900822184887795764) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304034852) (lf 134702523793446) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211569) (lf 7453277321781414592534) (lf 3211569) (lf 3211569))) (node (node (lf 56628540137507) (lf 954868679756480536) (lf 56628540137507) (lf 56628540137507)) (node (lf 113813212455107) (lf 9150503897146556252218) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726093) (lf 134702925660222) (lf 15906726093) (lf 15906726093)) (node (lf 3277151) (lf 7674755353052736733222) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 102258473926667) (lf 1368199) (lf 1368199)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 5704933443) (lf 134702523547656) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583272) (lf 101164197134344) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456909) (lf 116557561364532) (lf 11879456909) (lf 11879456909)) (node (lf 96111964126363120197550110) (lf 136353133035596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956382669815962) (lf 137998775959574) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 5682272796012252938260) (lf 3244303) (lf 3244303))) (node (node (lf 119857170497674) (lf 123154631262304) (lf 119857170497674) (lf 119857170497674)) (node (lf 954875284611965060) (lf 981901273039798324) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1108013067185963174) (lf 1130534359494672422) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3506491) (lf 7453232287984164061210) (lf 3506491) (lf 3506491))) (node (node (lf 58827831861283) (lf 1117015860944044056) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 981890278594658368) (lf 42336231399437) (lf 42336231399437)) (node (lf 1076488969238724782) (lf 1130525565414785092) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3457383) (lf 101166881636400) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 114361558040656) (lf 1106053)) (node (lf 846773498580074636) (lf 1116987273641295900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8707854109071898132676) (lf 9150539935839179931724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 1103512764146368586) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 425995) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 819252) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 1103463281961631756) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007261) (lf 6051198665889813790732) (lf 2007261) (lf 2007261))) (node (node (lf 14161207443) (lf 102261292744715) (lf 14161207443) (lf 14161207443)) (node (lf 141300197744817) (lf 8043600165833586163756) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556818520) (lf 1130517866014703642) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293467) (lf 7453277320681902964756) (lf 3293467) (lf 3293467))) (node (node (lf 15033958544) (lf 426008) (lf 15033958544) (lf 15033958544)) (node (lf 57729259986953) (lf 918834386253217846) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084331) (lf 1103489672657010736) (lf 61030211084331) (lf 61030211084331)) (node (lf 3260743) (lf 828759099465662500) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3473791) (lf 1071967769371164742) (lf 1089541)) (node (lf 7449600047) (lf 981886979388424220) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 8634112174264247173210) (lf 14966989007) (lf 14966989007)) (node (lf 2056403) (lf 7453115184498247565320) (lf 2056403) (lf 2056403))) (node (node (lf 139275) (lf 15436144742) (lf 139275) (lf 139275)) (node (lf 16644571321) (lf 112162668904506) (lf 16644571321) (lf 16644571321)) (node (lf 48933972287513) (lf 1130517865075179532) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303889002688) (lf 6051225687487578062860) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10000416900) (lf 954875276826345483) (lf 10000416900) (lf 10000416900)) (node (lf 6644359235) (lf 9150539918246993887276) (lf 6644359235) (lf 6644359235)) (node (lf 6913024067) (lf 1130514568150859812) (lf 6913024067) (lf 6913024067)) (node (lf 3162411) (lf 7674755343157132083220) (lf 3162411) (lf 3162411))) (node (node (lf 55528894275619) (lf 1116987273641295896) (lf 55528894275619) (lf 55528894275619)) (node (lf 114362699776136) (lf 8634112154473037873206) (lf 114362699776136) (lf 114362699776136)) (node (lf 1126030764498763978) (lf 138001461477438) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3539285) (lf 882806693175001126) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 128649974185995) (lf 11074117765) (lf 11074117765)) (node (lf 105564995960976) (lf 1053958868151468060) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573321) (lf 1103463281693196296) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 693629115311538184) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 954857688331354156) (lf 1695879) (lf 1695879)) (node (lf 12685107373) (lf 112163608428616) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224209946) (lf 1130511268542185492) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 7231979437793722482700) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 1053958868151468043) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926681115943860034904068) (lf 1053944574500094004) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 1130511269750145062) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 7453340372176197894166) (lf 3391797) (lf 3391797))) (node (node (lf 10847144912193109417990) (lf 1008916274136809496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314784459) (lf 8486484160886587736122) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960551) (lf 1130517868430622782) (lf 7449960551) (lf 7449960551)) (node (lf 3440993) (lf 8781559997477323096102) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205138888510980100) (lf 116557292929052) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387172460461703204) (lf 112161729380396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698586323) (lf 1103489669972656136) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284712) (lf 1044936277747367944) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14026940553) (lf 136348770959412) (lf 14026940553) (lf 14026940553)) (node (lf 864796144299327662) (lf 126458065109076) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 7453160227091591118868) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 128649974808587) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151012419) (lf 1117009263874179124) (lf 56630151012419) (lf 56630151012419)) (node (lf 7047274597) (lf 138001460477994) (lf 7047274597) (lf 7047274597)) (node (lf 3277119) (lf 792718202718519322) (lf 3277119) (lf 3277119))) (node (node (lf 90068884532267569981440010) (lf 426012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551661581) (lf 1008911876358930496) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976937) (lf 138002265882694) (lf 7449976937) (lf 7449976937)) (node (lf 3506539) (lf 96762929397808) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1071984267011932264) (lf 1597573)) (node (lf 1062952877763625100) (lf 112155286732828) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 1035940071327170636) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 1103509466014089296) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005335) (lf 1130493675819008012) (lf 14967005335) (lf 14967005335)) (node (lf 1810621) (lf 828743704692031500) (lf 1810621) (lf 1810621))) (node (node (lf 1220629) (lf 1116994970222804999) (lf 1220629) (lf 1220629)) (node (lf 12953559217) (lf 8043618180232095678508) (lf 12953559217) (lf 12953559217)) (node (lf 15101321437) (lf 1103473179177041956) (lf 15101321437) (lf 15101321437)) (node (lf 3473693) (lf 855785094202769428) (lf 3473693) (lf 3473693))) (node (node (lf 2885984291) (lf 13422362648) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 8634031089679745056822) (lf 57730333745221) (lf 57730333745221)) (node (lf 58830516477995) (lf 909823889604427824) (lf 58830516477995) (lf 58830516477995)) (node (lf 3195211) (lf 909828290805055524) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 9059926040) (lf 936859779073704010) (lf 4630585349)) (node (lf 12819226791) (lf 918839882200645660) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1117019159478976612) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7231790284410349322248) (lf 1728691) (lf 1728691))) (node (node (lf 253959) (lf 15704612970) (lf 253959) (lf 253959)) (node (lf 32439015923739) (lf 12483067962) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769369) (lf 1103509461450686476) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 693631314334793740) (lf 3227907) (lf 3227907))) (node (node (lf 116558232961156) (lf 112156897542155) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161633475) (lf 9150593961442522431532) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 1103509463061299236) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 693636808805924886) (lf 3309867) (lf 3309867))) (node (node (lf 10773348923200854310916) (lf 116553870114840) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 864793389747929146) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 138002266783818) (lf 7315742797) (lf 7315742797)) (node (lf 3342681) (lf 101166210547750) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221798021) (lf 1138716) (lf 13221798021) (lf 13221798021)) (node (lf 3959857203) (lf 1117012562409111580) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322191048) (lf 1130488177992351752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 7453232278088559411208) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 1008900883859898412) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 128656283091016) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 1130514567077117972) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 936825693676290060) (lf 3326217) (lf 3326217))) (node (node (lf 50029725442067) (lf 1008926169741606923) (lf 50029725442067) (lf 50029725442067)) (node (lf 112713432342661) (lf 981890277923356724) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 1103492970520854566) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 82469278236694) (lf 3522869) (lf 3522869))) (node (node (lf 127005875364007) (lf 981901273039798296) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 8634112156672061128762) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909415) (lf 1130531062570352702) (lf 909415) (lf 909415)) (node (lf 3375461) (lf 111063023042602) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900799099506311300) (lf 119856096296988) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 11543543852) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 1103492968507588616) (lf 1728707) (lf 1728707)) (node (lf 2056411) (lf 7674728314962298044424) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 981884783653765174) (lf 1204243) (lf 1204243)) (node (lf 105015844192430) (lf 14630551642) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510338139) (lf 1103509462121775126) (lf 6510338139) (lf 6510338139)) (node (lf 3211543) (lf 7453178241490100633620) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 1117021359777448042) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027736546106405347334) (lf 126450683117620) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047274569) (lf 16844898346) (lf 7047274569) (lf 7047274569)) (node (lf 3408193) (lf 7453340374375221149722) (lf 3408193) (lf 3408193))) (node (node (lf 24741897609229) (lf 13422362652) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8634112159970596012096) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449747505) (lf 16845045830) (lf 7449747505) (lf 7449747505)) (node (lf 3441009) (lf 1044931877553242160) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p31789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0433e85d917bd1bd621a888e8d9310b42188df68d8f1e6c06386c90de91aee39587330d761b1c36a8799227545ce36091718dde031a8b7c5ff1b0d45b606386eb0dde1aec36086d50f2a44ee89d8076a2d7031c1bd86ef22d320343ca51678e661f443cc5165845617fc6b28dfb22c210c439986c70f320dfa8b1d1011b8d45860d081d2911f024433f867d111d457e1998380a2b7019c87d8d72a2ab10c46ce50f9812643e21a1d155068635d26c9c701028932a607f810521ca34221a1cd9303960d0c8aa912b047e1a0417f827f053e456c654515d80e600040a2515b99e201bc8ad8183020a019407081fd046202348ae915f01b6107c8a5515f81f617fc6e1515d8cfa0254471859d1b7d456e87f8d0ca2b3207c3a74d93a2aa364a8abc095086a036a8aac23f2235453e8a780c6a2a720343805151901a1bba8a7c6f1229b42740a24343a26a0d0a8a5c0c70dde452636087010295451e2ff8c848ea71b1c3a951458bfe345a8a1d1411a36062c67551418306061c67e513b800a0dea696c08b011a34221a1c23f012201bc0e5868b0d0e1a0431c8637043244ec17d82ff06020a4414f80ed01b643fc879811d1a5a35d46788d931a1a08c40c1808b083e024431b863500ca43dc07480e51b8631c402684350162426c20883429a5b364c8a08d2ca1e70244879514183f635d237ec81d0df943d687a86d4a27f08fc037829103c144f63fd8714a2771a2c3438219039644ec14881dd227a44fc5608d74a27f19f42ef8b0e95831a040f585e3158144f633e8a830bc62a0289dc23f0d020bfa89cc681061e44de14882f8a127424c3955107830605120e5c1cb220e064289ac057226706ac0e351318d761bf40a3512f903a1caa896c81f0e2144ae34586870439072e0e5868b0d0e1a0406682fb049e44a6076821ca24f20743c85125884601a40c39123818e1bbc890c6c1223f1e541bc511d903e1bb26e5c68104760c5417d41cb8396372a877c6390c5a01b403782a721dd072e0e5911b8d020c4417d5119818e1bbc88bc6c10e02051a88ac0eb00f9444e085814e839703340688d91039608ec6d981fb1a8607f4661911180ae02b2887c7030ff61cc2886c14500e6442637e9093903a1b52448c81f0df1223e20283e283df025484941ed8d8e1cca0e5c67d15061a045388d9103da07bc53f85bd0a62223c44888930cfe29ec0e582dd220e0be417d827f019a08fc11d8d6f1b66074439786c10dde442406380e101ca330c64a910b809a01f2884d0f107861abc2d08833104a1fca883c3111b954416149814ea2071ccc06386c70de543e6340867f21f1072e87f8d1d030634048808dca8387070c00e81caa2031a04149831105f143fe340867f21fb024c0b840bf818202fc87dc1a103a143e60898174a1ef092c063874d21eb207437550f380aa02b2878c42f1c0d43be34080d505fd43b60d581e090031824366c6cd100143ae82b866ca1d3014c837482f8d561b4e41786d31043208434150e781e601f2872c6810cfe438e0498174a0b7194c82d47658c9e0d7427d84948da31b443b250e18c9e19ea0d8c1b10366190286fc64d0b1219da367c48b0f6a19c43678818a1bb0d1420e50db82c205ea86cc80f0da620bc86bc6530d59435640890d3904a1d5a868c2470605433e06681988eb31a0c28c875910454336331864d0d660aac33d50cb8f0a0c12864c2dd0609431e0d68034a18b196c35650c3860a0a1c3eac77d0ec320c43b04759904a1f52365c759060a1b2c3c050c184f2425634190950eb142fe32286709013202431050bd8e3a1ece40a87b28f831f0441887188e171b3c38550bb80b6071285cc8310f8142de26a86210f8a205440442cf8d020b3a85ac71d0fd720543ac47d7805e00c42a143318d06208441386d30d961f043f587e309a615242a586170662012c2af819d08e711b42398351002a1e2c40e86b888d3145440988150fad117e22f80cf08d142ce00d803106cd42c603580f500f942be0878136984b042c09b4c1f983e15dc2c08c24983f308c2be8c1ea15b42b4745838f1d0d42b61d28e8d07263a12855c137005e071a854c81d0e990b4634082d705a1429e34082d0a14b0b6435050a3819e064a1d2c3a5071a3a22850c06b01e601fa84fc797213b1fec381509b81a6035c01a50998b86191c2a790978d061f8c84ac815104d06b60d681af0c81424e21d83e6a123198433b508f81e60642846c43f01b5422e27c8418a11318bc31d84a6a10f03cc0c9508581e6420e035807c8f9b20743e6508189f2107283fc0cb032d2ca659482d7178541f603583b3010141ee291843708cd41e603583b1010141de07c832104ad41d62298791103a1eaa294c23d0be512ae25586310949148629485270d411476290851d0d4141ce64084cf191941b604a833920d941c629184370a1d41be03580f7075e01fa836c3ff086a0f7a835c6830606208c412877ea0d3195c25f8670a0cf134c832c6830f82418e4188820a0c31914337854b10221f8641287e08e8f1a0c3a388031051417e27c86a088bb115c22e80daa0bb1914329856f0ae615d42ea905b8cde41663559057901e4156418882ea0a7046c0b750518c7618c42b7856904820782827c6450cae19c223dc47908f600d2306c5c704921832336c6450cd9307622684511839) (ReplayFast.packedGroup 6 0x19fc343867d1b0a025421e83e307ce0cac19c841d24f249ec6c3527d844617c293dc08b224b039c1c89124a4f3088c11480db01de35ca93bc6ef232201da93ac6a71b1549ce65e86f51c3949c666186f51c4548ee6ed8dd71956133c91d526f9b16328c6c384cf0dea3612933cd0124ce3782936cd771b1649ae3538d90a4d333d46bf8dd124cf0414932c2bd02d1491e3538e12989f0af42ce84cf09a249140fa81f70792313c3519246a4c733f42678cf6a4c3381c92fc6a71c01497690c8d7704623782927c3e7249e0ce46e6525b87d20f8a92cc151028d495e0f3825104fe0c04177521580c6031c37887fb0eee1bbc40687950dda207c39c838b065a0dec2a881e303ce066c13f81f1242a0bba671ccfd19c632f4082817702c949560b891bd1a39494e2ce83cca43308bc90c525189fa4872927c6ef101a1e54195803300c60e2c886837aa49b0f9c6c2524ba272371a924d1910f59491e0d481a70b9a418a922c22f057a00440098169078a07da921c39722db018c8b652418d8e0dfa91fc379071637d28f1c32b0672478c1bc4d93901a364a364c6c91c0e10a470c523d8dd6031a91dc6f51ba548e690d82291aed48de6968d09246b06848815233885e344a918c42f1ba148be9178235046e354a917cd6f04663782916c6a71aed45762ad915ca207440c0e95229833a48a2915c59d1aed201e41288070c4148a60e887330fa21c140a5522783420af40fc81f0a44b016c09b522380c600f40395221857a0bba90fd1910ea144c689886d4a43b18b431b84aca43708bc1128d94a43308dc6c8515d87160dea886c55103c543c603190f10fa21ccc0e8800f00064432878c0630dba1c148ae4433886643c290bc7fb0eed485618081f904a1484e8a98712a23b0054063911d0d79484637981f1241f1f4439f520d9a3a0af46c8478f901a1e3a905c10b22091e6e3bd879aa41308f42f852078fa21c5a8bad175018d481637680c6a40735cc15e8d94a26f1a0489b520193ce0c2289fc1ab227d47fe03180df013e01d48fed1910dc947ee15e81f099db01bc67651f9811a07c2569c64515a547a619091e8a3ef0b8c18151f58c321ab23b4c8250ed147ce3fd873ca3e3016c0e3513380b644ca8f7c321054547b607c8256a3d707cc04f873f0fa21b9a8f4c23904ad479e04880ef041a44428f2cdcb1a15295e028908493cf1d5c3c04991932204940948a569323279c0968990a3c70e2c68851e1847207828efc66f238b1a0c4088825104543d606390f500e9445e0359113809e439a876c06d22251b3e322846d09721b3a676c23921d92b4e329866e917b00bc00d81c6902707cc88b873a8f8733b46a54767906619c641287c282e31a0433e8ac302e22b4c1718305238a1dfa0b8c67102e2343c1888d0c82e319fc33e88bf0d0205c2338c767028619f43408ac30cfe22fc31c862d05ba0bac55782a505560c845898a9b02e219c23abc815102519c633e86811586097c32986450d161a1c68588bd0ce2204441287570ed209dc16381b503f6086454148bd8cfa26b43b388bd0d12189431b84b90982055457c8adf18be12541b090e6a3bb1bcc06347678cfa1d9c54d4cf19a1e43e467947678cfa1a04561825f0c961d9c13c811f0d12189431b89ad0252125c57c476799e219f43408ac304be1d54418876705860b8c56991c9155e1d7c3c4881b0c9622fc34486250cfe18dc1558b13135a194c33884b909822be456f8497092a0d840b88c2519d533c667891dba1f234323d8c8250f614716412876923894766325825f04f1471633e8681238a2b0a854c7372152092a8ebc1a122fb45f487d51d59a3a1a9c68d51d3861e34328e8c1f70e76203439791cfa2c247362a885eaa397097c13b50618af241820b9c0930cfe1a0401d8cd5021a05ca8e4c26505d60b0a8e3c0ed21e54716161825f1535470e33e8243238310e42f846f98df2207c36b51bf8c8a097c16187671062203c33751bd9a12167468a5073a0e6317a282c1630a0a346a8ddc67d087e17c28dcc43901b546de11282271a8d32a60328d8b1952062c0a551b58d020a4c17f51b381d644ea8d8c243235f19f42f8510580da44128d6c01b21cd4536188908e8bcb453403386f10e62031c2f281d89a4b207439b4c9f9a4a327c65151ab8bfe3832360c0670456031c37786c10e5e177c8b04b0f8bb22c3a8d4c59d1601469e33f867d07c6465c1f480390141467e0d0855b03b145468a890faa33b2034397519982a20512692c20303fa34928c8c80d0db14406033919099db44041a1919f233a072c33f8ced2332062c6b59071234b17fc6b2519f811a351a8cec0dd01ca319c035919ca3330d0c67691990396467c115868106220be413f914aa34701940a351a18b3a35828cfc4311ab5452e032914aa33b03940708c67221632828ccc0ff020a46628cdc8310ecd46668728d04a32f19fc33e809507c632bc2028dfaa32b192c13b90d50cdd327e0fd8c9ea327013c8505191807601ca8c7c6810c7218b488d82a705fd46366b0855b1bed462e40f86e2a31309fc87d51879a0a156c68950638c421a0c8318804a30b1b4c35651838c8a1b4c86b518181e244428bfc08d00ce06848b0917d83e645ee3969179903e1ce28a8d1510e5d45de0339160a2eb1bac40e86e0a277024402680ac911f)) (q (ReplayFast.packedGroup 6 0x4aac6ab855b0f8545760108de100c637446a9915d1b9948fe04a867f0cfa03641f383390656088c21981870116018c91f80c72527037c07386a724e148fe35386ef101a1e542198063247e381a93dd23524f64a4c07280df01ce48ec6e592aea52732a4010927b1bc208c433e867f246a025421981870116018c06386ef101a1cbc94992ab252a4acc21a83e7004e4aa294ac4330116061c6f0823100c6031c377880d0f2a4af42ad9294a57b354c3e1c7c31aa14aae6f08d5b0d823672949c0210866022c0c38ca924f637841188063018e1bbc406872f246a4934955808b030e08c403180c725264ada95dc68124de4ae66e882fb061e36e2955d2b31bf54a4e94992aaa56f1a048b9cd5322e60bea949c6ef101a1e542ad9292a56b09fc17f524d812a19fc33e924ca56708c403186811aca375c0d0855b05fe09fc0ec52ab9b96374293dc021246a32a40c3808b057a1a9c93d528b867203bc20e527ba4f6037c0739270a4f735bc0d0822f0cfa19fc04a843300c6031c37586ed0dde207440f880d0daa1eac39c879503e249ec6d992ad03fa0ce4661840907c949ee33e867f1c0e0254219926f1c46493621a80fd249a0f9a937c0630722025433f867d09fe0de4229832b07d20f92654c62d0d0218dc9558ca91aee08fc8dac2ff053e12b28b9c30f1aa137860e58de099534aac0108433030e022c0318d911a8e35dc11a91b524de45cc65451b5804236446a382351afe48d404a867f0cfa03641f3832b067249ec9454ca98e021a0417f827f195233bc8da8d74a563039407392afa52e1bd46d352ad80c6381c6fa803f071601da937c0df01ce49ba955c02124d54a9601c80a2a4c7156c8b65235899e008421981870116386491a8d852556374c11f823b24c64a92955c4cf0042443291ac021099e386421981870116018c6c282310d4e374c93180c70dde203439792a32469498e0729262a55303ec06d52a7819e095a952cd610d82368a951cdcb06854a862ff8da2a46b08c43408d610d4e374c17f827f23a3018c87d510d8d4e3862010c08b00c619fc33e8021221a474404a843d07ce38046c583391bde00fc1c592351c3a1bd465e80df253a088c11e82411b5a35ac0fe81a103e201dc94fd1910e754a7621e91aea46b022c03180e7084646bc11182431bb6061493b51d1a21a008404580630cfa384c91a8439253a088c11e8241048636b46b58ddb1b1603940d08185253e0f0c8e8529f887249e6031867d24f14a769489234a53703942149242a46b4434709808b00c619f470e80e7084248d406c82230482090c6b58ddb1b1606840c29278a5071084031833325054a3e031928387220dea91ad10d1c26387470092831bb6362c91a928f22814a3687d91250d7548d61c8910d1c260ccc21080630cfa4a3491a5299861e371a946ce130842039c04580630f2a203437780c7044a4a32941d10d1c020e44199842101ce022c031867d030a362c11780c70dde20343ca923586f644962a885eca21b4494221910d048208f411180d901a2133c0c3808b0cfe19f494183e30dea0ffc1f3832b25164a5c031867d0bd615446ab92351ab5355e031842f22e6355a94bc0e501be329a6abc0630f2a1cbc1bd838b22c2355a945c1870116018c9378d7f1af6037c01c842f25154a0e120823d044603640318d851b4635840729235834219f42f585510a06440a892d10d0486088c06c80d1099e19fc33e91251ba2374c6eb83e7065649ea892d10d048208f411180d901a2133c0c3808b0cfe19f4892928307ce0cac19c91cd24694a2e1c59277a4ee031a91ac187011648d46d38dfb1bd20394217838b22d948d60c3808b00c6039c212927b246a356a941c0630cfa38346b080e7084a068493cd1cd2205449688680d52249443633e85f1221a133c3168637087a4a0c25652639b96368a886c67d238219f49449299045e4a2c26781870042022c031867d24c6383408280e7084a031c37586ed0dde207440f880d0f561c4439c879502ca4a5c706842501ce034c06b80cf1bee0e44886927903e14a66267867f0cfa36148928095087a009c1f3528b8cfa470403680210cfa44941179289099e061c04580630cfa38340738425018e1bbc406879525164a5e2fa85511bee4a56212929380c60e441bf528b8116133c70680e7030e018c21280c70dde20343ca86ed103e1ce438886eb103a1eac03680d3019e37dc1c8910d03e249e40b2927f80220de2886c0630336004c0d0837b221a358293cc6890d0e07e493c80ad0166016420b52799c1a1094659809d09fe114a892d2791afd0086010912504864a2c6ed5125a516376c88d8dc6804305840b1808b00c60084892844324fe088c11e8243247635dc9188d9501be00e40fe9175013d4a4621c91aea49b009c06d51258042022c344867f0d0e19f49268095087a0f8c1f3832b0672107404b927f0446090c91d91251ba149fe33e9289249b00842678dd30486446c6df4021899e19fc33e82bd24fe008401380d724994a3e8da8dc6a51b372c6d6528b857a362a944c43d0be14a0e6e9824325054a1e12185f0a50b03b406d5283a36a36fa93fc2bd24fe35fa940c551220549fe15e84cf02c2058c04580630cfe19f42179279088603ec21c8d8524de02541f180df0072036c1f480a1044645d293cc4cf0d12) (ReplayFast.packedGroup 6 0x311c1db8bc89bd301bc11c80da8663008421d8330958719fc8388cb6834f19fc6e390711c1a388c2ce81a68a6b19fc8388da686a719fc939433182be039c0108437255238346c382bd0b3a19f43408ac2816b1c4439c879f0169069e31a862d0cfa1a0491a8d6482bf00848b1822f057a069c21d815f1bd20cc4708867d084e49ec7034331812a19fc33e802108760f9c19c8de518920cac1f183e9077e13f40458d5b1bda175495181a1007e018c1ce80770daa1b5c40e881f0e561cdc3c681d303ee07c41a985350b8215dc1984ded8cfe381c21392a29bd3057c01081a70876458c33e8431084637b493d80950cfe19f421d83e706720cac018802720e208bc04580631aca37a40d0803f071601dc36a881d0d721cac00a90fb020a09fc0a78cfa9bdb19fc94a802082bf19fc01081a70876143c28880950cfa0f9c19c832b07c60fa48b1822f030a022c03180c70dd61bbc40e880d0dc21eac3ca8ded1bca00fc0af8d5b20ce36748d3919703fa028a8d3c39d08a5419e04a867f0cfa0f9c19c802707c61a1c11c924d01b603bc840415f834e025433f867d004210ec1f383390a1e0f8c1f4832b22c608bc045818500c6031c375881d0f561bbc40687951bda379401f86ed103e1af43708511034200540af91a71bfe0e9c2294ded80c60de4623c395071637b20d3c021034e311c6fb8021034e311c2108e118cfe4a8a623c67f0852108c95541a7a2c608bc0c2808b00c6031c376881f0e221ce43cf81a7188e02d46fb4c47834e00841228e07188e32a633e927a989708e48d74c47804209148b1822f0116061433e8d5b0342381c622c5eb0d47018c9404335830a022c6544245887e381a0d3d163045e022c0c28063018e1bbc40687950dda207c3cf87390e220af401084fd048a02d462581a9034e0de20d4c3951c21069e39c808b00260cd40fb859720cd02d615e822f030a022c33e868109a249142ce83c903ee24740fa83e90b9a003c0cf81a9034e07e43518165013a418c6228c4700ae02d2904d18d111d0916010867d048a482470c843f24f548268b1822f0116061403180c70dde20343ca86ed103e1ce43889245256209049574245a412458c117808b030a018c06386ef101a1cbc376881f0e720af401084fd048a35840d081f703e245842e085350b4215743f9c7f3104a20cc3544245a2c608bc045818500c6031c377880d0f2a1bb440f87390e220b74010867d248a492c9548e29048a47341c052b1a2c608bc045818500c6031c377880d0f2a1bb440f87390e220084922924b1c514826010867d2562386421f9208a563458c117808b030a018c06386ef101a1e54376881f0e721c440109245249638a411e92afa5260de2714c0630cfa4aa41bc8381072a15442fa8e28a55310dc21f8e22a497018c9545163830a0084045924b22c64a7633f8d7f084649ce8388d86a2c719fc21d80950cfa0f9c19580631afe458c3ca880d0dde031c111929d2431492e010867f24e6492c213842d255741c4706524ba4e608dc925516380c6458a954c39106f14a8e8388dfa9aaf022c03180c70dde20343ca83331aae0de41ca8d689aaf0ccc03180c70dde20343ca8d56a53303e406d5273804249cc6c85295a0e2388a949c3951c5149ce33e843f24e649ee12085f0a4e737bc92d924b1afe10a46c2525b845208cc6a5524b830a022c03180c70dde20343ca8d7f2477018c6c2833322c70de41ca8d889bdf10fc6e3c67d241132a608280bd8502452a010c021195202f47008dc71bde14146ed915d22c645028aece2d22ba08c4218808b00c606842ad91028a0b37bc0458185057a14126f7c0df01ce49ca282ce2d046219f433f8e010862025403180c70dd6207437085051b5a17fc70e86f5086a48fc65e45058a0a38b470084310462018c06386ef101a1e546f7806f0dda207c39c8239249a387491d928f0aa2078c0cd85e303ed48ee11880130bb207da6f7ce2d1c0210c40318d6b0ab60dfa6e3cca91b15141633f8e0107160e446f7906d1c3902f60108ca91c5a022c709850501ca36b46e58ddb1b16167415e80bd047241dc6e340bd9b1602f47168d6b034207dc39d880d0e5e177c05e806322c148d62b98c4f8ab62f7a282c021195238b4709842d189e376c6c5859d0a0a45766b5924b068514160108ca91c5a362c045815b0cfa1a048ae8dad0d821414561515d8d0208ec94c82fa989f00846548e2d085a022c0318185046e031c376881f0e221ce43cf8c4f1b15355e2ad83809953008491a8ca91aae457492d80df01ce4a8c91d525b9952008491a8d5722ba378411880950866061c04580630cfe19f406386eb103a1b8493d83431b2a17fc6eb925b247548fe0fe923ea4f70084219808b030e32a491a8d5722ba37841188063018e1bac40e87ab0dde20343ca8239249a4aec937cdcb1bad45760c3808b22ba08e4958915d047249ba8aed293045e4574937c6a7086608bc03180c70dde20343ca86eb103a1eac3708e071b6649bc04a867f0cfa49c4711925b83fa10d491fd25b25494576353924d0866018c06386ef101a1e54375881d0f56381c9378e229aaf48d4010927b247e355c07280df01ce48ec11d92ae9aaf008491a8ca924f648fc6f080950cfe19f406c83e706720cac1118433030e022c03180c70dde20343ca915d0476))) (q (q (ReplayFast.packedGroup 6 0x10d488682bd17b205a42cc859f0d4a36fe084810720c5355e06c81850796022c031843d087238346b28dfb066608cc06386ef101a1e541c0867d22490f2e6df83cb1aa6355c01092271b8e37846e892b38cfe18d4316867d2563156c2b9927f8bb230da913c021011610fc21d8dd11bc2374c2ad833325064a846ffc7931bcb207c3cf43cb879636fe20f8423084e371c70343cb9aae0f2c6e3922f0cfe371c045818500c6031c377880d0f2a36fc376881f0f3e1bac40e87ab0daa143c288867d1c0e37fc1d3845307d237946fb918d812a0f8a6f2c021011646349298d7e9b7f018c1c88dc2879706146ab808b00c610fc21d922f018e1bbc40687950796356c6df8d608797022c0c28063018e1bb440f879f0e7210ec0109227072209146fb8de5079616746bf52278116061403180c70dda207c3cf87390dd6207436a843f087600849138df71bca46341e352278116061403180c70dde20343ca86ed103e1c440109227057a498e93f8168a44f022c0c292631b21355e6ab92271ba14abe2128e00a44f489c6ab8dc724c14aae03180c70dd6207436a80770006440a951c0f90325489e6ab92271ba14a869298d76a44f355c0318021244e498294acd6b25031a9c6b7524186420642913c185083e022c21e8df71ab608cc06386ed103e1c4439c879f1bca0f1c9228d7e9bcb08cc06780d301160fa41f583ed1bca32bc02c8d7f244e02c28c6c063000a01da6abc08b00c6108c1c88d571b8e48bc9208ddb030e4632920cd571b8e48bc1c884230116018c0c2918d818e1bbc40687951b870de41bf832b066648d48c68e189aaf0e44211808b00c6355c6ed8d53030e370c6f0922f0ab649026e1c0d90846022c031867d087a374c6e191252505370e3ca880d0dde031c1168d769aaf108c221808b00c606146ab922f0882031c377880d0f2a1bac40e87ab019e034c1c8842300c619fc33e837906560f941f484530a22064a6abc43d030a0e44211808b00c60f74063888f845e14d61198d4687bb018c37686ef103e2034388879506f2057e0c28021011600441998169057a3612010c02102be0f7407280e72272372c29a43dd911e0f7433f92a300412b0e8d88de0911f0f740af888f1bc22b0c6e58dc295870f740af8dd0911f057c56183dd236237421eec0211586057c6ab83dd111e32a41a19138a2c700141bc488f87ba355c561815f0042022c031867f22c637842188d691bda1e5440686ef018e058c838862d0c6a15cc6b2855b111d44e633f9138a4fb19f493e516387ba2b0c0af80210cfe46bc1219139a0e2375a1eecd571586057c1ee8ca9227237821eec3910846355c33f80211586143c288815f0116018c93d8de11bda458c0b180c722420f728b1c62d0c6a15cc8b1527b8722108c03191af0446090c6bb8d53034249cc1bc832b066648d46e952738cfa1e643e88733239a074a6abc02102be355c9375271853e0bfa925c62d0d0218dc6bb82ff053e12a26abcd570cfe0084561850f20ce057c925815f00c62b0c010867f0a1e14446ab8239072246bc6f08423011619f4340833306f21e443ca881d101a1eac3778453078217840638163123a03e46f44d5782be00846ab926f8cfe41c49374d698862018c6b4832b066648d48c681a906fd48d633f867d22df02541f350efa1de036a6b4c43100c60de41c083950ab635a26abc15f1586371c6f08d570ab6372c6a94d5780c62b0c010867f0a1e14440af8dc71bc20e448b783dd086218b431a85730116355c44743dd886219fc33e86eb0dde207440687ab0f2a114c1bc837f07d20cac1ee918ca2df0e440af8ac31b8e3784218862d0c6a15cc045806306660de43ca880d0dde45946abc163018e088c11a92b69587057c010843f1bc22b0c1988d571b8717fc6ce4d5781b21a040af92b91587057c010843f1bc210dc31a862d0cfa2b0c6eb8d57068635942b9855b161d355e06c868102be008421b8ac31bae0bec1878dc29587057c010843f1bc2355c5619139868617fc6ca4ac3804210fc21b8d5702be37845618231072210ec20f808b00c618d4316857322724484063816322cb177c447513980c6368c8c69164a2431bbc40687951b7f0e44031916e9aaf057c010843b1aae44846e991391b7d448691a8d5702be008421f8de1158608c41c8841f019e036406b808b00c60ccc2ce927103c6066c0fb91210e7549c62a892830f26095440f81f90e7207d291ac0210876057c91a924b9b96374a91ac41f0116057c010843f1bc22b0c118806302c645ce06386ef101a1e541c8916f86660de26abc15f00422b0c21d80d90d02355c8b78dd305f60c3c6df516f804210fc31686350ae6057c6f080d90cfa1a042ce8bdf0ab645ca6abc15f004210fc6f08ac3046210ec20f80d90116018c3408163018e1bbc40687950e5e4adc0d0855b2506076495a8dd29587008421f815f1586355c1a18d769aaf008421f8ac302be378421d841f0c6a18b42b98d5702c6458e447855b0bfe352a6abcded1aae4a826f6c22b046a352a5e4d16f1ae52b0e0af8dcb1aed069e01c833307da0284372880d0f2a492a0afc0210cfe057c07381a725450cc621b8dfa834f00840af80df01ce2b0c04880e50a6a0d4c15e80dd00e219fc31a862d0cfa1a041988de91b8e069c93885730dea0f8c6b284090ab6) (ReplayFast.packedGroup 6 0x20343978bc905fe072c13f919f0f852f2608383dd0f221b240458063018e18b431a85730722312c5e48d6b1aa635bc21d82bd22424822625c1070f222f249408d529793022c03180c70dda207c38886eb103a1b54010815b255601dc2ad80011bc248340b44791a45e37b40e546c9820e110c1ee8bc91b210f7606c839100c619f4340843f07ba03040c391e91ad60bfc13f928d1b150f7608383dd0d9246dc1168d4a8d930f7406c868102ba0bfc13f843d0116018c06386ef101a1cbc36491d11ac11b26045806322e50f7606c8391020e022c1ee459f80ee166636a881d0f220de2219c0d90d020bfc13f915b1a950f7633e8d731a8e089c89292aa87970af455d415d8722057421e80d9020e022c031867d24364984063415d887a041c04580631ae635dc11483dd018d041e1e58239020e107c0ae8599235e10cc7088e008b33057420f8239085210bc198924d1b8e1b22198c67f1c3a3834833850e82bb107c33f842308424abc28790671bed041e0ae8107030a372c93791e8820f372c083815d079608e40378021035246bc2cf92930b320cc22cfcdd71bc203f4926922b01b5166633f86810b310cc69168d9083530cc40d4925f1ba106a67038109887237ea083c3cb0472022c340810705ba0bfc13f81091b8e072c2cf8105249608c48a54109820e0f2c11c868105fe0a7c0ae80210116018c08481cb24a2457421b843b1b0e383411881a88b3f041c1e582390d020bfc14f815d0042022c0318cfb19de49341188cf70353031c92b8de50dd9042631686371ae9041e0ae83cb0472008404580630cfe041c8d7925d018e1bb4377881f101a1e7c3ca81090b3e4994282850f20ce36dc0d4833324ae38a22cfc3cb0472057408391af00de008433f868124d6166615e89150d4e036c07e8e22820f05740458063020e110492e80c70b32375c21b8dda8b331bb440f879f02ba1104010808b2476141421b843b2552495c7064441887e10e470e410782ba0f2c11c80210116018c220925d018e1bb440f879f020e04266bb8dd71bc2493492b8dd2820f022c03180c70dda207c39c8711019e05741e5823900de008433f867d0d0249ac15e8bd9242a05a435386a51bea003c084810718a2388c83681f1221a17042cf90628883022c33f867d0d0210f421c8e0d1bae31346df8d86834f0af42cc415d879608e40378021011619fc3408441189606146e580f901b6024404a89151ba232ac6e9815d034d312e6e584410796312c9278ca925263742915d22b1ba54a4e010867f0cfa1a04700850f1c0e419c6bf82bd17b249fe2ce8df6a49f312c93f92931ba1312e22083cb0042022c031867f0722493c625925d018e1bb440f879f24ca35dc6f08ddb24ae143c8338dd2a4cb1bbc40687950dda207c3cf87110796008404580630cfe1414287906706f236dc00892648a0b00840458e2d1b16141492b8e12a49f11041e5823900de008404580630cfe19f493f925d018e1bb440f879f252635dc6f092571ba60254927529388820f2c11c806f0042056c33f868101f2036c48a86a7241949fe2208c4b98960f2a220cdcb0881495e1999252a2bb45746c54d75887e12b2679c1851ba111062208dd11aea1104010867f0cfa1a047038d7f057a2f162ec8bd8888335d41e580210116018c1c88441030a060c8f48de119e610ec6e9833325421e844068795178911066ba925d0042022c03180c708821bb440f879f24ae376c6f0843b1ba60ccc9505257879635d492e808b00c6031c37887fb0eee1bbc40687950dda207c39c87110882033c11c806f004248ec15e81690022003c94781f10aa207e492b523b9b1610ec6dbc6ef101a1e5491d4441872235d41e5808b00c6031c377880d0f2a11049288bc5a4fe36da220c08b00c6031c376881f0e22110c27e84410722033c06983cb047201bc010867f0cfa1a0493582bd242a2f140b486a71bea03fc081833919d20f9402e835d027149fe11c806f052e079c2a8837e9aeb008404580630cfe19f4340843f087a47a46ba8dd1189235fc7008df71b7f0af4117859997b2031c2cc859f0d4a1bb440f87111b7e05a28f4c185030e376a6bac08b00c649fc06391e91aea08bc6db4d75a3d235d293fd1e9087a0e441ee8db6a3d3033c8f483caa4c34494377880d0f2a1bb440f871125064a3c0af8dd28797372c1e54d69845a43ea2acd1391bb50f2e2ac80210796371c6b48dd0a45719fc33e922b12d135a66f092b31aa50f2e1e585591bae354c010867f0c6a18b433e84391ba215cc6abd2271bc115661e58559083e355c6e38e110cfe107c287802102b619f434084310d92388c04a83e320da1164623920d1789355e6ab84331c5a10c49304d57883e371a2acc5590796355c0c2808b00c6371c91780c70dde20343ca8dc31ad238426e1c0631c0e4a4c6e14d57804219fc31a862d0cfa10dc21f92a906624ac46b245599aae371c94a81850116018c6ab8dc7245e031c91780210cfe18d4316867d0ae649842ac92278ab649fa2acc6ed103e1ce438881850042022c33f867d0d0238b46288d91057a06845ec816903e22f5c3528109020e17042ac90629aaf0f2c6ab922f24c218d43168573252a008433f8681244e156c5eb82bd24e9489e0c2808b00c6031c376881f0e22008433f867d0d0238b46288e231b22)) (q (ReplayFast.packedGroup 6 0x41c084867f0cfa0cc46558de10dea46a46e943539aa6378433f86350c5a19f42b98dd10ab630da198c6810cfe00841e5815d8002039c0838d9106a649d46bb41098cfe18d4316867d0d02369c6eb8e231b0e0af43538bd91c3a16742f18e0d17ae10ec1988572820f041c21c8dc700020394340867f004235cc1e58d94820f000407380210cfe1a046eb83cb1b0d0006010800102ba0004083841f236100060838001021248c42ac410982120af434080210cfe2aea0d4c1fd163d069e8aa8db28213041c6bf842f253a362a083c021020e04240aec1cb0cfe19f42ec8b00821319f4083824300021a0417f81a7021208940ae91c104fe022c6b2829f19f604140c1914a82bb069c0848225020e1a0412182ff04fe000404580630cfa43ec39987d10de6031c0c384410be1042600081072386361a083c1a70002041c010808b00c60f7491c80c70dda207c3888739021205743648dd1035248e41ee808b0cfe19f434082bd17b224540b48505001e040c0f881f903fa07ec8cb927f08651b260ae810900020f740458063034e041c91c80c70dda207c3cf86eb103a1b84010867f0cfa1b246eb8de124ae374c04a86f5086a48fc65546c982ba042400083dd0116018c0d381072472031c377880d0f2a1bb440f87390e22008433f867d0d020af45ec891502d20044007810303e207e40fe81fb0a0a10cc2f18380886733a46618d4300b610ca282c6810cfe19f45ec85d91c4505766bf80011b0e35dc0848d9107ba022c03181a7020e48e406386ed103e1e7c33f90710d4e1412084c00107ba022c03181a7020e042491c80c70dda207c39c87110cfa09040ae86c91bae10e42fa85510ac637449218dde8d9309040008021011619fc34082bd122a05a4007810303e207e40fe81fb2522338465b8d3b1952016c06780ac82bb090433e8d87087217d42a885631afe490c6c7410980020f740d3808b00c6042491780c70dda1bbc40f880d0e221ce4397815d0d9237440108001035248bc1ee808b0cfe19f434082bd17b205a400781f103fa465c3c887c3a34235ba3c8c00107ba022c01082bd02d203fc340867f1226018c87d916104fe177c0a792668d9305746bf415f83f2092a0aec00107ba022c0318109245e031c377880d0e5e1bb440f87390e221bac40e86d5034e00840ae815f0d920af46a98de10ab64582364c62d0c6a15cc010808b0cfe19f43408bd9122a05a45eb800f0206178c0f88ce9255a07e40fe805d198610ce07880ac82bf18b408486350ae6008433f867d02be355c6a9415f9a8e000408483dd245e057c31686350ae6008433f867d244e022c03180c70dde20343ca8dc282bf0084000810902ba0f740458063245e031c376881f0f3e10dc6c8922d0a09057631686350ae619fc33e8d65244e388a084c00107ba041c045867d02be0424219921b0f221b240ae8d528d93022c03180c70dda207c39c8711000204240d380210cfe1a0415e891502d2003c0f881f903fa07ec93c86c88f2300041ee808b020e10cc90d815f021219f40ae8d64886700041ee815f1afd0f760c2913923d1057e0af83dd020e486c0d380210116018c33f8681018e1bb440f87110e7210cc6a982bd122a05a400781f103f207f40fd86c99942460469044338dde2034397843900c619f48e743dd8002008433f86810796375a0afc0210116018c33f867d07ba10e493e8d77030a031c21986ed07060e2c40f8d7b0e221e7c836815f0be2361406683c707d2118a1eec0011b0d069e0838021034e0f74351cd9d0686352c9598db287bb069c16e8001020e369c2ea84391585069e0838d9d020e36540c28d730f860e546d540018002107c21184271c0e46c421192af004219fc3408dd107964a72000c3dd034e00042ff8e0687bb041c0008d9c834f000434081a704860bfc1ee82911b710f760838d9d23621a0412182ff04fe022c031843f1ab638041138187018e45446bf41a78002041c010808b00c619fc33e868107ba1a8c6549239087e10f48f48c491bee38046e881a71afd1a8e0008cf300020f74364808b0cfa1a8c6a9822702ba35da351c08b00c600041ee8229018e1bb440f87110d92008433e85eb0f220af40b4800f0d46356a3c8c0011afd1b2604580630cfa036421f91e91ab6374411980c70dde203439791251ab6018c8b08d7e87bb041c6ce415d83423112000c107004219fc31a862d0cfa05740008343039615cc2ff92271a950006083815d00421b243c8815d0042041c000415d82ba19f4943815d19520f740c2927a87bb0e44083808b00c60f7490d8bc5818e1bac377881d101a1b543ca916300ed1f0e0458063020e486c06386ef101a1e54376881f0e220084901926287bb041c1ee87c324b6089c6a947c382ba0e44219c08b0cfa351c8e692aa87bb041c6b9415d820e00841ee815d06861b242198791830a1e42219c021020e0f740ae834300031b2492e83910116018c06386eb0dda207440f86d50e2210cc00082bd0f2317fc6f040018042022c0318169000201da364c67f0cfa1a049018bc51b6510ce6b985ff1b2105761ee80d90d0210fc0ae91e924e245020aec43f07ba036431686810c6e46d40ae43dd8722041c1ee87910d9206146f085ff1b2a018c6a584330ab61aea364c10707ba1e4406c808b00c61a0406386c90dde) (ReplayFast.packedGroup 6 0x1a0405f8095000243e40ba803107ce03648c74001800234241e580011a0a02fc68983e3018602ec060802102e2018c31a862d0ab2072c2b9918715822a048b0912b0d761bd41c88d168ab3008433e8243251102fe87f80011a0a000468a83e3004219f434082451a12090c17f827f017e1ccc2f885ed0fa210e42a887991a2e4a0c68943e380420f8c2f285590d820d0e2cf83428ab30f8c04a867f0cfa1a042ac817500620f9c06c86c88ab30f8c1e580210002018c6828d131a16089c2ac81cb0862156c91b43e3a1fe0f8a360cdcb00410f8e01083e30d0208fc17f8291000234321f1c3e30bcb43fc0728021000247921f1c02107c6088c2f290f9231d1796340802104460bec0008d05044e474c68543e387c6008400081710bca176c0e545e587c6107c8d8802087c70f8c046808f1b090f8e0008171079600842f286c904860f740e58063018e1bac40e86d507c616743608d608d9343e48c780208bcb008416e80011a2a34142f2841f085a2b0a2f2c0011a2a023c01080630d02031c37782451a122034121872f23120bfa1e5c021000218e4316868104760bec17f830f23b60a9a0b9c43f19510086000802121fe343a010c021000219fc0b983cb0882167c2f281090876143c2cc90f91a16347429191448bcb19f433f8095000218b434086370bca1bcc68945e58cfa19fc04a862d0d0218dc38186c90002018c2f247038002018c87c85e59a1634b468e80e50862031c377880d0f2a17948f192348bcb000468e8d0b086a45122cfc43d19510f2e0b9800100c60f2c05d80c3021210ec91a859906560ce487c8d111a26311c01f859e8797008492d867f02e602540008681079636746898d5b01ca43e40ba810d0bc90f2e01081730cfa19fc04a862d0d0218dc1e586f3a1f21b260ba803107ce10ec25643cba4b6156400080631a3a342c6829187086203941e59235067234441c592ab0d76002c0e945598cfa0004031843d246a00c419c90e51a22342c6898d051a1200fc1c580e500ee1b5440e872b239d05ce0b9855887bb368c6b9859d1b6505ce0b983dc8d4729cc1718a708bcb33d42f28cda82e743fc0b945e58502054487845998c5a18dc25443e38cfe1a040498175021a43e46658cef07c6351a0b9c173000234546548333085200840008d0b0452341468481a11a32018c1ca8505a4e60de2220d21b247235ca1f1c151220105ce010843f0b32000421f81090872110420f80631a16345468b8d130452023c8b941078666448a010c00102e2018c33f867d0d02041c0108d0f19e23784049817502e600c40868cd502a20f8c04682310b3a374c1f38dd1083e10d421d84411bae376c1c8818b21e90f8e6bb8021820e1a2433f86870cfa00842f282390a0a1a8c1228443012a0f8c1f3928b1bd117962f283dda1fe0f722f2c107245e008400080630cfe19f42f2809507ce00c419590e51a3a34148c3843107021e643e887330002018c8b08d088a0b19fc34085048d8f02348a546a3800205c468b8d1d249a46f2010c0210d4600040b88437255210ec706859d1b0d17960838559a1fe091600092548043107c06b80d3020e0004031867f0d02039c01082450212156490c83dd21f205d401780ff021a35fc67a8cdb011a054406391e10dde09fc6c94559800200841228109020e48bc2ac4245800205c4122843b24fe35fa2acc0e7083e034c031867f0d020f7487c817501fe04346bf8d5b19ea336c046828102a2453a1eec0011a25008606c80d701a6041c00081710cfe1a041ee90f902ea00bc08692190ab2078c2a886a3087617941c880e7083e018c0108d8519ee337c046803b02a243d2351c1070b320f722acc68101a619fc0ba810d01fe43e400081710b3210ec2ac85e58312340467b859d19dd156690c80e7083e00040b880630ab210cc04680c70dde203438087c300c6156c6808ce9050246622acc0e7083e018c0108e191ac2361467b8cdf034202342ac4599a1f248722acc28102a21792219cd910ab6351a1eec0011a3a05c48de83cb887600048ea4107800219fc340823d02ba11040838d0f1bae024c0ba8023253200046788d0f0cfe1a040498175021a33540a8817300c6107c21e8dd31ba20ccc1e541078cfa08f42f8815d000218b431b843f0866041c1ee8d168867000421f8109083e035c069815d0882018c33f86811afe344c046822f21f205d40638cf501fe04343778cdb101a0544380814508660a046ad4107800210fc21e862d0c6e041c68a83dda1f212b2083c3dd000210fc084841f01ae034c0ae8441047a018c33f8681020e43e40ba802f01fe04340f18551250600843cb822f0ff633bc665870324b1041e000843f0212107c0ae8441047a3424117810687bb000421f8109087a107c069815d088219fc34085591ac2361468a8233011a0f722acc001087e042420f888f0666023c1c8815d0882018c8914505812605d401192988883000407390ff1a2d10ce00080630cfe1a0468990f902ea33d401780ff021a336c0a8814504fe47821eed0f902ea33dc07f80bc87970e442cc80748663449c36a415d8872371a084c189031a33f487c8d1a820f19f4892802180c6023c36392828003008400080dd01ca039c0838109252e369c04886a3048610e488d90ee8213372c083c15d0042000407280df01ce)))) (q (q (q (ReplayFast.packedGroup 6 0x61433f81a9248a41c40f880b524a6499a05ac0b51b66350c0cf83dc879701bc31a862d056607942c4856883530af40c28ce3099e1a9c933417380de0a5c0a74171817e008403780f30d0a0914345832900fa0134027801d01060e0c52b830107ce0af422081851a5a09040f181e102e2154413f8297237648843ba87790eee20343e887fb0f2a1c5c39e8ce302e634dc0cf83ca82e70614922842b099e0dec93440bf87ce0af412280210cfe1a0405f8abb000205cc83940bf800231b433f8c95035202fa1f3c021048a01bc0008c6901e636146b9868b0d121a1c52b807d0432013c02680531996328c64f8d7b07c7106c0bb83ef14250916010806f0d161a1c07c824502130d0c08480f904720952122c0f90472091412b43c380660db21a1c06f00a2439a122c001064231c20f8c421085a388a0b8c6811135057606386f10ff61f3c2834109a216087a03fc05121610086010807f1a2a042492a8d051a1e496c33f843f1a3241c468b84210002317c0338a571a0606741228d12821301fc68a808f0042343c682925b0212342c0008c5f0d161a1c3408a571a06342410c81fb0d45042668781091a16019c68d92330002317c035830114ae340c0ae8171193501fe010807f1ba636541a18de103e217fc89c43439aa636540008c7503e244e46ec834314ae34ba1a1c43f0842089c033819d1ba20916199838d0a0907c66ed84cf000231d452b8d951a5e1a2c33f86871aee08640fd8a7a834f01ac028808080ff008433f83c300fe41c40d38da3235638620d4d0710685069e01083c300fe06a40d3867f20e207c4847834283e3496c0c2808b1b6635bc7118067084203a406386ed103e1ce40008c9501e6022c6c8920d034207c40fc81fd2276330a0d4c08b030a496c0d4867f20e209148d2867f20e20d0c52b806b085a0c040c2808b02e2019c2ff8cb702ba34ea1a1c001228d091631a862d240615cc8b241a9860219fc8388001192a36cc7118a57084203a46a183e303f6364203fc3c300fe491c70c415d8406038487b40bf8002091203fc021000201fc63380bf07cd01fe01083c300fe1564216815d08660d0a0aec067004201fc1e1925b030a022c0d48ca301c20574063455980021a2c33f86870d0232546c8920d1c5a295c26782191a8607ec58f407f800231b46b9807f07cd0f8e6b7806721ed0f7615e808b0e7202d40f881fd1985069e92d867f0cfa1a041ee8d4b1ae6480c0d38db312322f645e082e5016a207c396919f1b390f0e010925b030a022c00083c3190235846c2806703420af421983cb9b0a368c345867f0d0e1a0410e8cb303fa038458f81f10e72207c37680c70a06384c8388e0d084637da1e1c0210cfe0f2c838855900fe06a421983c2817f19fc83880be878719fc838800120e60af433f8681157506a615e802124b60614045868b0cfe1a1c33e8681043a06a41f181fd01c22c7c4668b21099e0f0c6b580c7034248420d4c0010cfe1a0483981a918a901fe15e80fb0cfe41c4000868b0d0e1a0431b8c6d1b5a01ac267891514ae08646948b1f03fe329c02680b1238e01fc8378765199e36646d5848717a1156633f907124b606140008c691ae6351c6c580670856133c219867f20e2362c07d808b1946038406386f10ff61f3c0c985110a0d14d637880c6879700841e585351a8e0af42198d4b1a8e359434586890d0e1a0410e841919420fb40fe8b1c8a6b00841e583e7086610fc33f850f0a22019c92d868b0d121a1c33e8681043a10642ac82bd0a6a369c65b81fd16422c7c1e08b1c8a6b019c0c2808b084216646538cbb01d2031c377880d0a6a32ba2ccc421057a03cc033806b030a022c34080e307da031c58e86eb03fa07fc40e8d290f560144229838300fd156692d8185011635cc6518d871b12038421080c70dde35fc406853586660e3488f43e787ce10ce026806b22290f9e34586890cfe1a1c340821d08320f9c15e83e30866369c70e81fd099e2c7a1f1c68b0d0e087433f8681194e32f426783e3163d10ce33f868107da2c745e681fd099e36b21f3c68b0d0e087433f8d731946362c6c384cf07da2cb41f1ca57193d0f2e92d8185011600046338c8518d231b403380e908420af40d080c70dda207c39c81f103f207f40fd8c5518c6024402b80ed01590f1e07e8353886e036a1a1c001192a09163538c8c82eb45d405140218c6a18b433e8681004205d492a81851ba6354c6bb8de10b3a15cc6e883530ab6058c5ef417582ea343c6f7810882eb37bc8f440218b3200840ba92550686423c03686390c5a09121a1c0010c6a18b433e868118ce31d46408c95057a16742b98c4f18f905d60ba8dc6848b0c8415181cba35a053a0bac43f017f18b431b84a2804301b40108d2d000219fc6348d851a8e019c05f8d91085a0574063817524d905766c28d91085a351c03386ef101a1e540ae4175a0e205d46c3415d9afe0ccc2198380810b014c04240bf80da371c6c2815d1b0e10846a38067000231a40108d2d087e02fc063817581c6328c0b8c04d222902fe6c28d7f066634246c584cf084200046348d2d0dda207c3cf83c707d60fb46bd8ca300a64452010c021045e08b46a940218a6a35da000c0211b9602fc0008343004102fe87f802100021a0411f82ff053e0f8c8a1817304890006010867f0cfa) (ReplayFast.packedGroup 6 0x207439b81f303f207ec0e48fa482bf055c81140c7828e1b040af80c71eea3ecc7ee8ecf0116061411982bd034207dc39f87d10e2e1b22090c1ad0391031e0638f731d963ebc73190ed1e2201b40a7802f003604840ce8f950e0205dc7d78e6301ca022c01d91010dae207c371809f050707e40e041218e0205dc0728067030a022c01d81030452440436a86d7103a207c35c870f0e561b8c00a816502ce028404f84710576173414140c7a1da08a404680c71dfe3dbc72a8ebd0076068407281fd03e61cec39f880d0fa21b643738703013e04841b940c7a1da08a40368185057a11040a78229011a0af40d081f70e72207c376873b101a1cbc35f8067030a03fc2ac871101ca031c8b0873302ee00ec00a83771db91cce7538039002a0ddc79747119c8605dc71b4441811a3b1c78581fd020605dc0fa844102c9057e0a3815f1eea3f74036814f0036045408582d30de5057e0a3815f0e211c5629f80348e23360c036814f00361bd2380c1571fd50a0e0338d81002a07440e985370506418a0afc6c1028e1c040af470381ca4402380c06d029e00bc00d80ff022a042c16986f31dfe395401d80e503420234114837303e607e40fd81c51ed10dce0d08067011a1cec40686bf0db21cbc00a807722c20dcc7c146f581da024405780ad03221bbc2e982d904311bce0768091057a02bc05681930322174c35a84f905b21a84327862719ba16d44c88b5682bf1b040a38e5f1ede03b4036814f0a06006c0728d5f01da057c0cf86ef1f211bc60ab8fd08ddf03b404880af015a064c0c885d304261ad482f415f80360af40468229012207dc39c881f015a1d3c0af46c98d921bae036814e8d93022c07f810b02ca05dc78b46c1828e072e03681ca8d4707cc39c881f0e9e140c125468583fa07ec7604559811a061415e855902c9105e026806d22290f9e8ac8738828f051c1f38fc71fe23dfc7f18f57034204140c1808b044e019c2198ed901c207f40f98739103e1bb4063841714ae3e9220bc227011606840fe81f30e76203435f8067008645fc00a837720410f9e1f38f751f663f747a7808b030a0af408280670466068414086a287cf08a4219841707ce3dcc7a68185020a0a04223c4470c6f295c7ca444780ce48a21f3c229011a06842238f431d6a0af40fb8739103e1d3c7a981fd01c20f9c12544478502068404680670452111c75e81fd22f9111e1408189034202340338229057a1b0220bc22900d63ebc7b78f4b1d8e02340c282bd020a07f40fa873f0fa21c5c0b2817722263c2a1eec5d3082d051e1ee81471f8e3fc47bf8fe31cf23d5c22381552045111e08281830342022c1138067088e3ca407690f303f2204a223c1050306039403391312201051e1ee84471f663ebc72f8f6f1e960af40c2810500c608a407685050e7620343808449028d1416046809103ee07d40cf81f922223e42224c1551fa1111e1ee8233088e0a047a18f4f1c963d3404582bd034207dc39d8739101a207c36c874f01da1124281c301032111260728233049607e48e38ef71ec6055c88044478466019c31b8e551eea3dcc7a180e5011a06840c490fb21e21cbc0a8880d1dfe1cec8e381f903e50f9e18082ac87bb14141ee84cb08920f9c7d98faf1cbe3dbc7638229011a0af403180e5030a07f40fa87390e7e207c3e886ed0dce031c95285031fa6111c8388fce8a07039403182290a06031a1f3c28107ce3d0a224c5050892141404581850c6e3ecc7d78e5f1e963b1c11482bd00c604140fe868503e918de0c2808b00ce08cc31b8fdd1e9e0af40d086c1820a1a8e0fb8685a2921cea31bc23300ce022c31b82bd034207dc39d880d0e5e43ea31bc233030a18dc7a645059f8e3fc47bf8fe31cf23d5c76c8067044e022c0d080e50306041401c81fd03e61cec39c880d103e1afc36c86ed002a01dc063837120410f7628283dd08933dbc7ba8ebd1ee6019c119808903fa475a1eec505011606142248185011608cc1ee8fdd1e9e0af40d0810502d2156622081f687bb08cc0c28559020a0f7431bce6301ca1796878859f82aa3faa2ccc50f08fa13b21eec23300ce061404582bd07b91566119806701163d3475a82bd21f607f48bd81f48a0b14147b782811e851416045818507ce11267d98faf1e963b1c11482bd020a07f40b481f5088347cc38a43e7830a022c033823305023d3c7258f4d1d6a039415e81a1007207f40fb873b0e721cfc406881f0fa21b6437686e700ee031c0518383083e11241f48f6107c703ec23143dda1f605a4903873287971a4434f8328848b3eec0f8c2811ea506a640e870e82e3022407082030086027a084c21f017f03bc12b40b580620db2010d0ff004101f60008c708043008405a8d151a2601a421482451a16343c686800118be03cc684822f1a5a01bc52b807d1a06006c01b804d00a607ec0b98c9b1a2233ac07083ef031205d205ac0b5004202fc6ca800118ea03cc6bb8dd300de1a2c344868714ae01f46978219009e013402981fb19aa32ac1f18dcc817f000463a80f300de1a2c3438108816b02fc84780bf01e60f9c15e8021048a11040c28d2d00de1a2c34286870d020c041948a57010601f410c801d0036013c026817102e60f2c13f92210ef21ddc3b987d10ff6207c38b87a30e7a02d46d18cdf1966327c0bb8a10816b)) (q (ReplayFast.packedGroup 6 0x27c372919114ae397c378807288933eec16e8ec70dea3e4407083112416295c7a58e5f00720ab413f84490ab11d3694f80768deb03840fe8d5d044a0234021819f03e60aec39d87270c6f06fc2e185e58d0615763c3830486770cf419d86408ab301cc884872a8a2b111c7dd450584860bf2223c0c7088b0c44076819087c701cc36a81358dfa468a063c021018e141409a881286e31b4c35441d7809e420a0d2c1770ab1057e3a787bd0a2904d601080c70a0a0dc47b9815f1d96111c7f1827f0bca398c01c80e1030a022c6c0822700ce04d439681ed23161b748ee8077083e0e0c0d28f950c6e02841f4844507c63fa20d2c03901c207b436e80770e5a1c948c5819d040606fc3e985c9069611341fc81a38f521d3a09ac03901c20614045822700ce09fc0e881d70336003c0d281a3033a3e5431b81351e22016c2ae920523161bd404f455d850600e4070809f0dca46443a64135807203840458d81044e019c2ae920522e2462c448912d2322027c050816502ce01dc039820502ae1cdc3f587b30e2204d423683490911157601c80e11b021d3436a86d70352462c448816502ce027c102873710421fac388813508da15723a6c80d00ed18de0bb88151e21179631b80e1044e067410181d1225e1d341258301211d111e7f18f4d04fe03841138185020a111c2f28e628e631cc484e814a888f089c2234815821648921b8c5050342089c0af8021018e09fc1b88ebd03fa07cc39d919d0e5d0dc60d0822706e207dc0f982bd03fa3b620afc5050042031c0af881384fe3f740d08ff1045e3dd415e81f706e31cec8ce81d082bf10cc2828021018e057c7b983711cc51bd60fc90ba86e33f8c0c2808b1b0609fc01086f51e22040c1b8819d1f2a015c377480d86ea3f9a2aec6c50aba3f9a1b8cd830dea3c4401d80e5044e019c0e8872d03da1b748ee80770d7a0dc47f346f580aa1bd20afc505086600840af80c68ee707dc8bc877282bf0684113827f101a39e4397872d03da45e436e81f303f2471c794815f0e05203613f81a1044e1cbc39681ed22f21b740fb81f3057a07e472a91c71dfe1c0c0ab8f889017454c0a5455982061562404d16706f5141601080c704fe3dbc7e38faf1f660af411785051d8e07f407081f50e761cf49079191242e1b9c3998301211e397c01c87d3032203ec7e7844d00ed2016082814a8a0b3f1c7d78021018e09fc7b78185057a03b411781910a0a0c0439e921705dd0aee11282ba82eb02240ba480380ce440a239c657237d11c623884728ff7023c94d46bb80d21aea2acc22f0ab11fd604691fa8fe3039c8d347ef811e495a19ac23306691fb6215915e8fcb02248ff47e38aea42b23edc05b21551f66211928e8fa7022495247d1845a45fa1d2c3a7074901de031807680e7018c039407980c601e203ac06300e901ee031807a8a9b191c2a64165811605920e8c06703a1028e04480a283e702340f941678116059a0b4c08b02d10df6034837c86f701a41bd409f8112027a1e4c08f07910de60348378870301a41c0437f80d20dfa0eac06703a9076603381d883a7019c0e941d780ce075a0a5c065029505260328148828b01940a240a18112028213dc64b04f509e6325827884fb192c13e448f8c92123a246c6490919122e324848a84ef192c13b41f7811a07da1e6c08f079919be322866e8ce7191433944898c9212220fac08d03e9153e323854e8a93191c2a4454b8c8e152a3e7c64d21211f2640a88088f8720543f64763902a1d8a3dfc8150fc51cfe412873e8e8720943a1471b904a1c6a35fc80d0d7d1eee40687ba8e4f2034393479d903a48f235cc81d0d711e2640e879c8f0f1e243c347718f121dc23afc7890ebd1d2e3c4874a8e471e24391470d8f121c323dec7db0fb11ed63ed87c88f5f1f6c3da47a98fb61ea2390c7db0e411e9e40187f48f47200c3f7479f90061e9a3cac8030fc91b1641886c48f2320c43f8477b8ef61f4a3c6c77b0f7d1de63bd87ae8e531f4439447778ff61ef235ec81f0d791dd640f878c8e4b207c3924683905a1a0a3a7c82b0d051cfe41186828e7320a43414737904e1a0a310c80b0c411b164028620802b1b1400a46c38d86005235fc6bf00291af635e80148d731ae400a4733857a061411782ee8e5f019c6b4472b820a019488347118c96472a387c65f21bd1bb633090e08dc7016c85746d981f641ea1efc09507bd02c604880b083c301bc0f043e1812a0f821f2c09507c916c633e85b083d301bc0f441e580de07920f1c06f03c5079e03781e6859b1a0416646778c9a19da24bc64f092d13a633f84e88b6b19f42da44eb8cfe13aa276c67f09d9139e33f84e6810701ac04140af812202ba056c091015902ce04880b2893b193c24e44998c9e126224ac64f0929126e327849a8b6719f42d945b78cfa16da2d7c67d0b5d020603580808cf3193433c467b8c9a19ea169c68105a50b2e34082ca8d93024c829416f812605ba0b6c09302d913be33f84ee8d83000464444418002321220bc00118f90dde0008c7886e7000462c414f800232420a3c2432371031e0a380c7029e3f1a15dd0a903e5053e7f181a11efe022c7f8822721da3ca40a78ed901c207f4020817723d5053e8768f291efe105c73c8ff101ca3f8c0d0808b044e01b40a7802f0036408c0ab91010daa) (ReplayFast.packedGroup 6 0x3f9266dc2f104d60b2a66aca9d199f160454b4ccb8a5e152a661c6b30d41050627b84948277050400d813a997b17643554cbb8b86208265bc4770ec932ce3d385a4995f11dc24a4cab8c921ce2654c0f108c9329e228851a9947163c33b436f8c961ce21b2c365003e0dba650c7af0e9d145e27f8516993f13cc23b8496993718742a445a58b76169264ac47709350b1617182c4992302240468c36991b17145e04c898cd212b2642c6690549320623a849898fb1ad42954c7984ba31d6172828698e31ce43d385a698db11d424b4c698ed6319e3f591d898c7160433745a58bb2169262fc4f507ae139a3d2c7910f49316627f84d698ab1ebc40c90be98a31ecc2454c4f8ca642fa626c44f0b8a0fea625c2790c3242fa624c47d09d1311e16b86a0988b279c1824c37849208225efc12d02fd2f663d3873897af1c8c3414bcd9042097c8cd82c69783023c0448bc09793471485f4bc1889e0fea5abc08b011205f2596c46d09b12c863cf871e963f02449424b1d89ea13b2580c059015d2b0e8c6916f06724202395c0fb0e552b068c5879292330ccc1cb891586f620b619880768ee71dcc73282371cd50d4e07d83528fdb01943f6909f02951dce11582291cf51cf602680ae8e67044c3754715822605b2270c4e10d911c060299078828b062414081448de711f4278850909cd0c7e086816c80a3038c02283f301450006028800112263f7a177c3150331091601e8076834b150438a400180a200044168914800301443998773000203e438081a483e3150c32041a5922a08b40d08321048a400a000c0f90e02244c0d09003034a00044899003122a068411682bd03ee1cf490b818506020c7c17782cf04fe07c4375801b0de51dce02880f90e6608b40d08919222e39540c883151cf2091615e87730489246602889131ce201444898f7900a21ccc48980f908661c0448c4a138f360de2508c327063e1a824c8c4750929246680181a10349094611d80f9062a094248ac0f90321244e07c9240919b00bc09b431b86361a8244dd1fd014106960d28ed4911f173c2da41a5834a3c8a418c01b210520b61908f78903f01b406d480d862a202e11d91ec846308c48b8473380a203e49208fba8e57148c0cb424586020c84399827f21da0912380c23b062a095a37bc4fb0d411bd617e86ef84d6429a35cc23b04ad14de0d781c6878f08ec1e344498be617c4223c5390b69111623a8764818f0cb41bc4051818e01447f6414780da051a028c0c700a23f7a1f1c33b06d50afe21f8444825f090c8464051818e01447bc40c7818e111c2248fb31fba3dd4767914d1cce037c01c812f1e2e482c7a7818307c605547fc412f825e055c7fc412f9b3e05dc081803901be0684045822d00ce01cc36a86d7225e349435c88910e5e45dc0f981f70cba14dc0ff82bf025d1b9e1f980a08b3f03dc83e455987624282237c4fb092d11262248227088e031c2ac8f731d7a06840fe80e103e61cec90791910dce453472a803900ee1f4c226846f01f63e1a2acc447018e0144765914d1cc615642cf8f4d24161c047884559a29a398c18880e10dde15647a646ef807201cc36a86fd104911267b784491f5d0f8e08283e2842b468c84e86c28427085410986a086270c4c35046a3a3362082342c1c90a2b00cc1b441c18b9e0702281c1d30e6a1e6c1be4445848617ca09ac1350ded0aee0c181051015014622280510892031c28180cd01f603940d082250dde0aec8098ed503fa00e40f9873b241e46443738077089a1f4a15dc68501ca0684112808d05ba0c4490582f70dc21b5435181fd00721f4c15d80770b8a11341828e090a291a160d082250d0a3b540fe86f51a4a07ca342c0e5044a0c4417b86d50dea3a9c772803b0d0a01da37ac6d50dc203940fe80390fa6027c03b8177089a3cda377c0e50342089437780e5044a0c4417b86d500e601ec01c8ee50d0b0e9c77342f7834244bc69281d103ee09fc15c82f68a0711140288449018e1a1428146ef9daa07f401c86f48d0b068423786851daa482c351ceb502aa3b9a342c1a108de3b54188920b1d6a20c43954503818e11140288449034211bc753850304fe1cbc0f686dd0e063b540a882931d69140e22481a100a2031c237844510523b52237c0e5044a02340fe86a2888b014407284490342023406380ed08de11142818f2302ae405231bc07721261cba10dd19100ed04be097821b026111be222846f00ae00046de86ee88df11147cf80e5044a07ec406421b8e2211bc362875480a31124063881f00a2038471b8ed5034208941888a570d0a07cc39d919d111d01460d08225011a014471b81fd1059014616e80f3229a086c028908284370684112821b0d0a36ec76a86371f3d223e0e8883184fe0ab2416c1f305761cec180919d03a209fc1568e7090570cb41bd45218a420662414c3110559209e2e88218904b060c08291a28c6f07cc39d8727008618da28ac7870d05086e0468515057607f4760421784361a7410b4503a38e07e428182ba838307040d785b49047170c39f481f818e10cc2228e70903b173c350454da12e1532395c72f221e1caa409c137005e0722406c19f007a1bd60f9929f00e51bc62e8821c8ab30a4c1564515811a07ec0cf82ba8893031c28a8ec701c207f416e86f51f22112478581770082))) (q (q (ReplayFast.packedGroup 6 0x1ffa104c8510aea0824134809b058e231a134c20904d20b1e2be88ba84d3198446342098412197c13388c684130824133c5811169082642885750136231a100c65f01371acc33c4001913a21446c486b51ad2362404d800110a2034c06888e5111a080427c820912d6239c43a82ff0be213444bf420991ca171c446826502c208246c8897e8413239404a8091003200ac04985cf12f2422c2da84590a7224d44be858b0af623dc0e481b91ed508060488093128e0274104820112d508264bc894701a20244016801911ce25741b682ff069e0bac76b420182c23aea0e0c0950b66034c0688095089104e6226860681370004428890b01331acc6b4400190a235ac04a88451196000443689030272212447e8d810c8a0584236868310421c8c85c8791165a135404c88fb013a05f204cc42b02c2360441e8091010e024c27c8875120e07ac1e28eb91e7e0b1c04c809b0316187413482670b461af42ee92048273239c47f8161012a024400c80931ee23aec0f5809d03fe241c47d81c11ecd00066b58851108a000409c82010b8e239c47886450d061d7c42991d88403191406880910056024c0b082651ee23aec7a082010d061dc4161828103c23db209cc86911a21914341875f11a6221a000c84510a2217c00081eb0b820994048802900320b1c764817702723c3a000c84511961914000896f0b961a0c3af88d311e5000642288510412217c04a8091012600044ac887512aa24e42e5809d1d7605844a58d7b09d5000600086570c8a238c39f8811217e12e442c4001908a2144104885f0cae191443a80010b721cfc408887b18c6250243dc6450d061c8c42880910126027475d816110a60602000c095012616d431d84ed000121d604a8091005a00642e78dc689a30bac66e420990a221144658095110613c427c84d103d6082443f88db10e90826132864503d617046ad8683058e0b743a582091b3d134642288cb10a2220c27c84f10d36099432b864500020254468887b10fe222c23685b50a5a418a000c2650122024c000894512d22322000c6570c8a034404a80910056024c2da852d0a7207a400088df0b9a027439b90631d761efc268894b12ca16041a7854891bf35dc49c906308da24ea441c69b04ca195c32280951106254446f84f512c211b40b0893d12e616d44b7852d0b96418a49ec2650b82364246fc851110624f404e8951012200b400c896f06da0d3c76948db87823f7a310c7af0c41234e0dc871091a3172c44348cb8a223622104c3cb013a091c10448c9813a3aea431c5d50d55211646588c910a235ac47388db012a0244049884510c6058475d8f791e8211d46c481411efa13040aa88d11ca21d941d788d307da3dea46bc81121a64762464c8c9108a099432288d7097204a413c875d0ebe1ebc40d848b20d211b446f4dc78836106422c836a9b8709e43af881b217d36fe2a58dbd8f2a1d6a6ddc25d024a09e26dcc25d04f136de23a8db38cca12a26d6c4f718d9214e42088e710a604944784dab8c8a0bac82d4da7a12a1c426d1c4490b65367e43a81611275214642882b29b2307ac163496992d2222a6bbc5cb128123e609482791b2612cc477c46d091521466b5885108ea198425448e7812a024c2798d9090a321046bb88f911ce097c13c875d0e4221b40648095032605ec0b088498de623fa420c84111de2124096885091df049c09288ee90832104434812910f535de42f8d77113936766d3815505023c326c4c0c9032535de0148019026e35dc6b580d1005607846ce80c90032420c6b580d101260bfc6c48d9f1de936260498da70502368c6c44da79c7a05547954da382c23bea6cfcef3057a3bba6cec26501262124429827902c21d547778efb23360a041614d779aee032427881929b33122c6cac2791b271d7c3db4d9188ee13b2683c7390d9a181a163c093058e341c351480190021ce26c7c7391b171e542a44d8985d623fa48cc4291231361e00c802b038d36165ec85a292d305844b448df812a236c37988de91c716ec2e388e29b073cac0bb8eda9ac31d7c6b04d818b9624126bfc25f218135ee27e82eb230535de04a80931aeb11f42764d73807201d48fe87d29adf195c13282df218535ae01486ea9ad3198433d460b848e182a628cc510e6d359665084889ac3206c3374ad995ea2b8c1a58ad89abb192c869873f040e09f26adc5c103d620848cd82c09aaf023411291dc9aa706ac0f14d4b88520ccc1c08dff0799351e21683330ab60e026a1c08f08561e7269dc6590d5534de19082529a5f170c6654d2980da12aa690c093214d344668882b49a3b182436688169a2319846884d1b9d5605547494d198b6e173c1ef4d1183321ac46884d1782a2055c7a84d158d62344e3308d11855a19ea687c0fb01da3aa2416c423072220b41bf4d0d80b604f20b2c183020a0592685c7bd0e9d342611f81e09a0b0e84681c48709851be61d084870df201d2680c23b05f91be637c813099fb1dfc1824cfb80ca446267bc05f038d33d602f803499e7067c0ff91f899e314ec333864099df033c06685f099d7093c16c85d3015208721f3c22504960f9c8fc4ce9844a067c0fd81f299c710c42a9837a99c30b7416542598f6a20e43e387a70bb2168430a86a8816303bc058425384b203341294cdf8fd61e0266ec1eb0bb2) (ReplayFast.packedGroup 6 0xe0c06b80cb08c220fe631894b129a12bc25a89748e0701ac01280d507061c0c74083851d16047c4858527093a20fa381c0cb0326071606a8383023e328a09ac101234501860c591a2804b04d401283831b8e35ac4854025826a035408f838301ae032c0368027002e21a44ad80251a2e3fdc1d38ff516e625e476680df07d2018436b9223126a3e62030c0df0076462c05189351f3207fc7ed40258706256c06a8135004a054403081c512f2257411387030daa44bc49a88ad033a074c2a8858e838b032c00b8911015d0186012815101ca00ec1c1806112ba1c0c36b918b126a071476f83a71dc107160138017038a0fa41b44061823e035c0658027002e01845b9c4611b5a0d9a030c3ff07d20544072803b00e61b5436b918b126a360411381c50db201820e2c0a30ef607f47c9406180c23b8c76e818b1a850096072803b070601b400b80251ebe0e9c0ab8f5d00e61b5c8c589791d6636241f480a303f2080c0e28f4692f3032c00b8411015d256e09a80d51292256c421c151108525a6124830892b701b44bc8f5c929335ac5b943a392920e741d1903a929340a41d4902c90d30c84434491190aa10441d548778746378a209c5c30d0504d603580d5026a39ba192c08d03421af209ac06b1d0e04d4241806b090e39f41c18968826b01ac08f802312b604d40b78e52826b01ac0368e4902a6047c4ad81351c6a31ec20b80cb002e02bc05688770826174c03684ab18c625240b0891105ae1a84192852520fd104e0358413082a3a141cc8e7c90ef318c43b413580d601b472481011bda394c0c181351bc137b6011816e92b701b464f84ab0a12252c4a6c94d0976256a6f0c04102ee04c26efc4fb093925ee1c7897a895b1994256477b8406028a191c5070ef61c1a18dc3230635376e0ce81d09bb3177c1728d3a9baf1d7c13e4dd39b5a119a6e8c63f0c6612b206ac0d509fa34a26e6c66f21aa09e21cfc393073e39f26e5c3911e75371e6e383950722405a6e3d00d074e402a1d5cdc720560eac8164dc787420e8c81e4da787160e5c1ca90329b3f0e541c88397208d36660d088028a9f172c0dc827d1b7a153a6c8c22d22ed362606b80cb08c503566bb80d49b0303940378f8f1d8a00f410187d323fa01ca6bdd0d915a535de0118017026d35ae2918d289ab73a241c38e8299bb11d40a04cdb8c3209e264dc81121a636e24aec06f1f9a25747e548ad9f520e9c7d3485590aa0e9c1d4903c90ab40e41d5903a81ab03540358e4110aa3cc41d38f3290ab035479a852316e5035606a88ad070621541c583951b5a25a4796485580d621544a58e45070e336c71f485581aa01ac64d83871c7e336c42a84c112e9336e1c18ca39b5a25a264dc06b1c8911a63cb9169213a45c400491a281ab144423484510706035c065806b01aa119c742497b871239fa06ac4690706035c065846701a9242631d862f09510356228894b01ae0354037806b1cc23a2c25d8cdb12f6156c2f98e8e91eb138c2874469993615d422888f5072a11a448449458a5e1522484c94b118523d64a58cdd194612ec257897b12b6255447a86510cd224246dc89450ea9328e22883831945337622883831296328c66dc4bb095e256c33289549947035c0658cda993711441c180d70196326c65183ab19b7119c81c4ca38706035c06584672075326e1ca839708a20e0c06b80cb08ce411a2b8d0d304f915b62b8862f0ad9318e27d8c6c88d311a43394b738706242a560c6530d51235e46b8672944b06e42e5854e93871b2c8ec497d8026000c48a4979873a3d6a4b9c6d5224e0de24b7cac1014125a6013801706d5259633182ab01352586094848e92bb01bc035838d074e39724acc06d09512556036895188ea12a24a5cd2901ae01b4287866108fa12a2398c73103b1251682a89418bbe1aa249ec30312771e1c41d486981aa032c12b483f90d220fa49ccd9323b124d600b8025038d242e06b80cb08cd241e841801d03c1240e11388028d771aec0e948ff84d623f616b82cc91f70cb41c3837891ef0674479c23503a523c61bd80c503a5086e229821b0f5921fe026887e91db14e42db48e3819e066246fc23f24e1236e20488d386720f7a468c22b01c245c2465c1b103c123262678168900b060c40248bb80ca062c8ee434188fe0d04320489d803a04da445c0cb01920ce402e8034910f08b40ec48838312052a43fc0eb010111762958d2908b921ee21e85ad06820f8243ac7390f4e1682436c7a70f8d213616a8cda908f211c426898d0252294a426c125025a278a423c9c3144a049c5b9483f907e2134096884690d321a4432812910ed21a6093812511d900ae03781e30056036a42fc8110fc2152242cc26502c242da3e0c7c102f9214e34082d50d41212623a88458cd2190241ec6b521491ffe3318ca28cf314c42a444d38c2e18646cc42598b7613fc12c861b0c2e1fcc2d0425989fe16ec12c84d28bbb19a425145d78fd61efc64d827889a713fc26940b5803602d22e0c2e50609111e04a844689a3192c6d343c59cb63edc1c58fb88413214410483c50cc208221e2c6b30cf508262c68208858f3eb47dd859d1f890826104800105b2214404a8091058e17442da88b5043a087c2d9852d0b86091c0da85d50c1209a42a542c79176034c06888bf0bde175c80f42698f7e)) (q (ReplayFast.packedGroup 6 0x9ac17a82ca9dab13cc23b8ed380be016c24d4e1d9c3a128a767c1b914e519e684b86789d9b04a42454ec980be0daa763c1291c113b1607680ac9cbb188c31385688deb05bc37a82ce91bb03d446e4d959b2a123a3f3ce5d0fcd3b06297865520c11b1612e865d0d893af616e90d09d7736f413e4eb58ca63932759c47d0bb93a3e27286409acb19246b247b799be09f2386c7b70e1a056273dc6650945394632a8e509cf306e4738c25d04ed375e6eb86829cdf06e413e42f185aa09ac17882cc9cd712c4733c12d1c11399602b80ae9cc70b942f2427b9b7a09ea72fc4350a5538262698e089bff0b946ff43078e461e1c16b82d10596056c16e817d060e025c123821c9cbb1ebc2474e55825a134c2b84e53812e0882728c5790cdd009e2e480269c9f345c2464e4d8c962f222aec55d10751bd60b786f49c9714c42de8e47a12e152a43ac5310b7a21d2721c6650c81311e3408c469aaf355c2554e41886a119a71fd1d904f209745c44a4982c229222b8c571217d38f68b7843508391d0604a8035026e1d02607ce3d181e13044f64e3d897612fc4ec45d78bae1cda71bc2d9198538d608681369c5b19143238b809b4f0b946d34e298062007c09e445b88b6036a711c64d0d621a8270ec63b0ad1386690090be9c27196c17286aa9aff19942b94c718c9635fa436c48d0f5e1f9a309d1d921aa2b4a1fdc3fb0c22184c2d3886d09b10fee4108c7121720fea68ccd191069384631d862f09453836089816e9c1342fc697c81121a61ec46974e078c3e122a700c0fb08cd37fe3658db899b71cfc39b88110fd6336c3374dfb868245ba6fbc52f0aee170c6c74ca1994212324a0c659128137d633084a29bdf180c2fd8f3c8ae315c440847e3890219021d2c7e307491b3e09386ce9bdb007c0e34cc38c9a330a6f0c4590a550d7e22d835f0839326e64d904e9b8f16942ec87a7106e1aaa6d3cc45209d367e3f582789b1319143248b769b07177c69d4d818e7e20445694d69891e364c13e4c918c8e32426a1d1d9165132462de8c909a5f122c68bc61f04f132462988c709783194c5e44b738b8631024bdd1c50ce5086e073821a92db012468b40278af2009a4a7c0f30105234604488d0905b039c41647ed83161fb2483c44316e50bbe07c82ee91c3040c6f0477b80861dea192c0670649237611c890691b30e5c4bd43ab9b4e0eaa12cc5d904b123260c388c89093193c42446e781c61b9a46ac23b25311fd611787f48fdf10a43f747e580721f92452c64520b5225e11e9076909f15dc69747d385ca43123a5c0df0fa51d263588d688e830ce424d43fd8ab61aea1fdc61b09b1063e44b818f114a022c32585b901122384444420b81da02ca0c7c8970c9616e40d185b9112e1d2c1fd820b0112023c1fe88a517821d043a485d107d204ec0c780b311ba211c1a78879024a213a3a4c08f011216e43a583fd068a22945e087410ba21a6c045808d093a05048e384770d923ae23a2c72302f9082e45284fd0e96192c2dc808b011e022410585d10e8a1ce4410879f21722f041fe84d70e820d141a789671a86255a105c20b114a13f43a5864b0b72022c0478089129e32443a4873910421e7c85c8bc107fa135c3a08345069e23646a188d4929f192c2dc87468417229432585b9125e17443a3820a87f70fec44b48e197ae05f2105c089011a233c105892a87f71d2c32585b9011e0224470873907f622943a0869b0d1e110c29548e18e9616e45e0879f06dd082e0dc820a91bb02243d4c08d1d351d2647087458ba225da3a0c74b0d3616e40478089011a25c42e888dd12da06e410587450e821d243f590b90f520ff41a2834f129e35ac24d811f04f935ae045808f08d611dc26c895e914b023c04688a50b492f660d581e0914b16e43258bd887f71e7c1fd474b8e96192c2dc893f0b9e25dc5ec808f011a16923a5c74b1126174c452474b8b72023404481b904161d2c32586829aaf17748764d4388ee050268cc75715a5345e24381329a2306ac0f24d0b9a3216c2651c0e50d7530fe1888d1098430cb41be497d81e202ca35dc97d0d75221e0d08886982b16ec2e285c3184125e66c18f808b07160c4bc457f8b0615fc2c38c3e96e70e441d14add8bbe176460a485595c215f456e47e390aa1f8a1d2c8551d1a0e9474848559b3e215256bcadb12f3161c5864975869e0d3456b473d81d61cf2274c47709d1109e071842702e92576320833b0a7b14f401a495b8ca643ac354494d85fe0bf416a90a691eb10ec47a49498226441249ac9f5141206e44fb4911803e04da485c10b051e1baa2f6c6650ad117ae2f580d90bd9240e1cc83f3008a038c211832d11f61e4c8b487750f5a0d44259845291e7022c0828183223922b68b4837890bf064c41e819081ab17242a440278caa14bc42f866e804b156c479401780da03540128027002e0e541c889491ec9005e036806b023e393c1c683871c9a391c6b580168e4f1b9439381be90d313ec24d448988da1222421c6a920ae42fa41fc19d12051c0e08f8dac88c316542fa43679a16146a0e2c4e302dd035e8fc920f1aad009e013884301a9009e01280d5023e01ac381838d070e118473f81c5002f0e0c06b806d004e005c255883f06ce327c28741c5804a1c0c1c3838d00d611840e28e7e88c30354381811f1ad6) (q (ReplayFast.packedGroup 6 0x40dc636500b887e402a724c0631c91444613082789c9301940348e4894cb16045324ac189fe2b02886c4f102dd3f7e7ef83390041442e23a8c6d092a442602e8c24a08b36b427b903780ba1252747c2eb04ca0b024dfc6811d1e429a299c6490c9626fa1a3c20300260014396918b0e4a1dec0df85c30a660d1c6c743fd88620ff241bc0df00ed1b4e2dd88370f4e168478686110da520de41b87390c1e1aaa81ac34b01a924ee49d85c09faf03ec2954fd58c921cfa7e4cfc91faa40d42ad90449f9340dc7e485531fad40de2ab8555206d20267518e991d4a10c40ce832d070e2022883c387065a06842188808a1f743ec58685771621440e58691019dce2a7287dc5810afa2c22393c04304061c9c3bd409f8072027a87cc43b11a543d6265816ea1e7487c12550f1866610a41bd50ef807201d2797c4351e5d439e00d90e6a1d7099416150e780620da2872c08d044a07ec87b50e1819a420a401c0131005437e11e92a70a51397e19c8f4c963b0f5c58e43c38a16397c27341c980be0f0c0e450d98d621f3a29dc53b0add435621d83de998719f42e78cc28f471e8c41b42ed831a0bb486550d1890212a26c0c6451b01432e074842521ed430e298879520b2152a860c1ef094542f602f8fe09953101465450b78d6219da858c55b0aaa403a651c227194542be1a984a2a15b064c0c884f914211b0e197804b0d8542ae0319276a15306c40f250a5831604d2850c42f11f5424621188fa82671bfc4488132a11b10a419983788df3044c0e2431980761be2186c319061a1a82845c18b029541fe1968387090e0d4283ec0f1086a1014057801f07bd419e833877e89d313cc274507b81ca01da83cc539206541de85a817aa0e71c840bd506f92763f72834c3bf0b5d419e3b49062a0cb04b46dc506384be0b0a830c4bf202940c61c59030a0bf13ec24a505ba12e035282cc1b50431414e16b82caa07b3b84819c5d10b613bee154863f0951378627c8de0904f0b5c413477b81c21dea624c4f1189132be2798cae9c5b192c7164d9d82a2367217bc22d05ed11a603284689def011c1c9832d0a8a121c1aa48098ab620240124d5d873a00fc03a42059dee08146ae8efa9def1cfc39b877f0fd63bdc184424d849e093406d502d809e0202811c12d23b13116622866ea043097c80ac1251b85404e2368127091642f486d500b847a4a6266fccdf1fb9400e27f90c49fef014c8504ff58122025420d4ff1812602542764fdb87563a047ed8e909fdb05344844713829a12a2318c14d054d0476318863302390aee15d87128acf159c3204feb88da1232333c6670add31262848c489fd3097c7f347e38cca1f8a7f0c0951fc1211633f88449fcf0b8c1614fe5856e0a8a422cf5b08fa21127f1c59909d51b9e11e85b0808b011437342f185e20aca7f0c33900693f7e91a8020900f0cfc1ef46cb8d9609da266c769100e13341614d898c9636222fac2430be931e632d8c789fbb0b8c1824fdb87123a1a7e9cf4d09d93f4601e882c985b199c7ad864097172e2c6164fcf807601d27e6c0cd05f53e867f78fa103f63f827e5c28f09513d7633487e29eb709b41378034980709040f149d793ae275425f8c0293af12e425889d69e83194c7ae48438ca6210a616cbc305d62e3a257cf41095e3d6c6164fc786a612aa7d9c669090209bc3204faf8bba19a431f82a2979b192c5e64fa980ba04f25c5c2e505c62e2a7d3c10f022219027d2c641022a12a27ccc2e31b053e562e286829b7f0b8c5444d198c922cb42e290649657346456042f385e6036a4d9c1b91b7d0f3e8458ac3079e07ba4d8c9b3096a12e44d849b3965613044d9456b8cca15aa7c9c0cd05f93e4617283029f1f06e453c4f8792761aaa7c1c65f0d62437a7bfc6d31b053dc612e8f709efb1bac2544f719ee2125a7bdc6650c8214f629d853c9ef30d6c24d468580be1a127bac61f09a9048602f81208f93097432d87c89c9718f42f645a38b96191c39f88211c961ff43c8860903f6168a06bc22501ad3dce6c9848c8f7f1efc4274f71823e3cc277fc2491dfd381e25981290e6e3cc43d98e069edf1cfc7b5c77f12d12d062dd8b408b4714c42d14f698c96461430c8f308c1b092430687830605337e66f827888b7115422d4f67868a26427b1c1291e8d3d863238e4a87f311341fc4f5f80aa04f26b4c1291ad1232e12088ca91f3097447c4f5da0b242fa7adc4bd180d1e0e366878290c741544314f5784922b327a9c29105953d4612486089e9f04a47984f4d88760f827a5c8170f46157a7a3c25d1e61315625a834918aa12227a1c4b1096a12e44eb4f41895e12cc25b8c1093df43b425244af93de276c25789e89e7f3cd4165497b8c8a25ea79ec093059d3cde06481989e6b09c413980349e63192c8604e3d9c7a106a797c33907c13ca63298dc29e2f0f0412c4d179a2e135269dc5e319c234ea49ece1305ca24f2788c1b523293c362ec85a10c2a1aaa77fc64b1dfd3c2e32b8e4c9dff1cfc77dc77f06113bde101827c9deb0ce41f24df588ea37d25a0c5c70b862d02779c64b17ad29f60dc8a7c9ddf04946ff4ee783722a126cfc6451b3d2f263228bc89dcb16145634ee3837229ea770c63d05953b7e19c8edd80ba0da25e0c6451781367e72687370c32367a6dfcdbf04f93b6639090ca9daf) (ReplayFast.packedGroup 6 0xde207bc0f7010546ae0f68886a353039c4f0518f807e3a8a7e3c385018d376e1ff8462980703944f0c06b1c6523ce8c78ea090133a6c74b8e9d042e07ec53847318e0e1e6c1bf470188623a922a2c27f03c10ed62a9839722860dfa1c9c0e72155076607c881e80d70e4c0ec8eaf013601ac1da8ea91d3e421400e801b02e6151439881e3180608e43808eb08e63077c7e3454583b23abc1da8ea921d2295c2a2839311ba2782380c5fd1d39140e39a879b18410e4e07983931d62140c74e807f21063a5c02988091d55140e0ec918c87273a643808e9d1d4a07647578eab076a3aa48748ea3065a0e4c2ab822714ae3a5c0ce85028e0308f407991ab04ad076675291a91d6207647558701085e108c7568ea907661b62380c0f30e023a8c8d88e99237a23ec47987991d2607b40e5827f14ae376c74b41d99d3e225c74e400b83120194140800922e2452c8ce800f03b10026004800b0e61474e10b81fb14e94746749829f1d41472e2b18eaf019e033406491d11c6603dc8e591a71d5147460cf81b51d4a158c757855101ba033c01e839700ee246436a86d71d4e349407c87251d3a07ec67481bf0b2a151430283391d520ffc1f05093a12601da8e7c18b030e3a4c3998e94a39b3a7c89f8e968023004400991a3221e074a8e5c06b01ea036a8e3c3951d554716046822f22e147061168e9a99eb0cec67a51bf83123a7c14b8e92a37b089474d51bb8bfe3a728dbc0f31a1e38cc8cf91b5807a4692848c30f1d3d278674d8e971d3a085c0fd8a7e91e746c474c822701e601a43808eab1d460cb452b908501063a5c01b83b3033a3aa421180e9212223cc3c9879922f21c940f681d10502278474d51b1a3523ac4120856303c646be00e9084a35317548d451ad8bfe3aa28d4c0f323523aa41d98082a3533ac407987011e863a7403f90851d563a5c00c91a901b247b48d5c3211d3d46a66f48808a34f181474e51a581ce01da1dac57501e6110c8d083b5010546860299084a33f0e347555199852e3a7a8cbc43106fd0cfe21d833ea31f0a4474f4d99811a36628c6c5fd1d5d40be2ad843122d246741bd8013004908d6074823507220ff2797c3ff1e5d3a060c681851d5a138c74a494992923a7a61fce9f0dd6044c7408e951d3a06147508311187e14146878f438bfe3ac2740c7331d2a061475080f9187d31a62ad832d08620e024f0c19f03f606f48fc8c6920c50596402921302c9275e4eb8e81072240ba4ebc38507163a2a257c4af13ae3d0c26084bb13c146265fb84b117d1461e1718ab8a30346045c682eb177d460617282e317112fb65f68a47025a2d92839cc77227631fa6e2d0731b8935ce06f8d72a27701643278339227545fe32682b719a145964cb89a3025a2602839c2f119a13f8e1788cd89d9f321c1788c569d9719341578dc894ab33ec2348a2780220de24c7c98f14aa04a451348ed8a1e23b406d49d5890e0e1c4ea4e8395163b3c56744db87220e147414407880e136c87c4e4388ea390a75cc64520d5367e227851a99bf04b4798491da0e61d3a0f5c1eb012a0244049809d1d963ae41e081611239099e0928d9e8137099c04d49658ca620ba49dcc4903251f4e49d87d291db19fc069809501263f8a463c5d1088d21d6323887490a3025447643a3836a085a000c2d905aa0002104c25f19bd08062ba83970745026e463809b0aea032486c8198813715d44b2809b10a20804104409b81a215d44b2809322ca25343198311013545f60e38216a2ef45a48465175812609ac16845459d2e15147515165812645928b9c09322cf0b5c167516585aa0b3a8b1c47d09dd458605482d70ba6087a71ec23b01b50d763b2835d08f238f28afc2d71e7d457616b882722b7087c07780ae9f0f0b8c7c38fdca2b3098c0918278a0cf0b8c8338fdca2a3323c70f91498722380a5bfc5810afa2dfa88ac0e701ca36920a4c101029107560ce81d49ac3195c6b08e7096e30cc41bf4a7d94fa2c1252cc61d04ed2566326858c908319342c94643a24e1ee2178c643222a296425c8959097e210434c869505e210cc52b80f301062dc48a4845d032203648a8824d044145463278935024a2a428a4c64f15e52dc6079808322924542178c64302ae054c62d8c6f14b212e425f86230c52128c32682b70c9e45645108b710a122dbc70682f118ba05845a851598c9e04945015151a106295c0298d30a29310cc52b8c9d1a7e0ecc69c89031a6529668a48a588c87190c32689ae8c8744548ac864322a145663278846a2ab188c31484a2a2a3194c2e191dea29f0cc4846514d89fa1d6222ec6970d1a117406d51498c9a12e409481271451451e0ce9145844e074a8a1c33100f145062119075a0ea423289dc40906d903ae1dd83bd01d644e62088b0092df038c84683ed12dd44c60c48134a25714bc6c74d5d81ce357233cc5bd0cf1449632b8c44a24312e42c089d8a23f1604602445d8a1a117288dd11b097216042be89f094b319343278b7713d2049452c511d94b204a451448418c9e210288dc64f0afa160461749598c4618a44ac5115a22a446c25c85811351446e3269115153a04a44d740eb81e203ac1de51198c9a43ea88ac64d0c9e2bd42c08afaa0ff012483f51138cb60bac4174cc38a7216c226fc4fb19850cfe19f84df22dd145600e8514a06f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c749822f01fe090c7508e9b03120a0436340bd83b23a640048ead023a3a540838e93045e03fc2718ea7011e0a7c1778eb104863a840c480bc85df047474a80091d5a138c75384cb03b23a64752855b1a96167474d429f81b2002475681071d2603fc05d91a918063aa474e82d3047a052c7588e9b0dfe379417741d980d638cc0ec8551020e3a4c032829f04723a74601822f1d36023411f8ea1031245c48b4811d1d2a046c08c8ea51932325c1bf8665072e0bfa177c11d1d2a3a9426584e30fde3a9a0ecc29f04723a7460181071d2608fc75081891d3602340ec429f85de3a940838e9301fe00bc0358e3307220a7c2a8837f0f2e42740f0827f110623ca17fc6410ac23aba177c0091d5a008c01483531d5108de011802901ba46a406d84371d51002601780091d3208dc11f854500123a6411b823f020e3a4c0c5822f01fe0bbc3d4914a85df00bc17f423780123a64017823705de300c74e823905ff0bfc2a881e285df3a8407f81071d2608dc8459153031601948e28e9a846f002474c827f020e13f408e8e95023600bc25681e48013041c749800905020bbc7504009878e3a7475284ef1d62156c11b81071d26062c11780ff05fe00248a542ef878e3a7475284ef1d62156c11b827f05de3a7a11bc1071d2603fc11d8e9b1d420a0411b908a861f002c7508e9f061e47b2277c3c71d3a041c749818b045e03fc11e85670f52452c140880a878f278460187a9020e3a4c117818b01fe346c67d43758846343a08ec10702b6047486842ff9d4a041c74980ff004600a406e91a901b63aa421b84351d5a1fb475342ef861e0bf2169c1071d26008c01483c701fa3a846f482811d310a0e1418076854341ec141c00303a108de887888683b308bc07f802f229609fc0f2411785020742083cea5020e045c75882411d323a6c0d0801b047a044c74a82431d420af408a82d303b203fc0178809046e05a438b920f050508de00d8107019a045c75882411d3208f474e8e9b046e068411781d3210638cc0338c0303b2044c74a808b09960a8436b92050852108c1ba8ea71d5241ec836918e8543041c08b8eb1047a090c08a811305a63a547508e9b057a006c1208e9910120684017917905070a0c3fa4237820e045c75882411d32019c0898e9504863a8474d82bd034208f474e8c0303b20364045822f01fe00c4396919d22f244b48b881f702d210a42ca8236822f0a843968107022e3a7411c8e991d3606840128ea48543044c74a8107022e3a7411d8ea11d360af411c8e990342076406c822f01fe00c48bc912d03ee05a42ca859d046f132c8b78ea6822f3a9411b8e9918060a847198e9f02263a5408a8117045e00bc14b82ff03c90a8608380cd106108de3808c03003608dc71985fd0bfe3abc2cf8ea8846f076403381131d2a022c11791711d4a471c81741d9820e03340898e95045e008c01480bb030e06147568ea1025e01ac11f8eb11c663a6475291c707f9041e0148023020e036c68782371d6207648dd4237820e17cc64b8c990226045408b85351d420bbc1508ea70aa208dc75242a18b5a0a8432042ef820e17c211bc0290046041c06d80dd046e3a64117842900d6343c8cf86bb1c650a86150894c820f3a942778ea9046e3a641778e9b083e019c0898e95011608bc2b28eb1087e10f47568ea7030e467c08345658342107c0898e95045e006c012855b0e6a36643cd81870aca3ab4199843b1d4d13be1778e9b083e033c29a8ea1046e3a640898e95045e00a40a384371d4a3ac4756855b030e3662177c5351d4208dc74c81131d2a045c8d485671d523ac421b84351d4a3ab42778ea70ab6133c0358e3301ca3a7475583951a6e302c22b82ee8acb107c067837b0fb238cc1c180808a6b044c74a80ff0aca14d489e86a7087e10f47568ea711920af474d46a78a6a44f42b2856702263a5411b8e990d4e15447528e9b030a08bc07f803103420af46cc8d9102d210a439684cb1d4e45e48b7859503ed1a9e2f985648a6b15942b381131d2a061411b8e9900ce022c11785350d4e108c75246a78aca044c74a8185011608bc11b8e9900ce159c29a80290046107c68780da8acf008c01480dd2352036c21c8ea88acb008c0148eb10ace03748d480db1d5210dc2b245679d62044c74a8185046e3a64033808b045e1c048b891691d4a156c40183808acb1a9c7564237a33208da17fcc971932159475884310aa2022c33286410ac23abc1cb8c3f22d90a7e01781e2846f00bc0f0422fa372088c01781e1237208bc758823711e508be8dc822301fe00bc2b38439087e10f47548ea51d5a3a9c11781e904fe467c14f8e932116427c846429f805e46e4111822f03d20a7c8d88ea0845f159c752843d1d4e0ccc21f8ead08723aa48dc80c501fe00c400d80230052326464b85510ac63abc1c7837b0f2644b411782b91e6a23242b2811b1d2908be2b38551087a3a9c21f8ead1d4a46e411180ff1d3608bc75082ff11be09fc3f68e928acf46e41118023005200bc06d8e9b045e3a840f191cb239915962b28566a373470474c49498316061c0c68e931d2a252475051b1845e3a6a883c23d237134de2ea8e990aa23a7c69b81f920f23a6c3e891070b3a3a8c7978ea6a1231cd4897879b0daa0dec002807890173a84848880a82e705cc74f446988d2) (ReplayFast.packedGroup 6 0x3a1a0b1c5390b15052e2e185770a5e181c1348548823b1b8436a874b089a20da08bc25d202902f60968939091d01ee2e885b480d700d42a0802b87ae223a011c63d0c5e0a8a007c10d02dd00262f585f3087a16d2002c005005603e48de8e9c800b00147528375005500160028e9900123a7c1488828800b00140358e331a36002400783111d3d003e1e38e9d001200ac0358e331a1e003c36a912f1d4a08d4758850504fe1cbc74d400f8056343c06e806b1c6601ec8cf8ea4801300ac06e806b1c66018c0028e931d4206243d49171233a454c0048e990502045c0078882801300240028e931d4206240358e3300c600ac06e87a90f3a1b540668bd9017a3a5a004cea10046002474c40bd823a00aa004c7a9000a3a4c0c4802b01ba01ac71980630f3a1b5405e800902c63a8a05ecd0f005500260028e93031201ac7198063005603743ce86d5019603240048c99192e3a7c1468299017a3a5c08ed1b71d4902f60d58cf4804700ac0028e93039a3a840c480dd001219a419a82a91d2a18fc13590e300d638cc0158d0f000a03747528c89072208bc27180bc800b00ac07c8ea51d3a05cc74c8227000a1b54893912f083e047401181d300260df208ec0050daa449c20f8e9d02e63a64113912f00123aa42118379002604740e8400580121bac0358e331d3a05cc74c802b01ba032c06480091932325c13f8669000a3ab424f8eab072a076403b8e97007e052c0d68cf51d450016113806b1c6600ac2178d0f233e0bfc150800514261cd20b9c00902e500ae0158ea482c700fc1ce91a482970024375828f1d3d01be21a843e8047156c2ab80231d6100ae0358e33238e01bc75484ad00563a64113806b1c66300c1fe8eb10046155c74d8d910e6a44bc3cd86d506fa001483d406f9d3600ac74c806b1c6612b4113842318060e4435d8551046a3ac40f681a100de3a84121823705c23a4c40f8093012a3a5475383330bea052c2ca873b0f4207dc0b183cc85c3062c15f8eac846f00ac74c808d084601ac7198391095a089c601822f80c62f12037c02b1d320684046842300d638cc1c884ad044e300c0318bc5084601ac7198391095a00ac74c822700de074439a912f0daa41ec0028a1280df06241f1402b895a00ac1208eb1235a00ac256806f070609047588c0300d638cc2fe8eaf075a3a947518431065a00fc4b98076820f0234031803d03f6067c03b86d50dba34943a98ce923f2092c17085db0f3901be01582411d6212b48c68ea500563a6c046823f1d4209047588223095a300c0358e3300c610c403781071d4e3cbc19c83ff20da16541b48e8100be477474b920f19d1041e0158e9b04823ac42ce806f095a01ac71981db1d2e107c08341db835633da037c06b1c663a8c1c5806f1d3612b412381db1a22474c74b41db80d638cc751838b007e00ac1208eb108623a6c046823f1d42088c2568c0300d638cc8df90aa80df00ac1208eb1086203642568c0300d638cc2a8856103b601bc753843f1d4600fc196838b122901be7588e9b048e01ac71983bf0b3a16dc56f838b1d4633dc74b821703f62a0a015c06f00563aa48ab8ea71d4a00ac754806f095a01ac719822f1d5a10dc06d8e9b0136008c758859d046e0e0c0838e971aa6214445f423780d638cc8e388a0845f01ac71991c70852023c0158ea900de12b4601806b1c6608dc0118eb1045608bc8b690ab0aa200f46a98e96846f12b40358e330136036c21c8eb10aa608ac4a487fa805712b4123802b234e3aba015c4ad0056158c7a1402b9d4a12b412391bb046e00aa256c3c71d3910fe1d68dda883f01ac8e38e3287c709fc61f8e92878f244c74f430f99da087a17fc39123490bde01e82efa29e01da0dfc19d007a46940df87290db907560ea82d3807a424a0f1c1b103c50a7e029908281ef0ecc07b429b80a61562141c423070a20aa0f6cea51d32089c03491a9083e17fc758843d087e3a9c756808f0666467c891800903163a4c0358e33211a1e643cd81ed0dbe047414142379d6210f4753843f1d5a467c199808f00d246a420f8e9b044a448c117d1cf031606348e841d9807a037403b414b844e300c0049191233a01ec1508d1b023b09fc3754107807a300c03b86d51a4a33a474d40bd811e3a9a011c0231d3a3abc74f8eab180610e408e8e9b0daa34940838e99048202f208ec06b1c6603ec21c80091932325c08e807b00ee346c01b803f0dd63a8c14d828f075a374c1f1411d872a3a92083c009225e3644397855104fe1bac74982811d42090c18885ef0b2a0bda05ec5631aa617bc74d8e970b2a33a2011c8971d3d002e07e910680133a9408e8e95001210bc21484231d5a3a9c75484e320e10026011802900123ab400580bd1d6210fc06d8d0f1d4a076474c919f0052008c05e8eb100123ab48058e9d00d638cc6518551020e3a4c1178065001608dc3d48bc503120afc75040bd8016002475680bd1d3a041c74981d91d3208dc1178ea50ab60c3a05ecea503b23a640048ead0016008c014806b06a638cc11a8ea88017076474c8ea5020e3a4c11780bd02960a7c758855b00163a8411d8e9d1d3617fc6c88ea90e6a1e6c6a38c691d4e41b4751414b81b2076474c80091d5a3a940838e9301fe02ec8d48c031d523a74169823d02963ac474d87050ab646aa14fc1d91d32)) (q (ReplayFast.packedGroup 6 0x35dc23a871505ae0b6434f86930a8a122c29584fd0a1a4a640c882fb01e603142ba8db703d224444a885d50cd2256c1588b8b200d07a66d68883026e042c01784751222254433482b103d2405c73a900d203a3efc11a8fee818b0b640fc871502ca36b46bb85450d261a7c44181370216122c295850d163e0b5c17d84a500520644079929919ba11d4288869d0f9e031421688051586234c1f4844520f20a8c7249027208e3ffc7768e91209a08a401c8426885b36cc2f940c581ba1a741df8449018a3ba477686051da1031621680c50ee624541f6874b0dd21de422983a90bc2413248ad02504523fea402cff9208617fc81f442d894a2014210842c894b06140c18f58885b3d947459049030610b42524805894a3a2c73486051d2112960458063007245c438691531eca40947fd880505ca43da245d071094905960b28715027624e4286848b00da2454799806905ae43f4780806d05b21a7c34c868b0d3a07e42a2852310be423c58f82fb1e76037407c8e4512f200142118f1b00720614114870d02ea262479c491585ae43f409d82d90a8a2c7c48a82fb12f107660ec89df025a2702245c2d705b2122c16b8715127243f4286813b02ca0b6434f86990d161a740fc898710be037407980ed01f225e44c9891590ca0b8c48a8125129124565af89bd20262d72432c865122a26ea4c9cf011df23c6c79d8e45000a0614032822900721c3479c898902ea108c799498987d20fcc4698f2c8e1b0fb438649878e2a41c2432c125024e2d42386c42102e912260bd871d0e321fac85c8d1687eb058409289c682cb1c5416b82d902ca1a4c50d8a1d0d3e1a744a68a2907ea263409d43f5943628741718a2310ca36b451086490e1a14ac2868545163e0bec7ee85e51db640943bf83f50f62287c86e84888e1b41c42bfcfd70321059616b82d902ca122e7e6819082cb0b5c38a893921fa13f434586990d3e0b644c3869d0a46217c07c8989027605942bf8fdd05c61df48128ff320aa17fc3574165946e28d448a816508da122c0a1870c93131a7c23a88831b5a047c612891112a219a44c482b1145628cc17290069313097c1048f29148d24e6349868b0d321a7c34e8fd710bd15fe5218a410afe24e20b2ca33122a3be47958f0105ca0592252c4750949261e4c58985130e264c4c4898d88ea24424c4c2e304be192c4c48fdd0bca1b2c3bf87b10912151c4c64993930e25344c949e9860a1dfc3c090d30eae312a2c3c58712f524e649c88ee938f41dc8ec497592ea4474093812516ed25d64f48993025a271a38ac2d712ea312438a85090955284e1718821230a466c30c8fe693cb47d47f349e197da47645b246a38d4647224ebc12503ee187c79849cd84be3d3a0f1c63d03c52716324864b1521263e2e18ae892eb0b640ca40bd869a02f24a6c6bd189d252609689ce922b245451a81291309245609681251399244e16c82b69223198488584a8858343ac1608825221e3642276c16d09d9242e17590c489b7171c7a8438f871e136a479c64f1c850f0e27883c291bf0ea48da43cd8cfa0f3245fc4231f8d228627d8f78913b037c8774837807220da29dc6650a75225e21a8ca882a7054c85248878d623782441c475208903c6078913890d30b6410f48558b763c32429c649212901c60388d9c8f93192c3e4435f81ca2462053c0a706bd0c8e191813490a303b458048318c8a192c5be482b80b6431a04fc1fd013d20a602c833908120da2405c4351bb505ce0b989d7072a0e341c38e7e82e705cc40583a107323a12405d029074e39f20b9c1732055202632287369007191439c873f0f2a204433786150c3215247988345023e12623fdc4950dd91fd62ef8d068fe709045ec47ef8bfe0c22270c4e109511fb668e866e8fb3199470e41f78c9207da396c66508ea128a181c5fb06051c962e98c468af7191c2bd852f0b92425c81a46bd93ce3f720b9c173207106be0d791f0868f06e466541bd8bb2177c6214171833a019c101804301121cb41a3918b0e4a1af40b8877b037a098c2e281231e611f562ef814a8f5311dc6d685091aad1e8e254810b1ef90a9e2ef8d830f46157a152cebb109d078e15282a7047e078a3cec4fd09d11e660928f468e531924628449588ea31b424a805d06d200c419e833909524414375890b0042212238bc7d505091c1632b87018c8a477a363c47d18bd1ab632587390d061e543af86ac8d77172c0dc87e121a61ab652c854a8d4f12fc75a46718f0e3f72303c73f0beb1dfc7ee45f1888a2eea2edc83b0d5916de3258e068b3f12ec627459d8bb21fca2bfc125025229022b3c1ed0a861f5c44e456581f242b22acc5790caa465229ad0d710661da43388f75058513be277853515d1151606681908a6b2b64277834915b513be4ba8ad8895b263c2568127025a2712256c9e5024a2dd2247c6b510a510fe1db841f886a0f7a18cc10306310ff61c582ee87c70bfc2118972879b174471b43c7863e35d21cecbd721b50dd6076833580aa02ba170c5b5043e10f446d42a38afe2152150c5d105ae087a14cc5c51b010a06325906a81ab0d3c06a426986c621a211bc691083908be14681dd227e3f7c7ae8cf483ef049c62841ed806224420ecc1d914a204945b741d9824e04a451141d3812a10ec06d41d188b242020b9c9d7073a) (ReplayFast.packedGroup 6 0x17c602b81c6845b068411681f28b2f0b5c378456b8c9604b46eb4565a11215aa2aec39119450fc61f883eb0b41151632786f68a6f0b541654535a09e415c709453380a60db2295c47d094d1436151858b2035135680f90b11f8512960ad80f31275122e17c8f35214d119e046822522e103f607e846688930d3c3f380d4887315746c1442d885a308c2e68b42885b172c2e48b30860b1c5c18243a39b2623ba1cec64710450cf6323867885bf170c39b42c38cae373211ac097074505963228cda82bb170c401400585b200140ca40298b7625ea002c235085a00a4002815d023e36b46c4816505be33f439f865705be0b0c7c34165823e36b44ba415d805208d4002842d0e2a05941048b7d145205848e4876f0e4205720b2c029046a001438a842d02ca35bc27e81430955031616f9124800b00a416b8005085a08d4062839d067a36b423a89ef09fa0b9486b8d7b1066434c2c08e3f16a90cf611a802905ca04ec19e439d9bfe2d6219ec42d05ae031416c800505f20abc78f40c585ae08d42168029023e36b46c482e50cb6031419e86ab114a20cc41d873f0f0e18047c8433d85ca0b0c2f240c596b2031451d42c38bee4492014c235000a1c54014842d05860b5c54f42c385c61a74161811f1b5a36241ce843914620cf43298f870bee179221cc12d17360584833439d823e36b45a68b47097226e2161c2e304122d2450c8b4d02c2436c32286530e320e7482a90b923361aac16182c50baa165c30f8a9b09b20efc2d9442d800a0b6468a433f8122085a19ec3050563279c569416585c60824182877f0efa1c6c82a90d702bb2df486d8a28800b08d4002815d085a05944ba893909fa0b8c19e4165800a08d416c871500520574216869f0d26059427e857e82cb0b8c21c82b102ca12e419f8a2085632df41588a2888730b8c8ec875521a641543bf86af23ee17ec7b4442d8cd2220c6d68137021625420b2c98302ca270219fc2e305622df419ed06f21ad0ac6171816121b61c6482a919b13c908be2e2909482bb1a7c4c682d70e2a1a4c34f82d9005215fc27e8005046a0574158822f152212dc546422f814e08ba158c997130214cc4d2825f02c2284c7f385c30ed6211c633415d82ba268c4cb825f130226a42e18cde82bb1a4c387813b0d3e15fc28684fd02ba2a44117caf10562280a0aec2e30c92029c4fb85e5024e1cac2a291ed05f617cc6f78f14814f04a4104400585ae27ec16b8a8905ae001434f898d10ca1a4c00287490cd21c5416c869f0d321a2c19e857f0a1a0574053833f07aa08bc24f828f0c8214e43ff422f8d261a7c16c80050e9215fc286842d0cd21c5425489090c7e342c0c880cb05b2151458f866905ae0b6434f86990d161a7439585450aca107417d85f3042e08bc154433f8cd21a643458dfb067e3f2a053c7150e921a4c34f82d90afe14340ae869d08b2064406580ed15861a4c38787490e2a0b6434f86990d161a740ae85450aca06442f98b1f042e029c29b85b082bb19a434c868b02ba43541478340867b1a4c16c869f0d3a10e4224833c891304ec441813688931cac2bf433d8c960b640c880ed01f2085c0da827d0ebe112419e8682889319a409d881512a110e621c852b0a1a112221cc43908931514224442d8d3e1a64345869d0192217a215c58115ad0cf66f78f190bf23c72002c9130d321a2c00288831b5a04dc7f684a4800b1a4c34f82d9005215fc28682d70e2a43f434c868b0d3a07e409d842b10ca3bf4045833d1c76018c2918f2510be039c7e680ed01f23c7c0028f13030a08a401c870d1e462b0c2ca8f0f03ea45e490284231e4110ae4c28a35097228ea19ec69f0d321a2c34e80f310bd08d634582d905ae08d4215833d09161a6434f8715131a36b408f888303f210b413c87550ebe466c40d853509121354523453595a62ca2245c25b04ba097c29a442d867a10ac11a82d705b21a2c216848b04b6097429ac8491709122e16c869f05ae08d44c681f9085a2ca46d6811f08563cc45df85850b9217c45dc442d85b20b5c38a82351b5a047c34586990d3e2634215833d1106097c8ec8755233610b424584d597ea05848318b8b094b3ecc09b448b846a36b408f82d90856097c798848b088a12942e48ac8894b17145f2448b9dca2b3a216c2d9148e3cc452285850b9228f42228a3e867b10ac34f82d905ae08d44c68dad067a047c04d890f0c2624c219ec42d0a8208d4317895519ba0cf46d68883006a042c48444898ca63732216c42d046a159c6d6442d846a3374296842b0d3e0b6416b898d068a36b40fc8539023e10b45df8bfb04be16ec798442d8c96047c2e187390d061e543af85490b02350a215c2d90d3e08d44c6842796ca109c2c08b60884f36042e18b60846b24e4014871505ae0b6427e8acd046a2ef45ae8a41139e0ac60b08125091108d64fe8693156611b40b084d50f8a1ed43f58839046a278425c9023137908d681189bd096e2d6c387894116c507a62e28cde82cb058429a415d900e12a2062c12d17a5019604584cf08560572014c71505ae0b6434f869303f205944418dad026e35dc014810b021a03147a2848b00ca33742958f8b0a1a15140c88b1f05f64a6406e80f31d7e3e047bb8e570452062401c870d1f12234c1f4817508463e12062c1651b5a220c09b810b0052))) (q (q (ReplayFast.packedGroup 6 0x2b0e018836a955f2abc4d64ac19802113c6084ab39b022b8252aca551cb52abe4d389a11e2e2692541c4fb083529f627b883c94cb3efc0aa8f488aaf29942aa8557202129967dc85531f8929567dc83911f79002600485b0874b0e940ae4a498b6216cc04a81a483ff3e3476181ff1f590e3e0668192840308041c74a418756356a51ecaef07822c0a51ac5d310bd28768518e00941b13dc23a8c6d0cc21e8a4e9c5c91b01272e4bc864515a61d5c50e87369297024410f44e984ba252a014c4771fa613a2013c029141a274c4e584c1097212fc5c98b9f175a111466e89e717320d145db80271765274e50689790cae28d452089d2946b28340148979097228f401484bf0982195c4bc8a35148319bc40d8a3f8f0e170251aca0d17c22fe422289e719ba2f9c5ff8345146928f65f58a3785ca449251ac02717f528364bc85bb1b0100a60148aaf005226b401489790cae19b440890d3153636ec5064a338b862c2a515c5bb0e7d00a64bc80288e0b2d04382435d996e0d7246ac0d911a9027e06f809e8a93170c2a4476585ae1d92450c47911410816325820485c30b842d847fb8cc21fea1dac4310769041e1128106921f0244487435d89f60d7246ac0d311a90f8e1c883e287fb00fc1fe41178cae045a18cc157063128861d49148943f17448ae46c58c961b12361c08f0d8524268b9890891df3cf44774a1d8b8616ec5d94a1b939204945174a1980ba0db2509c66508ea3df24edc9790e01083633284750f463202058c20d016125e64bc8cce92f715f453249798cd643ec4bc897b09ee026c4ed49798136160457a8a09155625e44e1497b999e026c2c08a0915562c1432b825d12f5279e27b89da93cb0cc487849e385ca2a1a4f0c6570caa2ec238ac62b0e29277e567857915a1276e332847513b31e8c636447f806211fc7be49cf89622f02401c5091005264e4c98218938f04b46ca49c384ba337a4e0c5d5158124c66d681ed0a7915162e9854491b31c0c64d439b8c9e24c2100c20111b239f41cd8e84937b194c35549bb8cae097409484b91b8526e626084b513c51c4e240871287871bcc1e183e08627033406c846486170c2c18942a9829a0aa2389c6690e25264e732821c931b19a423a8496931313c435049878c76139a4c2cee31525125e32786410d12125a367c2f501b51ade002821e8be308642f8821c8ccf053409b453d91060da466e409b8b0219ac87d866b08561adc334809b0aea194c36784f71322220c4a88359029a00d429e86668d9f1adc4c28aff135228243678af4930b1424759466783ba199a35bcb0514122614426866b19aa39ac57a89870d0219ac2dc85c70b8a29fc57482d70d6e15124c3c9a9097e099a4c2cb05141219ac66a8abf04be260e329897ba0c226a24bcc5bb1615257612f8cdf1411255616b903c922711fc489493d84ba3c42300c2b3203517de30085f7127924e62368f7323b1200e23a89ef1b5914ae284852a8f3b16f4861415d82ba2b82239c2eb20aa466c86284fd21d6056c274415d8856200c49c847312ba24e40ae847397222d9c17584731af6056c3ce8954927324e45e346a382c21a8a401c80316d22e546098c070b863d8c4ed494b825a3732401c803180a447c4ad4803900616044ad880390062e445b382eb12f6252c4bc497b96ce184c09489d892f33c2c2fb8f4090072f1c5c3880312bb170c382495b8b8636024aaca491811252e890911e8bcf179c2f480da92933834154493b8c8e363a3e0c7c109b105762c0815d168924e65a7815d88ea0572498c4751225245623d84968213042410c482b835a33da401c8031795005e00b882a8917005c24541d3802e074a29ec0170a79244e00b8f7a9223005c85e400b802e002a487c0171c79117600b845c9213005c8af4907802e30b2476c01711d923be00b8f3e849b005c12648d5802e42ba465c0171fc1211600b884485e7005c17948c3802e3d6a22dc01708b522de00b8f348e83005c3a048b1802e257244fc0172531226600b88d4912b005c58f4353802e0d4a097c017025d036e00b80da806b005c01a447b802e11ea432c01720a1214e2e588528f6f06e43db896890a706e42b5483b824a270a41ac5d31c6d200e2c08bc68f070454882473185ae1cc23b2cee100f5173e2e783d7005616cc29c82be89b71ff426d406b802e0da458e816b00d50d6e32081a5802e0692155c9690f06136a088c5d10d41032e1ad905e80db0dd409b813b02221d9200bc853019620ec036874921b219841558d290952005c27e846b1006225444c88b71162250429787c91069214e4a5883b918622c43ffc6530ffd208e2798c9486f3108c1bc480589960f7a401c589113d1ffe2e185810e010b0e12e82c28fcf174c11047738b8615dc3b947cf817601d23e2c5c90a5e416a3b9c52f1b15032e06581908ed714bc7a545498a5e15dc2a4473185a20b3c31e826b0a0a40ca38bc6471bed0e3e1c78e8d206240ea38ac63d0c6618e431f856f1196392a1c7c907071e3a22386c85304f2187c65041398b8a04e2234ca7d15290f7639e91b309f20f72215c42b0b062b82006ca55001a11a237bc73123451b4e2ec86d28d270cb434942599876310412c8c348d2701a4218916a86ab121c02483548d172a141248ad48cf313c435885090afd17e603d843d2065) (ReplayFast.packedGroup 6 0x23be4778b1496631ffc88043ab89720eaa3d8d0d30f622cc22a3c7b121a6151c7ea4b3184f2187c76644db8d76136a593c2dd0bd925864b08ace9587372c79946f585ae1bd2422c8450dd529f632081ad02322442522c6691df529063729169050615442c642378d1e08da0b8c19d02e24512519c05f00b2087a513c091012a10623dfc5c30f7d287e32585bb0bb21b4c39f88211066466c35784cf1fd10be617c802093bf192c6eb40fd800a03f411047f18cca1e8a233c0e108cd108621083eb0fe1274e37e9127085e289c03049cf80362b0a4dbc5df0555262e4718e0088f711ec24c467b8cc619ea4c3cfb9085e3f024bdc09b114912b62ef84ac92c3092453f425992d609624aec9950492267249ed129132524b633f84f510690f9633483e4854f196415344ed89ea0f5c276490f8c962a5a477cb37025a285a46bd2a30651223651e8544906f359430d893a902726841a789a28bd317a44ca4631942e04944db43e584de18c213dc27b109d0d061a083e48f8b12dc4b046a78c8e1f12237c46f06d21262309c577170517b613590528bd306e44cb44e98cfa13a22e7c0910439044633e8110805b0064016836b1fe917367b08a9a8b7f47f441b450b8066005a179c3d105e500ce0198dec80d7228423b882304d201aa150c2d7104e0a841ea80ab11de03be06c80ee88f3096c0da866e85bf191c16f42fd87ae173c3b24285a0f217a417e42678cae24f406241e98936016c40940c5818a2ba40b2c16512f2360460a816582ca099c2e2828503d2031432284790d4e398c4e444798c8a398c5d54267818a2a5a0b2c47903d217141338dad023e03140b28dad023e13dc23a8f711e62243c12d88f284cf03146c0809b04cd11e623c89791b02305423cc5c5018a07a41428d810aea11e41338aab138615f4617895d0bd9099e2ba86451696195c1338b7e88f315d43228a2f0cae25ec133c2e5111a17b20f4c4b9018a07a44bc8bfb0b7e36020f4c4b9018a2d840f48a4513a2049423c8bf7097e045c1338b8d0b9a026c59388d707be2efa23cc4b9018a29145b089d1024a07a43278dad1106261c5a081370ba22efc017810f1482277c30941e9897203145b08a4503d225e45fd85bf08f22fa20f4c1e9097203145228be916c204b44968e092312261c50f82a10ba2209c28580a50c7a17e437380da930f12e40628b270b9a059404d8f47171907a625c80c5148a07a45df42db800a0b6a0f4cb6104be07a45f4488f911e087a483c34f0919142e1508a1f05a2414c41380ef003605bc88685f90a160f644c3466fa0a63af44134547825a09f42a38e4e818b031404d895a89d314e448340c58b02262c55186570c8a19bc408873f13162a8c25c8ac9004e2b6454784e907be031455b498b8b02274a4aec5d505ca19b2487c09b166111e60968164805313cc01440cb88f2032a032c18700c9047601c811c80db015403645cf8b9e1b1a2aec4230ab9041e072810681df03bc48744e98b92280457184e915451aae12e825f153d14de4f087008973262c2c0898b097225e404d85750cd643ec29b8b0515ea251c4e744b993161604132898b12f20fe435584b9128e2afc4ae8af4897309944c589790aea19ac15084b90e7a0eec21543df943e12e45a0801b003e208c1ef863d02de0b421efc07b0bf20f7a4c5c9471b0119ce25f867310321ef46cf43f98c9e0fe2355c66b19aa256c35547158ba240cc2f380088d57333c14c8b6a87f319f42e88a7c850b026c6c0426584ca026c142426587f20a142c08ad904c914de38a88f284cb191441090550ca625e42ba85ed0e2a175435582dd0a6e09924b2c58114fd25266de8a2487f319ac87d8284827304e41fc85d520d1223e02a8ae08da307644c541e38c7618d40f1466d8c8a2592269c12d09a634bc33644e98cae13a22b2c12d1ee6419207ac0f5044115568009005072239b225cca1f00b20a821e1c94911f90b0635a888e850f1ad41e142858ca62b6438042658c8a1a0c3b886d110422f043298abf1556282435182eb22262bfc8c1847309fa17542ba8265050a0a1c0e6855502860b042b284b915ed0c8e0c5832286b719f41ad498f960e26bc2598afa88b7116c20e472f8b7628ca03fc43300fe0872116c72f22f608b24bfca0f15de0274542496b984630d41e08c4083e306b40f840b180ae02c24a3c5c5131d24862e385c314fd1f161a787c4883f116420f48e58b762dca3dfc7bf0e6d0bee1238e528487090c17d488d8baa20ba2a6c6470a9907ae4bf888d124223944a381eb12d52d0e28a833b0a8516c62d885b30a7e0f7a5a0ca1f00aa0a8217fc03d05fd157e297855e966315f45d84b2f8b921a0a2f6c5390bd92ca6323912a90db0d3c43680d485fb0bf41654b1f815600d2524c5c70b862d0a2d4c5410b5126d62e385c3136917ce20e8e41083516a62d48a4881b3036417e43d58a7e0f522d4c5eb034a16a406885f295c3456c10c4ac1983a2b024c4c5c50b86308a33dc6b10cf5207633e881c911f19fc4c445f38a7e292484d85f287ab0f544474adf887616ca56cc5c70b8a170c5974a3d8b2628f2520c447122528f6215814e88c710dc23143ab947a2c4a1cfcfdb07560e7c52049138cfa14e43f18913006904ce0808133026923ce33e853911e52b5e36c84aa936326c459b84b7136d)) (q (ReplayFast.packedGroup 6 0x3c2402080651f7a01147df8199010a396c44e86d7112204c424187e503f206441f481c90143025c0ff40859f7a01147df808503320304784804100ca02841f4816702621bec3c681a91f82144c26141a986721dac87c84a51ed9059e0428045067202841f484830a6502867de8fb9084601147df80850332038c0608f090082004c05086e50dd245a43bc84530a263f041bf81d302ce0ec47e186050aae08f47d84199871a3ee2042cfbf008a3ef40608f09008201940098fbb07da066472d81a9070602120d4c0c11e12010410d8fbc83330e9c0c840459f7a3edc7dc874b0089061e20480131601059e0098084813f0304784817702061b5436b81a92316059c0608f0902ee061c0c28fc11f6a10ec44c809e827f132c836411d867241b41ff8c9f0a65042e6ae924908410306060831f19ba04ea060c11d1f7a3ee47df90e91cb60e5408e8fbd21d2396c0788ec300ba019444e86d50db61bf43bb8199090604fc085810d01823d220cccfbf063e144403284c2823b3ee47df806500260e340cc87ad232208447dd82131d86227408e421388120cd20cccfb9033238a47df838d0846017418f85110426396c073845307d20db2109c01303ad08467df838d22ed06667dc8fbf071a108c18f85110026066419c80cb1f762c0476180e30571066624884831f723efc1c68423063e144403284c30f721eec89387ad211a3eec6ab85090876435446d83e91d86038c229409f9f5a027c7d84191913a037c44d411d83ae396a076c5770afa27ca06ec643098903064128f6c81770e54199842912e62272032c01301763ef406e8e5b1f7e29940ab8f0921da19a403280c103324334257847511aa3802060c0dd1cb629947df81571e12042c244406581ba396c5328fbf02ae3c24876810b01763ef4009831f08ae03b403280930d9e05b2032c11d1f62037472d80bb1f7a0c7c7d682250a463f042888fbf02ae3c240608ec301be018c7b68c4900ca3eec0f6841e81db02ec7de80ed063d047618f880d01763ef4076c52301ba396c5328fbf02ae3c247d790ec81bb02ec7de90870a463f047df90e91f6e03b41d98fc31f7242843c98775222e295c7848ef71f1903062198e5b1f7e29940ab82bd1e1102ee08e80bb0866396a05dc0bb023a004c0c984f91f7e0cd45b340bb9f72108c08e84430026353c6a8831f0a220644195830d14aa02ec06e8013063e064418680bb01821ad41808d511a9e04741958fb903f2217c10982111f6243cc17f430d863e14447dc8423023a110c0098d4f1aa20cac72d8a5501ce0c3406ec20b1d8a0fa402c84531f6e03743d6430d9aa2353c009811d063e0cac72d80e70d6a0c047dc842300d2084c42f8f8d04220c32195c73d146a46ca18fc01303250c367d890e51f590af602a8c2485730fb483a4243847a10f440f421b9f7625bc7dc41fd9b0e142a08ec11d1f6e004c14f8e5b1f7e29940ab91091e11047608e8ec283eb086c3c5411d83fa3efa076c013010503768b480c68027004c07980dd1f6e03ec7de8e5b1f7200fc19683e281bb03ec7de80dd08463ee206ec0dd023a18cc31f84a9023a18cc31f829d022a3df206ec11d0c7a18cc31f8b5b01f63ef406780cd0192353c6a88fb501da3b0c079889f1cb63ec41148fbf01ba06140c48f6d1e923ee40fa889d0daa449c1bc908d06563eec3b58a7d07d2119a0fac1570e663c24135831e81bb396c01c808916b60374855411d823a03b4761411d9f7e03ec7de81f51f6e04740fec9031f71047608e80c9019e033444f8fb101e6396c5ad8b5483eb047406480cf019a227c7d880f31cb62d6c5aa811d0192033c00980cd113e03cc72d8fbf01f63ef46a78d5114ca055c784810b0942127c19d801708ce3ee208ec0c9019e033444f8fb101f63ef45b183e9002603ec7de83ed1f760fcc7db83390ed63db472f8595080e032406780cd113e3ec40798e5b0b563eb411281fd048607d4692811c8487353c6a882b9057a3ed418682428e971b948b488be88cf3ec47c682ff23fa1dea10dd127117d004e00980fb1f7a113c06680cf112a3b0c07c8fb116a2033406788951d8603cc72d8b5b0b7e1d2a009cfc11f7203b476180f300262d947dd401381e6396c01c8b5d01f63ef42128b5b043603e47d880f3011201a407d8fbd084a2d6c06e80cf0192353c1f483f310f63edc7d6833911a608941f0859500261cec8bc920f2322481445d82ff030e3d2402f8f6d02262112009c1fd044a01a40f98ce90336004c7c68911115a119c0c3818b1eda044c7a44b6fa2d2465a17fce5b05fe3e325b3c1571e112d9672d803901f63ef42128b5b07da086a5b1c5ff1f892d765ae80f91f612d767e280fb0bfe3ef25adc38301f63ef452a8fb9070b0e147fb8fb696ab35cc5a8c1fd1f592d3e3238cba968f339c67286a089b715dc26d4b4594062a4409289a2968317642dd8d84943f0b8c50f42fb8f0e1c8c18482fb0301222e0ad88fe90170f04369470d8c921c32336c64b1b0a187479845f781362aac17285f71d7217f4336451587fe41b4405851506ca439c4458c9e966f2e2c3ff9180888f111c2f348cd894612ac24086ea8bf728c40968ba08a6b14d42fd8f908ed7138c86a46138c262e0232ac6550ed63942012c01d1199000e218855b21220094009800322860dea118c08d0461) (q (ReplayFast.packedGroup 6 0x394674803d0e99018627c8e2280930184023804912b50186023804904a625840e182b71f2e3a0c1588308809b13e40624049808e160456785810bed011e12981c30d16440c15b8f96808b1ab42e640418d5609e2009c5df161d003607f86ea800f3ee40038fbb01823c24032800d1f7a004c8438e5b14aa00ec0738044802700347de8fb9000e3eec0098d4f1aa2144402080471d86038c1f6914107060e12023c73d065610541ee4041801a3ef40038fbb1f7210a472d8a5500810036006831f0a46149c7e08047000e3eec0608f0900ca1ccc63686f31eda133c3684047863e148c060867b0a4e3c247088c6d1f5e19a44ba82dd12f641742564041800e3eec0608f0900ca00ec073810b00ea3edc36f877908a60fa41f688511d8500367dc80071f760ccc2148f49001a01241c080410dfe37941e48595008e15442f540479f72001c7dd833308523d2400680490702010437f8de50792178c7e24041800e3eec7dc8f49001a01248468383066610a402080c11e120404034808f00ca004c030882522623f047b68fb5034e3e34023804d07921e8435f819f1f5901360098093025e001c163404981823c2408080071f760ccc214806500261e4c3cb8de5213a0f24030882522623f047b68fb5012604bc16340419e923ee40038fbb01823c240328e5b00760124020908c8093396c7dc83951f7d00360608f091e92001c7dd8fb9085201941f4800d1f6e0fbc761873d1cb60f1402480c700831e5c3cd909d0dbe1f3c09a400d801a3ef41f48fb900260104761804d1cb60ebc23184aa809b001c7dd806501763efa020c00d01e23ef2006c3e9000e3eec1f683eb1d8621447db4007800e3b0c006804d1f7e030478480131f7202bc1f4840508123ef40398fb6801b00347e080071d863efc1df8e5b00de01040728fbd1f6210140588fb9072a0304784806501e203147db848701ba4282006c0071d86004c6a78d5100c6102c206885f0182001c76180630812377c7db80131e1200347b6810307d210147de80ad01823c247df848700920e64032804d00ae396c7c68d5d0dae1dd444883571f1e25b2031c0071d86004c05980c11e1202147db8049001a3db4081808b000e3b0c00981f9013e007c02680571e9a396c7c6859500c6074c1118fad033e07cc39d86bf065a3ee204fc0071d86004c0574085800e061c761407383ea41fa006c0071d860254009800d1f8210ec27180db038a43f4017801b023202bc0569053081a0b5c11d85f0801b01cc0038ec3077e00347de80411f7e0304784873d08123edc6ef8487140501ce0038ec3077e00347de80411f7e144c21280c11e12019439e83e908123edc0248487073201cc22987ad0f1e1eec1ab87ff099101ce0068fbd1f7e001c76183bf00821cf42048fb707320304784804907d2144c212815b00ca02e405b80e91f6202148f38f491f5a3e340cf832308e21f02020ce5b01ce01ba006c0071d860efc0098d4f1aa210d4202800d1f82010426e873d015e25f472d806f003e03941f08fb10ba2284410785208083001c83e8ec2801b138c83e40079f7e02540608f0900ca010472d80df1f720e5444e800d1eda05dc18c809f000e04fc7db400d8082396c0328fbf1f720e5444e86db0eee1b5c3ba86d5224e0efc0398fc101823c24271800d20da3edc243832d11f630842628355086215e432a400d877e01040398fc109c6396c7df8fb9072a10ec06f8fbd0df2143c0068f4880833ee40208fbf01823c2403280130102014c7db8c8113a901067dc8fbf01823c2403283830142110c08e83b31f6e3f0c24380411e92030c7e090a10f261e5c448877711c213147b6809b0e65030e291908680833ee419680c11e12121c0348041011201946a681010262051c47d8c21018604d409982150dfe1c1c1308fad0eea1e340cf83550ab213120a3c48700821e4c3cb87750eee0d4426183f70eb104c60a9909f214102867dc8fbf01823c240328fbd000e038c0bb8f6d010a3d2400688f51f82144c050400d8846030478480650026353c28880a11f82138c0e98525038a147c87e82230062003486a81ef031220741648fb481430404211818b13a61bdc3d587b908a6131c2be8298810b1be484790870226443463e40739cb6037c037cfbf1f7603047848e5b007601940378fbd074e144c03a86d50db61ddc04280731a063eda042d1271f7610f47dc8fc50bbe465a039cfbf00de3ef42898e5b074e109403280c11e1200ec03a86df0ef2114c1f488d30996327c1b28e5b1f7e3ef41d380c11e12019401d80750daa1f348938513084a3ee41de857506f20dfc2838337031a0a9a037cfbf1cb6004c21a806f08ca01940098d4f1aa20fa4202840107fe100c7618fb70742065c5088b551f6101be2888fbf01823c2472d803b00ca01cc36a86db0dfa1f343bb81531e9201bc6828fb680df144472d906d099613f404a80c11e1200ec032801300de3f0c7dc8987076a141c7e2818d028e3ed2022d14f00e9001e0038fb10142396c0328a5516a21f92003c0a114aa028409881f91cb601140608f09010a040c7b6809302023d240038fbd01c601040328013032222741f483ed23223eec19c876b1f823eb4212824304a23f147da818d0461028602280a100be4212050c04523420284098ce5b00ca29543f240858182) (ReplayFast.packedGroup 6 0x170c84a4041808204e406c90cd0d66198433b810b18c6049c2ba8f2d19ae02643878153096e07bc57a84f90a9e20d453c4099a19a1acc330867701b2042c09c8c63024e010466b8f2d0aea0264259814112421c320a0c005125a174c0bb806108da1594554409998c60a1a020c0990272036486686b30cc219dc0858c63024e15d4326834505360dcc0a08041029608d40b2828795ee2a9457a8db90ee61d6a0b2c13902ca05da11ac73308fa2c7437587d7054d05de57f8aa70a9e097453d89c7000a174c259806115f90596399846d127215941588a9e8297192c4fc8a031412282c12e865d0a5e153c4fa892d02ca2812020c0990cc20d1409c80d9219a042c631812706220c7415c84a9008218fc23e8a03140a0b3449c89fa80830ae4254846b0c7e11f416680410eba1c843d7848d15e2436c55c414181321acc3308677053604e406c90cd0216318c09385750c9a1c3c23f89cf1d923df431d82871d920d14190831d057a248449a80b71b7209743ad8cdf0f2a2bd45128a788217198414c40d98cc2433414c810b0272050425e8153128e1acc38786610cee4334326814b046a198435986770216050409c84bd02a61c3c4a384b30c9615d406c89470c9645346fa414b827212f40a98127024a055c23a8c6d190228245008a0b0d120d141d883ad089e42a40a58e610ab63a120a0c10b219a05dc0a04235889e3d1c55141778272251c2278a010f322a8a0a0c10b0c96251c1b3410b821604e48668177140e2aa45738b05024a05020bbc139219a28340938aa515c62bd40a0c5c91e8d042e11a8483027604e409486b30cc219dc2ba90cd128e042c0a08152821704e409486b30e1e042c0bb8aaa8217270c42d885d1412282c1a7810a846b1acc33086770aea04e48668a0115462ba4832875b0eaa1d743ca87af046a1c3c57589470a5e25144eb84850d8908d6241815309de1f120a0c4b7090611341a48f3b1e5a42cc3758ad681ab035430d890681b31fd457b40718132433454386b30cc219dc2ba8139046a05043878a99152e14bc2e1828902762a440938373058e2a3c06c8a9509663914188838f03ce01c40ac8fd50e110366359870f1532193427c831d106a20742ef80d914d90b1e09c844910da12cc2368a95152614ac3998c48851305043598661152e1c3c54c90cd053232041a2871682831984866829902a608d409c90cd051205045488127096e2b0c722414182a6318c6d68a8f152a112c25e82c702810a2633090cd0db2233211ac94f01321acc33089f7219a2a1c3878a99046a2a5c15c865d0a5e0c4418e81cb119a12a427e846b0c7e11f41668a9310b22a22143c3731c723c1c1438288858f318c64090e70dd50af61b2836b00b21f9a13acfa7116e09d215cc73309c212aa158c2d5214e1e0c16742a789023e9214cc21b02750a260aa81571de10a1e3758115822a1f8a140c25d0cba1d84362828908d6050c2544251917a3432121c0b7054908f638b8b10846b191c4874231a3b22af2076c0ed13e216045884223886603cc14f9080843711d43d14213869a35a2108c6830a9a1d7c52c420f82521c32102cb190ffe2c6a0fac28109a2091c82c41ef897a12dc5794127968a049c09489f682833a2c7b281511e75042e2a7810a827326a40f781391026268c4d085c9132e4594386413983de26844cb89a903e605044d5865f027215d433b86b303ea08144ce4139935207bc4d081f3028226ac2e486470e72083c34d869109ee13cc3878aaf0272054a107c9a903de26842e4864703e61a0c10780b1036a3d9c19e89ad079a0f7c4ce86711335083e4d481ef13421724356899683e707cc4d741ff98da1a4437641f58d6607d20f7c1ef133a265c4d481ff040b04744ca41ff83de07d64ce89a90c8e170c2f28e6305ba0b8c4cc85ed133507be0f989af132e26a432381ef132a172c341875f219a39e44cc41ef83e626bc35989811352191c16c892d134a07bc4d685bd0a621cdc0fa90cd133107d64cb89a90c8e1a8c3e4899b08da1a042a289a283df07cc4d782d9130226a426f89a3219a26642e181ee83e71ffc4d441ef9386265a0a0c5770b92191c23a87f51652113c1a28141134d078e1d18db88393174410f419f8c5e067a0e2c47d050d06a67fa845a834f1744170419f8c4e078a0ccc28d1ea506462e38c36831714e42d44187870626c20bbc34f0e19059e2e3858682cb11b43108fea82a7054c0b28aa1151a051c56389ff133e04941048ab504d6192c48e815b028e2b1c4ff812504122ad432585e51de60b740c0820511fa29d20a3c147219a2a840b2ca8d13fe267c092825d1e62054e2e18ada828f2b6c21585c3156504fe04d8ad282731714366879f0f2a40d41a5852d027104d636785ec826721d468383eb127504c632585c70e9d04762e58efe8173407c05c8b0e821715243f087fd0fbe41542e185df1b061f544a08dd905da1822081cc8f1c060e2c6f840f192ea1ffc42340e385b2044206ec12514c5036e1f4816481b3168c54d40c789f21c92061c23502f90306096870c817709ac1e140b98aae135205bca8714de06e455540b3a20634aa058c5e9135102b68818fa281431a8431582ca813f19948688a128127179c83c408589ca1b2203ac5b101b22552039c15b05ba23fa037c0551c6901965bf861280c7))))) (q (q (q (ReplayFast.packedGroup 6 0x171472684bf01da1c02011c997152a01943398b6a803f002c23a80410cc2344c34889d8803332043ed8cdd032a0064005820d19020104127858d03ae0eea00cc00513221a6c2228c8106ea088200bc00b0c5a11d431c86350436125a005c4750016005c00c801f004619a4254805f0cd20534842810a80470064327800b002e007c33484751055007e4c88c810d12016c424856708ea199c6d940198032008c23a80f50032008c2228005003d008e2228017001619a400284750c9e31b40c98c81131a1a6c34483610e26252c1cd804e803f1a6c44740198032005c00584750c9e01546d680fd0046007c6ef849b10461a243348341018a117c2158ac10756410200fc02301fa01546d680190cd211d4029801f097210ac56084a908be0a5c80c401f803e014c0ee800500aa11d42e982691142252c389803480a7007c07e80231fee154400c8005002e01547168dad0cd211d4327853b00a613ec2e982691296016403e83e51161016600285d3129619a451e830b055222c2029c4b906d2016422f842b158201bc7ec8fab1ffa05c4775402380aa05da00fc0190b2201546d6801700160014327801f09f6174c4508053109215142a181b30432065418d83170045014e02a80190546014a00fc0551b5a006400582a308be014c00f8add0bd6412c0628ac080a7001423a86870d12053c24d80530101007e00b800b0cd2193c4248b43002e212402a800b0cd2001423a864f0936080434d8081003e013a02ac019002e002c33484750c9e015434385d3109202e40d881650b16150c19d8cdd028d059605c801700aa1a1c42485d308ea193c67885611dba14f40a3d19302c902e602a85d30d0e005c00584750c9e02e46788edd0a7a117c07e856d19de40b40a340b98016015433480190ba60a8c2c5869b092a17ac05c405580aa19a44a8405580aa0174069410b8cfe042c19c90c080ab33740a68005026e01549518220821701f4882802081fb164c00cc01901ef31b423a80f5a06e034e38981368033006400b800b0cd2001423a864f0d361a4434484fb0926212419d804f0e1e28cc237404f8a8607c400e8ae08033005c00284751322417c640869b0d1221240d7888e802f005c00c800508ea174c055826900b6087a00cc00508ea40dc34d8a3319021b8c447401784de09b400c8035002e07b46d64017802e433c13680170032238c44a889f22f9005e31c8005002e1514136804f038e2b82027c26d04de005c1358639000a11d434d874102da428c0dd85991ba1006600c88e701a611d428785dc803309bc09b8dac802f11d400b85250bb9005e3478005002e230c2e783271e6d005e348868f0c72001432781951422032c49e400b8016005c137813701e9002e07a85d100ba016c02a88830016111427d8a83083a0f4407e400b81ea005c02e800b13221a44376828f051a0a2c522400b81ea005c02e805b0ba218f402a8caf000a0884027801f003203dc21f85af00160eda07bc01704d603d402e805b195e0314441804f0216117c0b940f581ea03dc02f8c8081ef03d407b8059190103de00281c881eb005c137826d0c7a174407b88cb0b69020643f80f5010103de00b826d000a174407b894b08f506ee14e828f11ad064e1ac8c8081ef005c13681c6802f03dc00b81779b5a065207bc0170cfa21242a08c8119ee005c64084750ba219a4002864f129603dc389836106b503de38980f682cb117c0a3c20102a503de866801711e61744334800508ea193c4a5835b04d212e4588814715de15ec586406f89722b0422f83212031005e00b86690cfa01bc2e8800508ea193c0fe894b06b6220c0ca4017a19a01bc334867d109214fc00b88f30ba2001423a864f01ee07f48c9859112960d6c02e905f195e0e7c25c810b981a04e45b48bcb07ea292a07bc8f30ba219f400284750c9e07f44a5835b06c2013c2c683ba80df19f47f68848802f174433e800508ea193c69082d1021a01bc00b86b681b333740ca40cda146143a000c0cd2342020c46e80d9000210cc07981cb210600746848329046e03dc4328db2819b445c06c88dd019a46bc0f08d0901a20f2c08540cda35e01041a188dd01b2445c2198217097203340008d0906521ad44c7414b99a2334c35041418cca11fa066cf271f4223ba041c1e503ce00748704001a35e0b648d980010d3e1a7488b80d90686010408581e1019a020c14f819303a203c425c91031e09042e24e80531229036602082b280a329040284099929239e2038c4bd194d010603890cd008227e412e8a0901b2042c6318139024e170c79840418272036486686b30cc219dc0858c63024e15d4020809902822bdc5528af51b721d6c3aa8795029629e42e583468297318c8668aa504ba2bd457b852f1152229c1f486b30cc219dc4968af10d8a0a040e7858f070611c40dd827a82830264020813901b243340858c63024e0504002892d0ba605945558aff03c623e425b8b050296054a0b2c0d90ba624b40028139219a042c6318127069a054c2e1814b1ec62a9c2368aa9096607da0a5c45900c2088c1b94141a19a24840a0814b04862ab20a5c9211ec604e20a0c1391ec62aaa04cc0410272036486686b30216318c093870f02a6026425b834d1556078c57f892d12423d8a04cc13901b243340858c63024e192c5528af51b72) (ReplayFast.packedGroup 6 0x157c3048233011d050e8378f98826714c409941318c96398a029c4ff00a5046607082030495043613890a682170e742e38b34805b13e40168459144d037606e8a94815b070c05640fd971236ec51c40f58cd61802076cf310c3e1ca2066c64f035a048485d8498803f007c10a40cb803e1a4a05cc01f072502ae00f90aa811f007c865408d803e20fa00ac01f0029022e44180d28113330c58840878b961ab2041c6ed00820ab2040cae5069e2bc203ecc331f0630c203acf5714f501be09487b080c3171c7b7405b8bb229aa02cccdf08f215aa02ac6490d05014e82982dd060e176a027cb6d1452027458a4029871e0d4a00fc01f0ffe22ca00fc0550052013c425801f024a23a200fc029011602240bf8055009e23a43908055003e013c09888ce809f020400f88928053219c02a88710c96007c02d8860803f014c02788c500aa022c047801f005224a44af805915e6018438e87190ec642e426b84d91ad613f430b861f0cc2002c2538901028631d2030cb57003d01664af808b011e022459687cb0e462f7c54a4029809e22ac01488c50d62007c326808b011e01640308005022213dc68c895280c3022c04487450171016603a87cb0e4600142e888c500b2022c044806100de2f7c47540758116023c596800500df174446286b10c9a0164088806109ee24da014c04f0116023c046806f0fee1ed401480750b760fea03ac04f011e0234648896280df013c047808d00de1694014c08b011e259c59684d712ae13f4014406f811e023485c85a5169e25da00fc053011e0234440801f0f8e1e9c03785a5111101be0298881003e1ed40378074803f2314358804f10fa0164045808f165a21e427b801e80eb21ac2e8805311020154438804f118a01643b7883900fa384c16b85d500c201d2037c04f10fa020c3da806e8107022c0478b2d001621e2037c05510e21dbc3c2806e80a7013c02a808b011e014c438887d18b2020c3e5886b0f0e1dc4037c07d04d6432482940538116023c5ab871921723164391804f0122258a027c8c50c9a0154043804f00de014c27a82fd07ae11f41e38d7518be13b464f811909fa00bc00d89251226192445c892b0bbe19642e1837080a701bc02a8053124632342e2879f015502e63238b2e80df022c046805300de2d5c38c919b058a1c7c3cf8723009e023c0448c4d012224fc17e89168123191c209406f80a6013c047808900de0bf443988850c8e17240d18c4c80df21bc03e87690be9014e46280550cf222ba027c04f011e0234037888900a601f2037c08b011e02340378b570e3e1c643d3919b0b4a0b1448d406f80aa022c046890d125e16ec037407d80aa022c046886f058a21c2027c8c500b20b5c048804f00fa25c4278818f1c4501f6047808d0b4a1fe43918b5710b9013e05c85bb009e01f443940b99112250c5ab8b21191901f6047808d16ae1c7c39187a700f9024602a808f011a024449785bb0b4a1e9c055c36f11d1024623e80ab012213f446284f500b20b5c2e98e23011e0234065859d0b49024646284f500b20b5c2e98e2309ce02e40558091019722244b88b570e321c8c39090550fba1e1435487ef0a3102ae046860f0c2a2d044448b570e4602aa05cc08f01721a9436988891db22d5a05cc4f509ce231402c82d70ba6388c048888912e22d5c39187dd017224cc03888568173005c4ab864901571a0c2e1897681230f4c46284f500b20b5c2e98e23011e02342dd85a51b8e1e4416e89090122271441040918156174c27a835d1daa0d8c8b085f281070b94045808f18b21d9c80140819ed602240468743032101f62d386110d0501be5e688e880cb062c03d405b811202340c885c70e8d016687f8d2c80ab0104462405399661db2027c08f0112023462687a50b4900d63358048804708c454a400f804a1ea42e98dad19ba005c23a803510520ffc00783cf1aad003e01a8095004a032c3d488831b5a3374005800508ea193c33e800f0cca14e4479802304e9003e0128035002e025406587a9110636b400580050b160a8c007848b0e620ad459b9008806b00942e98dad001600d42da862f053100d60058017004a1ea46d68035001e001444180cb0122122c8b3815d01523374208802717160ad48168554806b002c01a80250ba6001427b864f0832147401440358d020be2014cdad001611d44f7402582ee005c005800508ea464c87680d91dbe12ac6d984a90e5618cc0ca86f3001e162c85383a4804706b42a081a6803f00142a280170ff500661599018802f002c00b872d13ce11d43f88c9f0199005e00c8345003e005c3ff823c802f00d400b83f90045005e00f84450016305400b8025193e09644bc8536804b006400f8017088a0d841ac8137021a00a402a8258802f111400c8c15006a007c1b08359002e002c23a864f1b5a07144f781370ace3e9c012865113b62c42012c0251dea17ac291858d077a020c7e491f1018a25aa01ac04f003e1ffc01a404f809e36b400c8361026e0434087800b003e1114168918100a601563ed80c480a72e045fe89f314d220ec5ee404f80461ffc011801f006b00641a2823c8047007c222800b00462e044c489f3176a0974798812514d1008e011804f006a27844f68bab187209742be8dcd024a298201ac9e10069013e60f8b9713ba0b0c0928a4c806b)) (q (ReplayFast.packedGroup 6 0x314326897e80c71654326864f00c6080c4778cc880db000c0368c7f22760ffc055405d8aea189c311824100b901b601680690aea03ac0368003015731840238c6b18a6080c34a86990442193c05a864d1f5203144778c5680db01a463d8333085203ec0018c61008e31ac0148383005a0fa42088c530ef61b9437091690f12338c87883c9192615442ca82410bdd01a60a6802c80bb19342b490fa808744640164029805a15d43138623005100b6311862911aa01a4001864d005a389469e80e10b1900b605f80690706000c02e80c9075a028401680430daa0e0c83d806c8087011c893912f01be010c05540df9a3e364469140ab9b3635246cb832d01bd010e8a3804318423552016c00300d200b405f805d01920eb4050823f075a0e0c02386990d2a086407286d501561a5c3268695112a440c0a5804881cb011c34c869504320eb41c1912701fe03946bc8c211af903fe1c18d33184234c2072d1270706011c0728d9b1842365a072c3830c9a039411281fb00ee1b743a9824b06020122064c383008e36bc69f83bb1c06039401e80770daa449c8788e1501923cba02ec0bf00d20e0c00180470d2e1a64346869501fe36bc69f83bb1c06039401e82f105de2d1c70a805d020503fe2a8895881f7188c31488d4817f00b43268c8f0b1a18a47678db3241631ba034c0030c9a164c6478d3f01fe3892021c0471b36451c6ac402d805a15440018043070601a46308d3f1a660eb40508d31017e02ae023907b1a4d01a60558043191e0eb463b802d18f6011c63583830aa201a46328503228d01a663d83ad18ee0cb40348c730706154431186290ac6324c218837b22d2128c0238c6b0c5210dc07d88d118a6225476781df0fe103ee21b86970c9e1a540c4818518b6317407d90710a46044c27184651d9e3d7c20d40ab80860e0c0168551008e00f40558d9b1c06373c07280770daa44bc8a38d590ac638140838d7c815700f4016804301c20e0c2a880470c4e188c0a283ad1b5e37742b78e5d01ca08a41208077015603ec36a8e2b224e074c8788e14828b00f4016804301c20e0c2a88047077605146cb80e500ee1b54893912f228e35542b191971be502ae0c680aa828b0cb40a28079807a0e0c2a8804700da1b54893912f06f6037c2188d490ac636c2036c383008e01dc03c803302ae01b46664145865a00f41c1855101ca01dc36a912706f903861c18551008e38946438da91bfa0eb401e80e51bd601dc19686d5224e44bc1bd84311c4e158c6b380df833a23c2021c0030c9a054c06f80430b263892021c1530006011c32780ff18d631cc63d822900d20e1c63b836507fe10441f48c7f18a610a402180e1040605d40c686d9191503fe0a980470d321934327869507420e546f18d9b06ca10441108cad0406061a06fcc611a660e5469e40d185e22d1a016c02d000625647158ddd031a323c69f803d008e36bc11480e51c4a02ac70140c981923632055c395085e02aa064c59500c502de02380e500660dd41788ccc812b16fc3bd4033808e039406f8ca4805b000c02386970c4e18ac34c864d0c9e1a5431484370066025406480d11fe20cfc69085b511da00b406281ea806710dc0018047006602844ac8df1191e36bc69f80e501f61b64291846507060fa403b86d723161dec65f88971c2a0ff470140a1816e31dc0258c608067193401983ad0b1500ce0018047191e36bc69f80e5007a1b641a9852307060c4c03b83e908221b5c65f918b0ef5000e01980030aea189c31180a1020215ba050d119000500a62b79118801b154487d400381420e0c02386970d321a3434a815d005236bc6f88e03007e0cb407f8b47000633fc080800d0dae41ea080c0470d321a540d585f1038500360238daf01ca35b46c68637064a09fc00640ff808e36bc32791331ada343483d80ff0dae0c946c64003808e36bc07281511f9e1b5437e800304fe0522001ce0302da000c6888d6c800705440238daf01ca3f3c36a89d31c561bf40808003028a38bc15f8ddc82db189c3118e5d0fe615ba014c64d0b1a361c3148e7b0a4600a20aecc870c9e0bc41288c568143054c42080a0829b193421541038c9e0ce41ff836c8067017c02386990c9e1a540e1803306da104410e40bf8daa449c61040b7807e00f469840a18206028443b8c7a81430e241cb8c76808f011c311862b014202dc05f91ee829706a425c40bf862a011a05bc0a1008e18ac05f80a10c9e0a5c0a680b71a5634346e240b7816e19340da85930d32011c07c82390d2a09544a5824d08ba428a05fc321062a321205bc0470642028434b86990d1a193432786951b92026c66a8afb135e04a409d814a816719340e180b28143193415986970d321a34326864f0d2a04ec0ae4047814205b405b86950d32011c313823b017e0c3c2828d7e814305b434a862701421b9c8f640a18c9a0abc6da86970d3218943468695004e02845c540b78c9a0abc0e18d2b1d0602dc68082e51b6905b6311862b0c9a47b411d82391fc9011e326858d0c9a43ec02383211b91011e32690fb02da011c31390df206619342f581bd1c5d05b6313816d0d2a1b9c004416d92f217ac71785df12f217ac71787ff0bb230f20b2d10319890576078814a829f45440a941478dce1bc2047c5df0cb21cdc417839d1a0e0dc43e187fd031a) (ReplayFast.packedGroup 6 0xa408e8acc805f0004063402d873a2de2015c12502522942014c01d00822c0a00ec7ff15fd00365168e671735001e2a0802f021a00ac0b740038ffe2b3c3e98a370b820b9432b877d10c613f42ba866b0fb243ea000c0010c4618a425440018006189c003801d0052188c32680470d2a0ecc2c685730686003434b86990866107411080490002099414b80b2805300a400380030d2e1a64346864d0d2a445c72e90fb01a1003600e80070006011c32683b1075e397487d800c80531934014802d08563892016c8410053001c71380471b52000c01483b30bfe386a014c0071c4e011c6d485fd1c4900367178daf0bfe387a003c0030d2a1a64003807f0385001e00382f1001a000c02386990c9a1a5469e910308660882003c003222e1a540238699000e0884006864d02c900764a78002801b455400180f30baa1a5427e8843165625e4223911a800f10cc001c00d0006011c32680290aa2001c6358d711a9244546c8912f0daa00741c185830b2636ba00ec0470c9e091403b8d27006e00ec45e813d1999001e32680290aa2003400180470d321a5401681c3117a07e42f8801d033600cc88a80071ac6089c8a2919d225e1d4436a824b060200e41c185830b26387a003c047222a1a5434c81c30be2066c00e81f9117a1544327803d000e0c0401f8077007604f4663855d19b100fe36a86dd225e1d4c8a2824b044a3512003c03d0c9a1a540238699038617c40cd801d117a154401c86d5225e451415b8006807b19341c18593144100e63278077007604f48bf40338d2a011c34c802d038617c40cd821d0c9a00a42a8800d0006320c6328605228a323c39a85930f360e0c01e402d8c9a003401485510006011c34c8695006600e46418c650c0a451c64787350b2600b43cd8383044200f663d90f1050641ca01cc0290c9a003401985510006011c34c8695222a00e46b186051ada164c01683830442356412286d5224e4a0c1418d5f2276355201cc0290c9a00cc01e8551228e44bc36a907b0b06010a019c551001a000c6308d1f007234e2016c0290aa219342c98383005a15d40068003008e24840198c6b1a4e352488a81d5048a440c32b86d50fda44bc47b40338aea15442ff803318c2347c01cc55d1a6500ce074864d220622945958229084a06340468c65007a02e2016c00d0006011c6418d631b4a34e488a82d3228d00a600680030c9a163487d8c8f1ada053c1c1864d21f6163470f80471b5e17fc7178603222a1a5c34c868d0c9e1a546c68029034200b40da803316222c3442787e90ebe00e413f8637007609445a340398c9a2a740238daf1d960c0438883e6806719342c690fb1b1a00a42f585950fa208b47608d61152d00b601480470d32193434a8d3f04322cc40df400d8006011c34c864d0d2a0734006858d21f636bc70f8029020234fc10c9103150229fc2ff8654805307e40e180471b5e34fc0fd8d8c801b00a4006800300660034021802d0052000c01f80388087000c32683830b26454201fc1c30aa200fc2b18e1f1c063f4469f403f8c9a012418081c30aa200fc2ff8d41007a20b4702403f9c4237e469c822b007a41ec36a86dd224e1d4c87881191c1644ec65a40398c9a00b40e18029001a154400180430ac6164c01f8383007237e2021d1510772054a01fc0a10aa2189c311864d0ad2164c1c185ff1c0a01446f9402d80520034001802d0067323c2b18c930bfe320a016c029001a000c0168df91c06158c2ff8e04805b00a400685510006011c34c86950066158c70f915102a60ee40ed82211a7e44ec01e907b005a3852019c0290aa2000c31386230c9a15a42c98383006600e40218df3007e0146141879b0dbe41ea021c5ff005100e602391150c9a38846f3822b019637041598291052e37540c48cf88067011c34c869503b6088489d80331a72382c01e89e520f500ce2ff8d411c2e00f483d802d86624a0a014c047000615440068c6b1b5e366c2b18db11b4a00b465280291a4e000c0238da518d6366c1c88153076e36a489d8da1066601e2016c0471b5e369407380291a4e00f41c886990c9a1a5404b82210092440c25c83e9005a081c6c0402d81462dbc3724029808e19340ed91350386365c65281f900a10036023800d18d6000c6d283a902a615d42a88d9b07720ea402381db1a4e237c2118b70801b15d42a88003001a18146fc839702a60ee40ed8047222a1a6432686951a7200f448c8e0b227632d4110820312ca440a006c0030c0a320a001c069000600b42ba83ba800701a41c18003001a321c01980291c1d00ce0238da91a7a1a643278695067244ec1ff8f2f1432088465c80c500c500a60068c87008e36a40018d3d007a37f4016835f0aa2010a006c06d012a00a400680b700650036001802d0c9e00a405a809500da00e401e800d1fc6193c7d440398c9e34cc006803b1f523312006c64d001a0d7a019c003005a011c3268d9b1a4e00f40068918805302540368003005a01a4014805d0706011c1f48455082200cc01c8d9b05ee349a01cc033015634cc64e803905dd02ae01e907b0daa1b5c3c4918b0ef632b41af8429066615442a983c908c2330204ac06d00d20e0c001804701560fa41ff84111a6a368404a8cb0815700b4034857501d6000c0628695008e1a64110864d0156440c64e40ab8006))) (q (q (ReplayFast.packedGroup 6 0x22d401680270e5e248417e806d13820032016c02d0ffe2afc12f80271306282203bc6c70019009e01387ff152e2c14504807700f2213455f4079827e204486987ff204647643818af480ef1ffc013813f10362b3c03b8671157d01de3ff8acf004e19ac0248011827e2c9c008402780f201dc3ff866b00fa009c54b807f0086111409d82b300d2334a03fc4b9036a1ffc3228aab15d208bc738407980ee1ffc0138a9715560994222807880fb1ffc582407995ea26ec09c40778ffe000c5554075888a2bd2029d163001900fe33e803f00a501ce273800c80e3109406b406f97a631c45bb406d92aa17442d98ceb05e501ae16b8ed70211010e2e984f9008501a6093916480cf05cc1db81528003000409040638002045202ec00101c5014e00084e880a3000440e404d80021f8a023c001137d010e000883c807f0004678403d8002190201dcf47156100de2e891750bda04d40978ade806b3e3c57a403389ea0032013c033004e000c5c64027804e00cc01a4027806619ac01b81530006009c5c486bd0b3e003c5d540278006194c4828a2f004e1744335802508ea003c27d82a105fa0f547698bab001a22dc02940378066054c4dc8037169600cc0a989b9006e2d840a989b91b4d00de01b8ec7173a369c5654037989e206c4e48a3f13a100ce0a9802d006600dc3ff89b90ca600ec4da8bc880771ffc4dc8c4f10222f04037810a806f054c01b84c1027100de01b802d189e204446c90d30ffe191439f800109ee16e42478a1b1c7d00de0a987ff006600dc0068c0f0076059c59e403b989e20643de8516806f1ffc01681531006303c62788190f7a00dc64d89c900e22eaa01bc033006e047c40187ff181e313c40888e7006600b401d806b143625e4382403b805a1ffc4018c0f21a600ec4078c4e807700ec2398a1a807703f409c403788ee13cc062868503d100ce01987ff0cd6303c215859301e900ce0198979005a00dc01d82c3024a04e201dc033139500de4bc87ff145e299c12e8ad31022203c82a826700021da432986b505b219142e9802f058228e40068dab12160bac747859b099900ce00086b505b21ffc0a985d107f2044416084f9001a194c0198a5318aa2932019c0010d6a0b64088804d036a0fe401687ff0cd6054c0198b9d08563582019c4b51ca900b63ff8a96805712f40a9402985c607d200fc5d50bbe0222006c00d027100761a6815280231914408880f10361cfc82a8787060626f2006c01d0052007c5f780330052007c5af8125005a2c940068153002200ac7c18bf103720a9200fc01f007600f401b8b48807b00ec2e1802d002200ac0148663216e261403a857506121dfc3f090d30a962964549403b801a00b401581530022144401d90d8803f00cc0068153002200ac7c18eef05ca007a01dc57500fa26dc59c4037806604940168b170b9606e44ef4033805a00ac50a800d02a600447c18a5d0052290c51185df09b6296a016c02b140a00a4008800d02a63e0c0168b5f16f619642ef84391f0e0b741728b5316920b5c331867b033202ea016c029002200340a986b10a2200cc03e802d17de050c2e28bd5005e3062016c033024a192c01b8eef04122e8c0168bd48067170c0008011006604943588af10e1a31c404080c7157500ce00884f7024a00cc01d8209157500ee0148acc80670004325800d02a600447c186b100520b5c017811100662fc45f18bf30aee177c099403380220b5c092864b001a054c7c18eef169e3cc4016905504b62e9469d8ba6805700a44188a5f17ea2df40928eef04122ea45ed8c350056170c016c5e500e62472015cc3500562df452f800d02a62cec2228853185500ae5be802917ea297c092820917b63bbc5d4883118363e542e287870bca24744b482dd11162cea006c011005200b4006800f005a00cc61a802b00522fd454981250f6e2cea019c02b1526049432984c10ffe00dc2b889e91c3242fc08b9021202a06d4408881904c2098c06d871b0e1605643938189006605e2006c02b005a00a40ec800d16be2df432984c1217e204440c894d1b4e1c6c385817b02b2060c0828033857605a2006c02d160600ac0ec80290ca613047948c4f204215c412d8811102e206c0da8787018a00342c285470d762b2c5e88b330cde174c16b83091852091c3ce400d898200ac08b800d0136134c613402b805a288c52f84c1006600ac7048a50806700440168a5f0ca6130485f881121a6288c6d68883023e034c6dc8a2c805b2814008802d0d6200cc0458082806700446d6802d82762a4c09280110d620e0c5788aff096e0d3410980bd1e5a261455d802f06c9007e21c8b7a802300a4566801f00222d4c7ee802d0efd007e0088a05003e2f54171883b13d5007e32585c30c0e2aea008cafd140a00cc0148a93159a097432d82e51dde37fc2e087d308720c14365812b02461e043be850100ce06743b1905518f2384c00f85e1002100ce0198aa680730b5c82982cf04b6056c061827680672814000802904d600cc5498039124e2c942f682dd05ea00ec5f982d10dea1b245f7801b00620e7427488331b062fc201dc64b005216ec2ec882f0c32337c0058aca80732a4c0198a7b0c9609ac57f85c30bca0b748294033805200cc5af80610c8e2de2019c0330b8e192c39f877f12d200de0148bee8067) (ReplayFast.packedGroup 6 0xac13582d105ae3b5c2f685d10382001c00d80a521ea1b3c01b8715021a18ec039910d032d001e00c802b000e09ac16882d71dae17440e080110236044c01f819f0011004613582d105ae3b5c2e881c1034a01940048085007d001e00c802b04d60b4416b8ed70ba20704003801b0062042400880af019e0172008c0190ba20704015800704d60b4408d85ed052602a401b8c88800f0b5c008800707aa2c7a008c26b0bda0a542e88011034a015c035402b807a00ac7c980190ba2070407582d7008a209c4c981b500ae0f5445b80ff02020392022c03d01de00aa01ec02b1f26006435c8596805700643b289550b5a00942cb80f90b2e0b5c0828256804b17440e0802520a609cc4aa8765087a0b5c16785d1012643d4294811113250096829827305ae0b3c3b280a521ea042c45b4019800200ac023803d05ae01dc00c8024805703d401580c2808703c4798402b807a20cc023807704d60b5c079861919be0142012cacb016616ec09840198c921cfc419877f00ee00640968f471e6202d40068059008d006603681310111005e03d801700ee171c4ef81b901d5005e00080f0801f031409680be801b096c30c80f2801713f40064001809e0004215804f00160acc0278019000207cc00780eb002e0d140128c6301560cf4371802b008e23cc2864025801e005c02f804f00320004005845f01b60da480c81410b15005e027800103e60064007847520be320440a80168033003c3ed8dac801f003c000804f004a001400c8dad0d6a01fc88b888c8033013c03b801901d6000400581f30b86046406e8f470135009602780010016164c04b400f809e00940078194804b002c02782b5004a03ac00c8001067a011c33e8045008633744418121026e162c0b1810f00990116027801901d600040058dad0087046404a4025868a036200cc02500320004027898b001e0122012c0250032010c2e9840f19ba01146ef4043803200040218cdd1439011608f804f0002002c06980eb00de0264022404380320094208804f0002002c15988690159009600c800108be013c0058043004a018c213808f0c1a01f2031c04f19ba0d146d6811f00c602dc075404380320004027800b08be14f40a080428133034c01d80fa80df07cc323874f00de1ef40dc8a950056146a04aca950132028203fc0011261018e02780d68033006402780010b250066027800b0031005e22f80db1eaa405c0aa91931ce50006000800b08ea1fc40278017088a034407280eb21f614bc02780eb0c8e038c723400198da041c34484751902005c222804f0016027404f866514261cb40008063080e14e415980e3008e3e7c1e0807e80f3045472c404f809e1984005821a809f010400582ad03fd002e07b84f7001601040ca400b81ee002c344866908ea033407b84fb0016034471680eb012a056c3a780790e4207cc0be817b024a013a04ac0f709f6002c105809480f3002c03c409581ee13ec00580d101d6025403cc079014602ea04ac00b01c60252051c1b90145025607b84fb0016034407581070d3e025403e80a393be038408f80a2812b03ac06586ef017207cc0928095216a39ba065c0d102c23adc268804e816f191c2eb40ad81c610ac2c98fa281470d14640408d810604b4046409da1f6163404bc2b30159023e05b82e5084d01764028da280871ad404784f90b1a43ec04b804300ba032c2f58e30812f0394075812700ee037c152408f81d6035c87d8097014607e432380e50602023a04bc12701d6039429780d721f603ac03d89b300ed025686d8181012a027404b41278e06010407840e18c8e0842037c07d01c201ba090c12721d239dc80d8121201d049e80c8ff71cee045480d4123871a054a090c39502a5047625b8152823311440a94117870e054a08ac3a702a50036275800c82230f5c006410d87b20032085c3db001904260b5800c820f13cc00641058ba2051a049c8c70125040e2e188368203191c3df40ff85ae0a1207dca95004e03ec07ec5c301d5009e27e802681f72a54222815308a238b40af84bd03e503d61ce80ea81e7338465e40298052020a04cc099013501be03e8f470409000e001806e81d7000c586403b800600ea00fc003003d02b600180ac81bb000c06e404f8006013a02dc00300b5039e00185fa81cb000c58840e38006440a070c0030c61037e0018ee681b7000c56040d780062622069c00314910346001842c8197000c0de40c980062fb2063c003178503160018c168187000c50740bf8006293a05ec00314c502ee0018a168173000c5ac40b780062d3205ac003171d02ce0018ba08157000c58340a380062302050c003167d026e0018bae812f000c5e7409580062c8a046c00317a5022e001891e8113000c5234083800628ea040c003158901fe0018aee80fb000c58a407b80062a1203cc003145101de0018a9c80eb000c56a406d800628c2028c00315f5011e0018b12807b000c472402d89f20142013c4ff00ed004633e803d0bf201ec40382d7008e01ea001c7ff00062aac00880c5036a191454b8e71128e4252001c003109a00b2001c7ff0ca600440168acf00062aac04d8d81188a2c9c56c4011804e313c3ab8809004e313c01387ff10361e1c0368acf005a1ffc490853500222aaa013c0270ffe12ec258807502a501b640790550ffe)) (q (ReplayFast.packedGroup 5 0x13a004c00f008200ec0008047129e01242ba8019002a00bc0e18009005229fc08e800c801300e402d80b1001201e47ce4047801e010401d804b08be149c0234003801e00ec360800306ee045c20b404b801e010401d8a1d09f2011e36c804900ad0116019813914da29c40538a78808301140258047003100de6388abc802b04ec0fc8069006e00e41248041007a0052020c1c3126a3c0a01ec5c71faa3daa01bc139003201a4020802103f200f401b811d0b8e275a01bc051006e014c152804280bf082455f400b95d206e453b400980b602c47cd400380160024001405d801601aa02dc00b12b9016600582da80af002c2bf405380163a0a028cf830005013e7118002809b221c001404b8cee000a024c6750005011e3588002808b197c001404380162b3a020c00b159500fe0058ac8807b002c4fe403b8b12000a01cc00b04a500de0058ad08067002c5394031823a04e2015c00b12c100a600a8a02804f002c4f18a8a804b4364001402180162a2a00fc00b055a003e00780198016065200ac01515e9005e002802c802b002c565864705be02442e180610fd61e1c39185e506120b741238a79230e00e4548401180160b7456591870bda2a92007c7490005003600e810280170104001c001000601da003c7390e6e1e543d980d48007002c003808d0022000a003c007109a004432580fd0d061d7c0068af3017a419404d400d8c9603f439f87fd000e005c426800d0ba20054073801f0cb60dc4417802705ba003c012844f0c16165a00ac0fd000e213401d400d8c9603f439f8833000e0b54023800d008500460088007024e03f401d4011800e002c4268080801703f40788c70800703f46388abd000603b425981f2800f005c03b8007019203f46388014800f01dc32580fd0016012400386830ebe0042005c1b5009201dc00580fd000e174400c80050051006603b864b01fa1a0c028800b0ba204b400282fa8017002c03a4015800e031a005c0fd0032014401080770c92011c3418771145620cc00585d90c921a0c3af812d04fa1ce43d3872300560b8c173808b19be03048ac91110cda187402585a1065e1b0c00a913d241e33cc30c8bdf11920dc2015c649105e186466f400b808e020c02d80bf05c63fa450f86d30d5e056c01983bf0015006602880190102008600380168037123413c861d07e1006607e86490e6e015465587eb0ee21e9c00c80892046109a00cc047145620cc2ec82e3197a215440586af0c320efc27e8fe702b6014a008c711011a09f2004c6c10c6a162432f84170246110428a8021226e470c2b940078032001c2cb82d700563b5c8f640078032) (q (ReplayFast.packedGroup 4 0x4e4003c129023a03b2002c001003e271400b800f007600640028013000e005400686190cb2337c505400d801e005c2e9803b002606d402e8019027216dc09480370013013427e8370800f00044e28575001204e400681f900221964003803f15d2228c57681b718e2341c400882f06e219b407482e900e1001e0038cab00aa1cdc7988d0716161e9c3af87b30c3e006a008cb09000e2baa004c00100110036000812900132b8c57a813315f10016000801f001e006401d813904fe2714002812915ee00447bf40058002001400b81b5003e00340078019027227142ba8001005200844e68007156d00160008017036a007c006800f003204e44e28009005201a400289cd13f500164eb868309661d7c002802d0045008602f80428033000409c8017036a170c397804315ea0034094805e8007008400182ab0bbe2a6200bc001002e003c2ba801914f22a440438af48033005c09c8019004200cc09485c713bd006600b8139007a29b4094892113bd005e000800f0aea005c5488a970202426454c803b0039005e00c8001001e002403489df0e5e005c4a340259b7e008200ac0010051003e0128018801b174402e40098092003a001c0010006011c020803b129e0d940334003808200ec4a780030012000400a8045003213e400485d300b2) (ReplayFast.packedGroup 3 0x1001e00140018a6d152215d454b8007007600740818001000a2a4454b800f000629b4003803b0061001e54c800705ba009c2f68024800f00042ef86590b8627144174003800a003c2ba8002800b00040078017000a002c0048139124200340038af4801b00047c7801d041d00260008139138a15d401d8921001a06e47c78a810b6e19642ef800908d100360298a7f136e2c22005c001000a04e44e28017001e003401d8035002e002c56c800f0aea04a400885df0d4e00ac400400d800200a409c8129023a251c07640058002001400f80190052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31789 : (runProg 6 (evenMask 217) (s31789,get4 s31789 0) p31789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h78 h79 h80 h84 h85 h90 h99 h107 h108 h114 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31789 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R (R Z7734 u28 28) u99 99),(R u1 Z5 1)⟩,⟨Z1086,(R (R (R Z4910 u20 20) u78 78) u84 84),Z1086,Z1086⟩,⟨Z1952,Z5661,Z1952,Z1952⟩,⟨(R u56 Z2891 56),(R Z6644 u99 99),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4095 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1358,(R (R Z5068 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6008,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6859 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4343,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,(R (R Z5168 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u63 Z2411 63),Z6232,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3425,(R Z7064 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1791 u43 43),(R (R Z5406 u90 90) u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2677 56),(R Z6469 u85 85),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3616,(R Z7366 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3873,(R Z7776 u99 99),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z4942 u78 78) u90 90),Z1128,Z1128⟩,⟨(R u7 Z1981 7),(R Z5739 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6686,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z269,(R (R Z4144 u20 20) u84 84),Z269,Z269⟩,⟨Z1386,(R (R Z5090 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u107 Z2234 107),Z6052,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3210 126),Z6892,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z441,Z4416,Z441,Z441⟩,⟨(R u80 Z1649 80),Z5231,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2488,Z6352,Z2488,Z2488⟩,⟨Z3456,(R (R Z7130 u28 28) u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5471,Z1833,Z1833⟩,⟨(R Z2740 u61 61),Z6510,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3665,(R (R Z7527 u28 28) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3976 u76 76) u78 78),Z7835,(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),(R Z4981 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2024 u99 99),(R Z5858 u114 114),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2964 121),(R Z6741 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4181 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5110 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2262,Z6098,Z2262,Z2262⟩,⟨Z3322,Z6953,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4532 u114 114),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1704 65),(R Z5299 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6398,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3527,(R Z7178 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4791 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,Z5517,Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R Z6550 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3733,(R Z7594 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4055 u78 78),Z88,Z88⟩,⟨(R u57 Z1244 57),(R (R Z5036 u78 78) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2078,Z5974,Z2078,Z2078⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6813,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4231 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1556,(R (R Z5136 u20 20) u84 84),Z1556,Z1556⟩,⟨Z2334,Z6152,Z2334,Z2334⟩,⟨Z3372,(R (R Z7018 u99 99) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z609,Z4624,Z609,Z609⟩,⟨Z1753,(R (R Z5346 u90 90) u114 114),Z1753,Z1753⟩,⟨Z2643,Z6428,Z2643,Z2643⟩,⟨Z3572,Z7278,Z3572,Z3572⟩⟩,⟨⟨(R Z964 u84 84),(R Z4861 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,Z5594,Z1920,Z1920⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6600,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3776,(R (R (R Z7648 u28 28) u85 85) u108 108),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R Z7739 u28 28),(R u1 Z12 1)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z4915 u20 20) u78 78) u84 84) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1957,(R Z5681 u114 114),Z1957,Z1957⟩,⟨(R (R u56 Z2900 56) u64 64),Z6653,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4107 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2157 u46 46),(R Z6016 u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3198 126),(R Z6867 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4362,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5178 u20 20) u84 84) u114 114),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z6248 u85 85),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3433,(R Z7097 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4741 u76 76) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,(R Z5425 u114 114),Z1821,Z1821⟩,⟨Z2700,(R (R Z6480 u85 85) u108 108),Z2700,Z2700⟩,⟨Z3620,(R Z7384 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R Z7798 u99 99),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R (R Z4950 u78 78) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z5764,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z6700 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z289,(R (R Z4151 u20 20) u84 84),Z289,Z289⟩,⟨Z1393,(R (R Z5095 u20 20) u84 84),Z1393,Z1393⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6064 u28 28),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6896,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z456,Z4443,Z456,Z456⟩,⟨Z1654,Z5245,Z1654,Z1654⟩,⟨(R u80 Z2500 80),Z6360,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3495,Z7139,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1837,Z5486,Z1837,Z1837⟩,⟨Z2746,(R Z6518 u108 108),Z2746,Z2746⟩,⟨Z3677,(R (R Z7548 u99 99) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3988 u76 76) u90 90),(R Z7845 u108 108),(R u1 Z44 1)⟩,⟨(R u56 Z1197 56),(R (R Z4996 u78 78) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2036 56),(R Z5926 u99 99),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6757 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4192 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1476,(R (R Z5116 u20 20) u84 84),Z1476,Z1476⟩,⟨Z2268,(R Z6122 u85 85),Z2268,Z2268⟩,⟨Z3328,(R (R Z6972 u28 28) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R Z517 u43 43),Z4558,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1723,(R Z5319 u90 90),Z1723,Z1723⟩,⟨Z2581,Z6406,Z2581,Z2581⟩,⟨Z3533,(R Z7217 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4807 u76 76) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1894,Z5527,Z1894,Z1894⟩,⟨(R u62 Z2789 62),(R Z6562 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3739,(R Z7612 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4060 u78 78) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1254 57),(R (R Z5045 u78 78) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2082 u120 120),(R Z5984 u85 85),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6835 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4263 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u63 Z1563 63),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨Z3380,(R Z7027 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z625,Z4636,Z625,Z625⟩,⟨(R Z1761 u114 114),(R Z5361 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2660 u99 99),(R Z6436 u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3591,Z7314,Z3591,Z3591⟩⟩,⟨⟨Z969,(R Z4866 u76 76),Z969,Z969⟩,⟨Z1924,(R Z5611 u114 114),Z1924,Z1924⟩,⟨Z2864,Z6612,Z2864,Z2864⟩,⟨Z3783,(R Z7673 u85 85),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R (R Z7753 u28 28) u99 99),(R u1 Z16 1)⟩,⟨Z1118,(R Z4923 u78 78),Z1118,Z1118⟩,⟨Z1963,Z5691,Z1963,Z1963⟩,⟨(R u57 Z2935 57),(R Z6660 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4122 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1372,Z1372⟩,⟨Z2171,Z6024,Z2171,Z2171⟩,⟨(R u126 Z3202 126),(R Z6879 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4382,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u80 Z1638 80),(R (R Z5185 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2454,Z6264,Z2454,Z2454⟩,⟨Z3443,(R Z7112 u85 85),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R (R (R Z805 u76 76) u78 78) u79 79) 80),(R (R Z4747 u76 76) u78 78),(R u80 (R (R (R Z805 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z805 u76 76) u78 78) u79 79) 80)⟩,⟨Z1825,(R Z5448 u114 114),Z1825,Z1825⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6492 u85 85),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3642,Z7495,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7810,(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z4964 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z5817 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6712,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,(R (R (R Z4166 u20 20) u84 84) u114 114),Z296,Z296⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5100 u20 20) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2254,Z6078,Z2254,Z2254⟩,⟨(R u126 Z3302 126),Z6900,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z462,Z4464,Z462,Z462⟩,⟨(R u1 Z1668 1),Z5266,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),Z6370,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R Z7153 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R Z4772 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1860,(R Z5494 u114 114),Z1860,Z1860⟩,⟨(R Z2767 u85 85),Z6530,(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3708,(R Z7578 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1229 u84 84),(R Z5013 u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2047 56),Z5950,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3018,(R Z6769 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),Z4208,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1498 u85 85),(R (R Z5122 u20 20) u84 84),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2313,(R Z6130 u28 28),Z2313,Z2313⟩,⟨Z3339,(R Z6988 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z548,Z4564,Z548,Z548⟩,⟨Z1734,(R Z5330 u90 90),Z1734,Z1734⟩,⟨Z2613,(R Z6412 u28 28),Z2613,Z2613⟩,⟨Z3547,(R Z7244 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4832 u76 76) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1900,Z5543,Z1900,Z1900⟩,⟨(R u126 Z2807 126),(R Z6576 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3756,(R Z7619 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4071 u78 78),Z141,Z141⟩,⟨(R u121 Z1279 121),(R (R Z5059 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),(R Z5992 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6842 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4284 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1580,(R (R Z5149 u20 20) u84 84),Z1580,Z1580⟩,⟨(R u126 Z2377 126),(R Z6196 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,Z7039,Z3386,Z3386⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4659,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1766,(R Z5375 u90 90),Z1766,Z1766⟩,⟨(R Z2664 u99 99),(R Z6450 u85 85),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3596,(R (R Z7333 u28 28) u85 85),Z3596,Z3596⟩⟩,⟨⟨Z1044,(R (R Z4889 u76 76) u114 114),Z1044,Z1044⟩,⟨Z1936,Z5627,Z1936,Z1936⟩,⟨(R (R Z2875 u120 120) u127 127),Z6622,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z3801,Z7699,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R Z7761 u28 28),(R u65 Z20 65)⟩,⟨(R Z1124 u85 85),(R (R Z4937 u78 78) u90 90),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1974,(R Z5726 u114 114),Z1974,Z1974⟩,⟨(R u57 Z2941 57),Z6672,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z261,(R (R Z4130 u20 20) u84 84),Z261,Z261⟩,⟨Z1376,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1376,Z1376⟩,⟨(R Z2186 u108 108),Z6032,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3206 126),Z6888,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4405,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u80 Z1642 80),(R Z5216 u114 114),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6280 u108 108),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3451,Z7123,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1829,Z5460,Z1829,Z1829⟩,⟨Z2729,Z6504,Z2729,Z2729⟩,⟨Z3649,(R Z7515 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R (R Z7823 u99 99) u108 108),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),(R (R Z4973 u78 78) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z5838 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2960 121),Z6734,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4171 u20 20) u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1447,(R (R Z5105 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2258,(R Z6086 u108 108),Z2258,Z2258⟩,⟨Z3317,(R Z6920 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4516,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1692 65),(R Z5286 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6382,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,(R Z7159 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z882,(R (R Z4784 u76 76) u90 90),Z882,Z882⟩,⟨(R Z1867 u99 99),Z5509,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2772,(R (R Z6544 u28 28) u99 99),Z2772,Z2772⟩,⟨Z3725,(R (R Z7590 u28 28) u99 99),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4036 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5019 u78 78),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2067,Z5960,Z2067,Z2067⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6795,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4223,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1541 126),(R (R Z5128 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6142 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,Z7003,Z3353,Z3353⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4576,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1740,(R Z5338 u90 90),Z1740,Z1740⟩,⟨Z2629,(R Z6422 u99 99),Z2629,Z2629⟩,⟨Z3566,(R Z7261 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z943,(R (R Z4843 u76 76) u114 114),Z943,Z943⟩,⟨Z1911,Z5562,Z1911,Z1911⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6588 u108 108),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3762,Z7625,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4083 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5063 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2117 121),Z6000,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3119,Z6850,Z3119,Z3119⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4316,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5153 u20 20) u84 84),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u126 Z2388 126),Z6214,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R Z7049 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4688 u114 114),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1787 u43 43),(R (R Z5391 u90 90) u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2668,(R Z6462 u85 85),Z2668,Z2668⟩,⟨Z3611,(R Z7356 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z1076,(R (R (R Z4906 u20 20) u78 78) u84 84),Z1076,Z1076⟩,⟨(R Z1945 u46 46),Z5634,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2881 56),(R Z6634 u99 99),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3809,(R Z7719 u108 108),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R Z7735 u28 28),(R u1 Z6 1)⟩,⟨Z1088,(R (R (R Z4911 u20 20) u78 78) u84 84),Z1088,Z1088⟩,⟨Z1953,Z5665,Z1953,Z1953⟩,⟨(R u56 Z2894 56),(R Z6646 u99 99),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4096 u78 78),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1359,(R (R Z5069 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2136,Z6010,Z2136,Z2136⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6861,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4344,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5170 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2415 63),Z6240,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3427,Z7084,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R Z5410 u90 90),Z1818,Z1818⟩,⟨(R u56 Z2678 56),(R Z6470 u85 85),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3617,(R Z7377 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R Z7783 u108 108),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z4944 u78 78) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z5741 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z6688,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z270,(R (R Z4145 u20 20) u84 84),Z270,Z270⟩,⟨Z1389,(R (R Z5091 u20 20) u84 84),Z1389,Z1389⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6056 u85 85),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨(R u63 Z3229 63),Z6893,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z446,Z4427,Z446,Z446⟩,⟨Z1650,Z5233,Z1650,Z1650⟩,⟨(R u80 Z2489 80),(R Z6354 u85 85),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3458,(R Z7131 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1834,(R Z5482 u114 114),Z1834,Z1834⟩,⟨(R Z2741 u61 61),Z6512,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3668,(R Z7529 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7839 u108 108),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),(R Z4983 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z5864,Z2030,Z2030⟩,⟨Z2965,Z6742,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4182 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5111 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2264 u43 43),Z6100,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3323,(R Z6961 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z493,Z4539,Z493,Z493⟩,⟨(R Z1706 u99 99),(R Z5301 u114 114),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2556 u114 114),Z6400,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3528,Z7182,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4793 u76 76) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1885,Z5519,Z1885,Z1885⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6552 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3735,(R Z7595 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4056 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5040 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2079 u120 120),Z5976,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3048 121),(R Z6823 u85 85),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4240,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1557 63),(R (R Z5138 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2336,Z6160,Z2336,Z2336⟩,⟨Z3373,(R Z7019 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z615,(R Z4627 u114 114),Z615,Z615⟩,⟨Z1756,(R Z5347 u90 90),Z1756,Z1756⟩,⟨Z2646,Z6430,Z2646,Z2646⟩,⟨Z3575,(R Z7279 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4862 u76 76) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1921,Z5600,Z1921,Z1921⟩,⟨(R u63 Z2836 63),(R Z6602 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3778,(R Z7654 u85 85),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R (R Z7749 u28 28) u99 99),(R u1 Z13 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z4916 u20 20) u78 78) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1959,Z5682,Z1959,Z1959⟩,⟨(R (R u56 Z2902 56) u64 64),Z6654,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4108 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1368,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1368,Z1368⟩,⟨(R Z2159 u46 46),Z6018,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3199 126),(R Z6874 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4364,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1633,(R (R (R Z5179 u20 20) u84 84) u114 114),Z1633,Z1633⟩,⟨Z2429,Z6252,Z2429,Z2429⟩,⟨Z3437,Z7101,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4743 u76 76) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z5429,Z1822,Z1822⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6484 u85 85),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3632,(R Z7388 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R (R Z7799 u99 99) u108 108),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R Z4952 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5766,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6702,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,(R (R Z4159 u20 20) u84 84),Z292,Z292⟩,⟨Z1427,(R (R (R Z5096 u20 20) u84 84) u114 114),Z1427,Z1427⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6068,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6897 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z457,(R Z4447 u114 114),Z457,Z457⟩,⟨Z1659,Z5248,Z1659,Z1659⟩,⟨(R Z2501 u108 108),(R Z6362 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3498,(R Z7141 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1838,(R Z5488 u114 114),Z1838,Z1838⟩,⟨Z2748,(R Z6520 u108 108),Z2748,Z2748⟩,⟨Z3689,Z7559,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3999 u76 76),Z7848,(R u1 Z45 1)⟩,⟨(R Z1203 u20 20),(R Z5000 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,Z5930,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6758,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4196,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1495 u85 85),(R (R Z5117 u20 20) u84 84),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2295,(R Z6124 u85 85),Z2295,Z2295⟩,⟨Z3333,(R Z6976 u85 85),Z3333,Z3333⟩⟩,⟨⟨(R Z519 u43 43),Z4560,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1724,(R (R Z5321 u90 90) u114 114),Z1724,Z1724⟩,⟨Z2582,Z6408,Z2582,Z2582⟩,⟨Z3534,Z7221,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4809 u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1895,Z5530,Z1895,Z1895⟩,⟨(R u62 Z2790 62),(R Z6568 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3741,(R Z7613 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4063 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5052 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨Z3071,Z6838,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R Z4271 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u63 Z1566 63),(R (R Z5143 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2345,Z6172,Z2345,Z2345⟩,⟨Z3382,Z7029,Z3382,Z3382⟩⟩,⟨⟨Z644,Z4644,Z644,Z644⟩,⟨(R Z1762 u114 114),(R (R Z5367 u90 90) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2661,Z6440,Z2661,Z2661⟩,⟨Z3593,Z7318,Z3593,Z3593⟩⟩,⟨⟨Z1032,(R (R Z4877 u76 76) u114 114),Z1032,Z1032⟩,⟨Z1925,Z5613,Z1925,Z1925⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6614 u108 108),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z3784,(R (R Z7674 u85 85) u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R Z7754 u28 28),(R u1 Z17 1)⟩,⟨Z1119,(R Z4926 u78 78),Z1119,Z1119⟩,⟨Z1965,(R Z5696 u114 114),Z1965,Z1965⟩,⟨(R u57 Z2936 57),Z6664,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4123 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1373,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1373,Z1373⟩,⟨Z2180,Z6026,Z2180,Z2180⟩,⟨(R u126 Z3203 126),Z6884,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4390,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1639,(R (R Z5188 u20 20) u84 84),Z1639,Z1639⟩,⟨Z2459,(R Z6268 u99 99),Z2459,Z2459⟩,⟨Z3445,(R Z7118 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R (R (R Z806 u76 76) u78 78) u79 79) 80),(R (R Z4749 u76 76) u78 78),(R u80 (R (R (R Z806 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z806 u76 76) u78 78) u79 79) 80)⟩,⟨Z1826,Z5450,Z1826,Z1826⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6496 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3644,(R (R Z7505 u85 85) u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R Z7813 u108 108),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R Z4966 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z5823 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4167 u20 20) u84 84) u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5102 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2255,Z6080,Z2255,Z2255⟩,⟨(R u126 Z3303 126),(R Z6910 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z464,Z4499,Z464,Z464⟩,⟨(R u1 Z1672 1),Z5269,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),(R Z6374 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3505,(R (R Z7154 u99 99) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R Z4774 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,(R Z5495 u114 114),Z1863,Z1863⟩,⟨(R Z2769 u85 85),Z6532,(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3710,Z7582,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4020 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5015 u78 78) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2052,Z5954,Z2052,Z2052⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6772 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4212,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1499 u85 85),(R (R Z5123 u20 20) u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6132 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,(R Z6993 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z550,(R Z4567 u114 114),Z550,Z550⟩,⟨Z1735,(R Z5332 u90 90),Z1735,Z1735⟩,⟨Z2619,Z6416,Z2619,Z2619⟩,⟨Z3550,(R Z7251 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z940 u20 20),(R Z4834 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,Z5549,Z1902,Z1902⟩,⟨(R u126 Z2818 126),Z6580,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3757,Z7620,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4079 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1280 121),(R (R Z5060 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z5994,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6843 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4288 u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1581,(R (R Z5150 u20 20) u84 84),Z1581,Z1581⟩,⟨(R u126 Z2380 126),Z6200,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,(R Z7041 u85 85),Z3388,Z3388⟩⟩,⟨⟨(R Z650 u78 78),Z4660,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1768,(R (R Z5376 u90 90) u114 114),Z1768,Z1768⟩,⟨(R Z2665 u99 99),(R Z6452 u85 85),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3608,(R Z7337 u85 85),Z3608,Z3608⟩⟩,⟨⟨Z1046,(R (R Z4892 u76 76) u114 114),Z1046,Z1046⟩,⟨Z1937,Z5628,Z1937,Z1937⟩,⟨(R (R Z2876 u120 120) u127 127),Z6626,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3803,(R Z7701 u108 108),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R (R Z7764 u28 28) u108 108),(R u65 Z21 65)⟩,⟨(R Z1125 u85 85),(R (R Z4938 u78 78) u90 90),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1975,Z5730,Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z6674 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z264,(R (R Z4133 u20 20) u84 84),Z264,Z264⟩,⟨Z1377,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1377,Z1377⟩,⟨Z2187,Z6040,Z2187,Z2187⟩,⟨(R u126 Z3207 126),(R Z6889 u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4407,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1643,Z5220,Z1643,Z1643⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6284,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3452,(R Z7124 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z811,(R (R (R Z4754 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨Z1830,Z5465,Z1830,Z1830⟩,⟨Z2732,(R Z6506 u99 99),Z2732,Z2732⟩,⟨Z3651,Z7517,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R Z7825 u99 99),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),(R Z4977 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z5841 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z6738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4172 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1459,(R (R Z5107 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2259,(R Z6088 u108 108),Z2259,Z2259⟩,⟨Z3318,(R Z6922 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4524,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1694 65),Z5290,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6384,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,(R Z7163 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z884,(R (R Z4785 u76 76) u90 90),Z884,Z884⟩,⟨(R (R Z1868 u99 99) u108 108),Z5510,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6545 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3727,(R Z7591 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4049 u20 20) u78 78) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,(R (R Z5030 u78 78) u114 114),Z1235,Z1235⟩,⟨Z2069,Z5962,Z2069,Z2069⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6808 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4224,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z5132 u20 20) u84 84) u114 114),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2323,(R Z6144 u99 99),Z2323,Z2323⟩,⟨Z3355,(R Z7005 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨Z1743,(R Z5340 u90 90),Z1743,Z1743⟩,⟨Z2632,(R Z6424 u99 99),Z2632,Z2632⟩,⟨Z3568,(R Z7265 u99 99),Z3568,Z3568⟩⟩,⟨⟨Z956,(R Z4847 u76 76),Z956,Z956⟩,⟨Z1914,Z5564,Z1914,Z1914⟩,⟨(R u56 Z2828 56),Z6592,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3763,(R (R Z7636 u85 85) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4084 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1312 u28 28),(R (R Z5065 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2119 121),(R Z6002 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u108 108),Z6855,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4328,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5155 u20 20) u84 84),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u126 Z2391 126),Z6216,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3420,Z7055,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4702,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1788,(R Z5392 u90 90),Z1788,Z1788⟩,⟨Z2669,(R Z6464 u85 85),Z2669,Z2669⟩,⟨Z3613,(R Z7357 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z1077,(R (R (R Z4907 u20 20) u78 78) u84 84),Z1077,Z1077⟩,⟨(R Z1948 u46 46),(R Z5639 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2882 56),(R Z6636 u99 99),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3823,(R Z7723 u108 108),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R Z7736 u28 28),(R u1 Z7 1)⟩,⟨Z1092,(R (R (R Z4913 u20 20) u78 78) u84 84),Z1092,Z1092⟩,⟨Z1954,(R Z5666 u114 114),Z1954,Z1954⟩,⟨(R u56 Z2897 56),(R Z6650 u99 99),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4099 u78 78) u114 114),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1363 u28 28),(R (R Z5071 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2138,Z6012,Z2138,Z2138⟩,⟨(R u126 Z3195 126),(R Z6864 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4348 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5172 u20 20) u84 84) u114 114),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2417 63),Z6244,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3428,(R Z7085 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4737 u76 76) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z5418,Z1819,Z1819⟩,⟨Z2680,(R Z6472 u85 85),Z2680,Z2680⟩,⟨Z3618,(R (R Z7379 u99 99) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7787 u108 108),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z4946 u78 78) u90 90) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R Z6694 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z285,(R (R Z4147 u20 20) u84 84),Z285,Z285⟩,⟨Z1390,(R (R Z5092 u20 20) u84 84),Z1390,Z1390⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z6058,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨(R u63 Z3230 63),(R Z6894 u99 99),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z452,Z4431,Z452,Z452⟩,⟨(R u80 Z1651 80),Z5239,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2490 80),(R Z6356 u85 85),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3489,(R Z7132 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1835,Z5483,Z1835,Z1835⟩,⟨(R Z2743 u61 61),Z6514,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3671,Z7533,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3984 u76 76),Z7842,(R u1 Z42 1)⟩,⟨(R Z1177 u85 85),(R (R Z4985 u78 78) u114 114),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2031,Z5878,Z2031,Z2031⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6744 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4183 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5113 u20 20) u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2266 u43 43),Z6114,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3325,(R Z6964 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z514,Z4540,Z514,Z514⟩,⟨Z1712,(R Z5315 u90 90),Z1712,Z1712⟩,⟨Z2576,(R Z6402 u85 85),Z2576,Z2576⟩,⟨Z3530,(R Z7184 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4794 u76 76) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1888,Z5524,Z1888,Z1888⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6554 u28 28) u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3737,(R Z7596 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4058 u78 78) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5042 u78 78) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),Z5978,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6830,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4248,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1560 63),(R (R Z5140 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2339,Z6162,Z2339,Z2339⟩,⟨Z3375,Z7022,Z3375,Z3375⟩⟩,⟨⟨Z620,(R Z4628 u114 114),Z620,Z620⟩,⟨(R Z1759 u114 114),(R Z5350 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2652,Z6432,Z2652,Z2652⟩,⟨Z3579,(R Z7283 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z967 u84 84),(R Z4863 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,(R Z5602 u114 114),Z1922,Z1922⟩,⟨(R u63 Z2842 63),(R Z6604 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3780,(R Z7659 u85 85),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u1 Z14 1)⟩,⟨Z1114,(R (R (R Z4917 u20 20) u78 78) u84 84),Z1114,Z1114⟩,⟨Z1960,Z5685,Z1960,Z1960⟩,⟨(R (R u56 Z2904 56) u64 64),Z6656,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4116 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1369,Z1369⟩,⟨(R Z2161 u46 46),Z6020,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3200 126),Z6876,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4371,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1635 80),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u107 Z2432 107),(R Z6256 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3439,(R Z7103 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4745 u76 76) u78 78) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,(R Z5437 u114 114),Z1823,Z1823⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6486 u85 85),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3633,(R Z7491 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R Z7801 u99 99),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R Z4958 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z5772,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z6708,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4162 u20 20) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5097 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6074 u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6898,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,(R Z4448 u114 114),Z459,Z459⟩,⟨(R u1 Z1663 1),Z5260,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z6364 u28 28),Z2507,Z2507⟩,⟨Z3500,(R Z7148 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,Z5490,Z1856,Z1856⟩,⟨Z2757,Z6524,Z2757,Z2757⟩,⟨Z3691,(R (R Z7568 u28 28) u85 85),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4010 u76 76),(R Z7851 u108 108),(R u65 Z62 65)⟩,⟨Z1210,(R (R Z5006 u78 78) u114 114),Z1210,Z1210⟩,⟨(R u56 Z2042 56),Z5934,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6759,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4197,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1496,(R (R Z5119 u20 20) u84 84),Z1496,Z1496⟩,⟨Z2308,Z6126,Z2308,Z2308⟩,⟨Z3335,(R Z6985 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u107 Z535 107),Z4562,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1726,(R Z5325 u90 90),Z1726,Z1726⟩,⟨Z2585,(R Z6409 u28 28),Z2585,Z2585⟩,⟨Z3545,(R Z7232 u85 85),Z3545,Z3545⟩⟩,⟨⟨Z917,(R Z4816 u76 76),Z917,Z917⟩,⟨Z1897,Z5534,Z1897,Z1897⟩,⟨(R u62 Z2792 62),Z6572,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3750,(R (R Z7614 u99 99) u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4064 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),Z5988,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3092 u64 64),(R Z6839 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4274 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u63 Z1571 63),(R (R Z5144 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2346,Z6184,Z2346,Z2346⟩,⟨Z3384,(R Z7032 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4651 u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1763 u114 114),(R Z5371 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2662 u99 99),Z6442,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3594,(R Z7322 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z1038,(R (R Z4883 u76 76) u114 114),Z1038,Z1038⟩,⟨Z1928,Z5615,Z1928,Z1928⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6616 u108 108),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z3787,(R Z7691 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R (R Z7755 u28 28) u108 108),(R u1 Z18 1)⟩,⟨Z1121,(R Z4929 u78 78),Z1121,Z1121⟩,⟨Z1968,Z5698,Z1968,Z1968⟩,⟨(R u57 Z2939 57),Z6666,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1374,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1374,Z1374⟩,⟨(R Z2183 u108 108),Z6028,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3204 126),Z6885,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4392,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1640 80),(R Z5206 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6272,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3446,Z7119,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R (R (R Z807 u76 76) u78 78) u79 79) 80),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u80 (R (R (R Z807 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z807 u76 76) u78 78) u79 79) 80)⟩,⟨Z1827,Z5452,Z1827,Z1827⟩,⟨Z2719,Z6500,Z2719,Z2719⟩,⟨Z3645,(R Z7506 u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R Z7821 u99 99),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),(R Z4969 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z5826 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),(R Z6724 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4168 u20 20) u84 84) u114 114),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5103 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2256,Z6082,Z2256,Z2256⟩,⟨(R u126 Z3306 126),Z6911,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z465,Z4508,Z465,Z465⟩,⟨(R u1 Z1674 1),(R Z5271 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),Z6378,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3506,(R Z7155 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z864,(R (R Z4778 u76 76) u114 114),Z864,Z864⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5497 u114 114),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2770 u85 85),(R Z6534 u28 28),(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3713,(R Z7588 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4022 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5016 u78 78),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2057,Z5956,Z2057,Z2057⟩,⟨(R u57 Z3020 57),Z6773,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4215,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u126 Z1530 126),(R (R Z5125 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6136,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,(R Z6995 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z555,(R Z4568 u114 114),Z555,Z555⟩,⟨Z1736,(R (R Z5334 u90 90) u114 114),Z1736,Z1736⟩,⟨Z2620,Z6418,Z2620,Z2620⟩,⟨Z3563,(R Z7252 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z941 u20 20),(R Z4839 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1903,(R Z5560 u114 114),Z1903,Z1903⟩,⟨Z2825,Z6582,Z2825,Z2825⟩,⟨Z3759,Z7621,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z163,(R Z4080 u78 78),Z163,Z163⟩,⟨(R Z1282 u90 90),(R (R Z5061 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5996,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3115,(R (R Z6844 u28 28) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z366 71),(R Z4306 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1590,(R (R (R Z5151 u20 20) u84 84) u114 114),Z1590,Z1590⟩,⟨(R u126 Z2382 126),(R Z6208 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,Z7044,Z3390,Z3390⟩⟩,⟨⟨(R Z651 u79 79),Z4666,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1771,(R Z5377 u90 90),Z1771,Z1771⟩,⟨Z2666,(R (R Z6456 u28 28) u85 85),Z2666,Z2666⟩,⟨Z3609,Z7347,Z3609,Z3609⟩⟩,⟨⟨Z1047,(R (R (R Z4904 u20 20) u78 78) u84 84),Z1047,Z1047⟩,⟨Z1940,Z5630,Z1940,Z1940⟩,⟨(R Z2877 u127 127),Z6628,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3806,(R Z7713 u99 99),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R (R Z7765 u28 28) u108 108),(R u65 Z22 65)⟩,⟨(R Z1126 u85 85),(R (R Z4939 u78 78) u90 90),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1976,Z5736,Z1976,Z1976⟩,⟨(R u57 Z2946 57),Z6680,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,(R (R Z4136 u20 20) u84 84),Z267,Z267⟩,⟨Z1379,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1379,Z1379⟩,⟨(R Z2188 u108 108),Z6046,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3208 126),Z6890,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z436,Z4408,Z436,Z436⟩,⟨(R u80 Z1644 80),Z5224,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2482,Z6292,Z2482,Z2482⟩,⟨Z3454,Z7127,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R Z5467 u114 114),Z1831,Z1831⟩,⟨Z2735,(R Z6508 u99 99),Z2735,Z2735⟩,⟨Z3661,(R Z7518 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3914,(R (R Z7828 u99 99) u108 108),(R u1 Z38 1)⟩,⟨(R u71 Z1165 71),(R Z4979 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5853 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6739,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4174 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1461,(R (R Z5108 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2260,Z6092,Z2260,Z2260⟩,⟨Z3319,Z6926,Z3319,Z3319⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4528,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5292 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6386 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,Z7166,Z3522,Z3522⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4786 u76 76) u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5511,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 Z2777 62),(R Z6546 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3729,(R Z7592 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4051 u20 20) u78 78) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),(R Z5031 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2074,Z5966,Z2074,Z2074⟩,⟨(R u57 Z3033 57),(R Z6811 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨Z1553,(R (R Z5133 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2330,Z6146,Z2330,Z2330⟩,⟨Z3357,(R Z7016 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z602,Z4584,Z602,Z602⟩,⟨Z1749,(R Z5342 u90 90),Z1749,Z1749⟩,⟨Z2633,Z6425,Z2633,Z2633⟩,⟨Z3569,(R Z7273 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z958,(R (R Z4853 u76 76) u114 114),Z958,Z958⟩,⟨Z1918,(R Z5575 u114 114),Z1918,Z1918⟩,⟨(R u56 Z2829 56),Z6594,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3764,(R Z7637 u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4091 u78 78),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5066 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6004 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6856 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4332,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5165 u20 20) u84 84),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2401,Z6224,Z2401,Z2401⟩,⟨Z3422,(R Z7058 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4704,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1789 u43 43),(R Z5395 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2671 56),(R (R Z6466 u85 85) u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3614,(R (R Z7358 u28 28) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z1079,(R (R (R Z4908 u20 20) u78 78) u84 84),Z1079,Z1079⟩,⟨(R Z1949 u46 46),(R Z5641 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2885 56),(R (R Z6638 u99 99) u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3827,Z7725,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R (R Z7737 u28 28) u108 108),(R u1 Z9 1)⟩,⟨Z1095,(R (R (R Z4914 u20 20) u78 78) u84 84),Z1095,Z1095⟩,⟨Z1955,Z5670,Z1955,Z1955⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6652 u99 99),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z194,(R (R Z4100 u78 78) u114 114),Z194,Z194⟩,⟨(R Z1364 u28 28),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2151,(R Z6014 u108 108),Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R (R Z6865 u99 99) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4356,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5176 u20 20) u84 84),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),(R Z6245 u85 85),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3430,(R Z7091 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4738 u76 76) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z5419,Z1820,Z1820⟩,⟨(R u56 Z2683 56),(R Z6476 u85 85),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3619,Z7383,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R Z7792 u108 108),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R (R Z4947 u78 78) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z5762 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z6698 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z286,(R (R Z4149 u20 20) u84 84),Z286,Z286⟩,⟨Z1391,(R (R Z5094 u20 20) u84 84),Z1391,Z1391⟩,⟨(R (R u107 Z2238 107) u108 108),Z6060,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u63 Z3231 63),Z6895,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z453,Z4440,Z453,Z453⟩,⟨(R u80 Z1652 80),(R Z5241 u114 114),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2495 80),Z6358,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3491,(R (R Z7133 u28 28) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1836,Z5484,Z1836,Z1836⟩,⟨(R Z2744 u61 61),Z6516,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3675,(R Z7547 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3986 u76 76) u90 90),(R Z7844 u108 108),(R u1 Z43 1)⟩,⟨Z1182,(R Z4989 u78 78),Z1182,Z1182⟩,⟨(R u56 Z2033 56),Z5898,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6756,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4184 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5115 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2267 u43 43),Z6118,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3326,Z6965,Z3326,Z3326⟩⟩,⟨⟨(R Z515 u43 43),Z4548,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1718,(R Z5317 u90 90),Z1718,Z1718⟩,⟨Z2579,(R Z6404 u85 85),Z2579,Z2579⟩,⟨Z3531,(R Z7208 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4797 u76 76) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1893,(R Z5526 u114 114),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6560 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3738,Z7599,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4059 u78 78) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1253 57),(R (R Z5043 u78 78) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2081 u120 120),Z5980,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3059 121),Z6833,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4256 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1562 63),(R (R Z5141 u20 20) u84 84),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2342,Z6164,Z2342,Z2342⟩,⟨Z3378,(R Z7023 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z621,Z4635,Z621,Z621⟩,⟨Z1760,(R (R Z5357 u90 90) u114 114),Z1760,Z1760⟩,⟨Z2657,(R Z6434 u108 108),Z2657,Z2657⟩,⟨Z3589,(R Z7310 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z968 u84 84),(R Z4864 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1923,Z5604,Z1923,Z1923⟩,⟨Z2863,Z6610,Z2863,Z2863⟩,⟨Z3782,(R (R Z7667 u85 85) u99 99),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R (R Z7752 u28 28) u99 99),(R u1 Z15 1)⟩,⟨Z1116,(R (R (R Z4919 u20 20) u78 78) u84 84),Z1116,Z1116⟩,⟨Z1962,(R Z5687 u114 114),Z1962,Z1962⟩,⟨(R u57 Z2933 57),(R Z6658 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4121 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1370,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1370,Z1370⟩,⟨(R Z2162 u46 46),Z6022,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3201 126),Z6877,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4372,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1637,(R (R Z5183 u20 20) u84 84),Z1637,Z1637⟩,⟨(R (R Z2451 u79 79) u127 127),Z6260,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3441,(R (R Z7108 u28 28) u85 85),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4746 u76 76) u78 78),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1824,Z5441,Z1824,Z1824⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6488 u85 85),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3635,(R Z7494 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7808 u108 108),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R (R Z4960 u78 78) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z5774 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6710,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4163 u20 20) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5098 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2253,(R Z6076 u99 99),Z2253,Z2253⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6899,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z461,Z4455,Z461,Z461⟩,⟨(R u1 Z1666 1),(R Z5262 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6368,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7152 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,Z5492,Z1857,Z1857⟩,⟨Z2766,Z6526,Z2766,Z2766⟩,⟨Z3696,(R Z7572 u85 85),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4011 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1222,(R Z5010 u78 78),Z1222,Z1222⟩,⟨(R u56 Z2044 56),Z5942,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6760 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4203,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1497 u85 85),(R (R (R Z5121 u20 20) u84 84) u114 114),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2310,Z6128,Z2310,Z2310⟩,⟨Z3337,Z6986,Z3337,Z3337⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4563,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1729,(R Z5328 u90 90),Z1729,Z1729⟩,⟨Z2586,(R Z6410 u28 28),Z2586,Z2586⟩,⟨Z3546,Z7242,Z3546,Z3546⟩⟩,⟨⟨Z932,(R Z4828 u76 76),Z932,Z932⟩,⟨Z1898,Z5540,Z1898,Z1898⟩,⟨(R u126 Z2806 126),(R Z6574 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3754,Z7618,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4067 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5058 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2091 57),(R Z5990 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6841 u28 28) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4276 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1574,(R (R Z5146 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2347,(R Z6188 u85 85),Z2347,Z2347⟩,⟨Z3385,Z7037,Z3385,Z3385⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4652 u114 114),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1764 u114 114),(R Z5374 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2663 u99 99),Z6448,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3595,Z7326,Z3595,Z3595⟩⟩,⟨⟨Z1041,(R Z4887 u76 76),Z1041,Z1041⟩,⟨Z1931,(R Z5626 u114 114),Z1931,Z1931⟩,⟨(R Z2874 u120 120),Z6620,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z3789,(R (R Z7693 u28 28) u108 108),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R (R Z7759 u28 28) u108 108),(R u65 Z19 65)⟩,⟨(R Z1123 u85 85),(R Z4935 u78 78),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1971,Z5715,Z1971,Z1971⟩,⟨(R u57 Z2940 57),Z6670,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,(R (R (R Z4127 u20 20) u84 84) u90 90),Z247,Z247⟩,⟨Z1375,(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),Z1375,Z1375⟩,⟨(R Z2185 u108 108),Z6030,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3205 126),Z6887,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4399 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1641,Z5214,Z1641,Z1641⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6276,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3447,Z7122,Z3447,Z3447⟩⟩,⟨⟨(R u80 (R (R Z808 u78 78) u79 79) 80),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u80 (R (R Z808 u78 78) u79 79) 80),(R u80 (R (R Z808 u78 78) u79 79) 80)⟩,⟨Z1828,(R Z5458 u114 114),Z1828,Z1828⟩,⟨Z2723,Z6502,Z2723,Z2723⟩,⟨Z3647,(R Z7512 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3884,(R Z7822 u99 99),Z35⟩,⟨(R u7 Z1149 7),(R Z4971 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z5828,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2959 121),Z6725,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4170 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5104 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2257,Z6084,Z2257,Z2257⟩,⟨(R (R Z3315 u120 120) u127 127),Z6918,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4515,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1675 1),Z5275,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2521 57),Z6380,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3517,Z7158,Z3517,Z3517⟩⟩,⟨⟨Z873,(R Z4782 u76 76),Z873,Z873⟩,⟨(R (R Z1866 u99 99) u108 108),Z5499,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2771 u85 85),(R Z6536 u28 28),(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3715,(R Z7589 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4035 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5017 u78 78),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2061,Z5958,Z2061,Z2061⟩,⟨(R u57 Z3022 57),(R Z6775 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4216,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1535 126),(R (R Z5127 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6140,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,Z7001,Z3352,Z3352⟩⟩,⟨⟨Z561,Z4575,Z561,Z561⟩,⟨Z1738,(R Z5336 u90 90),Z1738,Z1738⟩,⟨Z2623,Z6420,Z2623,Z2623⟩,⟨Z3564,Z7259,Z3564,Z3564⟩⟩,⟨⟨(R Z942 u20 20),(R Z4842 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1905,Z5561,Z1905,Z1905⟩,⟨(R u56 Z2826 56),Z6584,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3760,Z7622,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4082 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5062 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2115 121),Z5998,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u108 108),(R Z6846 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4308 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1600 u79 79),(R (R Z5152 u20 20) u84 84),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,Z7047,Z3412,Z3412⟩⟩,⟨⟨Z657,(R Z4679 u114 114),Z657,Z657⟩,⟨Z1777,(R Z5380 u90 90),Z1777,Z1777⟩,⟨(R u56 Z2667 56),(R Z6460 u85 85),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3610,(R Z7349 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z1049,(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),Z1049,Z1049⟩,⟨Z1943,(R Z5632 u114 114),Z1943,Z1943⟩,⟨(R u56 Z2879 56),(R Z6632 u99 99),(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3808,(R (R Z7714 u99 99) u108 108),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7768 u28 28),(R u65 Z23 65)⟩,⟨(R Z1127 u85 85),(R (R Z4941 u78 78) u90 90),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1977,(R Z5738 u114 114),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6682,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R (R Z4142 u20 20) u84 84),Z268,Z268⟩,⟨Z1384,(R (R Z5088 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u107 Z2228 107),Z6048,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3209 126),(R Z6891 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z440,Z4413,Z440,Z440⟩,⟨(R u80 Z1646 80),Z5227,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2484 80),Z6350,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3455,(R Z7128 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,Z5469,Z1832,Z1832⟩,⟨Z2738,Z6509,Z2738,Z2738⟩,⟨Z3663,(R Z7525 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3974 u76 76) u78 78),(R Z7833 u108 108),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),(R Z4980 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z5855 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z6740,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4176 u20 20) u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1464,(R (R (R Z5109 u20 20) u84 84) u114 114),Z1464,Z1464⟩,⟨Z2261,Z6094,Z2261,Z2261⟩,⟨Z3321,(R Z6928 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4531 u114 114),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1703 65),Z5296,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z6394,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,(R Z7176 u85 85),Z3524,Z3524⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4789 u76 76) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,(R Z5515 u114 114),Z1871,Z1871⟩,⟨(R u62 Z2780 62),(R Z6548 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3732,(R (R Z7593 u28 28) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4052 u20 20) u78 78) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1242 57),(R Z5034 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2077 u120 120),Z5968,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),Z6812,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4228,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,(R (R Z5134 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2332,Z6148,Z2332,Z2332⟩,⟨Z3359,(R Z7017 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z606,Z4623,Z606,Z606⟩,⟨Z1751,(R Z5344 u90 90),Z1751,Z1751⟩,⟨Z2635,Z6426,Z2635,Z2635⟩,⟨Z3570,(R (R Z7274 u99 99) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z961,(R Z4860 u76 76),Z961,Z961⟩,⟨Z1919,Z5577,Z1919,Z1919⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6596,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3775,(R (R Z7646 u28 28) u85 85),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4092 u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1341,(R (R (R Z5067 u20 20) u84 84) u114 114),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6006,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6858,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,Z4340,Z387,Z387⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5166 u20 20) u84 84) u114 114),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u63 Z2404 63),Z6226,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3424,Z7062,Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4716,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1790 u43 43),(R (R Z5403 u90 90) u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2672 56),(R (R Z6468 u85 85) u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3615,Z7364,Z3615,Z3615⟩⟩,⟨⟨Z1082,(R (R (R Z4909 u20 20) u78 78) u84 84),Z1082,Z1082⟩,⟨Z1951,Z5643,Z1951,Z1951⟩,⟨(R u56 Z2888 56),(R (R Z6640 u99 99) u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3828,(R Z7728 u108 108),Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31789 ok31789)
