import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34094 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 9371954890327439704108) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745221) (lf 1130534357749841932) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007267) (lf 666609715228344332) (lf 2007267) (lf 2007267))) (node (node (lf 221195) (lf 954865381221548043) (lf 221195) (lf 221195)) (node (lf 10920940892388331929636) (lf 116560715481146) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6376071191) (lf 792723702625468452) (lf 6376071191) (lf 6376071191)) (node (lf 2105533) (lf 7305658333195195957270) (lf 2105533) (lf 2105533))) (node (node (lf 3422773267) (lf 16644137080) (lf 3422773267) (lf 3422773267)) (node (lf 1071953480082866342) (lf 139646433312840) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 15101305049) (lf 138004682096708) (lf 15101305049) (lf 15101305049)) (node (lf 3162395) (lf 891802890871013412) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 864793387331960872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 9372063005305799114848) (lf 12953559213) (lf 12953559213)) (node (lf 57731273269289) (lf 7453205256490795139080) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457353) (lf 1044953867785797694) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597573) (lf 85765396856843) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 105560230330420) (lf 6644129827) (lf 6644129827)) (node (lf 112163810721930) (lf 1130531059751780372) (lf 112163810721930) (lf 112163810721930)) (node (lf 958549) (lf 7305631306099873546252) (lf 958549) (lf 958549))) (node (node (lf 95118293049477) (lf 12885426187) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 1116994970223198266) (lf 1417261) (lf 1417261)) (node (lf 8120901705) (lf 137999849865254) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106334) (lf 828755800259641370) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10182981046450943836164) (lf 774704904928591900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105564995960976) (lf 9150621000632472748108) (lf 105564995960976) (lf 105564995960976)) (node (lf 15504007331) (lf 1103509466953613406) (lf 15504007331) (lf 15504007331)) (node (lf 3211559) (lf 891803990382641190) (lf 3211559) (lf 3211559))) (node (node (lf 1279039888305635340) (lf 14227767336) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288670369) (lf 137998105485324) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930564976683) (lf 747672309095251976) (lf 59930564976683) (lf 59930564976683)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 105562444922920) (lf 1409392645) (lf 1409392645)) (node (lf 29139809902597) (lf 1117009263874179124) (lf 29139809902597) (lf 29139809902597)) (node (lf 1062970472097464460) (lf 1130531059885998102) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2089207) (lf 909804095509348364) (lf 2089207) (lf 2089207))) (node (node (lf 81605370723245044590002182) (lf 14227767303) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 1026926275271098432) (lf 103915460059277) (lf 103915460059277)) (node (lf 12765696388194831515674) (lf 1130531061228175402) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3252619) (lf 7305703374689027883040) (lf 3252619) (lf 3252619))) (node (node (lf 14563860629) (lf 954848888547246108) (lf 14563860629) (lf 14563860629)) (node (lf 12416508055) (lf 1026937270387376212) (lf 12416508055) (lf 12416508055)) (node (lf 1892455) (lf 5903624711100845686792) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 101166881472560) (lf 3309873) (lf 3309873))) (node (node (lf 8117414155484147122316) (lf 918828887084269612) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 1130500272620437512) (lf 13624729795) (lf 13624729795)) (node (lf 15906676941) (lf 7305703361494888349704) (lf 15906676941) (lf 15906676941)) (lf 3375461))) (node (node (node (lf 581639) (lf 102258474123275) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 139646433312820) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 745555) (lf 1130534358689366042) (lf 745555) (lf 745555)) (node (lf 2056315) (lf 891794094777942036) (lf 2056315) (lf 2056315))) (node (node (lf 3288473609) (lf 15033171979) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 123151745499208) (lf 3288719403) (lf 3288719403)) (node (lf 17047486687) (lf 138003608961118) (lf 17047486687) (lf 17047486687)) (node (lf 3244301) (lf 7305658340891777351716) (lf 3244301) (lf 3244301))) (node (node (lf 14564139145) (lf 1035913683316555804) (lf 14564139145) (lf 14564139145)) (node (lf 34638576050203) (lf 15435874394) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805324288167) (lf 7969669054559328321544) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309887) (lf 118759604551748) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 7822338316140471222316) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1130484879725854732) (lf 1630279) (lf 1630279)) (node (lf 139654017630382) (lf 7969885227341442498568) (lf 139654017630382) (lf 139654017630382)) (lf 3482023)))) (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 9371972904725949218860) (lf 12953329809) (lf 12953329809)) (node (lf 12101532535098123534404) (lf 1130493676355878932) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2023651) (lf 8191020978444014092300) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 1026922978950807610) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 102261695660090) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7986733127) (lf 137999715647524) (lf 7986733127) (lf 7986733127)) (node (lf 1941725) (lf 1044936278686892054) (lf 1941725) (lf 1941725))) (node (node (lf 12013707411) (lf 85765396955164) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 116561923440716) (lf 35737416605713) (lf 35737416605713)) (node (lf 17248821409) (lf 1130525565549002822) (lf 17248821409) (lf 17248821409)) (node (lf 3293467) (lf 828759099599880230) (lf 3293467) (lf 3293467))) (node (node (lf 102815008776339) (lf 1116994970222805032) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956091) (lf 1144039658134257764) (lf 69823350956091) (lf 69823350956091)) (node (lf 66527500509225) (lf 6272631650169745866760) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260747) (lf 999917870841004100) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597575) (lf 954848891969896476) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 123151745351732) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 1130493676490096662) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 7453232280287582666764) (lf 2007253) (lf 2007253))) (node (node (lf 6346382602072256233604) (lf 6040387595) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 9372062984415078187066) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 1130514568285077542) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148555360443678942) (lf 891813891624452122) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10537312389) (lf 10469408796) (lf 10537312389) (lf 10537312389)) (node (lf 3557187603) (lf 136353133035596) (lf 3557187603) (lf 3557187603)) (node (lf 59930162274341) (lf 5460866824533992112136) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457321) (lf 8191246172719034187814) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397517) (lf 139646433181736) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620096901296) (lf 16845283390) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 109412288176133265261609034) (lf 7969741112153366380552) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 1105960) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 136347495645236) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 1130494776270176282) (lf 6375989319) (lf 6375989319)) (node (lf 13872496543863466164312) (lf 675621312529612820) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433745) (lf 1144030862041055243) (lf 1433745) (lf 1433745)) (node (lf 130304007577765) (lf 1116998268758081600) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101304989) (lf 138000521003056) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 999900283084193824) (lf 3350935) (lf 3350935))) (node (node (lf 12416376969) (lf 7822338307344378200092) (lf 12416376969) (lf 12416376969)) (node (lf 135252279705766) (lf 9150621005030519259220) (lf 135252279705766) (lf 135252279705766)) (node (lf 56631493189671) (lf 7305577260705321746440) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473717) (lf 891809487940780080) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 1116987273641361452) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 137997836648456) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 101164197068808) (lf 1957999) (lf 1957999)) (lf 3506533))) (node (node (node (lf 1630343) (lf 116553870114827) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 864793389076840506) (lf 15503581351) (lf 15503581351)) (node (lf 1744981) (lf 1130500274231050272) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 7969885233938512265236) (lf 1007675) (lf 1007675))) (node (node (lf 11879456909) (lf 15301959780) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 136347495645256) (lf 3154468903) (lf 3154468903)) (node (lf 17047478430) (lf 138001997414462) (lf 17047478430) (lf 17047478430)) (node (lf 3211535) (lf 6494019616045590200356) (lf 3211535) (lf 3211535))) (node (node (lf 972878684649324680) (lf 136349911810076) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11585104751532957843482) (lf 139646433312858) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135805726941383) (lf 6051225685288554807304) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440961) (lf 909835988728627270) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 112161729380396) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1130493675819008012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 8191327221019652587528) (lf 974947) (lf 974947)) (lf 3506547)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 1144008871808679980) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 50032947060803) (lf 134702523645972) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 675616914483101708) (lf 2056403) (lf 2056403))) (node (node (lf 42334217805837) (lf 102263910383674) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 123157785346106) (lf 102816082665643) (lf 102816082665643)) (node (lf 12618104422856315781142) (lf 1130514568150859812) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2089087) (lf 1044917583901917206) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 85769020833820) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 1117004865827717196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7181475939) (lf 1130522267282505802) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 101166210334758) (lf 3440925) (lf 3440925))) (node (node (lf 837755303000948874) (lf 1116998268757737512) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11732696719070832476190) (lf 136354877866086) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 136355080093924) (lf 738665110243147784) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375445) (lf 8560289158177139441734) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 10469212167) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 112156226453556) (lf 12013887651) (lf 12013887651)) (node (lf 1495254455082893324) (lf 138001058545686) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 991351) (lf 8191120057635816423436) (lf 991351) (lf 991351))) (node (node (lf 7527046286980775231620) (lf 1105992) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 112163071557696) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711950553) (lf 1130500274902138922) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 7969885237237047148570) (lf 17249018081) (lf 17249018081))) (node (node (lf 954848892909928580) (lf 837755298638151708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 1026937269984641108) (lf 12550824099) (lf 12550824099)) (node (lf 107598678076771388835266596) (lf 6051162634893771505672) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309867) (lf 8781650069469870669862) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 1117018059967332392) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602263833815416992) (lf 1130480481410842632) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 109412288176132714901618730) (lf 6494019600652427411464) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3277151))) (node (node (node (lf 10000375941) (lf 136348770959400) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 1117015860944044084) (lf 125355399856260) (lf 125355399856260)) (node (lf 1835212) (lf 137999044558874) (lf 1835212) (lf 1835212)) (node (lf 141303956300009) (lf 7969732111551181389844) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433735) (lf 9329000538) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 9372062987713613070400) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 972865486348386336) (lf 3383707) (lf 3383707))) (node (node (lf 12416458901) (lf 954848890023739420) (lf 12416458901) (lf 12416458901)) (node (lf 135251876954262) (lf 136353669906516) (lf 135251876954262) (lf 135251876954262)) (node (lf 108203214755541699262988326) (lf 5903633718300100444168) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391803) (lf 8560181059691454447664) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 9150422824656682041388) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 1130514566271811592) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826438291535) (lf 972878683709308936) (lf 69826438291535) (lf 69826438291535)) (lf 3211625))) (node (node (node (lf 9740061023700435124228) (lf 126453166161972) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 9371810782835944980538) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544308434414017740820) (lf 1103490771094913056) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208915397509228) (lf 8781695095570539806740) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 11879587985) (lf 1117019160754192486) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 15033172040) (lf 7449468967) (lf 7449468967)) (node (lf 193520556818464) (lf 134705744511038) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326223) (lf 792723698934480932) (lf 3326223) (lf 3326223))) (node (node (lf 50029859676187) (lf 1008900880973791272) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126003273486450858) (lf 125359358771296) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9076870068535266394278) (lf 6051252706886319079432) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 1071965575314260038) (lf 3178821) (lf 3178821))) (node (node (lf 10625756967207516225552) (lf 9150539918246993887276) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15436669062) (lf 1130500272888872972) (lf 15436669062) (lf 15436669062)) (node (lf 1007699) (lf 5682263784414951669772) (lf 1007699) (lf 1007699)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 85770966892555) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 102261695397940) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1130512368053829652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 7305604284502109274124) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017453136398098442) (lf 1144016569262653498) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 783720904639398026) (lf 1035930175990972474) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5973385289) (lf 1130496976098770982) (lf 5973385289) (lf 5973385289)) (node (lf 69826438225983) (lf 6493992588950267789338) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29139004465171) (lf 6862963500321660567580) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912544912) (lf 1026932872340865100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15504023779) (lf 1130525566756962392) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 972878685722574886) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 13690830888) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 17046683754) (lf 175926223028256) (lf 175926223028256)) (node (lf 16644907236) (lf 8781388844198808289288) (lf 16644907236) (lf 16644907236)) (node (lf 3490133) (lf 8781695125257353756746) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 94567060045864) (lf 872488965) (lf 872488965)) (node (lf 29139809902627) (lf 116554273030196) (lf 29139809902627) (lf 29139809902627)) (node (lf 13758980237) (lf 1130512368188047382) (lf 13758980237) (lf 13758980237)) (node (lf 17114800375) (lf 891813890684928012) (lf 17114800375) (lf 17114800375))) (node (node (lf 253963) (lf 1026932871938015243) (lf 253963) (lf 253963)) (node (lf 11068532859376786243596) (lf 12885639232) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 50033349713947) (lf 1130512369530224682) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 828753601639006240) (lf 3162371) (lf 3162371))) (node (node (lf 1302679) (lf 864776896402423836) (lf 1302679) (lf 1302679)) (node (lf 11363716796102272647188) (lf 8412724220483030745172) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003074085041039229092) (lf 7305541231908302716936) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506477) (lf 1044936280029069354) (lf 3506477) (lf 3506477))) (node (node (lf 6936696433977169445004) (lf 16643981352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033746499) (lf 1130488177992351752) (lf 5033746499) (lf 5033746499)) (node (lf 7315742765) (lf 8781415865796572561416) (lf 7315742765) (lf 7315742765)) (lf 3440993))) (node (node (node (lf 1105927) (lf 1026915282369413164) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 15435874356) (lf 56627600613411) (lf 56627600613411)) (node (lf 1835152) (lf 1130514567479771162) (lf 1835152) (lf 1835152)) (node (lf 9445854497302812360888) (lf 7305703368091958116372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140957193) (lf 139647037456474) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 1008922871206674504) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8523604059) (lf 16845832254) (lf 8523604059) (lf 8523604059)) (node (lf 3260681) (lf 8560181050895361425440) (lf 3260681) (lf 3260681))) (node (node (lf 14564139157) (lf 85769021243420) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 15033172058) (lf 16711688377) (lf 16711688377)) (node (lf 135805726957799) (lf 828744803935240200) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162431) (lf 108863999754302) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 105564659515436) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1130534357481406472) (lf 55531042086981) (lf 55531042086981)) (node (lf 139654017630382) (lf 909801896486092808) (lf 139654017630382) (lf 139654017630382)) (lf 3457387))) (node (node (node (lf 9740205152083120300038) (lf 139647305891892) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26940786647049) (lf 918836585679126586) (lf 26940786647049) (lf 26940786647049)) (node (lf 1098997070630109332) (lf 1103509462792863776) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056381) (lf 7305631311597431685142) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 868363) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 1117018059967332424) (lf 16040468655) (lf 16040468655)) (node (lf 123710025179297) (lf 134704670638148) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211543) (lf 8560081973902582349860) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 6040223784) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 15033253984) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500755045) (lf 828750301493461000) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227975) (lf 1071978769453793374) (lf 3227975) (lf 3227975))) (node (node (lf 12953329823) (lf 1116987273641672748) (lf 12953329823) (lf 12953329823)) (node (lf 40136939708425) (lf 891789700288266252) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 6272559594774731063308) (lf 679987) (lf 679987)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 1026915280154820652) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166948361) (lf 1130485979774369812) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 7305577262904345001996) (lf 2007251) (lf 2007251))) (node (node (lf 352267) (lf 102260621656075) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1008908577555562554) (lf 1400875) (lf 1400875)) (node (lf 5973270551) (lf 1130500274499485732) (lf 5973270551) (lf 5973270551)) (node (lf 2007277) (lf 792716002353086486) (lf 2007277) (lf 2007277))) (node (node (lf 5570256915) (lf 17046683659) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 16643981384) (lf 1450033) (lf 1450033)) (node (lf 15101304993) (lf 1130514570432561222) (lf 15101304993) (lf 15101304993)) (node (lf 3195163) (lf 7969885242734605287460) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 102260621656104) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 126459138850916) (lf 12953559197) (lf 12953559197)) (node (lf 66527500738633) (lf 7969714090555602108424) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162443) (lf 972886377069330500) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138823) (lf 837755296490422283) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 12885426228) (lf 11208532131) (lf 11208532131)) (node (lf 13691871370) (lf 1130534358286712852) (lf 13691871370) (lf 13691871370)) (node (lf 958517) (lf 6493992581253686394892) (lf 958517) (lf 958517))) (node (node (lf 112710479093893) (lf 1144019866924613643) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131685) (lf 1144016568390074426) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332425) (lf 137999849914406) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153061709118619886) (lf 7305676349792728727578) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10537312403) (lf 94568469331996) (lf 10537312403) (lf 10537312403)) (node (lf 105564995944592) (lf 13691076684) (lf 105564995944592) (lf 105564995944592)) (node (lf 1876069) (lf 1130534363252768862) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 972868784883269670) (lf 3227943) (lf 3227943))) (node (node (lf 1279038238836817932) (lf 1144030862041055272) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197695665) (lf 137999716098084) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030076801099) (lf 747672309497905160) (lf 61030076801099) (lf 61030076801099)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 125353654517800) (lf 2483134469) (lf 2483134469)) (node (lf 55528894308389) (lf 1144030862041055284) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214727) (lf 1130534358420930582) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 7453376395475658784780) (lf 2023655) (lf 2023655))) (node (node (lf 1187979) (lf 14227767307) (lf 1187979) (lf 1187979)) (node (lf 130303739125901) (lf 125357211287616) (lf 130303739125901) (lf 130303739125901)) (node (lf 104576584825607806998102042) (lf 1130534359763107882) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3285391) (lf 101165807730720) (lf 3285391) (lf 3285391))) (node (node (lf 10805764233) (lf 85767947354140) (lf 10805764233) (lf 10805764233)) (node (lf 16577405095) (lf 125358553464916) (lf 16577405095) (lf 16577405095)) (node (lf 61029942616135) (lf 6124985639985762959368) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375413) (lf 891813893100847152) (lf 3375413) (lf 3375413))) (node (node (lf 8117414157133615890572) (lf 1008900880973856812) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161600707) (lf 138001058430984) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 7453277314084833198088) (lf 15906676909) (lf 15906676909)) (lf 3391845))) (node (node (node (lf 1122439) (lf 105557411659787) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 16643981364) (lf 11745419427) (lf 11745419427)) (node (lf 14295916739) (lf 1130493677161185312) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 891794094777991188) (lf 1040507) (lf 1040507))) (node (node (lf 3288604689) (lf 1144037459110920203) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 125351037190216) (lf 3288719399) (lf 3288719399)) (node (lf 15034212510) (lf 134705745166440) (lf 15034212510) (lf 15034212510)) (node (lf 3260685) (lf 7969741127546529169444) (lf 3260685) (lf 3260685))) (node (node (lf 828750302433935496) (lf 126454307012636) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 32439015923739) (lf 1144040757645852762) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108608413863) (lf 8191029983444245594120) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 122058139484228) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 8265060173910305767468) (lf 14966579355) (lf 14966579355)) (node (lf 5302198343) (lf 1130485979237498892) (lf 5302198343) (lf 5302198343)) (node (lf 958563) (lf 8191246156226359771144) (lf 958563) (lf 958563)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 126455380754476) (lf 15100813457) (lf 15100813457)) (node (lf 12101532535098123534344) (lf 1130494775867523092) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2023635) (lf 8559955859918876213260) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 1035930178205564986) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 12482986042) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375923735) (lf 134701180813348) (lf 6375923735) (lf 6375923735)) (node (lf 1941693) (lf 891795194289618966) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 837755296490520604) (lf 14161191059) (lf 14161191059)) (node (lf 35737416572945) (lf 9150539935839179931724) (lf 35737416572945) (lf 35737416572945)) (node (lf 9445746397716005191840) (lf 1103509465343000646) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326235) (lf 7305703377987562766374) (lf 3326235) (lf 3326235))) (node (node (lf 6862900449933387776138) (lf 105557948629032) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 136354743648356) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13282196222757367775272) (lf 6493992579054663139336) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3342667) (lf 1044953867785797700) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 85767946993675) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 589876) (lf 11476983971) (lf 11476983971)) (node (lf 59928551710789) (lf 1130494776001740822) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023543) (lf 828755799320117260) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 9328869448) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926403964965) (lf 1008911876090298432) (lf 59926403964965) (lf 59926403964965)) (node (lf 136904298930389) (lf 1130525563401519142) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249067257) (lf 1044936278955327514) (lf 17249067257) (lf 17249067257))) (node (node (lf 14295474325) (lf 1116978477548339228) (lf 14295474325) (lf 14295474325)) (node (lf 1532083) (lf 139651667968076) (lf 1532083) (lf 1532083)) (node (lf 107598678076773038304280644) (lf 5534653800828964536328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195179) (lf 8560181054193896308774) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 123152416636968) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620096901280) (lf 138003608412254) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 109412288176133265261609002) (lf 8191102041038283653128) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 327691) (lf 9463472261) (lf 9463472261)) (node (lf 94569074278532) (lf 139646433181748) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 1130496975293464602) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 7305586274501646270484) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302667) (lf 123151745499147) (lf 1302667) (lf 1302667)) (node (lf 103915728511117) (lf 1144019866924957760) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832804045) (lf 1130512369932877872) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 1044936279357980704) (lf 3416479) (lf 3416479))) (node (node (lf 14563860617) (lf 918820093004709916) (lf 14563860617) (lf 14563860617)) (node (lf 135252279705750) (lf 14227947604) (lf 135252279705750) (lf 135252279705750)) (node (lf 61029808136231) (lf 7969660047360073564168) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506485) (lf 972874282441408560) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 7084387488397454164012) (lf 4228128799) (lf 4228128799)) (node (lf 1017928978064261315) (lf 1103490769484300296) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 69826438324327) (lf 101164197117960) (lf 69826438324327) (lf 69826438324327)) (lf 3539301))) (node (node (node (lf 1122313) (lf 6040223755) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 864793390150582330) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972254741) (lf 134702523744288) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 8191246162823429537812) (lf 2089211) (lf 2089211))) (node (node (lf 1187981) (lf 1117018061242564708) (lf 1187981) (lf 1187981)) (node (lf 4228243499) (lf 139646433181768) (lf 4228243499) (lf 4228243499)) (node (lf 1843297) (lf 138002265882686) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 8560054952304818077732) (lf 3244303) (lf 3244303))) (node (node (lf 972878685320429704) (lf 139648446742556) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11585104749883086422042) (lf 16643981402) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135805726941351) (lf 6125012661583527231496) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506497) (lf 972886383511928902) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293661) (lf 9150503889449974857772) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356253318) (lf 1130494775330652172) (lf 13356253318) (lf 13356253318)) (node (lf 974931) (lf 8560262102494514708488) (lf 974931) (lf 974931)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 138001058529300) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 7453160222693544607756) (lf 2056371) (lf 2056371))) (node (node (lf 80999653353768227677749252) (lf 12482723851) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 9371954898024021098554) (lf 102815948431523) (lf 102815948431523)) (node (lf 12618104419557378146326) (lf 1130525563267301412) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 69826975227999) (lf 7969885235038023893014) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12013756563) (lf 10469310492) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681310224) (lf 1008918473831350348) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7181492323) (lf 1130525565817438282) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 101166210383910) (lf 3490077) (lf 3490077))) (node (node (lf 837756402512576650) (lf 116553870278696) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 139653412798566) (lf 1581121) (lf 1581121)) (node (lf 15638249700) (lf 7305649318299359805448) (lf 15638249700) (lf 15638249700)) (node (lf 3391829) (lf 8781650087062056714310) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 112157300195380) (lf 15235113123) (lf 15235113123)) (node (lf 12249124496039062568972) (lf 137998776123414) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523800679) (lf 792710504794947596) (lf 8523800679) (lf 8523800679))) (node (node (lf 253969) (lf 589835) (lf 253969) (lf 253969)) (node (lf 11068262641749675245580) (lf 9150503900445091135552) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136354476007636) (lf 138001058709546) (lf 136354476007636) (lf 136354476007636)) (node (lf 17249018049) (lf 8560262112390119358490) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 837755299711893532) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 116555346821204) (lf 12550824083) (lf 12550824083)) (node (lf 107598678076773038304034852) (lf 6124949611188743929864) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391789) (lf 8781695105466144456742) (lf 3391789) (lf 3391789))) (node (node (lf 103914654638221) (lf 15435874344) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 1130484879457419272) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 765686707604766728) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 139647037456424) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 125351439925300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15034056848) (lf 137999044608026) (lf 15034056848) (lf 15034056848)) (node (lf 141303956185305) (lf 828753600833699860) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1433759) (lf 1106010) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 1026932871938015304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510338139) (lf 1103509463866605616) (lf 6510338139) (lf 6510338139)) (node (lf 3178761) (lf 999887084515262496) (lf 3178761) (lf 3178761))) (node (node (lf 14563942549) (lf 116558702215196) (lf 14563942549) (lf 14563942549)) (node (lf 1581241) (lf 139652204838996) (lf 1581241) (lf 1581241)) (node (lf 131407277777123) (lf 6051207670890045292552) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440955) (lf 8191327243009885143088) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 864785692495446060) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 1103500665089097736) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503584176538181550126) (lf 999900281473581064) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359083))) (node (node (node (lf 9740205138888510980100) (lf 425991) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786663433) (lf 102260621770810) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307530389) (lf 1130512368859136032) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105595) (lf 693636810550755350) (lf 2105595) (lf 2105595))) (node (node (lf 1319057) (lf 1144040758250029158) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 1117015860944044104) (lf 7449600047) (lf 7449600047)) (node (lf 193520556769312) (lf 138004682096702) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195157) (lf 7305703376888051138596) (lf 3195157) (lf 3195157))) (node (node (lf 32437539397651) (lf 11543085096) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126003273486450842) (lf 9150612004428334268512) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9076843046387410583718) (lf 6125039683181291503624) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 999917876880851032) (lf 3195205) (lf 3195205))) (node (node (lf 10805829789) (lf 9371900847131911159852) (lf 10805829789) (lf 10805829789)) (node (lf 126457193447558) (lf 134702523580428) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007667) (lf 5903624713299868942348) (lf 1007667) (lf 1007667)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 112159246352395) (lf 1138821) (lf 1138821)) (node (lf 3422871587) (lf 12482723892) (lf 3422871587) (lf 3422871587)) (node (lf 99740291179273090748661770) (lf 1130514567077117972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056518695862450) (lf 7453178237092054122508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293082253) (lf 105559156588555) (lf 95118293082253) (lf 95118293082253)) (node (lf 837765199746654346) (lf 126456320278586) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8120901717) (lf 1130500274633703462) (lf 8120901717) (lf 8120901717)) (node (lf 14093884496544902529118) (lf 7305649328194964455450) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46732801122323) (lf 7822194192156302082076) (lf 46732801122323) (lf 46732801122323)) (node (lf 105564995961004) (lf 125358016593996) (lf 105564995961004) (lf 105564995961004)) (node (lf 15369789635) (lf 1103509466550960216) (lf 15369789635) (lf 15369789635)) (node (lf 3244321) (lf 999900283486847014) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 1117004865827602472) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 1144050653250650218) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030211084387) (lf 6272640657369000624136) (lf 61030211084387) (lf 61030211084387)) (node (lf 3539285) (lf 8781695136252470034526) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 94567328481320) (lf 1409359877) (lf 1409359877)) (node (lf 55528088969251) (lf 1008922871206674484) (lf 55528088969251) (lf 55528088969251)) (node (lf 130305886871693) (lf 1130514567211335702) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 999900281742016524) (lf 16712130791) (lf 16712130791))) (node (node (lf 385035) (lf 13690830859) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 1116998268757950528) (lf 97318390292645) (lf 97318390292645)) (node (lf 12765696389844703002698) (lf 1130514568553513002) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3187075) (lf 7305658338692754096160) (lf 3187075) (lf 3187075))) (node (node (lf 10805764245) (lf 864776897476165660) (lf 10805764245) (lf 10805764245)) (node (lf 1387172460461588500) (lf 123159530176596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1099005867797004452) (lf 7453115184498247565320) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3522861) (lf 909820588183765034) (lf 3522861) (lf 3522861))) (node (node (lf 8117288054694580748428) (lf 17046683688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5570617411) (lf 1130491476527284232) (lf 5570617411) (lf 5570617411)) (node (lf 7315693645) (lf 828759097586614280) (lf 7315693645) (lf 7315693645)) (lf 3490145))) (node (node (node (lf 73735) (lf 1035922481624170540) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 1117019159478976564) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1728595) (lf 1130522264061280282) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 101165002424340) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214731789) (lf 139646433181707) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1026937269984591944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 69825364451407) (lf 134703463465030) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 8560262115688654241824) (lf 3293449) (lf 3293449))) (node (node (lf 12416458889) (lf 10469720092) (lf 12416458889) (lf 12416458889)) (node (lf 1531963) (lf 125351439925338) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 675614715459846152) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211583) (lf 127555697705022) (lf 3211583) (lf 3211583))) (node (node (lf 10805829787) (lf 9371810775139363586092) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 666609718516678668) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040902830) (lf 891787497708224520) (lf 16040902830) (lf 16040902830)) (lf 3506539))) (node (node (node (lf 79174032212100) (lf 102259413696523) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128485) (lf 112162668904506) (lf 57727649128485) (lf 57727649128485)) (node (lf 1098999269653364884) (lf 1130534359092019232) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105589) (lf 6493992586751244533782) (lf 2105589) (lf 2105589))) (node (node (lf 1812111379) (lf 1138794) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 15435874376) (lf 11745452199) (lf 11745452199)) (node (lf 17248821471) (lf 138003205521476) (lf 17248821471) (lf 17248821471)) (node (lf 3227927) (lf 101166076166180) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 123151745187880) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559227) (lf 1144037459111002208) (lf 12953559227) (lf 12953559227)) (node (lf 57731273498665) (lf 720650711330979848) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293511) (lf 108856349327422) (lf 3293511) (lf 3293511))) (node (node (lf 15100813471) (lf 1144008871808548908) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745223) (lf 1130512367516958732) (lf 57730333745223) (lf 57730333745223)) (node (lf 111830139851395718072385586) (lf 6493920523659648335884) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 125355869110316) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259970569) (lf 1130488178797658132) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 102263910252602) (lf 614411) (lf 614411)) (node (lf 58827026571307) (lf 1026922976333479994) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376022087) (lf 134702523777060) (lf 6376022087) (lf 6376022087)) (node (lf 2007261) (lf 101165136642070) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 1144050654123114616) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365801) (lf 17046683720) (lf 26941189365801) (lf 26941189365801)) (node (lf 17248821465) (lf 1103500669249847366) (lf 17248821465) (lf 17248821465)) (node (lf 3244315) (lf 8781695104366632828964) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 102261695397928) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 15301689444) (lf 12684992669) (lf 12684992669)) (node (lf 66527500738601) (lf 8560009900915381501960) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195211) (lf 999907975236206660) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 85766739034123) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 1116998268757737524) (lf 11476967587) (lf 11476967587)) (node (lf 112163810721930) (lf 1130488178931875862) (lf 112163810721930) (lf 112163810721930)) (node (lf 2040053) (lf 828753600296828940) (lf 2040053) (lf 2040053))) (node (node (lf 112711552835717) (lf 112159514787912) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 136351925076026) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 1103490771497566246) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153061709118619870) (lf 7453250302382673575962) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14295408787) (lf 1026906483658752028) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 1117004865827848268) (lf 1466419) (lf 1466419)) (node (lf 59930162520101) (lf 1103512766159634536) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260711) (lf 999890383050145830) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305586188) (lf 7114276904) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 141300197630113) (lf 138000118751274) (lf 141300197630113) (lf 141300197630113)) (node (lf 61030076604459) (lf 7305658325498614562824) (lf 61030076604459) (lf 61030076604459)) (lf 3359067))) (node (node (node (lf 4630618117) (lf 126453166161960) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 7114276916) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 1130491477735243802) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 8191264172823892541452) (lf 2039929) (lf 2039929))) (node (node (lf 1187975) (lf 14228217940) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 126456722931776) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101305045) (lf 138000520953904) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 891813892027105312) (lf 3293443) (lf 3293443))) (node (node (lf 12416458903) (lf 10469572636) (lf 12416458903) (lf 12416458903)) (node (lf 16577405079) (lf 9150611997831264501844) (lf 16577405079) (lf 16577405079)) (node (lf 61029942616103) (lf 828743704423596040) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391797) (lf 972878686393663536) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 94565113954348) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 137997836599304) (lf 15235342531) (lf 15235342531)) (node (lf 15906480301) (lf 7969786148149640167432) (lf 15906480301) (lf 15906480301)) (lf 3424613))) (node (node (node (lf 1237127) (lf 105562444922932) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 17046683700) (lf 127005338427555) (lf 127005338427555)) (node (lf 14295916691) (lf 1130494776672829472) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 972858889278619668) (lf 1007723) (lf 1007723))) (node (node (lf 9731940489) (lf 1035953267949748324) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 7114276936) (lf 4228259887) (lf 4228259887)) (node (lf 139653010940062) (lf 130854232694894) (lf 139653010940062) (lf 139653010940062)) (node (lf 3293453) (lf 8560036937906308562980) (lf 3293453) (lf 3293453))) (node (node (lf 972865490509791368) (lf 10469851164) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11585104751532957909034) (lf 868442) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 131407143526599) (lf 8559964864919107715080) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375425) (lf 127555697705028) (lf 3375425) (lf 3375425))) (node (node (lf 14966579351) (lf 8412634126500250615852) (lf 14966579351) (lf 14966579351)) (node (lf 6912811079) (lf 1130488178260787212) (lf 6912811079) (lf 6912811079)) (node (lf 958547) (lf 8560181037701221892104) (lf 958547) (lf 958547)) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 15101075617) (lf 11543593004) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 1130496974890811412) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 8781316788803793485836) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 102261695397895) (lf 1663115) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 1144016568389943354) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7986733079) (lf 1103490771363348516) (lf 7986733079) (lf 7986733079)) (node (lf 1810621) (lf 972859988790247446) (lf 1810621) (lf 1810621))) (node (node (lf 10403111059) (lf 954848888546983964) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 112157300310092) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1859683) (lf 1130531063107223622) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 7969786164642314584102) (lf 3375389) (lf 3375389))) (node (node (lf 711654513434574986) (lf 105559156588584) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251527134608856825886) (lf 139653278580836) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 136904835916005) (lf 828752500516749320) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457357) (lf 8191327255104513048646) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 1008892084880637963) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 136347495497780) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1130496975025029142) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 7305676342096147333132) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046280383705464964) (lf 9329000520) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 12885491776) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272277) (lf 1130531060959739942) (lf 15101272277) (lf 15101272277)) (node (lf 17249067233) (lf 891797393312874522) (lf 17249067233) (lf 17249067233))) (node (node (lf 14295408773) (lf 7084387479601361141788) (lf 14295408773) (lf 14295408773)) (node (lf 1466531) (lf 9372062994310682837068) (lf 1466531) (lf 1466531)) (node (lf 107598678076773038304280612) (lf 5682227753418909384712) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244331) (lf 8560262118987189125158) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 15033172008) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620096835744) (lf 138004682154094) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 109412288176133265261412394) (lf 8560036922513145774088) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 1138728) (lf 10000343173) (lf 10000343173)) (node (lf 125355869642914) (lf 123152416636980) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449862223) (lf 1130500273828397082) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 828750302298767380) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433739) (lf 125351037190155) (lf 1433739) (lf 1433739)) (node (lf 130304007577741) (lf 136352327729216) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832803997) (lf 1130514568956166192) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 891800691847708704) (lf 3449251) (lf 3449251))) (node (node (lf 14564139159) (lf 112160655638556) (lf 14564139159) (lf 14564139159)) (node (lf 1107986675349635222) (lf 1117009263874359380) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 108203214782563847118798918) (lf 8191020976244990836744) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 7969885249331675054128) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 837764095804915756) (lf 6375612447) (lf 6375612447)) (node (lf 42336097181763) (lf 1130512367248523272) (lf 42336097181763) (lf 42336097181763)) (node (lf 61030076833871) (lf 891813890416492552) (lf 61030076833871) (lf 61030076833871)) (lf 3424615))) (node (node (node (lf 40134925950981) (lf 125351036878859) (lf 40134925950981) (lf 40134925950981)) (node (lf 26940786663461) (lf 105565599039546) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544308436063486623812) (lf 137999447212064) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056379) (lf 8560181044298291658772) (lf 2056379) (lf 2056379))) (node (node (lf 11879456905) (lf 1144039659006836836) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 1026943867054456904) (lf 7449468971) (lf 7449468971)) (node (lf 193520556818520) (lf 138003205521470) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))) (node (node (lf 972878685320413320) (lf 837764092583575592) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103916399583387) (lf 17046683738) (lf 103916399583387) (lf 103916399583387)) (node (lf 131407143297191) (lf 828747002958528520) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 999907981276201030) (lf 3522881) (lf 3522881))) (node (node (lf 10625612834976808796176) (lf 954857686116761644) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457193447558) (lf 1130496974353940492) (lf 126457193447558) (lf 126457193447558)) (node (lf 974899) (lf 8781695088973470040072) (lf 974899) (lf 974899)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 139649520484396) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 137998641905684) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 6272586616372495335436) (lf 1859795) (lf 1859795))) (node (node (lf 81000833945388945089052676) (lf 12483387450) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082649251) (lf 1026922976736215098) (lf 102816082649251) (lf 102816082649251)) (node (lf 1777753) (lf 1103509463061299236) (lf 1777753) (lf 1777753)) (node (lf 69826975227967) (lf 8191246163922941165590) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14161240211) (lf 1116978477548240924) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 123158993305676) (lf 106114751783085) (lf 106114751783085)) (node (lf 6913024067) (lf 1103509465611436106) (lf 6913024067) (lf 6913024067)) (node (lf 3522845) (lf 891813892429758502) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 589864) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 9372063008604333998182) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080093924) (lf 7969732104954111623176) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424597) (lf 8781695123058330501190) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 10469212171) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 13690830900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832738507) (lf 134700241289238) (lf 14832738507) (lf 14832738507)) (node (lf 1040503) (lf 7305703363693911605260) (lf 1040503) (lf 1040503))) (node (node (lf 385041) (lf 1138760) (lf 385041) (lf 385041)) (node (lf 11068532859376786292772) (lf 954868681233039424) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232909905995) (lf 138000118300714) (lf 52232909905995) (lf 52232909905995)) (node (lf 17248821441) (lf 7305649331493499338784) (lf 17248821441) (lf 17248821441))) (node (node (lf 1252017190627065862) (lf 102265050841116) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1387172460461703204) (lf 14227816532) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 128108474425509) (lf 6272523563778688778248) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440941) (lf 7453277332776530870314) (lf 3440941) (lf 3440941))) (node (node (lf 121506840682637) (lf 1144040757645852712) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 1103464381204840456) (lf 4765294659) (lf 4765294659)) (node (lf 7315742821) (lf 7305676339897124077576) (lf 7315742821) (lf 7315742821)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 139647305891880) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642884) (lf 15301640244) (lf 125355869642884) (lf 125355869642884)) (node (lf 1671312) (lf 1103490770692259866) (lf 1671312) (lf 1671312)) (node (lf 136904835801273) (lf 7305658332095684329492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 783713206245867654) (lf 737291) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 8707709976289488486564) (lf 13690830920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 69825498701915) (lf 1130531061630828592) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 1044923081460056096) (lf 3211529) (lf 3211529))) (node (node (lf 12416360585) (lf 1026906483659063324) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 1035951066443415642) (lf 16711688377) (lf 16711688377)) (node (lf 128108608643271) (lf 6124994647185017716744) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506491) (lf 8560262124484747264048) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 8412580083304722071596) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 1130525561388253192) (lf 55530505183301) (lf 55530505183301)) (node (lf 140203773452463) (lf 1044936277747367944) (lf 140203773452463) (lf 140203773452463)) (lf 3391851))) (node (node (node (lf 79791760605864921497911300) (lf 425995) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 12482838586) (lf 57727649128487) (lf 57727649128487)) (node (lf 1098999269854716114) (lf 1130514567882424352) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2056429) (lf 7305604289999667413014) (lf 2056429) (lf 2056429))) (node (node (lf 1450129) (lf 1144040757645852683) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 1144037459110920264) (lf 11879702699) (lf 11879702699)) (node (lf 15101321437) (lf 134703462531140) (lf 15101321437) (lf 15101321437)) (node (lf 3227925) (lf 7453277329477995986980) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 1116987273641295912) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126003273486385306) (lf 126458870415456) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9076870067985174806694) (lf 6272613635771236352008) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 1044953873154637912) (lf 3162439) (lf 3162439))) (node (node (lf 106113677910173) (lf 94565114265644) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964805) (lf 137998105034764) (lf 48933166964805) (lf 48933166964805)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 116557292929035) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 1116994970222805044) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385855918090) (lf 1130525562193559572) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 991349) (lf 8191048000041778364428) (lf 991349) (lf 991349))) (node (node (lf 112710479126669) (lf 1026926277485690944) (lf 112710479126669) (lf 112710479126669)) (node (lf 837764100167843978) (lf 9371981919621785370682) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510288969) (lf 134702523793446) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529086) (lf 828753601236353050) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 46732801187861) (lf 8412490002516081475612) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457409680) (lf 9150611993433217990732) (lf 97318457409680) (lf 97318457409680)) (node (lf 15369789603) (lf 1044953869060997208) (lf 15369789603) (lf 15369789603)) (node (lf 3277089) (lf 1044936279760633894) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 1008922871206674472) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 139654620758136) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030211084363) (lf 6494001586253917896712) (lf 61030211084363) (lf 61030211084363)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 9328558120) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 116555346772020) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738445) (lf 1130525562327777302) (lf 14832738445) (lf 14832738445)) (node (lf 2040055) (lf 1044936278015803404) (lf 2040055) (lf 2040055))) (node (node (lf 647199) (lf 13691347020) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 1144019866924826688) (lf 97318390292621) (lf 97318390292621)) (node (lf 12765696389844703002650) (lf 1130525563669954602) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195139) (lf 7305676353091263610912) (lf 3195139) (lf 3195139))) (node (node (lf 10134659209) (lf 105563585773596) (lf 10134659209) (lf 10134659209)) (node (lf 12416606375) (lf 9150593983432754987092) (lf 12416606375) (lf 12416606375)) (node (lf 1099008066820260004) (lf 7969624018563054534664) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178801) (lf 7969903260431649685546) (lf 3178801) (lf 3178801))) (node (node (lf 8117414157133615939732) (lf 1144050653250650152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5570650179) (lf 1130494775062216712) (lf 5570650179) (lf 5570650179)) (node (lf 7315693613) (lf 792708305369038856) (lf 7315693613) (lf 7315693613)) (lf 3514795))) (node (node (node (lf 188423) (lf 11543085067) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 868404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 696403) (lf 1130525562596212762) (lf 696403) (lf 696403)) (node (lf 9187586568371679461560) (lf 891813891221798932) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288473613) (lf 139647305891930) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 14227767368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 105785658228184424664121374) (lf 138002266783818) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178765) (lf 6494001601647080685604) (lf 3178765) (lf 3178765))) (node (node (lf 14563942537) (lf 1144000075715526684) (lf 14563942537) (lf 14563942537)) (node (lf 34638576115755) (lf 15301640282) (lf 34638576115755) (lf 34638576115755)) (node (lf 131407277777063) (lf 7305586267904576503816) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244351) (lf 108863999754308) (lf 3244351) (lf 3244351))) (node (node (lf 10805829783) (lf 11543314476) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 1103463281961631756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17047609518) (lf 972852292208853000) (lf 17047609518) (lf 17047609518)) (lf 3285391))) (node (node (node (lf 1138699) (lf 102263910105146) (lf 1138699) (lf 1138699)) (node (lf 57727112224777) (lf 954865381624414266) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269854716052) (lf 1130494776941264932) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2105581) (lf 828753600967917590) (lf 2105581) (lf 2105581))) (node (node (lf 1812127763) (lf 16644104312) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 868424) (lf 16040452267) (lf 16040452267)) (node (lf 15101321377) (lf 138003608223812) (lf 15101321377) (lf 15101321377)) (node (lf 3277079) (lf 891813892295540772) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 426024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 136354475212896) (lf 12685107373) (lf 12685107373)) (node (lf 66527500755017) (lf 720650711733633032) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342663) (lf 122052099473470) (lf 3342663) (lf 3342663))) (node (node (lf 10805813393) (lf 1008900881645305900) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 1130514566540247052) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 828743704692031500) (lf 2023669) (lf 2023669)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 9150611975841031946284) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745161) (lf 1130491477332590612) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056439) (lf 7969660049559096819724) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 1026922976333217803) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 1035930175722438714) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376022039) (lf 138001058660388) (lf 6376022039) (lf 6376022039)) (node (lf 2007229) (lf 891813891356016662) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 774704900767809564) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 954875278302806092) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272225) (lf 1130522267014070342) (lf 15101272225) (lf 15101272225)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 12482723880) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244511) (lf 1117018059967381604) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731139051561) (lf 6125057697579801018376) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244363) (lf 1044943972181000260) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 85771235688476) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 112155286896692) (lf 12013838499) (lf 12013838499)) (node (lf 13624688778) (lf 1130491477466808342) (lf 13624688778) (lf 13624688778)) (node (lf 2007269) (lf 7305658327697637818380) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 116553870278663) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416811) (lf 139650460008506) (lf 59926672416811) (lf 59926672416811)) (node (lf 66526426865737) (lf 1130512369261789222) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153061709118554334) (lf 101165405077530) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 117108525670547) (lf 85769020932124) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 1144026463994724428) (lf 3959857203) (lf 3959857203)) (node (lf 57731139018789) (lf 1130534363923857512) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 7969885243834116915238) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397525) (lf 737320) (lf 88521223397525) (lf 88521223397525)) (node (lf 869298094524989600) (lf 138000521404464) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 58830516477995) (lf 7453232278088559411208) (lf 58830516477995) (lf 58830516477995)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 9329000488) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 737332) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 1130493676758532122) (lf 7449731147) (lf 7449731147)) (node (lf 66528440295513) (lf 8781559983183671934988) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302673) (lf 1117009264881107028) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 12885770304) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101305037) (lf 134701986119728) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 972878685319921696) (lf 3318163) (lf 3318163))) (node (node (lf 14563942551) (lf 1116978477548503068) (lf 14563942551) (lf 14563942551)) (node (lf 101167016493206) (lf 126458065109076) (lf 101167016493206) (lf 101167016493206)) (node (lf 57731273252903) (lf 666607516205088776) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 1071957878195994672) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 11543150636) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 134699301765128) (lf 14161633475) (lf 14161633475)) (node (lf 130307430383788) (lf 8560081958509419560968) (lf 130307430383788) (lf 130307430383788)) (lf 3457381))) (node (node (node (lf 1368199) (lf 4832264203) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 1144050653250650164) (lf 15503515811) (lf 15503515811)) (node (lf 116562394103954) (lf 1130496975696117792) (lf 116562394103954) (lf 116562394103954)) (node (lf 1007707) (lf 999880487445495828) (lf 1007707) (lf 1007707))) (node (node (lf 10805715085) (lf 15301640203) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 737352) (lf 7449485359) (lf 7449485359)) (node (lf 139653010940062) (lf 16844881982) (lf 139653010940062) (lf 139653010940062)) (node (lf 3162383) (lf 8781397866791225835556) (lf 3162383) (lf 3162383))) (node (node (lf 972878685320429716) (lf 1144000075715657756) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11585104751532957909018) (lf 136347495776346) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407143526567) (lf 5903651732698609958920) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408193) (lf 130854232637508) (lf 3408193) (lf 3408193))) (node (node (lf 999887088878043286) (lf 918828889097732140) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6912794691) (lf 1130491476795719692) (lf 6912794691) (lf 6912794691)) (node (lf 1007735) (lf 7969903241739952013320) (lf 1007735) (lf 1007735)) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 123708011454609) (lf 1116987273641803820) (lf 123708011454609) (lf 123708011454609)) (node (lf 50033081294923) (lf 1130500273425743892) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056419) (lf 6272568601973985820684) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 102261695397899) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1008908578226700346) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12618104422856315781190) (lf 1130512369127571492) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 9445858999802391134396) (lf 999881586957123606) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12013723795) (lf 1026906483658653724) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 13690945612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6913040483) (lf 1130534361642156102) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 8560081975002093977638) (lf 3391773) (lf 3391773))) (node (node (lf 837756402579759242) (lf 12885426216) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 11732696719620923834398) (lf 15435907174) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 136355080093924) (lf 738665109840494600) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490125) (lf 8560262136579375169606) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 1026906483658555403) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 954875276826345524) (lf 15235080355) (lf 15235080355)) (node (lf 1495254455082893380) (lf 1130500273559961622) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8121147495) (lf 7453250294686092181516) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980976582794) (lf 589831) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926672416781) (lf 1116998268757803072) (lf 59926672416781) (lf 59926672416781)) (node (lf 16711885013) (lf 1130534359494672422) (lf 16711885013) (lf 16711885013)) (node (lf 17249067201) (lf 7453376403172240179226) (lf 17249067201) (lf 17249067201))) (node (node (lf 117108525670533) (lf 7527109337371195686940) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466515) (lf 1008922871206723668) (lf 1466515) (lf 1466515)) (node (lf 107598678058756990325784612) (lf 5903588682303826657288) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260715) (lf 8560289140584953397286) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 15301640232) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027619828400288) (lf 1103458883646619656) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 109412288167125515646877738) (lf 8781397851398063046664) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 136348502523944) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 15033172020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101173905) (lf 138001058578458) (lf 15101173905) (lf 15101173905)) (node (lf 1693419988130267224) (lf 7305631310497920057364) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302663) (lf 126452897726554) (lf 1302663) (lf 1302663)) (node (lf 103915460010125) (lf 139650862661696) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738461) (lf 1130522265537675312) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 891800691847757856) (lf 3514795) (lf 3514795))) (node (node (lf 10805747849) (lf 9150503880653881835548) (lf 10805747849) (lf 10805747849)) (node (lf 135252279607446) (lf 1144030862041235540) (lf 135252279607446) (lf 135252279607446)) (node (lf 108203214782563847118798886) (lf 5682272789415183171592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 8191246178216592326704) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 102266124582956) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692867) (lf 1103492968507588616) (lf 46734143692867) (lf 46734143692867)) (node (lf 69826438324303) (lf 909828288926007304) (lf 69826438324303) (lf 69826438324303)) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 125353654517812) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 9150449853951027707962) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308436063486623764) (lf 137999447261216) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007725) (lf 8560262109091584475156) (lf 1007725) (lf 1007725))) (node (node (lf 1187977) (lf 15435874315) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 1035951066443415624) (lf 4228243495) (lf 4228243495)) (node (lf 1585320401457315872) (lf 138003608223806) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293455) (lf 792723698531827748) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 864785690750451752) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1144050653250650202) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266394310) (lf 7453178234893030866952) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 1044943977549987910) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652048) (lf 116559775957036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126457193447558) (lf 792710508485935116) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007715) (lf 5534689831825006821388) (lf 1007715) (lf 1007715)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 9372062976718496792620) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 1103490770289606676) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 693631312589963276) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 1144016568994218042) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 125356808634426) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510288981) (lf 1130534359360454692) (lf 6510288981) (lf 6510288981)) (node (lf 69826975096895) (lf 7305631313796454940698) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1220629) (lf 774704901304713244) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 9150593979034708475980) (lf 106114751766673) (lf 106114751766673)) (node (lf 6913024035) (lf 1130534361910591562) (lf 6913024035) (lf 6913024035)) (node (lf 3178785) (lf 909828290939273254) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 954875276826345512) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 16643981418) (lf 175926223028272) (lf 175926223028272)) (node (lf 16644907238) (lf 8560027915313891016712) (lf 16644907238) (lf 16644907238)) (node (lf 3473749) (lf 8560262138778398425162) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 1116978478555529244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1117004865827602484) (lf 1351717) (lf 1351717)) (node (lf 15906480331) (lf 137998776172566) (lf 15906480331) (lf 15906480331)) (node (lf 974951) (lf 101164465553420) (lf 974951) (lf 974951))) (node (node (lf 647185) (lf 112156226453515) (lf 647185) (lf 647185)) (node (lf 11068532857727317475340) (lf 116561118134336) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232909840411) (lf 138000118349866) (lf 52232909840411) (lf 52232909840411)) (node (lf 1157564758855778496) (lf 7969732118148251156512) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1237139) (lf 864776895194464284) (lf 1237139) (lf 1237139)) (node (lf 1387172460461703188) (lf 1117009263874228308) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1099008067021611234) (lf 6493884492663606050824) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3457325) (lf 891813892698193962) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 868392) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 1130485978969063432) (lf 5033730115) (lf 5033730115)) (node (lf 7315742797) (lf 8191120055436793167880) (lf 7315742797) (lf 7315742797)) (lf 3408225))) (node (node (node (lf 738671712145571973) (lf 94567328710700) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1368103) (lf 1117018059967332404) (lf 1368103) (lf 1368103)) (node (lf 15034056848) (lf 1130512368456482842) (lf 15034056848) (lf 15034056848)) (node (lf 9445854497302812360920) (lf 8191120062033862934548) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1187857) (lf 1138778) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 1117004865827602504) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8523620447) (lf 1130534360165761072) (lf 8523620447) (lf 8523620447)) (node (lf 3227913) (lf 7969885240535582031904) (lf 3227913) (lf 3227913))) (node (node (lf 14563844233) (lf 1035913683048022044) (lf 14563844233) (lf 14563844233)) (node (lf 2039993) (lf 123152416637018) (lf 2039993) (lf 2039993)) (node (lf 128108608643239) (lf 6493929528659879837704) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522875) (lf 12348588094) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 864785693569187884) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 1103509461182251016) (lf 55531042054213) (lf 55531042054213)) (node (lf 17047609574) (lf 1071957875511640072) (lf 17047609574) (lf 17047609574)) (lf 3441003))) (node (node (node (lf 9740205152082650513412) (lf 1138740) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57727112241161) (lf 918836584605384762) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002018649834406036) (lf 1130525562998865952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 720658408315027478) (lf 2056413) (lf 2056413))) (node (node (lf 1204243) (lf 1144040758518464614) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 15301640264) (lf 11879702695) (lf 11879702695)) (node (lf 15101321433) (lf 138001997414468) (lf 15101321433) (lf 15101321433)) (node (lf 3162391) (lf 7969786163542802956324) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 105557411659816) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 9371981940512506298464) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1908841) (lf 6493974564656153624584) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 1044957171689521246) (lf 3211591) (lf 3211591))) (node (node (lf 123705863954589) (lf 11543461932) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259987013) (lf 137998105083916) (lf 57729259987013) (lf 57729259987013)) (node (lf 811059) (lf 6124985642184786214924) (lf 811059) (lf 811059)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 774704907143184412) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 1144016568389681204) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 1103509461987557396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958565) (lf 8781343810401557757964) (lf 958565) (lf 958565))) (node (node (lf 112711552868493) (lf 1035933476740448320) (lf 112711552868493) (lf 112711552868493)) (node (lf 837765199679471754) (lf 12483117114) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8120967257) (lf 138001058676774) (lf 8120967257) (lf 8120967257)) (node (lf 14093884496544902398014) (lf 7305658335394219212826) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46732801122309) (lf 8486276978811053899804) (lf 46732801122309) (lf 46732801122309)) (node (lf 864788446912544912) (lf 126457528238156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15504007363) (lf 1130534362850115672) (lf 15504007363) (lf 15504007363)) (node (lf 3162407) (lf 1071957877524906022) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635348) (lf 116555346772008) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115557105825) (lf 137997837049864) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030211084331) (lf 828753600028393480) (lf 61030211084331) (lf 61030211084331)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 102263909990440) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 14227767348) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906480269) (lf 1103509462121775126) (lf 15906480269) (lf 15906480269)) (node (lf 17114783975) (lf 1071957875780075532) (lf 17114783975) (lf 17114783975))) (node (node (lf 647215) (lf 116554273030155) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 9150593972437638709312) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765696389844702937114) (lf 1103509463463952426) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227907) (lf 7453250305681208459296) (lf 3227907) (lf 3227907))) (node (node (lf 12416376981) (lf 9371810766343270563868) (lf 12416376981) (lf 12416376981)) (node (lf 12416606359) (lf 9371954912317672259668) (lf 12416606359) (lf 12416606359)) (node (lf 1099008067021611172) (lf 5534689829625983565832) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244337) (lf 8560262121186212380714) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615939724) (lf 864785690750517292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6644392003) (lf 1130496974085505032) (lf 6644392003) (lf 6644392003)) (node (lf 7315497005) (lf 792708305771692040) (lf 7315497005) (lf 7315497005)) (lf 3539297))) (node (node (node (lf 319495) (lf 11543863340) (lf 319495) (lf 319495)) (node (lf 10847144907794660253702) (lf 136347495776308) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6107603027) (lf 1130531060154433562) (lf 6107603027) (lf 6107603027)) (node (lf 9445854496202495295672) (lf 1044936278552674324) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2214731785) (lf 1026943867054456843) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1117009263874179144) (lf 1433647) (lf 1433647)) (node (lf 140202833862815) (lf 134704671424600) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195149) (lf 828753601907441700) (lf 3195149) (lf 3195149))) (node (node (lf 14564139169) (lf 125354795368476) (lf 14564139169) (lf 14564139169)) (node (lf 34638576115739) (lf 126450951569498) (lf 34638576115739) (lf 34638576115739)) (node (lf 135805324288199) (lf 7453160220494521352200) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277119) (lf 111063023042628) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 1116987273641525292) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 666609718919331852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139654017630382) (lf 1044909887320522760) (lf 139654017630382) (lf 139654017630382)) (lf 3309935))) (node (node (node (lf 106507) (lf 918836587893719098) (lf 106507) (lf 106507)) (node (lf 57727649128457) (lf 954865382698156090) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376071239) (lf 1130496975964553252) (lf 6376071239) (lf 6376071239)) (node (lf 2105565) (lf 747680006079299606) (lf 2105565) (lf 2105565))) (node (node (lf 3422740499) (lf 16643981323) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 136347495776328) (lf 16040452263) (lf 16040452263)) (node (lf 141302345490593) (lf 134705744511044) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293463) (lf 972867685371592740) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 136347495333928) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 139653010145376) (lf 12685107357) (lf 12685107357)) (node (lf 66527500754985) (lf 7305631303900850290696) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408201) (lf 972886377069330494) (lf 3408201) (lf 3408201))) (node (node (lf 12953329821) (lf 123156845821996) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 1130525561656688652) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056437) (lf 666609714825691148) (lf 2056437) (lf 2056437)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p34094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c62a085d6a25f18d426b869ea25b0c9c19a512ba1e633aa894cceb088e33ca893c0890cda0a7414d803101a640fa892d1131849448e14183a120fe2fa45f882a919051b2e365867084ab078412a511f811219b488f5121811219b401c803b17ea305488fc10703560642406c80f101a40da379c6f30ffa1b5288ecc4b0b4a31627d0cfa1177143ee224844521f5446e13c8c7ca1a7039486951198446092a825c0c70196412a88bd11722322f840cb8be4a23306740cc8c04a22f301c622819b17cd43de31190f6a22b19ac2ee45d98cd6176287bc32721ed43b68768c25038e309a889c13501fa03e460245d180be1bb439280c10ba20982883c28b018241dc3954be9a20e2fa45f6511199763fdc65c508580be0b9c842510f884643cc2148039012944363f58722a21704d4616510981c203745d85107855a0a9463f51058e36440e3f586d6a2032f447fb8bcca1d7017c13990eaa1ff017409a50fd8b4a32a287dcca91fee329a87cc66b091613a465550f7866a407c1b350f5901e1d3a879c08d1fee108c21c8bfaa1e3038c0708bbaa1df188c19a90350c9543b60e481cf18892fa61518be8a1d700ec03850e98e8a0cd2873cca90a96340a828c7fd0dbd0c3e828830ea1cb417c5f550e3989231642a58ff718ad3f062fd86711f821f8a870c6d10d3d437e07590dd80a602a2360c0c10dd61b04391825ea1b71ff439543b1840e0ec286cc05f2181435e0e381990182025486ac6e70ff61b72869c087009602a2868c6790cee050c867c13d03791df633c8677009601340e046c9888e112c68146c78efa030436486f08d771c7c39386bb0d8e1b4c3bd909aa19b1b04865c6eb0181432606086e70dd61aec36086d30ef2426e84d8074a18f1fac3bc50c58e4e1ecc3bd50c380be018465350c18432097282fc08720bd42fe33584e8a17b00c414f50bba0fe31a285cc447089642de6668ff7199542d62d283b9096e107a12ac08904a942ce7fb8d08a1631bec09a50af8cd611343668cbca15b315c7fb8c58a15726dc1438986a15301c40018134a14f013c7ec50a5811a035284fd09f0181428e36180c0a1431fac37d509f8df61fac37546c38d861bb284ec0c10dde0c443a0c6c70e81426e00383e8a133169461d50978102020c625509580a6092a849c7fb0ded424612189c6a11f017401e80df211b01c4827c0c1209e1b4a383c7dd0e0d422e336822b053d422610b80830872340468b8049076e005a843c39303d9421606086eb0d821c8c82b46c38d861bf409a508381821bac360872304b54196832871ea103073c09a507f835241ca83ec7fb0e3d41ee3fe8702a0f3089414f47758ff61dd283bc7fd0dd11e2638387dd0f1141d638b81eea0e719b4838c089031d41368268199010e3002837c0c7063141b635d86d300e141ae37e87dd0e4941a609a807120cf1bdc832c7fb0da5418e38c87fd0de541862148418a0bf10e4211505d811a109a82dc6c70e4d1f5640187d4a0a71c9c06086c70ddd09563369052849b093400f8254a0b3022482950578432096a82ac4e91a45414e0868192a0a3030439e904f8ff61b9a826c195032e06646118c0120970144054504988921114823cd0f1fee345a822c6750c1e17fc027853ca087008401a824a8da3203436887ff8ffe19c2820c6750c1e17fc29b503f8cda40f604481928d3b18b434e503b8c52132c23a501fa03e1d3a117c22d045e186a367c6cf0fed40e60bb819ea06f18b48115011a0221d3a81ac7ef2067200c3a250318c6e0f9424750278ce213c48138800a05f18f431286b306aa196a816c229006d40ae3688764a05313b43c9902790061eda812c1e9025606f2811c6630d3d4086406901f901e1d0a80ec3371fcf19c47f38746a037187432647e78fce17ea3cac7f30f291e963d2880f0e19406633586390d45405e3c89015901e1e92809c7a52023203c3f6479d901e1e72807c66d06e60dd41988298a01b1c44805c7f30e8d402611982fd0531401e1c1868ea00b0bec14c50038c9240062768fff8fe21fcc3dc4ffd8d5619627fdc621093211742364ff9878210827fbc08d0782109a32fc6b10cbd0dde336837d06ed3fd633683769fe7031c2714ff183ca138a7f7c2e506220e3439e87598ff61d627f6c66b0d5e3fae1c0868e8abf1f7437e45558aaa157c30d45338c3e14cc7f4c6710f8a3f9e3f988048453089c114861a9fcb01a41f54fe394260df45524fe183be138a7efc63b0cb93f7626a84f09fb7031406782109fb3018c03d4fd78b8a1a3a7eac6250c72196a7e9c66b0cda2a8a7e8c0f11f9f0e84190450985f2177a210c08d0841140e28485030d1d3f3627d84f50d1d3f2e22c80c709c93e865e884b717a91b360ef84fd09c91b2e40286cd0e8e200436587ef1f413f2626783850d1d3f1e267868e9f8b199c20985b709763f0e33887a51f83203c3ff4fbf85fa0a6a2d6c6670b6e104c2d64fbd8c3a192c2968fbb8fde1f0e40187c29f73199c2df8fb7856a3ed633887370fc2201a301c6110c063ece2e28fb1898e1a3a7d7c6670826130234ec64b0d3a3eb63f68fab901e20327d4c11503193e9e24f849b16753e9630e85890952193a7d1c46308ca00da7d0c64d0bda0cd27cfc5b9136d3e7633384d308c212ea555c49f09422aaa557cabf093a2aba324c61d0c91) (ReplayFast.packedGroup 6 0x32628a7c0870cda0af414d514b85f21772384c38b02fa1d843d98708a1ab4354060511980a60afc112824aa1d31ba4060504199620d846624c0981162b02565d16107352736336808b05760a724b3d10503d91d4602a91188e9f0d840be4747a2061b823a2c0fd02691ca61b082888def118426984bc8d3f177466b45ff81a6259a140c0830511063e18882812296063c891904104a1063e18885ff0e8e063c34f8acb0c3a19b42bb864d0fde200c3a28a5d225a2a7a34fc255011219e430986070cea076c83f89cd0695193630e914e8503063c18880890502076c81f907f00621d42140c5ff17460c4412a8c29031e1d1c04489b700b601ac33c86130c0e19d45658c630c5a037c0e4835104ae2b0416d82d5223e0c0c0b28c09092a00ec07c864d026a1fd437b87e10ff61ca436982810b1201ca0c7c7470bfe0c444db915f0e9e1a7c8b48353224e31fc5d182550c26181c3368351191244f40c78c8304fe0c1c8a78a6b14421fbc1ae880321d1063e04486790cee19b417b8319018e03a40c78c87a07e041c0e1469f862209542ff915f224e022430986070cda076c0c7907f03fe07f41a88c89227a2fa434f8c828e9f457c2ff8c8706222b2c044866d03b6063c3a389b70cc20d5c0ff8ac915421d3c52f515f8622448c125914b84aa184c303822306a144de183839aa247022433c86770cda007402a80530322064c0ed81c28fe30c1c563474786221d1c0ed907f0cd617fc12a80890c26181c3f88a11069619e430986070cea27361a88ac105b203c41d089268fe3076c81f801d006241fc12a86130c0e0a84893824b17d2320c078834b06a20d4c34fc2f7063117fe1888089136e19ac11b85ff0e8e076c81f907f00621d44530823d142117fe34f861d136e09f413c83110cda453c3f887f30ed227342ff916906a6286451090f787120e5a4e6c9b704fa1a7c30e914f0fe21fcc3b48279046e0c4412a808903d2076c8b3903f20fe00c43a89127139a08f41cd8a2122460e8465849cd8622022411b81db20fe40fc01887510cda26dc12a91670cc227144e6874f06a6275a34fc9b704f208dc188825501121984335866d159607a40ed903f20fe00c48b3869f047a1d4450889cd141e1d3c1aa89d68ea319e433a866d05ba0b6c17a829e8d3f1984335866d14c2297c50c914b06aa28841cd83890ece1db4401876f0ea2205c1b385ed0d3d2b2e1888acb22d20d5c52f4acb8e8e0c448b4835706a626dc330866d15922a843a7c38921ed17fe4db827d0c460c448b48747229e1fc43f98769048609e411b83530bfe183c33a866d0e9e0e5c1c4853d15292b06336915e8e9f17fc30786750a7a2b023a3c31100d645a41ab835304aa26dc335866d15462b2c5308b9b0c460c9c89b8747066e0cd408b827904fa05941cd84950eda193c3b787f88e8f44dc33089b7062201ac8b4866b0cda2a8c1a98acb14c20d5c5cd90f7064e188c12a86790cea1d343a187470ede203c3f987f90e9e1da41b5839b05060c0c13f83070c9e44f424a82d9223e059289bc661136e0c448b4866b0cda2a8c1a98acb14c20d5c5cd90f704aa184c303835104ae0c9c31185ff0c1e19d41ca9137066a1d243f08729050215dc2c28537171144de33089b7062201ac8b4866b0cda2a8c1a98acb14c20d5c5cd90f704aa184c3038351064e19e433a823704fa08f489e9137101e1d3c1b5828305aa0b6c0748926a26f188c3a187ed066e193c08b849502c943de19390f706ce09e489b516984aa459e3098607069545962ee8c7aa2c7204489cc8030ea1422e02d80df039207b409a8c05a1421c6a4b3c0c706410c461888c0512ce44e45dc4967936e0c44602908b189a09fc1398c4f18be31240ac813f12ce309289cc155189d422e84586130c0e44e41a9834aa273422c18891551809444e0788320a1170c4460286130c0e03d44938349027e44ea55ac0e9058e0c624b3c06718b6120c62b872f8ac60fc2188c117189e0d4c188814502b6057c6128bb918b6017401d8c512276075488986f70ff61b4c3978c4d01e2249e17b83208e5f0384039840318a50c46622831103963142188c311189a19e433b8117037a313c1a98927222e437462380e9010e31444b3834105ee3094845831900ba444c625909705421bf417582170fba1cba4b3cc4f136e312489d826f02922ee2397c72f0515249e330866b0cda249c49d896712660c9c1c49138862319e433b8117037a311462783530622458c49d4311988a19dc08b8c4f06a617fc308831108ee2ad48b1c39518a143b68538c46956b2ad45104311822e445c62280e3189e26dc0a68161184a43b45dc805d222609e413986f7188e31243fd805304461cf4628824b05ca0e541508310956b047455a50dd810e03a416390dca2c345243b4515f84560bec14f515d89d61382362c731002e1ecc362515b8c96456633887ef100620028abc01d0096070c0c851558cf219cc09f813b0755454e2ee8c428d9f1b3c3cc4fff9ffe13ba8a8c26d1911453e316864aa29b20443d3c8030f4d452e26c8a44a2931fcc3f8514798a2095461951458f461ef440a479390061e4a8a1c623064e0cda8a0c42719d544fe14f8cb4a27b19ac33689cd14220e244eb513b8c26181c1a8513986ce44de1cb902ba0561d3a89ac28f0e5a1fac3919133a182)) (q (ReplayFast.packedGroup 6 0x16c336829f229e273401a821317ca311c03f826f20a615042a583ed18ad427e2269153050a07740e2805b0102030437387fb0da601b484f8c65231245ca84fc44d22a6071402d808101821bac3f5877900da46b437687dd0f621b9c3fd86dd01a6032c33691b50d3246cc25b8cbb0536453c150909f17f946d604080d3019619b465a829b229e0a8484f8bf4a367071406384dd236313ac22c51ad81a6032c02d866d081a109c01a83b3053e32dc64c91ab222101b62269153038a016c04080c10dda1f743af86eb0fd61c8c3bc86e90ffa1e1439586e70ff61b7414281dd019646a47fb8423084e10a41d9905f235a46bc0368bfb0332443a8d7c08119462fac01f8199012901b6040805b0a9643041f4806d07f2435c5fb51ad80b631946398c6f2357152c62051a9810211340e286610cd619b48d08ca1227e2ea467584b7234f1694544828b16d2107420f83630d26469a8d0c69922e30d841c84c318cda30c4636516f8b4a2a228a9c28503ba469407f80d30cda037c07080d9188a31b463b8c7b18d22f9c8a7905f18ce30c663a83610b4a12dc5444285a34a0a1407f81c501a6032c02d866d184a30ac61e8081234245bc6188c2d053e00d41128c2904de45dc62182f122a6414c07080d922e230ba8a9c0cf0a82152c1f98c38a0a7414c12e4c31850a034c3359153050a30ac17491a5187a45bc07f8c250cd630c461d84b70b4a2da434c8c32a34f16fc1de83bf1f8130c68d080ff184a02040e280cb00b63fdc2138c390766152c61b803f07f20fa43bb87790ffa1fac35e86eb002e030407d80df1806309c0a88c30a34b184c30391a383ca0d428d0c0d3019619b41098219053e30b28bcc447089645e28cfc0d30bb946762d28cb4a3370bc402d80e101821b9c3fd873d062546660ef8c6c8fcb200c3f285faa32f0a84144519598ba077c62251938a0e11628c4c05b04de00f4038517d86c20e2a8bbc0d3222945b6881873ea2cb03f4040912302f944fe06980cb0cda084c10c913ea2bb07a409980ff03ce19ac673840319da13dc27051238cd61c0c3fe8719224345740f7509f8072427a858c0df04e60b8c834509f8332024a843ccc3139a325a603c5e119ad0a16099913a81ff184c303825506a2034c3358c0923260a148c480fe850b020c03f808517da095e82f8cba81ff302412b81db038a016c1428cb518ce037c60380c10dd603fc3f580032161301e60480d30cd60bcc2ee8cc281ff095c0ed8c0918ce037c65a9193038a031c06980cb00b619b437386eb0ff61fac36e87170df604d48b680f707260e540c88cb1032a0c6407f82a101250a166038257038a016c1428003224204d4175909e850b301c8c98257038a034c06780cb00b619b41428191006203dc09a86fd0fba1bb406082eb05da09ac679856d1f4b122c6744c0781b2421a142c1db00d60a148be828516de06548c9816f031e076c0e2805b01821b9c37680ff0ff61f748ca87170ebe0a941438c69198a07bc26b839096df0bac1708cc4850b06548c981c501a6016c3358285210e03fc06082eb05da177467940ff84ae076c12a81c500b6184c303866b0dce1bac37687fb0fd61f7436987170df601c4039813501f203fc603917703de135c1a5835714962dbc3118337206a3e92603cbe7223e301a843c16f031e076c069866b01be2f9c82f916518e90a160ca8c0902de063c0ed81c500b6023c06c919505420a1415480c10dce1fec38b90870446448c125519581b2464c12b81c5019e016c04986df0ffa1ba4060848b05d60bb46748cf30ada0fc28c9cc0904ae076c0f181c5018e034c065805b0cda33bc63b8cbd01be020c175919301821b9c37587fb0fd61b7438b86fb22da04d41c9839501ee000c07c8cd10322307418c8195223e0a840498bfea327078c069866b2322344c7fb8d0908961774691519181a619ac22184471a12348c8c7c56d0bc146362d28d12981700e401d8beb223e302a8c5c05b007e10140395189889a1774824518785e6330a8b2c5a522c946161ca83129a1b15b48bf8c8f04fa3432620c3f907d1095e12a81e3187a45bc61982571856302461682eb03b6309c06f81c500b6020c06086ed0fba1d7c37587eb0ef21b9c3fd86d3230a31046218699071e0e548c18c2ea13715041354c4181a6016c33585e10ada45fc2a08c3918820ffc84d518584aa078c61e916f1866095c6158c09185a0bac0ed8c2701be071402d808301821bb43ee875f230a30bc1ca827f071e310434c917f1885461612a81e3187a45bc61982571856302461682eb03b6309c06f81c500b6020c06086ed0fba1d7c069866b22a6460e0e280c701a61a641c7918187260c828bfc0d30cd615742f0425784aa184c303825706a145f606f90f118d141a602d90a90f661c9c12d8011000a41a2854c05b0db61bfc854517b889a41228bccc751fee31ca8bbc71d0dfa0714065805b0cda04d407b84d3032206540f751758fba1d7a8b9cc67139a318a8b6c1c50196016c336813503da03dc8b65171a29e2f8a8b7c445089230ec7fb8c38a2db06540c85087838a031c06986790cea0b6c6319087063141e63a290a10e0941de00b80c120ee1af2398c7b30e61320e3368c831962022c83c516ba2d631824e6c225139945ae1b08cc2a2cf109c666470983a20204384515f85ea) (ReplayFast.packedGroup 6 0x43262458c36a1371bac3f58779076600d402d83f921360fa2620c0ff00da302484b90ab038a016c17580c10dd61fac3bc80d3019e43240ef909b1881432607f806d1812425c85581c500b60bac06086e70ff61b4c8b590c918dd45ae17590ab01fe01b4604909700b645ac0f28c5d19fa45e45ff516b85d642ac07f806d1812425c02d916b186e2f8c6129179807e435a8b5c0ff00da302484b90ab038a016c17580c10dd61fac37d86e70ff61b4c3a2916798a6432601f83f900e542ae8bb83e100da302407f81c5089611243648c611986348c82f8cf303be0794600836118f6310c0cc9164980f109c65d469fa33233ba0bdc17b198a05ec069866b180e42e434f4c0780da30240bd8cb105d603fc6268361174e425c0e280d300b61984335866d01821ba43fe87030e561e146038ccb1fee333420b8cd519ae16945518a89051e0a3420d869509724126110821f1f4b16fc7e04cd58cd6463a20bc2eb06c2004c00a8183082e0a3a603c0ff00da302484b817b19620bac0e2805b01821bac3f5877901963e9466a83ff180e0fa41d983b922cd301e069866b0a82150c6034fa58dda1f743af86eb0fd61bec07f817b189a01b40e2805b22fe335c7d28cd103ca1d146174fa5981232c417591a094e31a641c8417b81a619ac2ee817a854f016c864417b82f603fc0368c09212e071402d86610cd6466c7d282a700da30248cd817b01fe425c0e2805b0cf219ac339866d209244ac06090ab0dd6311463383ad0fd60d845388a6b0ef216948dc512b888e45e2855c1df02f601b4604919b054e412407f9097038a016c06086ed0fba1d7c8558699232a45f465e50ab81fe01b460490972336071402d80c10dda1f743af82a7071d412607f806d1812425c0e2805b18f645ac0ef8d232092123606086ed0fba1d7c1c542a780da30248cd817b01fe425c0e2805b21560a9c6308c7b22d607740ef8c431a4603f482480c10dd21ff43818183096e345c7fb848b1a1d0a9e02d80ff00da05ec604919b2156425c0e282a7091a16948bc80c10dd61fac3bc91b9225631148ca8c5903ba3fdc612848b18ad46e68bc80cb00b61a642e58c4103be31d47fb842718e60ecc1f483f918dd3106065805b1a263fdc2138d09076631028bcd179089a46e2895c36101fe01b46049097038a016c857c0c11fa71bb43ee875f0721123684b81c50cc2319c6258ba5215e07740ef80c1185a32f437487fd0e06121c2459110890f03f425b85a30b3a060c1af848d090e3f02153d0970cd60c441538c6703ba077c6168cbd0d32122c5b484b722210a9e0e280c701960d847e986950d320a9c895872b0ffa1ba406091792373112c0ef90b2a34b3fdc689512b8cda0a341838984854f19b45448661088e12e406086e90ffa1c0c3958785051e0a3400a80110442087c15082a5054e106c0be8fc1085206540578ba0a157302484b81c50cc219ac7d2d19918da31445d48cf3196a33bc0ee91531866030407e86e90ffa1c0c39587851f4a169425b841f077a2da400a8183077e1a4c1458363054e3f027d2cceb1fee3e9284ec06d181232d407f90970196016c01e8217002e0a2c1d98acf8b4a45020bdc6730cf207a4036866b01a617741d68c0901fe19b484e90ab159e2ae45368ac7050e330c6258cb50d3205ec0bb8cbd03ca422c61650ab981219b41ca8307215632d284ec06d181219ac06985dd233619cc33c81e9075a03fc0e2805b0cee19d484e8395225631440478199037e0b64491509da12e19ac336909d159e29b456385cf22d633ca895c39519e64694223844b225546961ca80ff18a201b46049097038a016c06086eb234a1fac61986fb0e891b263648d0f0886345a8dbccef03ca30ca8dac6e7018146ce82f8ceaa35b0e541b089caa34b0d0466c519b96de0b9465a406d81a619ac2ee806ca15b111422490aca2e733542ad8ccaa2a711142248ceb213f3fdc674406d80da0a1614282f105e63282142ccaf05de33ca036d153050a07748d280ff038a034c065805b0cda01b46578c6118f633cc69190490102030437387fb0da6427c661829f044a462464b509f81fe318404081c500b6412406086e90ffa1cac38180c701960d8410c8289054241340be8181000612dc68b84230852435c641d05f180101b68a991a501fe01b46558cef18ba320c65e8361213e111c22590b3a166344a84fcc83197a086407f8c5d01020714065805b01821ba437587fd0fd61cac3bc828f0b4a344c7fb84271a120ecc2a58c41988233f2641c0ff18ba02040e280d3019e032c02d866d053e00d41098225084e324c689826f088e414c2a0854b07da3422036d153050a07740e2805b0cf219ac339844d213e0eb403691730102030437587eb0ef246b46418c65194232a464d86992335420e1ca8abc9907034c8d9908304e609bc64151b38ce619e40ee83ad01a6032c335866d0426085489f829f19061a646338cbb23370e5425b8abca10711340e2805b0102420a8b9c6730cf20a140ee83ad089a03fc0e2866b189231446228c4d0d3209cc1ca88a3233501b614281dd213e113407f81c5010601b46248c51188a313413983952335427e226915301fe0714065805b213e063c6249173212e312c88e80c10b4a3fdc21386eb21c6315c1d987eb18a61de4620517381fe071406980cf0196))) (q (q (ReplayFast.packedGroup 6 0x1c0c84b81c5018e079c614818102fe004c681836119d233cc7fb918f19d5340e37687dd0f621ba43fe8785196a444465e8cc308321a6421484dd09d6114a614c1c5018e032c0ca86f114e230a46748c6d1fee065c0cc8ceb182a2fd42d28051083a10a40554c298cd619b41b0841f151a2a247fb8c1b8d324632538cc7b19e641341b082a10306004414446f18cd632d46338c29197a330c34c84dd03d6455455e43eb8de203021c6c17301fe01b46049097038a034c02d838d03be427460c8c37183a030437486ed0ffa1f74381872b0f0a1d7c8bb83eb1fee103c1b08bab14e2344a5d5c3610cc219ac33685a5096e12e420b8aa3051a0a3c20d8bab0d2a41225fbcc3d096e30ea207cd23096e411a1f5cc09186e0d846878a711a110e360b9806d038a034c1c681e507d630645fb8c1b0e9e3fdc66a912906c2323c8b2840e991f310c2238c3a8e9f07940b980ff00da302484b81c518e6448c3a74c1b981232e466a8c029833306417582ed19d233546794c19981232d465c8cd518812fde1f5838d03ca05cc07f806d1812425c0e280d300b6030437487fd0e061cac3a78ff719aa29e45fb817d002203f4147909918852fde1c683eb14f21b9c3fd8717038a19ac1b0912118d929e637587eb0df645fa3a7cc39197233a407e874e87d72fdc8bb83eb081f44ac63d43eb80da30240b98c03017e05d40bb819502f603fc84b80c7019e016c0cb8199081e111c8798c1b17fa340c86e904b19220a8401e821705121cb43f586bf002e0ecc1f5440f833202fc0ba81770cda411c8268c01082a103c15082c714f20a3464b90890e5a1fac35f4c03a222111c6614bf7871a07940368c091a1a2fdc5fdcc4123852fde1c681e51a1a05dc0ca817302f603fc0368c09212e071406380cb00b6030437486eb0ffa1fac381872b0f0a1bec847841f1fee2fdc63d919918ea105c2d2841b051a10a404882a1015e2f9a5fbc177032a07940bd80ff00da302484b81c500b6065c0cc874518062f8c86e8bf6883f06546398197033230645fd90dd2096107c647508f81fe01b46049097038a016c06086eb0fd61bec8be4d0d832a05cc0bd80ff00da302484b81c501a619ac2f08cd518e630e465c8ce903320bac5fd90dd1a1a423c647438d81fe0e340f34a93833243ca1c6c06d02e630746048c3701fe425c0e2805b213a0d8417580c115261ba43fe87030e5645dc0be801105120a3c150838d1a12348c7fb918c871b03fc0368c09212e071402d80c10dda1f743af817302f6031c06984b7208e1a648de838c983b034c88a917b1a1246448d24a93832a01b46048173186e4274175836101fe425c0e2805b01821ba437687fd0fba1cac3af9177152634246918c771fee065c0cc8d13183a2ffc2d2904b05420a32549d09d05d60d8425b90470d320e345498c731fee30c2549c6770cd619cc336819703d62a4c285814d0282304a84ecce919de3fdc25b8cea986f444425b8cbc82e703fc0368c09212e071402d9177215605cc6308c4b22f20bb4060423b8b4a33aa0b9c1730cda2a2c0b990b50476071484e8c37233245946194c37986e42d48e0509d986e05d484e4c37a16a08ec0f4918682e705cc11d90ab22ee03fc0368c09212e071402d8c37238a42d411d80ff00da302484b81c50dd21ff4381817f01fa30ca61bc173047642ac8bb80ff00da302484b81c500b630dc8e2c0c1238732d41768cf2a38303fc0f3519787f232da61bc23b038a19ac37387fb0e2e30dc8909198986f1bac3f586fb038a016c3a290b5215601b406980cf019630f425b8c3b084e426c61b50b5847642ac8bb80ff00da302484b81c500b604cc8db8cb519e60bb406086e90ffa1e148cb90b519d5465e07f806d1812425c85581c500b608ec8bb8cf3196a0bb406080d3019e032c213909b19cd05ce11d8173213a07a40ee91878d3e46062458c32a13b065411d90ab22ee05ec07f806d1812425c0e2805b196a33cc63682ed032e06640608c1517ea1ba486e904b0ffa322415086bd0e5642728bcd0ab22ee01b407f80d3019e032c8dc84272136314a63fc429084530a6633819718192fde6168be31852412c20fc217232d08ee07f806d1812425c85581c500b645dc62080c10dd61fac37d86e90ffa1e1438186610cd619b45fb91b92302330c5d28cbb077245e46339187047645fc65e8699096e107c546817f0b4616741af810309123f0211dc3b90dd21ff43c286bd0dce1fec3b886d3215605ec07f806d1812425c06380cb00b606540cb90dd181a31fc028803d015632dc21483f908320f7c03a81750476005a8c0d17717ee46e41b080ff00da302484b90ab038a016c62080c10dda1f743af817b018e034c6048c4123020e2a8dfc0c701a60c728dec393063146ee335866d151a12dc2458c3aa37301b460480ff2343063c8cad11d18c1463e2d2841ea2ff03fc0368c091896071402d917ea30f01b46048c6701fe312c0e2805b0cf219dc5f681bf0332257465e917f83ca45f63a28c2c92bb19ac34c84b712b945e60ee81df22d730b4864c48b19793106175918697ef42ac8bb80ff00da302484b81c501a6033c065805b081a108c213905f08522fdc6618cb705e6426c0604bf7806a42ac07f806d1812425c0e280d3019e016c17580c11882426c6298bf70072432486b81dd18dd) (ReplayFast.packedGroup 6 0x19b406b80d904ae0a7c01380d4884b01b414283ed011a45ec0e9808100b619b406086e70ff61b7421282c70ba51bbe01c80968ba71a64036917b0102074c142805b01821bbc3d987df186e32642a585d2884b0234040866d19860a6c14f82a1006a08942128c97085210e401e809718010fb625b8ceb096e225c65d83ed05be01b468b917b03a6020402d83610d322f8c17b8ccd01c242ba5f1c06d096e345c44b8cbb07da0b7c8bd81d30102016c55080c101be31d455ac6130c0e0d440a2834895431a641b081d31fa5225e036917b0102074c1f682df00b612dc17a8ccd01c203345608d1719d61a6406884870a820fc4873448781821bbc3d987df0ba50fb603684b71a2e001c1f68ceb197619ac33683610d32226444b80d501ea121a53ccd170c1e181c335866d14f10fb603684b71a2e45ec0e9808107da038406c8ccd229e2ff2549c273210929e62ba90e71539136e34c8aa687db016c336808b15820a7c6548027006a084c11282f1192209bc829854107da439a05ac6990cd619b4553406d8102016c05a806d09b63fdc20f8d09197a33f401f83f920be2ffc06c911505be0be417f8cd119560a9410c8273051201d4881872c89b701b405a808100b619ac689911505be0be417f82fd19a232ac6778cbd01c2086413981d109b6105489a44db80b619ac3a7406da22a0bf417f82f905be033425b81d3016a020453c8ff720be109c1d9806d151e016c33585d70a822a4c65384db19952a4e02d8449219a2a0a547c0e101b22fc2541c05b0ef21c8c1f483f91946332410c827304b901b625b81d30102016c12b8cb12222326465b80d900721124139806c94f30bf417f82f905be016c65d8ccd1952038426dc273043219ac33685d70a82414c26d8aa680db0fe403680c094e30fe4153474fa262414a11dc66d01160a7c013823a890f333465d86790ce619d433680f301d631d41d68bfd05b20a948d6423b8cf219d4336808b05360a7c06a8225090d05e60018072816b02d40bb81790102016c11d911505be0be417e83bd196a454c66280d900720a9486a80928d8b00a406a423b896e19b41b0823b004e008c01480d1053e301a05accef0cd60d8405a8cbc847719ac1b0823b016a30da243c0eb05b9107e336838d81160bf4163c29f006a109a11dc361096e05dc0bc8081000e016c224823b01e603fc65d8257011a108c06c803901aa10a404a82df21a908ee22484b70102016c33580ff1976319c12b808d0846037c01c842921ae05ce16f85dc81ff19ac05ac2fd0bb901b6375910300e9001e33580d301fe001c06c806d17ca417c2ee91b880db001c06c80d30cda0b1c0ef80b521e60e3488a806d02e633bc6898d2306c245ba0b9c06d071a001c06c80b521e619ac336817315122a3420f86990475107e335838d0cda05cc54680d3222a0b1c0ee8c430902135c68f8507150505ce03682c703ba0d846198173090233b2036c0d300da02d488a838d058e077c60480cf0cd632d465c8cbd19861a6457583f10ac632dc2028cc0871b001c06c80b521e60b1c0ef81dd071a107c6898173090234420b9c173058d107e05a82c703be034c0369115081e302461b909d06c2077430986070cda12dc2d281731a3207ec547849f06960d5c5504173818e464a05ac2c703be077400380d900da3024335866d22ee02d48b5848706c22a2454686930b4a1a640b9841f18791a4e691848b1885121e8c08cee816b45dc16381df03ba001c06c80e100da302412b838d077a0d8420f8173096e02d4668441f89160efe82f8bfe82e7345c6898699237502d60368c09000e036416381df04ae0ef41b081dd071a03f48bb80b501fe425c06983b9096e348c5ff85a502e6324c86e81f515690ef66778bf5096e46ca1c6cbf720be2f8a12bccbd17da12dc12b42c7800e037c06c8be720be31d416383b718dd0b1e00380df01b22f9c82f8c7500da3024633917718f616940708c69016a03fc84b8c6d18620d8463b81e5184e03f40b98c6304460b1c84a417380b600f410b86c5051d001e03680ff01a605cc0038c571fee33548dc400782e603fc0368c09212e0714069805b071a001c0ee81df1832307406086e90ffa1c0c39587850e9e33543a78ff70cc219ac243841f209203f40c1836106c62ea46778ceb0b4a463c20e8b69002a0ef41df86931f4a0a2a20fcc43083e33ca243c6610cd62e9465a9111185a32f46618699090e2da23a7cc39197233a420fc0fd06c2060a003c38d02e603fc0368c09212e0714069805b0cd619b461481e5183245dc003874f1fee107c53887030ffa1ba40608c8f22520d845468a8922ca173c63d4a7182fe060407e83611865107e069806d02e6306407f8c09212e071402d8c0314f20302003d177185207941c6817301fe01b46049097038a016c686800702f63fdc647912901fa0d8483c818282f731cc54986c8800f34348bb80d300da05cc6148c1903ca0e340bd80ff1812425c0e280c700b6030437386e90ff61ff436987030e561e14538841f1fee412407e818306c231b4675915d231e001c0395049986630ec20b918e883f33a41b0841e9a1b45dc069806d02e630a460c81e51812300c8474c2980da30a40698173183130a68bb806d02f605cc60e838d01fe302484b81c500b6030437687dd0f621ba43fe87850e56)) (q (ReplayFast.packedGroup 6 0x74c677494381ea035226ec2e920ad0406036810109ba10448948103213d137608080070cd6137446cc4e919dd137608080f5175232840368081000e016c330866b0cda074c208828519e6030437487fd0e561e140818ce900d23fdc675841701aa0bd465a8219234d105e045919d11a1040e6798ca10c1e181c1f08102820301b4003866b020213a420b417b8cd6001c272806d02de19e433b86c920be1b3427b81bf19ee05ec68384031285105e208917b1a46112c22391a51805040604c8100820715d4081410180da001c335866d082204046558caf0d3203d454688d911ba03541b0915e82030744040805b08220a1406086ed0fba1ec4036866b0cda04041f08ff7082e13741b08a8918362a3226ec069000e1374613ccbd175b03d460344dd83a201b434c84dd09d6257607a84588a9306644ae441783a2020402d80c10dd21ff43c2872b0e0601b433683bf208e03d41b08219082e10644428181051210a40488195054202bc6004101850a01b430786070aea300c08081038a962d82080c6e90ffa1cac38181d100da0204330866b0cda348c5d683bf06c208645448a8d03060a245438697020604042dc85491f8130765448a8d030616842d38697020604047e047778eee30663fe8784980f022c17a80d488470234211417982f2060a601c66b1a122fa46874bf780b6030437387fb0da601d4002905297e30edc6734be98d322db25f3cc9902ea2faa5f1cbf502ea32d25d5c66b175505ce335817297571b346364ba3838e31b25d0c66b0d992a763368a9a9527019c17b80d4950719ac3668c6894e319ac3668c6702ea2f9a535ccc302ea300249bc3610b4a2a7a10fc7030e561e1410f47df8cd6001c27283610cda13dc53a83fd07f233ea362c2ff19a910961ca8a6a882319ac8a5428d8cd61042110c05b0a82414c139827722e5087e1b082eb03a20204330866b0cda12e420b85a508360a3c448828d154610a42df8011042e088410f82a10d2a05f40ca80911f822e845d180530161104617f85dc87db19ac206816f0cf219dc3399111196e112c1fc8cc320be44543668bed037e0be463383ad033232c41ca893680db026403643bf8dce1fec3698cc301162b046579189210d0a9e22180ff197502d617282ef19350266335800709d101b60368099016a0a9c67783bd877e02040e8836107790efe06c83be877b348c17683ed1fee342422583bd0cd619b455385cb153d0ef602d80c10dd61fac3bc83e9076a33f2153c06d0132348c05a8ff71a12112c0468081197a2b0465582f10a960ef467781d1054d0ef604c8cbd016a03843ef82f519a10a9e0468ac119560fb47fb8d09077a0a9c1398cd087db3fdc68483f919f90ef600382f504ad02d603680991a46344c05a80e101b233445ff8cef02ea32f42d283610cda2a7a163ccab1a46183c303866d1a1215d42a58a9882eb0bd48a740b58132344c677806d0132348c223808100b6074417980c10dd21ff4381872b0f0a02d46048bab197902d603680991a46111c04081d100b60bcc06086e90ffa1cac65580b5197a16941b08219051d02d604c8cab00da348c223808103a2016c17980c1016a3344139808b05e6030437587eb0e4619b418782a1053a084c12d40b581161ba43fe86bd0dce1fec36e80990102016c33682f5229e0a6c14f8bff0542084c01c86ef012610440ba8016813301b41f68099084a02d4362809900da0fb421280b519e60bb4046917b03a6020402d80c10dce1fec36e82c7198a136c1de42c787da109400382f704ad02d60e9808106c20b1c17b8be3058e0bdc05a42c7858e001c04680670ba7035c06a42c7858e02d605a917b05d6016c06086e70ff61b7466b808d1906136e1528c7f0ddd109604c83ed00da109426d85d30d8b03641de45d380da0fb404c842509b6023421383b305be45ec0e9808100b6030437587eb0ef201b4679805b213a32848d58ce689b70b7c3038ff70c1e15d48bd81d30102016c335866d06c2136c06080d921e6320c34c8a9d0a96439226dc2df03a61bb43ee875f09b20e42212c3ed000e109412b8be2884b0264036842519e60bb41f68ff7011a45ec0e98081000e016c06086e70dd61fec3f586dd09b6174c82f8423084e10a401483b301aa2a0c079854b235e31922e9ccf3194e2a4c66544db858e0fb212bc08d04ad109603683ed0132074c040866b0cda0d8426d842501b2320a212c2eb1fee45ec02d80c10dce1fec3698897058f0234003825781ea1b1421340998132095c6048cb484af01b404c8cf322f6074c0408257058e0b7c17a909d194233142a580e104e629c467342c784ae0fb4046866d058d095e65a809987da0234036917b03a6020402d86790cea109416f8423084e10a401a80210766026460482f7186e32dc658803f07f2038412b80c1011e1b9c16c87fb0dba1dc404b83df17d2148c127409987da02342128427006a0b7c33685d305ea0a7404c8be3a0be2a3a04cc2a100da0fb47fb917b03a6020402d866b0cda030437387fb0da6225c34c905f154e020402d80c10dce1fec36e808d084610a40bb8099221e2fac2a58486912f016c6578d0f19ae3404139803f07f201d22e9c06d1986174c06c8256884b0fb4046806d22f6074c040805b0fbe10940338c09186e31040608cb72136109a3efc08d000e) (q (ReplayFast.packedGroup 6 0xc4e06f80d906252216303860f07c215d400880070cd631846248c5d0fbe03d434c854b01160bd447980d4842719e433b866d04251f7e00891a084af00440c7800718c2095c88e477584aa0d42397c05b026a310a26dc255227510760ea8c4318760fb62d28c2c862731ec83f8c00854f0bbc64c4213811241cc0c98025020e035407480f1038505ce3ba86d2815f0044003866d18a232d404490bd032501b60ea81d9187a095462e4011842601b400880d9015e05cc5fa8cf320be33ac2d289a5042602bc679806d002203645fa905f19d616940378ae485133284679860f0c0e15d4674854b16bd05ce336806d02e6084e036801101c202bc06f866b05122a0c6628cd704263342144c00700da004406c80af01be29c45f1828900ce302417b8bfb19790a2600880d917ce037c53880af14d6001c036866b02f6300c0348c2704271a644d4801100da19ac0378aea82f7183c303866b07c2152c2ba88cf16c61a6461340af8022038403680070cda10440578cc502e70d844c1801100da19b40378a72820333342228cd080230044080806d0cf219ac339866d02e6084c8bd817902f60d845448a8d0b9e348c36683ad18f608ee1ca8a6882f70044109917b225233cc6778ff7089605ea109c28d0022001c335821322a62362109c007217e08ec336806d02e60d841098cab04e6260a11dc011042643ec139817306c219b403689828427040466281730022001c10990b7088a31fa109c011020211243ef8cd082e70044080806d000e05cc8bd81790302112c22390bf2165060633c866b0ce633cc6618d2301162b043668caf075a31ec1398395131905e685c8cd682e7004407f8cb502e644442228099197905ce22482a707da32f2057ccb105fa08ea008c179020201b4040805b17420044604919b01821ba43fe87030e561e140b981810512084c6798ce91fee33ac20b85a5231e10740098015085205fc145819505420a945fa80eb015d0a260c081731742020402d817902020044604919b01821ba43fe87850dce1fec36e806d051233cc5d48ceb011a417c26d8bf4851330c40c0421386c22e8a0c0c1730022302403680070cd6330c65a8cb3030230a20c1c0670e5d06060088007181219ac1a084e922d505ce1468011974205e4036808100b605cc14280c10dce1ba43fd87fd0da61c0c3958785042606040088ce919e63fdc6758bf1231d004603682851742020433683611512060c0088289054a43cc18990fd195d0c4e5d0808100da0d840c1800300b609cc038418184262e84040805b02e60a140bc810100da001c0c08ce9194232d40348ff7047609cc67580c907e2030437487fd0f0a15045d39052830305cc0368181195e0264639418184262e84040805b02e60a1406086e70ff61cf40bc806d0cd609cc44281810d8203442a08897135219b42e58a8907120c4a44bc3f11a1d2216109817302f2040403680070cf219ac3398301198632e4034809918361a6446e80d501e60eb48418c668303022c0bc866d0301084e0b98ba1050a181c30783e10aea01b4468810107c2020402d80c10dce1fec36988968303084c14f417397420404040866b02e630745b7818118d232820c0c08100b6030437487fd0e561c0c0bc810100da19b41b0888503060604008819505120a8415282a317d219ac6324c1d983a03fc65a4c1d974205cc0bc82e501fe444464c808100b6030437487fd0f0a0404036866b0bba175c0648221174f115400a906082e705cc0808b6f02f201b4040805b0cda030437487fd0e061cac5d38ca106c222140c181810022065414482a1054a0a8c5f4cbeb21be31f25d3c6eb0fd61c8c02d866b04e644ca0b9c17901fe05cc65a81d1232e30da1dec42908a9084e1098c6e82f304040bc8cc519ae01b404c8be919a105e61468101198a07445d3806d0102016c330866b0cda02d406086e90ffa1c0c0bc90b701fe02646589041183a33420bcc101198a0744036808101fe32c4820817903060ff407d80fd077931fe85f8cd098532fa46144c7397d232aa637c08100b6030437587eb0e4609cc12d4be98cd62fa2634c21918cb08842eb4c3186c230c2631c6990a962d8a0bcc08100b604045b780c10dd21ff438186e70ff61b4c141806d208205e261bc0810cd63264139913117ed30c60368ba38cda2a2a468c66b16da2d942e58b60877b30bc6678141181d040603680070cd604040338c0905ee0ef45d19115186233cc07a80d511ba173c4684c31a2f630c25d1c2f707c2095c20886c8877b0ef45d0c1d117462e840e943bd877a040417b8c0900ce01b4003911518c630dc6328bfa98c733cc07a825718c60352632c66d18c92fee3358cc3196a1a6407a88dd01a91226335866d06c21a6454643bf8182306437443bd82020bdc604806d0102001c02d911517f6030437487fd0f0a12241de808100b6040460482f7222a2fec060806700da001c33683bf18cb0d844428942891332d46798257175233aa1dfc10105ee302403680070cc219ac33683bf174a1a6412b8a8d16d212242428cbb06be168e2d1859d1f81318e20b8cea986f3024618c06d000e19ac614c4e9183719b46848cbd1a463fdc1b0916f1a250ef637487fd0f0a040460480070cd613a403680811a4632f41de8ba91a25301660281f097530ee48c741d383a2) (ReplayFast.packedGroup 6 0x4e0098411032642fc0e94103800e2f141f08069213a01ec026804b0efa445c4ac4101809601ea04cc35f09721a542d140138c26181c009835080db1a5c1ae84b48027004c20881930202050c00984110326040c85f83e1020201b40bd8ceb18da427467985a521a202644ac819917e905ee85f83e10326425c0bd8181195231d4859805f22f62a84060809901b62ff20c0c361217e19b422385a5111a2a2425b821f18ee1ff437480c101b602645ff417b86c242fc1f0866d18f6103c8688099126205e60cc8c00820704040a186070c1e15d408086790cee19b40bc8ceb194233a467981030a96169454c8177219e25820bcc66b06c205e468b8a790d3206020bcc0650cd613a41b0866b0cda05e42d28aa30d320b1a0bcc6070c1e15d40768d0f1a4612dc0bc817a83274654188418f829233720bdc66d06c212245438caf0a8e349a0bcc593208a01ea080c0070cda2f145e88bd906c2169454490bf1f41004e0038bbf028632ec2088cc3088e326402f8007177e312c036909718ce004c06080db17da026602580ed00ca01ea009c66b09d21bb43ee87b10dd21ff43818cc3088e001c5df80ed193232d465e84b70de205fc0bd80131a0501b603682eb05d23282036c2a71969004617c8320800f0044003866d00da3144044819300664504008806d031e02646508c09196a16941468cf2815f016c0bc80c08133004403691470132075c0e48bab19dd0266057806d198a0044628866d0112001c0c98107182a1cbc87586d30ff61b9c171808500b619ac060844511b101b60578011000e19ac03680991812084c146874f1fee023400880070cda225c04680070cda040411081930066109a110c011000e19ac612848b09d23172080c01100b60954626909718c2038422580c10dce1fec369916681330044003866b0e9e02bc05a806d1fee10340088099216e315c65380e104aa09cc3934099815e01b430986070eea02d404c840d0022016c6308c4d1892438c22580e104e6314c1fc8bf70d76003412e40999fee0044003805b0cd6107c82e8033207e314c6268c571892312c01f83f901c209cc03a86d30ff61c7c899406d8022063c036809918121f7c12a841d00da026460487df0cda0224003819301ee02bc39782551882016c3358101187632ec0418179018245ec0c0c4e91a2505e602d86c2820301b404c8c090fbe19b404480070326041c07b8033015e1cbc12a8011031e095c620810100b619ac042817901821114223905482f300440c78c0900b61bac3f586fb02f2169488541798dce1fec369806700b6308c687803b00e209fc693856307dd026600880070cd61d3c057806d02020a141f6872f04aa026446e90b6813301b414280af07da00440c78099050608840bc8445088e10540c04221a24e0a84042866d0112001c0c980f720e60654397825500b6030437386eb0ff61fac36e86d30df60c4c1108c0b01262fac03882bf2235088604282208627016c09a8c2e81331bf404c831287db00440038c61189a31646248085088e2214070805b01821b9c3fd86d304e60384008805b00e200fc629410180da0404604809907d91a4e1ca81ec87db1f7c12a8011031e1c8c1f690c90b4a1a4a1f6c3ed18851c8e61d848b1a25095e6668cb10b4a335a080c06d015e136c0804221854209cc02d830e82030f84303860f0aea00446308c490a96004462682730cd6026462e8699136901b614688cf000e19ac27480af04ae01b404480070e5e19b40c98025222a0bf401980b500b6040464d8c99194e302c655808307e643ec2ad80c1195a1b9c13f906c820302bc12b806d01120954003872f0cda064c012911505fa00cc05a810104e61c8c39383f3044241a461d4727a0d230e2110c2190106016c2a08221218211143938c3d0f6642a2080c0af199a332c042810107e51c8e8348c2c820332c40808219044101b605a8011000e19ac62c8c4909d2004407f8c4b0432021462680e10cd601b462e90ad18c912d625a8fc084af0a3412b8255119e02bc39780b5222a0bf43918ccd11bb32a461d88d184e641a2467c011000e2216335874f89d201b2397c00701be038485d8a8e8e470ee42218085016a001c12a805b01821b9c37486eb0ff61ff43f586d30d7a1c8c397874f21f230aa3a7c66d0112001c0c9810701ee016c10c80170076303c13990568e5f19b404480070326041c6588c0d21d6326212bc01118b20a340578011189a001c33584e900223124139911505fa312c10c8443010a0b94070805b0cd601b43a7421396de466c65840af8022063c003866d0822084c6288cf30112064c0198acf042602bc17a8cb484271044003872f18120bdc10982568e5f0044003866d110a1cbc0468ff7112f109c62b803303251cbe20886130c0e1dd444b46fd8cda0224003819301ee0954008818f00b6021422385a5185a04d437e87dd0dda030406f80d918ce41fc5f64313802201b43368089000e064c07b825500b6330c691872f010645ec37e87dd0dda0c4c06048978022001c3358c6118921f7c4e690bf188e3174137869913752216003866b09d2181c208860f07c215d41428011000e016c335806d110a1034046842700660ecc81f8c5318c2317487183f908961a641f488f50ef21fac37580c101b2417c5f248858c0e104430987751109))))) (q (q (q (ReplayFast.packedGroup 6 0x1b40ad8bd1178a02140ed9073034e065483f8255000e19ac5e08bb722122ec45d982e500ba0754020807b01261b7c3fe86e9018211143668bd480f7001c15082a5224e2efa036c01302de001c0c0806d228e2f140aa816119da01ec0f1848119dd01ee0098007178a040c0338679053501b60098255000e01b45e88c3b02c2344403d81e30902344a03dcd1104aa30ec24090bf1a2501b611d81811812084c03386730cf20eb4009806d0206055416380c700f50b1e009823b0ce619e41d68c09042601b40818067053719dc83981c301ca01ea036c08504aa001c5e090f1176e2eec02e81d5072a01b45d980f90536078c5ea844521450a6e0038255176e0174042866b20e606540f6871d0fba1bb4060844509d22f52036c007177e2f045cf86790cc219ac33a866d223e041c5d882d9207e0a9489e89d303c6276c4e585a10b4e01b45ea413581f204d211dc01304aa184c303823b06950a3616d828981d20c8211dc18105ee079e07a81d386a60c820c9c08903c6250a0c7c0071785060626d80128207013404486790cee19b48ab409984863ef2009c0131812026462c81930d8a315c22183b90302040c604909718a231140e586c518ae018462582eb189a038c06086eb0fd61bec3bc86e70ff61c5c1ca86730cf20eb417f80071772019c309860703a6088c0c7826b069615040f8814b07d2127462d41d3989a0bfc6048c4b0cf219d462382d5054625bc2ec827b0aba317a0c7c6c518ae01840038bb902aa052489241818132004c6048411032502660c08cd9030208ec04c41818132184c303818100263024146800717a2074c5ec41818286056c1a5410183ba035204cc09919d6004c6048cb5051a33cc2d28007178a19e433b866d153e2d940bb8cd9058e259204cc6730cf2063c1d68013181219b404c8ccd18ea32ec1ca81e68133004c0c786730cf20eb40c0829b01320d8414480ef00ce01ea04cc0ef0ce619e41d68c0900ce32c46618c67072a04046338ba50cf219dc330866b0cda06fc04c8bec85370a3400942898cee19d4336804d00961df488b8441126224cc209892e830330240038bc1051a06020c7c013000e063c1448bc4831f004c003818f05122f420c7c29b0026063c144c0ed05ee0a220c7c00717b2001c604818e8537004c17b911485130c8433c867301ff0d4c1d54013802603fc081cc4f000e056c5dc40138026184c303835103ca42fa05ac08b1f7d004e00980ff18a2312405a8c4d188a038c62c80850396017c62e90ad01821b9c3fd873d230a001c5dc80ef04da43b207fc10301fe336411dc00702b62f1207fc103002633ac0408c6d038e03fc894823b198a31b40718ca100be0b8c67986730cf20eb4336828901160c0414d829f054208948a8830e8603034c85f428981c6017c17180c10dd21ff43958cb50432169414587f1136d08ee6798ceb000e2f1467784b7082e08ec07780630cf219d433690a700f6007c02582dd053908ee0038bc519d633bc25b80ef19e6105c63681c7010233140718ca100be0b8c89480c10dda1f743af86e90ffa1e143958063196a0c048d480d481ff08ec07f425785fa178211dc66b233e42fa07fccef096e03fc65a8007178a03bc33c86750cda2a2c5b2828713ee429c16a421f89723f020e9c007031f19b449b8bbe82072ad40e986130c0e468c00980070206063a0f3c36114d9074e009866b03ce13a4081c6730cf2004c1d6810303a6001c3358bd917763e845ea83950d322af204cc199127224b449f80991275079e003818f83a62f020c0c0070cda2f645df8bbb0b4a0d84212410381fe19ac8cf8ab50cd613a408141798dda0302081c6730cf2004c1d681d3020505d60a483508207001c3368bbf17822eec7d083610475004e30986070cda004c06580d3038a040c6288c591892021402f82ef22ee064c63089cd02ea0a6c2238c4717ca0a84021817902f6036c62281dd06a105e62168c528207004c06980cb000e19b40bc8bc5020632d412b829e820705e410f912919e60a140098ca1227e33ac0038bc50302071406380cf0b4a040c0c791990202017c0038bc501022fd406d80c10dd21ff4395807b0516013c1548c88831f001c5e281e702b63362081c0c703ba079408141798c26181c1a88179000e063c5e841798c26181c1a8821f03020f8400980d3019619b40ee81e505124344188801f00960a7c0bc4311818e033c03d41798cda0c441b0831318361224498817918f50c4e33684b7081e31dc5ff85a5033224ca188ccc317da319c2a48cbc8513001c33c867717b23e845ea8bbb09122efc0ba81bf0a922ec210fd177002506060408013038a430c20886c9050a06046758ca119e633a489f83b9043e30cc07e82890b4a32d45f189cd1912010c00b86bd0ffa1ba4060848b01b61a7a144c607194210446798ce90a96001c5e2860f0aea19e433b866d05122a6425b817719de258466c81df058f05540de421f994210446798ce90a96181c30785750cf219dc09981dd236e31b425b82890b4a32d45f18175033206fc4ab41818c0e184c1a880130822184c30381e50302087a153c0ed01a9095e0768221804e007c03d40138cda004c04582f5053e009c4a1421f8c0e183c2ba80070cd62ef45ec8bcd1f42318c5ea41d3a276184c303818182920d220bdd0d5012d) (ReplayFast.packedGroup 6 0x1e544094bb1898a11d25d5c70f0f6d2ea655a8474974f03ac22b4ba586b217625d1c3c105352e7e3ab87d696df03ac0564b5f8e4e1bb2572c4d509dd2b3e2da89b495831e4c3e1852b0bea11b2261c4d909852af6374871f0b5d2ad630a8536951f126c547846e955f081c1d54aab8e261bb2551c79309ae2a863db84ec9533135425f4a8f8e4e2a1e3fb901a950718b480d4a798a3a146c01b4a73894a11bc08b81c303d213ca102c37d0d1d07de10281f701a9068e08e81a294e3126c4d44a6b8e3e1ba2534c6710bce406a4edd1590c91274e38187aa939b0c9c1b549cb844a0a624dac085010624fa4d4d15920352696040807f03d606824c6c6c9130725843d4496783d20eaa4b0d149203524fe28885ae9277117c260477b80be1dec863905b1273432c006825c926f0074125417380aa094203ac3e902e601d2497c0f301a904d6020805d01b624b409a90930db924b60ce809291eb0b941ca838a91e7189c128448d85ca0e5424648dd81ba10b4022817a91b313240e148cf912e3d342018f48912f0fe41fe8f4a911b012c055488585f2176a407c5c508811f9e04987e703dd202e1ca81cb074d20260ea90fe8ad303d418e45658aca15a430d4807899a1a3a1e2c33f068a0e961e283c30c350e7e180906b04b506d683590fe836706d40d983a5073e1a3a0d9c1b30a060c8c053845685af0b3416b47638ec61ea425d47bb842a1eec8c44805873a1a3a401c7470129200617c83188ffb0be418e47fb89d6138a080c06502011fce07a83208fe30bb486547eb89961a3a0ddc2cb03751fa60f780950fcf414438c47e38dea1b823f0d10503dd1e8e88186f50f4601ca3efc03900e11f7619383648fb303bc7ec47d38ece0e5a3e7d07d09b906ee07381ba85a30b44167868e8f9b1d3c83a47c789ee11623e2c46b02411ef6013824a86c70d8c7e047bb8da641f412d42d7887e02b2169c2d70d160b4a3d9d01509751ec637090a121fd1eb607580a88f47126409047a18ce21d141cc479980e2419c36b478f8d563f523c6c6d3212643fa3c5c6ed0eb71cdc27641bb88b206ec22a434fa1b61d6a1a3c3470c1a0d3a3c2d0c507d105ee03f817a8f07017c82946c180be1b023c0c66321c1174617885d08efb036c86b46bb80c21aea394c0830e511de617291848d3b198c34e477595562aba09ac1c902691dce03489428edf072485846ef80fe1bba3b6c055049501d602d807480e3016c038407780b601da039c05b00e501e602d80788b6319942d845af8cca16ba2d5c6650b5516a633285a88987199c26144bf8cce12fa25dc667097514be30f852e8a63187c298425b80be096a04bc07f012d0a2e041828a82ff02040bf43e980c20fa2049c07f0125106e042841a84c3017c130425d80be097212fc05f04bd10660428418812b01fc04a43398c460ce219bc623066d0cee311833a88e31884238446f8c4211ba19ac62306690a3e041828e8c971874325469b8cc61a6a1b2c66906c9130633384c0897b199c25e436b8cd20daa1b4c66906d10d9e33483668c9f1874327446d8c4211b2295c61f0a5514b630f852c8ec71fcc3f347618fe61f323afc7f30f411d5e3f987c48dd7200c375473390061cca387c8030e1d005e3f580168deb1fac37a474f8ff646d235cc7fb0d711d363fd87828e8b1dbc3b6473f8ede1d5a39ec76f0e991cee3b7873a8e2b1dbc38a47378f7a1eea397c7bd0f591cae3de87a28e4f1ef43cc47238f7a1e3a389c7bd0e251c7e3f087d88e3b1f843e747038fc21e32380c7e10f011bf63f087c68d7f203c35f46fb901e1f4a37bc7dd0e391af63fe86bc8de31ff43b94671901619c2376c8090ce11bae40086708dd3201c33846e7900a19c22fdc7e90bf51afe3f185fa802f1afc00b46bd8d7a005a35cc6b9002d0e9e06f805b074d1b7e1b081d105d60e2a26ec05f09b91b5e07e805d210105f60e3817c8d9b188c89646c98cce1bda362c663225d1b0e04590088d53022c80246a78c4a3ff232fc6250cbd1a963128fde8d4703bc22c40b1810e02c2056c087015914e6313853884d7019c135429f81160a7a14bc08b052d0a660458298853b022c14e46a18cd61aa234fc66b0d4d1a5e33586a286e719b41b946958cd61a8232ec66b0d49195e312865688ef18a423b40ab810e02aa054c087015114de31385368a7f189c29f453b8c4e14ea29ec6270a7911f6314847c88f318a423c44758c5211d223dc62908f5196631286588cb7189432e45d98c4a196a1bcc66d06f10dd6336837486e319b41b845a781123ea20c6c0890319062e044818a832302240c843f180d20fc22d1c40d00251526003910089b703bc85344b9800e2f6225ac00717a112260038bcc884f001c5e44425800e2f0220fc007177d10760038bbc882f001c5dd4415800e2eda207c00717610fce0038bb887df001c5e243ed8d5a1a3a1f0c5c10d1d0ebe28d83ca874f259c038417d810203ec0cb817c86bf1f8439b435d8dae1fac39f91848627038487541bb887e140a0dcc1bb0d1a06e2188c5c505a90c3e35a83811f650c060e8805f0e890b1e27e8fe0853701a41f94255a1421d7211dc1df09cd084e0798454830342a4081c7b30ec103061d78681074d01ee3b1878a80db1fec3804013802601b48b4404380fe03741568043012501b611d8013000e)) (q (ReplayFast.packedGroup 6 0x46240388f0304e61db40b988cf0b8639ac34748c780ca01a474984fd1dae072406f80671e4e034436c86f703e20e4c3f9876f1e9905ae6558d19009213fc27e806500c6231c0b547bb84de1eea463c049080632ac68c84ff09fa13d427d800701a2031403484551d9e33d446388cf0fe60e761ce8fd70639231e03480651d16019c3b78f2090a7128424c88c6909f0c0c1398cd089ff01a47c684031f0913ee06880690d6a13fc42784fb1989213e35a80d107fa13ec66444ff89fe0fe41fe84fb1f1113fe034806709fe13ec79444ff85c609cc66180e100d2213c3b784fe909f101c42781d520d1213e35886ad10a620344274cc380d2019427d8e9489ff3e3427f8ed6901b2034326404999563464661806500c613f40b580c5009211525e9c37d031520e66f283f51bbd01266558cb11a32330c024806900c62f4c5e583f5178d01266d6842909fa13ec27a8d4d01a20314034806500c6016401388391bc235846c18d951bba07240248dc70d1e348c2e2843f1bce0c7414c8d3d088637146a080db1a5e05ea6e3c0631b2a019c6d480d11cd638646e248399b5a3534068806900c6371c6c988391f9a399c6e08e6b873a1fca733c06700d2018c6d28e1984da212241cc06300d2364c0338da501a2031401385c5087e0c7414c8d391b8234bc13688389b8f019403183f50906356a653c26d194d36b627d84f51a9a00a400c80270eda23cc1688d67a0ba203a32bc6390cad353606790be9a83019c03182e305c2366a697c2a5055a362268cccab1962018c68c84f702b2374a68fc0d1018a0c722d1c063005241742d184b4996b190465a4d19995632c468f8d189a47031421b84549a3f0fe403484f71a3d34666558cb109ee346268fc1591ed934660ac8f629a2f11542e085989a2717b419b4cb180c601a46588e6b00ca344c6554cb1995632c41fc8e6700ca018c689c4f709fa059210ec0c508a9086e10e821b0d7d32c603180651a7e35146588d4102be120c6a54cb180c6353403281e902ca13dc0318cb11a9934462758caa9a1f14442da852c9a1b009400c84cb099e04c265dccbb1b5934262cc85970a3214f2683c0d1018a16642e1831c8efb02043be4d0385de41a2680d03306751f8e0ce87e299fb33f474b819b1c4133f60ce81971c3133ee265847a99ef18b434d4cf3871240da677c7ef19db40cc19a4ceb84861b3262ccc590c9d33a66748d2f0336359a674c19d032e34b23f1c0950fc60482601c793180501d600a800500e91a9e31c86a699cf07a40b14cdd88ba40c266cc5c31fd9318631e835518c1335e2e1868e99ab11742364cd180d2019c0318da5199f3b8413c8f0a999b09b41378dc49997313c19a4cc98fe63d4a662c7f31e9d330e034806500c637a46b184831bc5150e6618f2f1e52150c7984cc399863e442a28f929987151c2a58f9a99833db42a58f78997b1d1440b4cbb84da371a5e1c385178532e613a8d8a996f03440628320996b019c032832b06a132ce139826f1dd932c606784e2995f01a40318dcd04de3bf2656c2731e8532ae0628458995300a421a842098631a1c61848f5839623d2653c2e30f051aee35d825c99470a7c14c8ca18656326e1be837285e30bc412e4479804200a401780351f4611e264cc6410d2d325e17380dd2195324e1bf8fc699230f2430d4c8f85d20982644c0e51fb1320e1c281bf11b2041c81e4c7f8e3e1eaa63ec37b17891e96033826b005a03520d0c7a5034131ee336837b0d1d31b62dd8c6c98ef1ad47f54c758c7a164c32b4c7387ae30f6288852a8bd717ac2f68c3c98df190461b4c6d87aa160c2954c698c5a1922560c3d71581319e26a84ba98cb0e142e280a705b1312e3118c4a98c7367c78983f91e293186359865898bf1acc25785d898bb18e462dc4b10bb1310e2db8c4297cb2f942774c598fde40cc8a14c57866e1cf43fc901a98a7021c04582d905a6170c6154c518a5a313e37e8748989b402c3664c4b9fce1b32437c7ef20661b32421c86f047a0914421486f907a08fc4374c498a2214b2623c4130975311622f846e988714441438c41882616ba61ec46f066e30ee39e879a9873006c016824a986f1abc32e45538aa6186a619c381010e006c045802d1fda30c647982da985f1ba437e852a985b0b6406680c3064130ae00d802d04a130a653585aa984f23ec2dc885e984b0c9c80e4c2389aa12f260ec1ff0755306e0438089099208040df46cf8d9e11ba60ac0cd01860c725afcb5f08d9303e17d822b04d530363c6918a98170bdc60042b18bd217d424742338c4640cc37582b1067508c611882330c3530263d38c038f6e13ba600c22304d52ffe5b7838501552ff604284450e9d2fee13f8f1c97ef0bbc0ec90ca97eb03740718d2e97e303c40ef80d497db0bd418e480d901a1fb25f5cfbb0c9514c6288853097d3453425e4be7896e1062383c7070dc602525f2c7370dd91f1602387c48de7100c23586f300e52f8e07c80fd1be11bce379812097b3044c81e4bd58a3e2f46321861a813f0c5c1c085c5013e0b625e6c53d0b82170c0584bc98b560c8e141837086370c8c064831a8ed3402c3b44bc586560dc25e1c4cf014e070a5e0ca6312fa161452a4bbf841a0eaa5dec50f0a592eee22e849708dd2ece22e8bb2977313bc5dbc73710292ece24b86c508de) (q (ReplayFast.packedGroup 6 0x24a166c21b08160124166806900ce01940af88cf079a3a4c79380f906261b4c84988091efd0f36034806700ca100c7458f2101f20c4c369909300d2019474588091ef50e2e16287bc859b0e8465b4281880a33d210dc40b009201a410d8ec510523b041408d1f059a0e2c0628019015601a463880630912201426484528717347c166806918e2018c244843d10090a0603480651cf203e40338ebb00760164710807f01b20a041c586e10126025415087bd1d6a462410a86d5079a1af21c5c06900ca39e407c90a10e550a060348e2101b2019473c80f900ce3aec01d80d1019e0314012819519fa062c1ad8ecd03aa0bbc40490690dfe09bc0818eb507160e4c18c82a105763af403380691d76086417480d900fe0164140872d0e62005c37286ef079b0f347674829809201a4032821b1cf203e40338ebb08160c4c36990930e572024766448f8c62123c3958a869033012408b806500c6058a3d1c0cf018a009400c81ad17a602a210dc21b0392019403481cd1d2a01240318117195613dc0b2421b818a086c22c43cf84de3bca10dc40b0092037c01d8117018a0064664871b220601c410d8c17079e2ffc41980d1018a01a400c802717860c74125884e879f305c88180df007601a4031848900ce01941e78e81194a03e43d184931e4d0f3e06f806900c6122408b806523120f3c0b284938a0223421e7c0690032009c4798c8c8437102c02480df00761c6c88180710e32414408b806900ce0194031805910a6236462a881902ca125425684b1105220dc310845d0c62162432487f50fda1c043ce840909260f4c1e780f9112e1af47138bf90435214e205804901be00ec38d91030e3241440628caf10a633461de8094909f213c66891891de51ef600c87bc99b70e8c18c48538d1a1a1c345806900c6122406880671c72389c18988531c6932be06880cf018a01a40338025032a067467e8e2703160c4c1bd837d195d3326275840b01be31540f74caf863238d262ac0cf032a009403480490816305c0c68cfc982f065c0ca80cf018a009400c80ab098e10e460b818d00d2018c2448c551d5a23442018eb0982f03140ca80190152065c06f803b019e01a4033806500b2009416082cf06fa062c7578e9b1d463ab474f8e75076e462407c88fd0da9225e0ce889691fb020c10c86bc912f036c04a48498dea1c123f4c19d0fd1102e6558049022e102c44b84b100d2018c6f288fd0b12212244bc89700c601940b2440b8092018c0328cab112e045c20581648fc7010406d87e2881715dc03180691b9a125432a840b0e021fd432788fc912f018c03480651aba13f42838de3090237820ebc53702a3185423d404983ae01240a8806300d23734032848b1ab105460eb815100d2018c44b81591a91234628288d10d1d225e0a881d7112e0122468c0c5087e11523f0c06500c610545da8d5b07ee359428085050caa1f8244bc06500c6122c0ac8d3e90a70e8c3f941d782a201a40338cc903ae3c540ac8e548fc3345c34741d79a3200fc664800702a2012403481d7195613ac28085070a0a214c0e688971cba336c34787e1004a006425681308fc3037c00c8027032a0e143f0824b195d225e280806900ca05647258897182e001c1d18d3c912f01a40328e4b112e037c06887f311a2396269ec76f1cb1214e0348e4f02b23b123f0c7e100e1075e68c8405199205440eb885300d239b432a8d1683af346401f8cc902a2012406880c500d2019402c80271d0e348c69781d708aa3da476284290b8a10fc22280df053238e479b82e902f60a9418e8f429a2f031468b4d2f8a0e32aa68cc06919923d740a881591cc5343628c85369a0b1fd43274cc987f201240a8848b00ca3a140ac8e48998b019403181cd03ae3542402ccb707470e8c402489780ce01a472a82ef1cc1214e0ac81508edb0dfc0c644fb8e7a0cea0a8c15109f601a403188530eda3732429c3fd112d13ee0a8806900c637447b583f91ec105460a88025003213ec26484c510a604c46624cb18c62406a429c025003204c4034806310a635242018e6290a70ff465844fb82a20314032806308a6132c26784fb198a214c0b283591fb5331603480631a9639a41fc8e6489f705440628d0d08a5054603284fb02a20fe41fe8e8d0092122c0a8c04900d2019c03281511e4e1204740415189f601a403281511d26100c7454151809205440348cc509023d32662c2e309f609cc070804903ae41a2661c64b206a0cda27dc04900d2019403184fb1bc2122c6b044fb89f601221fdc3fb0802376a27dc06900ca018c23f84811ab90546034806302a213ec6a48d4b19630fd46a344fb82a213ec1fc83fd1cc913ee068806900ca018c72e8fd102c90546034806302a213ec6e68dd1112f0fd46e544fb80d213ec7b5876d88063d7227dc3f907fa3d820a8c04902a20e8c65b439d873a3e0c2038f86873b100c2028f8e82d70fe41ff83fd1f15054626881510a1632aa024ccab1a3201240b5876d07f20ff444b84fb000e33e406880c51ec21fcc1ce8454912f13d47c4476d996232ac68c804902d60ff41fc806700ca1db47688e8d1e461dbc44b48c784321e0a3b6c4fd02a23dca27fc2e921b105ae0248d1900d205ac6558cb109fe13f476b80df1a0a019c7938f6b09ea13ec0038d1101a2009c7c1803f118e) (ReplayFast.packedGroup 6 0x2d1a68fc5131579346668087ee9a2f117c6334d1188be24ec80b846c92b304744ac4d0789aa203267ec769073502662c28098995f11746574cf5a02a1ed266dc02104a12a3e22e8a8e999f0f942a64cc9844a14f2663cbb90d8933161eb8ffa8dcb125c08e81eb0dca2eea65bc133092132be08e8a8f8c622a3a654c2490a79329e8a4864c994b25a408e8b50992f402c19b4c8f8c3a18845204c8d846e0cea644c6eb0fde193255ec6651579320e1a9834698e7198c37587ef18d131c625184a515f1317e17a832098ab187c5da4c3583d6067a618c22b05f60a7a60bc11d03d639325ffc6390cb92fe60f58acc97ef25942da895e97eb16d45a14bb58cca16d45da4bd388de2f3e2fc8336976b144455e4baf8cc618b44d44b95a2b2193a543c631135128663348665143129ae331866514c126d624f89a8900b29542da8a5c8b47168c40249398992320a3f3c0db0fcd12d606d84b4925b1a0c618492580fe325a48ec05f17ed1cc61759170873f0bbc1cf439d8b6a1cc20b5c16b0739245e2da8c72921f03d422a4909808224b2261c46109851ca617587288ef3038c3bc469d8c3a1a72483c1e30319225e02088968a6316d429848fd86b2317a16bc0eb05ad1bbe06c86ee91e70dec1b948d18cda0644446c03310a74174009484f8d5e326232bc6ab0cad212e0f185a6906f1aac80c48338a9601d2414c5f50981207604080831399206647c881910e9206e17e80d49033188c40c86650b662174374807f01060d7c15b823d1095206633285b30b86239c53589b490130c0c1d647fb848a0ada3f4c47b0fc3045c19d47bd86560d223d8c57b047e16f45de46bb85fa176a03ac0750d751e8e10c8c8e8f131ab432e473187b214c2396c72d170a16ec591472d8b6e16d458d472b898a11da354c6370c6218d45ca44938c8614642b74415823a2eca205c04b19110f3e10a82ef04b50f36072888c8627148401b42f18ab60a6a168c22b0d510a5e6678273079d086e10d8297122e090c48e4297847a08fc492421b920e243c122890882d307fc1c186af075501662dd852a8033152c17840078032001c10d806500b20ff41fc8e8c80b301940318d6107ea356a024c4cf03850066655800702d2086c024801907f2016414b803b09ee141c275806500c6105406284931cee3a3c70880df039a0ef43f4429780ca30d202cc3f909ee141c0328059052e0734747429780ca39da02cc3f90a0e019402c8e76843b1b4c038405987fe0fe427b806700ca016406f821d1d1e39fc7488e1108920b443d18e831ce60b8c1898081209d087606f803b09d61fa4214821c803313dc283806500c6001c20a8169043601245da8d511ac63314395831f00320a5c1e68d2a803311240328063018a00645ff87a31ab610a421c8d4f076a357c07d8197096e10643c4817e879b01940318007043605a4395850709ee358c66284491aa2140427580490082036c0ce83cd1aca102c15087e68817018c003806500ce355410d854708922ed420a816901a203143de8d530816336c6ab43cd80c601940338d5500b20b446ab82e321d241441e680931aa60a843de472b8d161f8237cc45f08d91b963c987b709e51af634d8fad203512d602087e88817085465343e389ee138a003c007005241721b6c459063f14041b640078436102c00384b5063e05a40af804901f2019c03180590dca110c1dc83e31b4635f46df82e30392038c85143e381f2019c0318059008e0f8c6b98d771af60b8c0ea880921461be45fa86bd11fa08546ba91191ae10f8e02380f900ce018c02c81c907c636f46ce880905de1be485186bd11fa036c10a8db11a6e44646c543e38392033c033806300b2038c3958da1072a0b941f1848b03e21fec6d5472b81c6072407c805905c6428a372c06700c601646c08da71b8637640e480e305c60e541f18d1103e11b86125853c896b018c01480850dc2417425a46e18dc20a5c04280c500c61b9421c8bcf09261162372c297018a018c229881b095a124c40e83d3178d1b8614b808500fe03140318baf081e34ec6548d2308b20db6282868e852f020403f808301a2033c0318025004e1b846968d3506da0a5c1c2818a8dc3020404280c500c600643d18bff087235ba1f1c71707c61d3a18fc007081605a410d804900c60b44370815f018a115422c8d1f0a0214142e2831e8dc32f5c1fb8bc6863f168c06880cf018a018c01283a30d1e0c7c1c282cb06fa062c674883285a3168c06880c50caa1fcc68384590b320c74280862718ed001e003821b07f2102c0b4815f018a122c3e38ed2800f102c06280070a021162003c21b07f2012420580c500b21b94370845901be03e406884eb09ee141400381c901f21cac850871b03de07c40ce83930fe638ca003c4eb0392037c00380d1018a006439590a10abe1c6c36c81ef03e246240ca839301520c8466382d11de11cae24588091ef91b9610d83f91956102c27b821b00ce122c79246e18392037c189827305c61b4c881907d07ca0f8c49c440b8092045c032806302ca32ac27e840b04360fe41fe848b1f11102e20584830435102e024811700ca018c0b2821b018a116403184fd091637a2166c04101f207243d8889682d32064062919300c6012408b806502d1086e062821b2326012403282cd00c6045c0b443cd855a)))) (q (q (ReplayFast.packedGroup 6 0x40925e4c4d31aea3e724f4cf7b0b6e16e44f44ba98a26172c5e448d391a62ea46138fd499572d942dc89f6984f13342d9862706fe19b43478fc1025e309c6558dc70a7a092c198822506e13f565cb85b914253e867d085b70b7227aa7d0ca0f0b7e2c925d4cba911a63ab67788b6a9753234c3688fa109aa198c311837f0ce21ffc376873d1f56405439b8ba91d5a3eb434d841316522c7c28c858d0a761b2411b816f1fa93ab633186230ffe40547564fd78b1a196a756c4cd06fe2e5c364816f06e618642578474975313341bf85c1088213b424a847508fa18640d5837291a71b447d084cd06fe189c33686451d5a16cc34786b71752234c7e3cf7b0b6e2c3a469c5b3099a234c2204ba98b662ea2756c6d10c46127c5d7420384060eb26b9cead0979234e05185c111a63f1a5d4c4cd06fe2ea264bc49508f92ea626a862d17521fbc81987a71ae612f40b783730c32185c64b4d7388b617e46b946d18da22dfa7eac3731fa70c9419a46d18da22d626e3c4cd0c2a147428d8dc708f5315e11e83348da32de462b86d113fe188c3318b1508261ffc80a8dc28da3188c2e089ff0da13f1e04384cd163231f40d58a6108f60a547d146d18cc62df46868b7509b21b4434d4fc188fa11ec3298ab498af315c4ffc5b913fd06a658c8c7d0352298417a80c0991b136467b4c578cc6188c2668671175e322462b873d092a15dc30a847d0a76045c6464ba9a036192c24a857717513efe7f285729f67189c2e08c929f5b19943ff90150dd21c7c54c8c6702de17d42d7828306e93e867788fa1099a0dfc313866d0d6e1a3c2e084229f530a641b84d739ae611ea7d2c22904953e8621185c118fa29847c9c0c908b13e460b784c09b8711846e14f8d895e3ca25b4c6630cce2da27c5c16f14053a1e3338e869f131d9c1cd4c03892e300a7c3c5191f0b15dc29d4ef186fe0cac31e837105a23bc27c1c5c10a7914ce12285329eff395463e4f7d855a0cea7bdcb230b7e2832726c6ab1c993de60b78b1898af11ec23a8117092a315a7a9cb850b7a28327a7c4951e513d363188e10992f11ec23a8117092a3d342d98c57992e179c2f98c569e9b14f429b82370aee3cba7a5c64d19db3ef43f785f719d93d262f68cca9e6f01440544f318e5e16ec3764f2f9a32193a794c12b08f93c9631187110e2a402c33885f3066d3c0e23084ba9de30d5c3de4ee1848a090c4b84ed389aa1a6a768c37105a20d443de812b1d9b053423e4ec1848a090c4ba4ebd85a20dc264bc61d192d3ad630e89a893b718744ed43399d6a0ce264bce110dce17b464b4ebb847e25ea4eac5b513a93ad608b847a98a3314419d4eb180aa11ea757c7a915323ab60b783729d471894336832b0c7a186a530ca6105313a7e1a987bc9d37188c3754c69a00231a274bc32b06f12fae2da8beb1879393e1818e4e9d2b16f4375496f848a090c4b74cc99fd230f2530c51d19911b2e3108b6914c228445cd8b7b0cce16f412284a50d9539fe39e8e7e9d2716ec748c3d916bd3a3e25183d708d9324e3368c929d1b16e43764e8b82de0a0c7fa469b8b9618cc34d4e8788be2d7a741c23f1f793a068058e7f8bda0cd273cc2451bc5039e07380a893ab16e44ea456f8bfa18042b74e77864a3fd273ace030916382249fc283127d1f2e08e87cb0a6139ce26b869a9cd30f942be84a120361fd438e854c999f144c2e58cce9ccf127c59c4e65989e0cea731c6630c5a38424d1c5851345398639b8e5989ae13b2663c4d7198d2d7e3108b5e9cab0b443de4e4f83d20e6a52dca670b96296a48bc583122d393631c86948163014c0584c91841a142a391c46b0a6110ce1ec85b70c421bb43738bb50e461d5c21982a907390f1e1e38c9089f713ec3384e4b848a0cea4f2c5b513c927062dc85b713812c661bd8a0386560dca4f3ca030b7a16ec4f34a03940616fc58c49e58b7216dc4f24e49894a38d608e8d4e9c4f07ac3d047cb8f921f2c39e87271c4e0ce2719c4a51a9f17ac6a74e278bf211c2479c60d11e5388604782dc933f090c4cf4e198c8219725e7cbcf08e1384631189a89a3f16dc68f4c0389ae300c5dd4de989ae2f926f3c5b50dd5378e33285110b6a377e7f4852c9bb70f1c82e4dd9899611d4231905c840b19b41024ca78192329a6e3c127006d371681a864e9b87136425d47818c6a13643c04dbd976e13b26d6c61d0c3e295a6d5c6ab17fd369e684853e936b18c44da4d8185ea0a7a6bdc03320b935de0698ca69aeb1e9c55049cd82de2732539c4a514e6193a6b9c117066d35c631286b10d1d35be181839a95972b2c80d493f8b6a24fa6b2c1f301a90f261e4905c94e7133c3f787f70f261cdc5394d4b8cca144c31787e51a95358e32086a09ac3407c3ee4d5f8cd230963118c2490530e2432690110fb917968a190350c99178e41485e30bca16bc55ecc7f098120a63ff8abd202a20a26aec63f0ae9345e82e83c90a6d329e14f803520b9260e31684a51306345a409cca71025356e2538af09aaf0d2c6aac1e11aa704340c64d51846e14f26a7d01b17a71fbc819879317a53536079845899df33bc3274c898cc632226a5c7ef0c95351e3f7864e9a271bac37387ef2016344c3254d4183d60692686c58d1a1934fe32a8d789a7b172c57d4d3b83f234b61ac83aa9a57172c5ba4d238b96) (ReplayFast.packedGroup 6 0x2b6421984a50c3e3bc40d48a4517822e52219c96f15b2125c21947718a6211ac19d44338c3e3bc4807837f08661bb43978ef103520dfc195864114063f6c458907f02de053480e824d0636091480b8efe8867403c30f89c91492125c52f8e8d09a610cc393872f17ca415c51b8bbb03d205bc267877092df06a44b785bd13aa275a4b7cad915923bc40d484a506fe065419586411fb622c483f814d068204fc0a4824d063625dc4b78ee31b2a3adc7288eff1dee00ec139880a92ef26fc5108977178218c411f8c489593187c778837f159219942da86ed0e5e280c0b786c915752b660d4837f1ea62ccc501816f0c3e2b62624c6491f763122842cfa72107187c4d44e8b9d163eba840cc8f0e85080e10180d493a70a0c2d7442f93a610ba3d9c7b30f8110ce33284329d77091475d507f86563af43de4be98c6a118426c8be9204541e62098dc29cab0dfc72a4bff8d56138c5ff40a381460122695cd2b16fd41562669054a0eb05bc0de4bb99772408a82ac8fd0c164152839c245060e0ad210fc7ff202a18d4364821f02de0c941b94433882610ca7a9cf530b7216d450250618d922db282ac12b095e11da81bc5110b5540a61ab85d8999319946644ff589460f5c37c4fe98cce19944fa4ccb999631227e3c6670cca2d927e0c6670cca2d6a56cc6ed0e5e2b62688c3c720b9298603480d4927f104c1ec86f91a221e5c0b7871f127e3fd24f3c3d914c127964f289e69f0b0e9414d4de38c3e378a1cec6650c423fa41ce46c38cda1b0a746c6651d192636318898c877f0efc20d4f4f8b9213447264e778c7e1a5a5d7c61d175d323e80a84bc9547128c5518ffa96eb0f4c25190290df12c363338665161906a677881a8967b13446d54b2f86ae1962534c5191483170429b4a3d86ae196a51dc031006a119a469c03511a528e634d8b7493c7198c3328b9a8ee3045c0de46d187a63fea0d4c1a90da21dc464789c11476292436889e3147128ee3688771147629040d48a3714a2323c22f8a5f09a63f1251dc1a90ee21b446478a69147629143688a3d1e9e270451784130dda1cbc7ce46958b921a5251ec6d11e9e28f2534c1a90ee21b446478a3b06fe40da51dc6d1147627044f1ca4520d91dc60d4877116d629a44f186231e9d29a64f18623201e3e84376872f16fa41540b78a338656418a4f1c6d1201e188c7d086ed0e5e2cf45a68b0b08263e723b8c1a90ee23f1c4f18b2f094a3f1c311837f14662f141418a690e7a2d9433287ff0dce26a437d91490bd217b432785ab066a15dc2e48237193219f429f4a339f8e12943118b690dce45248058e771f0a17b43178b630a3228ca7c2cb691c2139de3118fc7175d2cbe3688b3493c72d5c3688b2f0c4641b23b8c1a913c63e1235cc6b90ee20f7a4f1ce7713c528ce3278a3306693d3e333837f0c4e280c0b789e90dda1cbc82b84d11e9e3f0273bc9e920c1278e5bc89e308be199c311837f0dda1cbc58a8f8b1f5d347e2898d1f0d7e0a0c73b506d8c6229c2833c4d10cb9418e1bf83729f0b3e1436889c520c3199c311837f140605bc800c6ed0e5e1b227c2c6d116753b4625d8ed1098128ce11b8f8493c3400480d49c5938a16fc2db89ec938b2c1c2dc89e09383270451989c4a0af117c25e5055962624ec59684131735414e22f8faea09b31f416886411d3d2d5e333866516ad2f46313851917a1260e209898296d319945b44c2394d21cf419a85f30bda26a2589c45f1845278e58985b70b72278a589cb130b7e27f2825c283011e0ada824ccab0dd540d65a585b913dd2cce33386651665356e26785c10042028c8044cb5860e0e5a579c0c308b1298622e8b5e8047022401190348dc31b8424b849f14c12b663648b3491a700c423388d28dc31b846ad8af28dc32cf42508ad8852b02241b941a98b821b440d486e1196a0a52579c49915e50a5626785c106fe402482480870146183414a8370a093133c2e090092092021c05188d3203d298624e8ade852b29840688295203d41261bf86191caa119a0d4c5c103521b8601a80210a361b820d4cfb30d6e133c2e081a92011411e30e86ea9da305bc4794a458cce199452246d19da2371c368503793d228d45238a5d1aea2992368c12b099a40dc23e84950da2298c53589e90c3a1bac3f7864f208b25f42c48a2aa08318745ca50379f661adc2e0837f025607fc02481a986a606a2519c5bf146540d61b9837501160cc2479c4d111e54096044808b06e9407e1bf8331006e39560c38372916319047ed8371028a3952003c0071161407636489f886630cc41998036a033147411a50179d6e0e5477b4feb86ea0dcc045860d1fd54046311901c91e723cc61b500f8cce19945b34a698ff229a2368ced10da1402682e8440a00b03ac22c4ed186fe189c336832b0c82280c1b88185200a0a647688230a00b0cac1b882fd1ffb138c6b14feb8d5e403c1ba8fdf85fa1a5a7edc32b0c823af41a84ed18c32182c266837f1da13f06336832b1ac61904361c3710d86186a7c6c12120c607ba7a7c6191ac60dc417e8f4e9ef71ffc80a8fae9e9f1864305865d06e219f45304d7588263eb2469c6270cda0cc428e861a8da3234c3688a15973216e450a46d191a61b446ba8b6c9b8f13347c64d75899a3d3c1bf86230cce309e3ff9015099a134c3648be502de)) (q (ReplayFast.packedGroup 6 0x321c0df4a5381a641ba49bc031126d294630e8c72949b146c29e4a4b80161d3a4fac9f513910a2e2d2828a90a700d44294a43895a11f2519c6150a7928a66e88f4504e63c62510c349029a0d4250ec3890731285e81086cc941f32d43b486cc94030fdc6f04971850e25c24fec64313e6186a4fdc03b00e5270e4e18d8d19663b7a4fcc23d0d9927d650e828714bd27ce19689f293af18746a549c393ae270a4f9c32f006d27c617f826a93d73cfc7c083611d651af631686bc93cf0e24811916306d1275e13c826d1b3d27560e181c103e640f21b2c38906c9270e7848cb31b75042e2648d7082130424085861a936b07f46b249a3899e203a4b8c6cd0712358249cc86f0c9907de0fb80d5013624e2409c61d14e10e764098cf680531284515402780da00a424a89a3004d06a61228c50804f3d4c01480270656187c1bf81a9136a0e7424d8b4a873b2da44b841a9805206a41ce849b13dd0e7624d8631073a26820d4cf53136a009c332832b06fe2dac0d48b9c936b00a424a806d0d6218f4814402786fe0cac14a806d0d5a2f1464c86a105fa009a4d5c4a1160106a630f81a893531444636499b848a3d2a4c6c283133500a6014898d00da268e2648f28933710342d74027804e10ca4c6c029095a01b22d4c5110b51160e2c185851329009e013829881ff01b435a820706fe03fa014cf530052187c3188fc7135125ee3318665169d25de2c2898e86bf0f641af4029865600a2458ca13048a298a014c0291de222c24b8cb9b03522d9a49fcc8f0ffd22c65ce89e315b2187c1bf81a916d51ec635884b117491a861bf818506e50d7e1eb8ad6805300a44f2837f06be18e4458846112f618e4807863f0c56187c1bf89770d4224fc59086e90dfa1ec44cd46a196162d2420986cb0ffe05bc68f435f80520dfc4b8835f0d4225ee4f88a0f127e27aa350c97100520d7c230866713ca187c1bf89770a22280c3508bc492ef2d347488b2492e300a44f2835f201e2cdc4f38b1086bf0dfc03684c90cda171c6b840298c8200a4778866715b2187c3ff901508c201b4356906302de419c25e40298052187c036837f1de22b648078b67166e27e474686e9048a1174393835f08de080408b8bc520962362014c0290c72298a014ca6306fe01b43568625052a39541b980290d861a5a458c63916d500a60c286ad06fe182c233802908661dc67ef83708867113c06a41a989b210ca036c06d144201b477881a90ee22e1c24f81a91de201b43b88b870c62294c7e08f531c211dc60d48f530ee2199430e89b48ee306a403689d68e130bcc07d87088eaf16a463f84be8e4704ac10fc4cd08f501b610f806d16f11b2e3328f7a8b9f3d24296406d8e461b2c10f85b50a2201b4316809912e21c8c036862d0d9609142da8f4b0b06087c578406d843e2dfc2e7806c8627147c1894723843e22c2219c4610dda1cbc6b9406d8d96087c39189fd048a16f4036843316f618b47a5858513551c8e4bb85110b6a01b421986cb043e1c8c316809912f625c42da86650c3e0914373900b0eae1dc24bbc06d12ee18b42da8665210525ee04c899c92ef01b421986cb043e1c8e2da86650c3e2cfc50086e720161d5c39147fb89b21f42365c7fb0d96087c2508a288ff7087c52686cb043e270c31889768d97087c7788a508a634514248421f843e14c41bf86ca8fd3117c3e8c7ef0f4e35ca36ed0750d910e7628885b507391b2e501816f07a11a564bd852c843f14c410f862d0cc6291c24f869513ea16d47084695893e16f4841421f843e2db42e7c4cd06fe3f6c320812b1d9a41fa2d5c4d10d29162e80587e88a633ab4519816f1de2199c56c861f20010f6e320907e87a3127c4c6439d8b0a3a0a10fc06d0c3a10cc7788b69043e1b2c2da86710dd21cf437e839d13aa29921cec9fb0e46292a10fc61d13e62d3c52189a31cf101b677881a917163bc45be8ef11426087c5648ef115b2187c21989e30b1601b45b387ff202a3de4589406d9de22b642c589e306fe06541ad851118fa0a0c16883d1073a01b21e8cb1902de31f41418a4916261eac38f85ab14b6190c74f406d848a187c37486fd0a620f6c1e887ff0df64054338873d0e7614445da85ab0ff60ad42e780dd012a1b74036874d08321354589902702fa0cea2c5c61f13c6299c12286710e7607fc63e83530506030418182b4843f3bc456c861f0866278c1bf858b142e283c4fc8511043e3eb22c5c32b1de22b6430f843313c62b243ff901506fe162c5cd8b671f162c4a2c5c37f1de22b2456c8433173a0e7430f89e30ffe1bec5d486e90dfa4054338873b032a418c0b78b1314922aec1228e790a620f5c1ed8323048a41cc3fd82b50b16037404a90510fa10e7630f8d75073a09145244ad98b7a16d45074ac99de22d42510c1a916e110ce51081a908662d0c30e8fc11ea641b2510c4330352275e7788b8a8e47187c2de82451c961c8c61146a182de0a0c74687ff0e5e1bec25e86a10b552756252861f18461bac74385271a8d26fe3a686dc92f71bf468246a189a2172435049778b6a25ec75d8585189110ce826843292df0a0c2e485aa886710cc0d488b112de2d5c7a98ee10c3e421474086e692df10cc59d88b10c3e293433285b520d922c67788b7c886706a47a98ad90c3e10cc25288b1184609147f4906c9163) (q (ReplayFast.packedGroup 6 0xaa46a4481f810e022c0448d9b1b0e350c154c2a919d2207a156cd390a8e34ca151c08701160ab441d8d31054634da41dc2a50552362a293cdf50a4e3802127c24f0fa7030c00d8fd8869f022c0448e96849f022c0448e971076093c52f87d30a8e1a4406680870036022c016808904d609446c38d9b1ad634cc10b82a91b421cc41a787288fa7033400d808b005a02242bb88e511e2222c630889f04d62114128887104861b346b48d891b0e40cc1b082750fa520ee1278577107620f447888f71116318444f8389019a006c016826b108a09446d082711b1d20f641d824f14be15dc2a3883d0af62144066802d18c209ac42a883f1082368241ec0cd005a23ac476888918c222741c4826b1b4120ee1278a5f019a006c045802d01120cac1bb825310ca151c41d8859108609ac6c3483b94be151c00d802d04a6093c2bd80cd005a09ac41e883b048a361a432c01b005a022c044832b06ee094c63e80cd01862394438885b048a09ac42283191972361a42fc19903dd093e47d89010c76033406580c3010e006c045802d011215dc6308e9706ae196433e86810d621774273832105b2093c42f8db31b6e36e434c88789083006c0168251011602241c4889d10ca36c44204879803600b4128808b011223b444c885510f236c61218d6906c2362269ac08b01120dd247dc9010aee1a9c1aa88fa86eb0dec1ba48fb819a030c043801b011600b4044825106420b4c74b885f1b1236c4421827b1075217e043808b05a6217c47d828711290ab669a8d89055a36c252fc901010e0334061801b011600b42bb8c6104a2364c52f902786420b4a52fc0871a72022c6da82a914be20ec13d8dc082a3132c0a88f829df319942db86ea8b0b161477c4203870a080a1f6c66b07d940860ff901d82562f0a654c5c319511d1e28e82471f050ca62e180a7201204ac56c41198652046419b46ef8e8e1bba80bc147069515c65498570a027090c48a500f8bee0cd2806c6270c4a166210dc19d0435080e18b82029e1f16f47875003a0a2225a664c11d128d31c62da8cc896e72d146388b729673129c59c4aed95da31c456d4b3989522ce255ec64306a116b63ab84130b5a17d455e47578b6e104c3ab4bf19b5620dc1bd86af17e133f61b7884b0d852fc65f88cfca00318a41c288069b8b045c8a184951b893c3e12285ce9df3090c2e74ee58b8614e26cbc1e306e532ee7728cbb1b2d3b96772827304de3be2772cee504f23c3a186c8d104f20c324cdc62d0b7a266a67bc4d519ed3fa631884d3200514c631a853120453f7e22e86350d8a135c24b85309f1b03e40e48f8c9fb713240c64fbb8d121a3416c40e5809603927d6c05316dd1ece22f851107b2016420987b2988f11846234f8b8b8214fa497c08b05fa24ba419c44b10653e2617e829e9efb132c23e4f7b81e6142a7a5c6210dd53d267f28f4580423f624a0c3f508d625022bcc5791e8a26e24bfc9b112fe09144ba4a57847a08fc52b45799e9226bc2bc89b29e9315fc2c28b829e8b2e2c2bd8b909e53161c5c548d1807a234277fc039012505ce11481729de30e0c0df4e6f87fa0ffc737430da2da0c32770c6450b31234613c807087e723441f94ecd807201ca75dc0c708a93ade04180811c2930160e48c0521fd3ab60278251049633b62e185368ef714642c68538801f1dec1f4800f002a1e0a2e7cced0bd2173a676cced0c953a7e26984ee9d2b19f46864e8d83f20302743c35303fe0302644c61d19112e9e21c8ba69a77126c69d8a829d0726dc740c5b7133139e6148806c8cbf197c22c4b3f807603ec0cb80df02fe2cfc0394343867a0d0c7c24e5581160bec06a4e5181f6071c0bf4e4b821a241a379c03b0de5378607784f708a535966b287669bbb12bc3c7477f8f261dfa6ddd143187730ec5dd4dad997a28726bac75f0f7213b26b9c44b042a1e126b2d13906cf0c9c1b34d618cd20c9c35f4d4b8cd21baa6a3cd9f0a963732367c6cf0c9134ee3f7879319a915ce32185730c2e0d4268fc5c302a214f24f8c56d13e134163598d3a8e6307443984cfd8d5e2e6a4d1c0a7134516a62da85a8996716d481b4c918b8a32a261ec5b51879242606d8908964b170c5924a8d8cc62a32647c6231b59316e31e86b106ae316a643c2f32305017602e90a2891b072c24641b381d606ca3c2c54b0f0a006212ec7250db201c4002825c846708cc64342af99fa450a119c66f055e08cc7c44c878dd61b9c3b3900b1efa0e6a63fc61f1d292ede2768bb720450c5e18b831501a931ce31f85d50d2d1a7e442869e98db192c80984bc98bb04748a14c518d5a3172624d039201a450a089c69705fa1dc41ba811303191cae256872a97e30ea45dac2f917e12e962568c9097370dec1d54b9583d613ba5c3cb970b6e2ca25bdc2dd05b60c5414f4b67819217725a7c087011a1102500c16b1bba28046f5434d826e0d32011c37f0045039607280ac969b146c29b4b498c2e18241a54b3fa0f61b522b5c56b0c352cde1c1820711b115ce3218572964b147412385389643076c81e4b1189ae1e2a15ac28705692c061938a7086d30a0c0b78368848309043664a0f847a283a50fc669143d2a36333866915192b66231847a8bdb17b48114ac98d02070a55dc3891969015e094805694e30e241b34a5f8186033418c4a5b8d1e) (ReplayFast.packedGroup 6 0x8b438b81d2845b01746fb805f038a2ff43a78e05089a11247068e0304430f0417841e787261fca067c0af1bde07746f980df00ba37dc0e280c704e60e5406781d3a36207c2067c0af1bde07746f980df03c237c404081e51c1201746fb82ef00be071438b86f70e9e09742248541019e380a057c05d1bee0bbc06380d317c22f740e98301015e37c46f981e301be1dbc70487bb1bf612046fe8df50ad239ac70382c906d9074e02e8df705de071406986ff0abe040c82d81d304de09cc6fa8dfb1bfa15a43f98fd105760e4c6f98df9071e037c04182190f461a442e885410a1238320e9c05d1bee07140698d03079e13740708df51bf237ec07ec2bb0ad1003e02e8df704ee003c06f8df303ba076c6f78df11bfe02bc1cf855f000a1b6403b400f81fa01746fb8277038a074c701854707fe003c1778dfe83a73fdc702805d1bee09dc0e98e0901fa079c8c58e0083cf021402e8df7220624746ff40fd80ba37dc13b8d39016e074c70484491c0603f4369807883a701746fb81c503ca37bc6818dfe81fb41f405f805d1bee03f42a0825e81fb02dc02e8df7038a37fc0678e0903ca340c6f740cf888a2e8c70240cb81c603846f9815b1a5101de69c8076815f07740ed86c11bdd017646380af1bde34a41a1805c815f23ac07e405d9be637fc0ef8e0903b637c402e89f11c1a1b5c22682f30dfe02bc08180e1149501766f98dff03b637c402e80d3019e032c5ed8bdf045a088c1158df51bf20de41b089b503f2242c4c081a50e2a1c4c338876b055625b46b782d281fb056c6f9805d02ce0d4c6ff81d31bf60e544c7405d80ba37bc2ac80fc80bb03f411083a10aba158c7068e0302b637cc0698dff00ba038c6fe81e71bf50e861338e0b03a637ec13d8df5009e094428c8eac8443031c069822104d503f60698d2901fa30046fa827914be37ec6f783a10fe503f607e8e0b1a52016c0e285410aba158c7068e030896361c6f781e103ca07746ff8df11c1237cc17986990102037c2434d8781fa382c2b18d6b1c12077c6c343a19a5237f413c8dfb0742361e1a18df29ad7122c70140fd9a52031c069827f1bfa37ec1a08def01fa3f3c6f949f181a609ac2ae89f11c0635ac70581391bde122c70481df1be623ac07e4d6b93e2380c7038139190f120c6f74c0d8896111c44f8e029497321c6fd434381fa382c69480df1bfe2f845ee8dfd1496383402e8e030ac60d0a525c0d30f3315742ed405d838a0bcc225848b1c12078c6f88be30102017207ecd2901be071407e8e0d0f3209f46fa8d871c06122c70481e317c635aa3ccc0fd1c1a34a406f8a4b1bea00f43cc8df103c6382424588551c05292e07e8e0d1a52037c6c38e0307fe122c03c8e090da6078c84986c091a323446fa40fd9a52037c07e8df103c638242268d69038a016c700918b181a292c369418181be0e5413f8181071d361e069856d180103f607e81c51a5235ae6068e00815f03f404081c5015d35a61798dfe9a930b946fd8d4381ea2a4a0e9c0ed05ee074c6fe4d39880a380269bc1cb1bfd0a9e7028ba31c05018e03182a69a670d6c698c195031533a60e582e50e9d32ee04182eb2195096e5d6825b197305146fe4bad829a37f24c8d06504bd262e17182e91bf62eb46fc425b9bfe37cc703825b01ea03bc6fd8d2902da0e541a0835306ae37dc13989910942262a12dc13900ca381c5f08bdd0ab234a40b68341068a0cfc6fb825b1c060e961d28fe484b702dc05f83fd0886112c7028e0d011a035417e82f91bf237ec10c827304b62cbe832807894bf09bc47dcdfd068237da038c07111ef00fc70048f1828e381a463c3411bf91b0636b8df0843b020c463400184be1b0483e80010439056e0ad8dfc803309b41398df509b634a200ac54b0896431c88683e9002a0062476ce0711d705846fe48e587f2380244fcff71c09227603c8d28913341a46f7488b86fe0122444c3b51c0121e66fe88718292053469483fd1c0d15660a48dfc8aa715642a9409b870a026c0e148598cca2162432c0df03d9216e1be837090b3199c3348a8890ab27c42b6803505350c66041831890a3014409841fb83f6142a422c27104ee3662151ccbb10a20a8c4228cbb10a20a8c6c54851997609ec13e82711b39211613a8d86908718f4597481f86ae0d1a365c5b70d95124e2ee8492839f22d440f81ce902718c440948418cd21994448483b8b8220ea41fc287011a021c0458089012238bc70a841302ee224241dc4cb169d207e2c4884c8fa713241f646c789a61e2a18cc2eb00b9073e0178fe5039d0aa61bd8294842317147e441cf8422033406189010552207c0e7832118a5073e42682a90186033418c827d04fe016c046808700fa006c045802d0112092c3e98eed1dea3a647798e231dd209ac1a0844307720ffc06c85411cf63bbc1f481cf05d61b1a40fc63d0aee1a0459747d3819a030c00d802d0632092c15142a98aee3182151c27704fe09f476e424f88c212f2108c81f1076093c4808c5b0aee1f4c63080cd005a09ac06580c3010e00ac00d808b107e21047dd84cf09960844125813105460aa442d48418b822d3a41fc0c308ad20f6045808906560dda41dc0cd018615dc1908c611201207e12785770926240406685dd055b15dc1ab86a68553021c0458089055a207c2a38db51b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0c18df7180e03546fc800309fe41f4369815a8307073c0078a92830308bc135415b9a72017444e414987fe01d2087c2e7219503de087818a817f003c6a140639bfa02fc6fd82f71a6e037c033800f068237bc031831917c602240c987731ce9018e07a82f7001e08b454980631c1902fe69b80df060601c413f8e0b017e23dc03980f71c0102fe1ca86d3017e1d64087c35b11e903de1fc80d18306380a05fc015001e1b4c36c87590dee1b7c4328d311be101c669b8dfb0196003c6ff8395017e37f41a08def00e203dc3c640bf81960d6c47a875d220601c205bc34102d902be6f781d51131006670382e701960ff40578df7003220ca057ce070682321a03ccdf9039632ea018c0d101de34a405b8dfb1c1637f405f81491bee09cc17180cb006215042ad8e0300f2381c05780c591ca01d2057c0af1c12009408740799c16150406880ef1a5202dc6fd8dfd017e05246fb827305c6032c062899100f100c606880ef1a5202dc6fd8e0b1bfa02fc0a48df704e637cc0658031018a165c32a8e06829303242ae85df068206046f740d19c1637f40688e070caa11642cb84f70ab63824701848b021f05346f740d19c1637f405b8dfb01a2043c69480bf1be6032c062803180f21b6c3a08030821f1f640b080211c0e052417881e681a3003c06880191bed02fe007815b01e634a405f82731bee034617f855d0f4902fe0808e07019602fc0688df90da61f3c6fb82ff0f310406079919281a3056c6948079018b100c70040bf81e6003c04582fd125e04040348def1c0634bc2418e06816f2f845ee80f505f2115403b80b39bfa03d43f983a30b8a0c7203bc455098e1162015c1cf019637ec007806b00061dcc70180df1be637bc2418e0702be37f2001cd2901be37cc65c8def019637ec17b8df704ee0be4706854505ea37e427f907d0da61c942af80b321fe000c03b40259be634a401580251bf601a470184431c0a02dc05f80671bee37f406880c517c22f743dd8df5063a0e2c16485a31f9a10d422b402b80c6003c015810d85f2250a031c02f011a073c7028e0b08860bc4701402580ce0092015cdf31a5237ec01580b7017a003c06a876f1bee37fc1ca818100c613ac27b8c0503e2177c001871b0ada15748818e031cde0852031c00f09cd00ae17f80258ede37da00ac02b1c12009470180151bde003c24183e31c0d017e27c8fe0805700546f780251ad50016002908c804b00cc7f24015806600ac1988025002a383417c8dfb05fe37dc02f8dff019609746fe81491a5221c40a2807906ba37ca02fc27303b900ae01280151c1a0bfc6fb82fd1bf20be46fd80cb1bfe04346f88111021e2f845ee85410aca154c7018e0b04ea087200ac02b004a04346f880810222043c12e8be117ba00546fd82f505ee37e46fb80630e4207442a084ff0ab234a413b8e0b00be1554701405f9bee017c22590e901be37cc0e988f083a3018c01280151bf60bdc6fb805f021a37c4015808104ba0a9c87485591bfa34a406f822080c704346f88025002a37ec6ff82f51bf20d8417b8df70432097401990db051e169412f401591f6006400a40318ef237fa00ac0330602032c015805f021a37c4040825d219600cc7f28e0310f20052015c10d1be207446ff40259bfe0a2c187810d1be2231c6fb8111021e00ac0188be117ba00942a085650aa6380c7058063055608760e8825d00660874221825fa0ba3812031c00f04ea09dc6fd80631a510096145810d1be2043c01291750062097c2f08df90d221cc2198c29b1c050096087828b021a231c6fb802b004a003c06a87250062250c0778dfb1a5209cc2ed854109fe0aaa187c0250056003c2e9428b804a00ac00785d305150aae12f8df8851738344638df700660a2c2a582aa854f112c22382a6851704346f881d1118e37dc02f810f04ba00c412f8df904320a2c3948dfd05420524694830f043a09bc49b8df4861f00cc180c44b05573f94701428b8102097486d8c0d21d1097e14f8c9b0531097612e8d691c19097616f803104ba0a7c6fc82eb1bfd097601582df004a0974019801d00622f845ee833104be09ac138c5670ad5097e16f8031022a328c74b425d9bee0094007898a845b112c2238e031c0a02343b941818d2237cc0e480d7018637ec17f800f1bfe35241ca8181071e382c3ae855d2206300446840f7839203dc0018be31a620e9a110c1451be503f617a80fc842b037c03941d39bfa051464340cf85da0a2a02ec8ed00ba380c6fe8149190d01767f280ef1e89003e02e8df7018e003c69480cf1c16074c13890a71be9079e6f784831c0507762ac8d2883a7003c69480c7214e033c70585271d763e2c4d740cf801e34a40ad8df300ba37dc5f08bdd038a37ec17180e3019d071606380d3063a1fcc22c830f1d75033e0e98e09015e07140408df103c2033c6f741d383a607946f741d383c637c46ff805d1bee0c0483581d2815f11240578e0283a737fc02e8df7001e34a426d8df5042a034c1e7826104da15046fe8dfb1cd61fcc6828596838b003c694805d1bee017c0e281790abe15646f780cf1c12078c6ff83011be1033e0078d29090223b2007c00f1bfd02be22684451c1a0884702400f801e382c02e8df7038a031c06982ef015e37bc0f081e503ba37c47048df30102037c0678dfb03ce) (ReplayFast.packedGroup 6 0x15661398bfa87d318041f4430f8d6a0c3a05fc4c7017d155607a88008aa703647664547832e3942017c3531d19008e01780228a8b1914354452f80fe3ada296c1e120b1149e2628a428a2f199c2f1450987022dea281c5b5199513fe3118c2289f318c473440238036008a26ec37b1fd5123657584d715c1121e30e8623149110de02a902c886b036c42f42a5854a3bfa217c2fd13950fa630486170c1e3e121e7c4d7176d0f061d1806c874f12bc81443a38b8a324a1d0c50f0a2e1ae21cfcfff19610e3e22d8cb700cd07661c181d88717303c1b8423584ce08d21aec635071243dc65e9022868b131c1f6434382ee24fa1a0c45f188a12f419fc11720e90cc628c8f828633171410243158c4e335a187c4c517490c067bd845485f72e442e58b9685eb144c2e5854e85e302447da82b885c708f411f8a54858b187c3108ada8563020c88342ab9cca2ef2153cf0706c23c42147d03917563a7a145c4c51ae109f631c88fc84df18748ad421d843a30da12fc24304b5097624b8cc684b7188c37486710dfa1cf4807852c845f21bc541422d893e32c200cc4970031088e1c486c4839307240f74221893a1b1a10ec6af07560ea45da869683cf18dc158855083bb1ad463d41d986a630720eac63f0cb9074e13c880a83a303ec3794193888a2f9a028c1bf00a206f20c5c6e70bde14aa0c1c107031905fe02880aa82db13bc67a84ba8293135460484bc817f17f430380be818b090c062833a8247011406d81990e0e05fa087c6691d69040e53c853a81ef03dc7998f0504de37b207bc8451b5e09f477340d182720cac1a5405987b20162067c5ef1f79032e1c281bc818b313c29740bd9eb63ce41b08eaa81671db41b840af8cfa1a2c1d44079961e16ec5ae407789ae2d5203acb5909ae2db2038c1e309c501a61958bd880cf182c30c834a80cb1ad41c18aae80c7171422a405d8b6e104c2178c468063170c29e402b88c21fea012c1231785006622e83d908d900561bf866d0c52201a008c6170c120d22007c0e3021d001633f8ac880030004001c0e9057a2fb2000c0051bf600041728dfe8003003c0088df7000237bc001805d1a5203cc07a8df30ede37ea008c00300ba34a40088df501e603d46f98dfb04f201c2008c00301920044701822304d615b46068e0c802300046f7800300ba112c22480f31c1a0094704400f9bfe000c0088019010237c400580011bde0754001805d1a52005400780f31be60e5487f908b0dfe065408180f6803300046f781d50006035c02e8d2900b61d3c8658717214200046f781d50006035c02e8d2900b6005400780f301ea37cc6fd86d7072a12346f88d3310c9004607a8dfa800323ec0008e03005600146fd82e300ba34a413980011c06096c00180d710f201d2002c0f5000500065d6825b0006035c02e8d2917c22f7407980f51be605b46fd8341068a0cfc6fb8dff1f0a09cc17181cb0a820002001c06500c6381404280030032380c2a083f0800700c400180111bee0b8c02e8d2904e6032c02d800480cb37fc0ec81cb1c120b1c6f9406380323fdc7014031800600446fb82e300ba34a413980cb04b602bc6ff4019806202f412d8018806300446fb802b00ba34a4001827305c6032c062402b8a96151c0188e0c8033000c0088df705c601746948273019637bc6fe80190a8200ac70680310292112470480250906057c703402b80ba34a400180111bee37bc1718273019620cc1fe848b1c0e1f1c7044019800600446fb82e300ba34a413980cb00b60064706854b089623bc002c0050f05006600180111bee01746948273019600c42a383ff0d7637e459784fe8023000c0088e0b00ba34a413f8e01080a2652008c0d100ba34a400882ff1c1a0bec6fc8dff0006018c6f98dfd02be0062008c0670006032c02e8d2900b6003c8528e05010a00ac701801108860ee413f8279006237d46fe8e0d18020d0417385411bfe37bc0ea90cb218e23941f4402b80ce003c06a802f039e382c2b1829a8023019c0078e5501aa37e40e780311c1a169442340039bf6003c0018e0b00f201946fb802b00d2301c6fc821900623834008831b05421e8c39090db019e227a032c2f70ac61e92015c00300f200c4706800f00d2301c6fc8077121e10a4008802b086e381470084470b4a0edc20d80650f0d01e6008800317c22f7470180311c1a01e422a8077111202cc214844b00ba34a417a8df9005610dc7028e010b4a0fe420d877707d1056e22a807708b202fe2e28c7680f302fc701805d1a5238041fc8e03000638041da80311c1a112c008805d1a52016c1f4815b218e060c1908dff1be60bd406f8078830701746948be117ba09bc18d8df505920b14281845882b7112c3c28d73043237d407e8df8817f249c6fb4065a21a1e8a015cbe117ba0e8c6fe4011805637dc2a08065002238342a58e031746243c18d8077101d01960158df70a82000c70580650ffa38342a58e030b262e8c48780770b821102032c02b1bee000c18a8541001e00c4706854b1c061dcc017829a805715040018e0b05ee302c60787f3063a0e0416d85c30b25000e0e78003017e37da001c003039e003c2a285471c1a380c17c8a608007000c02e8d2900ce37dc13b8065005637fc17780ae8007073c02e8d29001e000c13b8a931bed000e0e7805d1a52)) (q (ReplayFast.packedGroup 6 0x2bf428880991329195e26c848c8c0b029c26781be86c71d1448e429d899e0d8a118c231053913066aa835088f70dec3208c6f109e33f463e41fb89be07ea14ac49f052906860d084c0855b213c1a9810d018100661568018873f045c64b435f8c820d4c10e43438bb61a5a12fc7c10df632ca00cc39f0d96195c2bb80190d560d0c33583dd15ee28ac4ca860504bd0d0e00c88f716061c8c1a1877915e2127c1af43438e460f7453a8af7160618c44a28ae708c223ac30e834304de13442bc863f0f110e7e335801912922bdc1cf86ab0c0a12ac391861f092a0f743bc847b15e118162d988990c0a0df43b6439f892a1c8c00c84ad073d258631f83130c35252600c84af092a1ff457b8a751606193c3f79033145633ac4ca47878c821e1a4a1d03d1de124be19586a117fd1c8e00c88f70e4523b63118fc28e471c8c00c88ed124f0a3c03648ed803204ac391837f124e2bc4581849f11da2f0c57381e9052923b658180190c620dfc4938af1093e2bdc1ee860511d9249e09584cd0c5208041f6809b00c5242e08b891c8e47006439188f78d560e9a405c49510151c8e3fe8723003204ac4054723803213341ee849502562bdc497872308ca242c44c8927145a23dc12d47238e460062497c49516061814493c3dd208124765e18e4f108d242e1c280a713a923de47b8a2c8f2f0e143cb428d851a0b5247dc49f15dd1ca630a86190e5123de12289de851f04ac256880a80330a3c00c86cb0d8734d41ac88f48667212c0c683330d8511ee59e8be4800f001c23d4773800e1dca21bc007086d15a6003856891eb001c5f8421d800e0872081c00702050c4e003831291e3001c852410d800e0432101c0070405239600389fc91a3001c53c4317800e0c5a44ec007203d1d6600389f283ef001c0fb4301800e301a06ac00701a900de0038036858b001c7d1405d82de1d6200ccadd058a006402e8af7128a2bc451588eb023a0f7437687271775017662d805c803301743558625051e0b141ee830107822bdc302801915a912ee12f899486030a3c02e8af70c4a1324355830115aa2bf425d8ae680bb234402e86e1073f2c0c578877906bf2b9c14ac4d3073d017602e84c711a2227430282c507ba11741af8294913b0b1457c8ad315c62274472886491a3017426784c911a1017657b88eb00ba1b84581863107ba23b67088a2a91a32bdc37088d10c0b16ec56a405d80ba1812475c5b515f92396318849b12c122662de89dc8c0b2c0c5158caf12890d7e24d83dd150d0a56376835f145a1c9c44c847080bb2bdc356828f06fe017418086050bfa0a5435087710867001c21943018632009a02ecaf70d5a1cb4468849509360c045748ad706be2bfc268805c91a311741ee88d115ae3d3451348d187ba3a42463c11d1b75006657886e70f2a006244fc5c51fd9201e1cb8283060631923d9c63f186d1ec67c4869686c70e1405389a3038210347c8428f851e0ab636582ad000e22d431c838106b20872156c6390f622ffc017c0d3018e0c74017428f95ba1b2c15686cb06c629d41478af713ba28ac2de824507ba096a147cae70d56189433582111456251408e8c5b06ae2bc43bc878f092a0a3a365c7fd0d962c0a3cbc5c5014e0b6a365caf707ba2bf42da86478c6209ba1b1cad515ce2bdc1b18afd15ba12ee20983d908be191c2bb8657092a1be43cb87910e3e40542d48f4f0975191e1ec84130f663d3c403436395aa2b7439682c507ba29d457b8ae715fa2c0c288841308be0f645af8c710d9631543238362913b16ec57b435f95be0d7c57c489999922b7a1eec66715cd03c60788c5e876b0ed41ee46cf8bce17c436743b18d6a0e0c1d8488989ae3dca43cc4d5068121c6333826e90df18a426283ec90cb199c373485f893e0e7a423c385014e171416e410b870a170c08548458d5a39da1d0c515074120ce13c8da89037303c3de41d78b82132c0eb43a78c7a0e9a405c4cd08f9201e61e8b9f0b51200671e819d1d951ff63fe85838b062bdc2c489ae8ffb2c0c79489b88ff701fc0428e1a8fd705dc5f447df860e284a3e7c08300fe0214717447b9f4611ea274c4e909c51eee3568c728197080426480ca89d313a435686968f4b2524409894e8f4725942db894c8f332b0c4bb8acc8f1b0df45e247878d1619f42d98bc512de1a5a3c2c6630cd22aa23c1cb7109ae2e323bfcb7f173a29947248b528ef32ab44a281eb15e113ee311811d09f502ce05983788eef34ac5bc47738116206a3b7c0c708b11db631487ea85f70bec5ce475d810601fc7164759955630d23a0c0a71acd1cc624c8ffb0efe1022394c3a50ae91c9681d86151f051b6e0b786da8e43187468947078cba1cdc2688b948dff129462246f3969616dc584427b84f643da36fc51900611b6e6b283988daf0e648b0864c8d8f16dc51a46c1953e16dc53d46bb8066008409846a98c62330a319c1772102450a2f6c0d90fbd178e1c485ed14e1025e06d80968bc3185c1a54503864e090c281417b823a309206ec0dd02f5174e2e88a8085df0bbc52e45d1926a047450d42ef9266047453f42eb85de0bac78345a596fa2fe44b445a3832e28722b5c95f14aa2d0c71a8b8a8ad304940968036886b071c21a42f58c660bd22b3c4991cc115960e38b3e8abf18d473942b58b720ad2013c523004d) (q (ReplayFast.packedGroup 6 0xd0a612c2971b4a09b46e049618cd625823efc7df1599097e12f8d0e984716fc53d4c07980e26ba606c6af18e5302e08b88e4961316ec5844c0983d60a52603c5bb13312b662628ad8980b25cc2df899897ff2e544c74741899e1d025fdcb970b6a2e2a5fcc3c708812fc61818e2097db02d434b4be7a0e2078c32e4be396e216ec58a4b5589362d525b1c5e916c52f868a488590dcd2f7e0698fa887f70fec5094bdb91a214f25bfc68d0d1611043b780ef11e12dce2de8922968b41845bf4b3996a6348c5a543cb8c320f2a576cb45171528065768b3916e501de03b8a00968b16ec5944b1d97b62d141e983d716392f6e1ea83d7161511de25784770cfe17625bbc6b10bb12d8e30f8dde80ef01dc2698b62940301dc5bb483980ea3dda1fdc5bd171505ae500816b07f620e25afc5b5135d2bd623a86890a7922b65ed8afc9157132c22048a5898a31da41fc4e1107d21f66d283f51b45215e6f58af51e5920fe2468f72906720cc6668d9504e63bda419cf0d10663b8a413c8ad114a21f442b8827107e22aa32bc6571b512bd61398f548caf3c8c1fc8f26891b195c24684d315e907c606f81f0907305ac41c48cf892a100c1fe88cf04f23c0230bc5c10ed901d65af80748797185c1e54bdd8c6a333a5edcd3d160901d65bf84d900e92d7e26980748dfb188437486fd07ae14ac2fa8b5e8e630f4c3984bbf9b0a34fc6c149f3907627ca472c1511076132c2e08ad92012014c00387470f590c4e5ea831311c92ef613c8aa8960318c424f89da8b472c042d19142824b20ec0a88f83024a04b44684bab9756347a0c5c64b0fde45243e1818a9773022c0438c2c976f17d42384bb587a60f725d6c1510e8e2eae1248006974b143429e4ba3988a045c14e4b9f8116021c16d4b8f8816367a5c4c51115c2343a5bdc4a115a92d562508adc967f038c3e64b378b6e4102597c5b9138d1c063f7861d1df228d2242c83b0e8e2642204c7f70e6e1fd438084ed090a102257fc6650c3a379a57cc29310b52bbe2e08d091f152bae11b811702a12ba647089a5106903c65e1884701e21e5a097c2db1b020b72093c12f024e23424ecc5b913b12b8e1fc8dd495c308dc4c649d788ba275a194c4cd06512b6e3118ef883f71ab40fd4ad78c463582152c0d90549033e2f380ce95a7127c7f449d58d5a2752564c51b14811fee04087fa958b118c67d4aaf8c46352a119c62304652aae3328c288317187c0c542218cce0882554c05b2119044e069811283a700f40e940cf8cde033a54dc0e319d10c36070830c952b19a4625498d8f2e26344d145398b8214e2549c60b0e51264e01089928d9f02dc82086cf16652a1e68e904095073b6c1ca8f8094ff365c0ea4a79840e132459b81071de129c647c8acf11cd1a7e34f83ac94d3127c4d64a61949e129451f43778b4e0dda52fc6690cca2612525c49b1ccd27ce30a89f311a101de26c8076949316e45c44a2786f61ad431f833389ba30dc34b81e30665287631385c10689160e11e89948afb2bf42dc89dc82cb1be4523415382a605641d540b78b0615dc2be851919da15dc2c180b70afa14645209045143a08dc0b2864113d2410c7df87510a6e1a24513847c862b0e1418a42d5981e0b522e9c5d30675290e3f78cb0816f02dc2be4a2d89ee1e22513c49509fd083e18b820f07020eb2088c1110695082e3638a5c839f014c02a81c2816f41142c18519143a08dc0b28641039e15dc29b867d0b86197463990431f7e136c51389d501aa082c27b80b6944f160c7d38a2c943b289c2be498b8c820d0c34b82ff06a125c65c785b7163d040e093812f020515fe26486b5200d14fe1958ba88927170c63b427b946a29742098a4682cb15f42c1827b02ca12b424985c30a3213142bb8f8713161d4423e44938aee2d34249427b82ca14fc2bf8971168e2e4c2bf8a59093632c471a87f912c61d140328ac504f62a6c195837f0fa22d824b8ca1d0b6625c451f8a6b102525c62c18a1d0b8619d42d98165144e08dc49b90431492292c55b8b53169627bc4b88a810656290a525c237093613fa524c68b0cfa0d4c5df453f8a7e15f2521c46717a114fe29f8a1c930338d4489453f8b66411429f87239302129c4d0453f9cc626ea0b2c1650af90bde29d853f0c2a1c8a16ac26b05ee0b52505cf9f12e516265c785b91415115e06484568afb15f44ca857f15f515f62c4857d1365267624d899c945b15dc29b85b309fd289e7c38582892714643218fbf1fca09a42494a1d944e160a0b2ca1d0b0502de3a880b702c9289e28c85770a6d28762bb8a6908a127f65b3845893e7049c10f49f18d020e2a4efc1eb09e5275632084df0cb91e061c48780936b419c5ca453188ba135c2988bb31772045c0998ce68f8316ec37540ad803a02b21a4c6690f810606033818080a301440568ef083eb07d41d5417582ea0d224cec49f1339264e05290089323132c23a84cb08c615a423e451f8a42185428f856908ed262e3218fbf08c62ec24c0c49b13252526195894882d30d4c0b4497788c218ca178c5bf05e125be3228b43093615aa1a6c32f06991da6366876921ed1f4626c846109361f44658427b84f608ba032c35300c925b62ea80d49293355c58c48998cc619945c447c18cca2a5235ec4d7093e1af23bcc7590c351c8e34484748133) (ReplayFast.packedGroup 6 0x86417482b080af170c29e85e111a2052c02b402595920094592803704923e2a591caf11fbe2c12284c5c3003e092405285089623170c28e82470a792c3630a8ca905892c1e35689d501652bd63128af48223044430d4af58cd61aac1084475898a12b4162847495cb169c0c1872a94ff29fc28e8a40950f12742df85f094ff2b242b481d6843b0e0c10e4a5f824a02ba29bc3e90a6d27664ec8ac694b7133c2e08a5a87c3133c1f04a4582de32823e0c61f0f81252665b8643129128ce1218de2945f0e0410e423f847e42444b9423f847e09144be4a2d8b7a25ca0c0c63d0c4a06041a349e58cc637a24edc3c7084126ae2718c6e83eb0e0c0fa49978656405c5cd40a3870607fc051441594562c1420a89448be3198c588452b8be214aa474c32b06fa1dc41a147ad80a61eb23e4cff7088117c62f888e90f9125e6257902e92cf1eb4455494d810e02241c184cf0381252e0cb86c88a6716f4299431386560c4a164c5c50592062a47dc4a111f523a63938e8e8ddf1904516469f81fa3a1a1b3cdd50dde38f2101cd7b207904a635783830d421dc410140a38252028a19fc2070d6a0e0c3d9869e806b00d466d40ada2860cfc1b3405180a202b481e48bd849a040a413cbf716f239245a546ff8486244237cc929148e28fc52784a50dfe1354589819709dd15161eb86f8831702bc0c58545016e18c47e0826e8f4b1fbc3fc903322721d142d1439f87b211c20c5c18b073e2c344da439f83160e7c4a6818b020602bc5588be3181201e21cfc7a5098a062c05b80af0e5a22f45869041073e14823d2c18b016e191441388e9129619942da87a491d323a42c28521023a265a474c5b5195e2c1a413ca2f14ba19942da881287ab047419d8529179d062e41385bb016e02bc0c583d5003122f605b887194ba19943234827816e16ec5b486468e430f640c5c61d031617a42f38c2e8a431c842f385f3198508c629082308ec7118c81d45318c6a14c2380c6670ec5083e061820e88f711ec58c43cf8c6a0f3a091c1c70245040e05b8103015e1c044138c070e52297c3234827815e209c396858502061c041c0887706bd209e0818701070202bc474835e8e530e0441e835e8e0302bc38089e50e52161478789728e53279406788270c621ca2413c23f138d1ca643889788e03040c05786cf135e02bc4f28a55152e2a5411e8a048d9f0dec812835e820702dc08146958a2216d434a41038e021b3c08187290b0a26ea394c5bb16551c0636780af17191b3e316866304de1516057872c88db16ec74d41038206299211ac3531735040e057864517822974380864c819f033c5b1826e816b259c57240af815e1b7c0578103046a19ac28c862708da12542a280b5046214f457a868908c611f409585690942209a2a2c0af02061254335851906562f4429e867d0d121a2c70c847d140604ac425446d88da216405b88bc88db02bc08182350cd614641958bd10a7a19f43458e1914fe280c425828f09c508d605b89e9046a15143234235816e26aa081cb55015e190c08185190a7a19f434580b7046a11b432789e90c3a2f82236c32b05aa1dc4469829885ef2d9c394423593d2276c11a42d586fe2f1211ac64f0fde1e4c62f846c82072d5405b89e90d9d02be5228a330c8a165c057849505ed02be322859714660b54057806d016e08d40814a3385aa27a432280b70b2e1b8432284b3150d02867f9877280af028402b42d5815e132416a866b0d5a0c5405b89e913aa1ab405988590c8d0b56057828f1465098e13182d4946728cc522c5c30c8a369a519c0b716aa26ae5b488bd93d241022a2c6630cca26aa057c8bd0a8a02bc24f8b568a8b151435689d501662164057c0af136b02dc323498b8c62192a45ec0b70c9e02bc28dd1490c3a313c4328b64816719041958c9913160d0c09b82fd016502be5998a3313d202dc32787f70e6e16cc2a28641148a02bc29e851d0a362c8c45e89b50ad232e2591c5b70f462de44ef8ac6936b1fdc39b87a3156226d458a4a33948a16cc2568a331761151605b8b230a8a2ccc5b4826e96672dec2db84a115f92c8e5998b2b175e2ccc4b88b230a26172c27c8ad4966702dc32787ef0c3a2ccc77c8b98966719145d78a518b66369a40dc64106fa206c5e24a45816e29143798b330c8d291605b849b0bd61b3a4acc45d15ad1b3e36790410cce199452289591665276e82085e70c921fbc4ed8a51176a25ea14bc297184a364a093c615024e087a65ec6af197731bc61484e2997319fc68f4cb798fa30f658c8c0f187917ae379820b0bd632ce08e87a2994731bc8df84e2815f243c3228353015e369a056c0ad128517ae37985eb0415014610384c90706014261ecd55068d29e66188f890ae908d64f48841208108c61968234816b190c16880b50e5208c2081cc3d0c2a040c10f4943840e132453c8942992f08341a980c0843b190410e4c87899a00c40938d1e98e316dc5cc416582ca28fa5e9c11d0bd717ac5e9864898bf17c48204c4f8fde19943754a518c3a1bac5288b278cca2c9a4e2c4df01a91bbe37785ec88db11b44e28a5116a50a365a383e515b9098e6078263051913062608c9a98971a3c0e182010d6d30f62cb853a8df3129c37c4c239846273a3efc7df137130b65af89b6819b022c04380c3019a409a614c64101a6)))) (q (q (ReplayFast.packedGroup 6 0x25fa0e7c1cf0495061e0c38a571d822722104c209046908ae1a98948830f26c452b8a068267292450440998706189c33586af07c1015e1d08057160628ac0c38a75013208dc1cb4099830e29d402b8099160a08ac5568a2b003204cc4a28b03116a02bc1cb8329070a321c50e8add15e23e9c719864f022e0d8c3fc43978d9a0dd639e87f913150ca64ee85831455061e04c8b05003204cc4a28057160622d419480af06fe280c0c38490865304cc4a2837f01322c1400c86270c822f1419583290fa61ab42e1877113950ca6099894500ae2c0c573837f140605bc1e88af084570264582813302d2251204cc057160602641158aad1456015c581864d0fde40cc8a48133128a18743138397046e1b3453a866d065215fc2d9886515cd0ca6578832915aa08ac5568a2b00ae2c0c32687ef20660e5c11b86cd14ea2bf457385b70c9a1fbc3ea87a70826319c54c85f502de274c1ba432984562ab45158057160619343f79033072e08dc3668a750c4e04cc4a28383099e17040ee8af100da0ca40538add14e6117c573439784562ab45158133128a015c581864d0fde40cc057839714ea179408b81ff178627744fc8994872f015c58180af0b8204cc4a284cf0c4e08ac556869103ba2bc41cb8519115a1af21cbc05716060a667c180ae8457015c581864d0fde1f548198133128a22d41ee822b072e0e2453a832b20c6061c14c80af0923356c2e08bda882b0a442194299871229d409989450656418c0c38ae706fe015c58188b5046e0a6413f8a2b0676045c3e88ad915b90a660998945071229d41bf832b06e20894336862715fa0a642be82d117520bf457d8a9317a10e5e09983dd09d6015c581864d0ff21d1445988af0d3a203436b839705ce11340e68b3e87bb015c581864d0ff21d1457887ef045628ac4ca862700ae0e4c34886b70fda3eac8198133128a2c0c1ee89dd0b860e1457384d519e629d419580150fd22b721eec05707261a4435b8b030266251430e823d060e2aec62b8a75064a0dfc1e0837115aa2b9c1418fb88457015c365413394560e8402b8b03032a04cc0c582370c3a0f7411583cf8ce239fc137422b82662b542db8afc8267015c581813304550e8602b80b7160504ce02b8b03016e06540998af70742015c58188b50afa23943a38117161a40ec24a8f2f046e04921d0c05716060f742909041022e12547be422b816e015c581822b15b9097611b8aee84572d545e9413387ba015c291801916062c144758bb480af28ac62d8af10266097457b8057160a2654121822b069a29d450b86c48457097457b822b128a28ac4ca824300ae2c1462d8af102660f7455683a103d21b14408881720661f043a2833b15aa32d408b83ce8743015c5828c5b15e204cc1d083988457065402b8c5b15e204cc20a8c5b15e204cc12e8af70c3e0f74257902f155a23ac71341d988c21364380413383b229d402b832b0c7a097457b88b507ba0d5c62d87bd06962bc409985d90cb61a042bb83710456124456e899114562b542dd84ba89232bc424b883e8267015c58284d70c6a04cc12e8af707ba1254257814702822b7422e8a2b09223a4c3cf8ad518be31fc4a283cf978627721a6c63d0d660d544cb902e83b3015c5828389155a28ac3598c5b15e207644bc834c84bb0d5c31e8c5b15e2097455686b303b240bc4bc8a2b128a265c56e811d1b7629d212ecc5b15e2015c58284d70c6a097431e8357071229d419587bd069604cc1e78495095e2b7422e8d7509210f3e2ec8fd713e1097602b8b0518b62bc412e8aad205e12541e7425d80ae2c1462d8af10d8a205c3a284d70c7a0d5c32c85d9074e265424a8add196a09745918bb30a6204d420584e11c75196602b8b0518b62bc436288150e6e20443d3879309ae19fc340865915ba125c12e8b9503d2251443c8ae68cb3015c5828c5b15e21b1440b8745116a26541cc8cb503d627741588944882b105456e442b8c7619621d0c7651f561b1202bca2b00ae29d43618aad18b62bc402b8a75065618e435583a706ae2b74497878f069625140a38141182d0d3656e88c71289015e51586ab0c7a00641ab865915f61e3c24a8ddd15ba316c5788995116a36ec08f811d023625140b483a113f21b344ee82370b860e14131834d00ad0e8631b845d0c4222cc45783dd0e861d2c39e901515ae1c9c3388cd5074210ac7ce8ae6843b0d5410e4ca99b5a088a04cc019160a18b457b8a2b11d6026262fc79320660f547a54c4f846e040a4cdc0b7133530be1918fb68a7314e405745e18bc22b0a612c9f7060e269a3ddc9d50f7603521aec7450e7a1cfc2d1427f8492091c01b427789ae0d7213ac27704fe379413a8da484ff09fc1398f2a84ef3d446e082771e15302603080850886432a5f1cac312be07ac5b843138cda40941894be19b9e374c25b8d6c97bf02dc0674bb5816e18b41374b9b97360fdc2028d7e931b16d430f8de30dd208dc38f898c975f1ad45bbc62716ed28ee2ad83f0845328ec1144bab93de0c1c55b416b874a05aa5cdcecf07fe35f25b3c8cf16ce0fd46df4b999fe6114a5bdcbdf031a0dca5bbc5c11f612d9e6128ef296c718f45bb4b5780b601846e64b33889a112c7b64b11816e1a7232cc58d0cb117864d7830714090ba63f98c6484630a4c11842b1962213340958baa8433) (ReplayFast.packedGroup 6 0x4ee78a80451e35041601c8e53032e03ec78c87c51e25036601c8e53085210e444b8e24801f010c01c8e530e0a05f40078f0906020a9a007c1c7008623c406c8f1f0186071c04080610896003a06cc2f91e12022478840d783a23c4a049c1e9007212540b3408981c61a4a022c47f0916024c78c403981123c547f280891e2a00e402282a507862ec435d4097807e0852044c0391e32035c1528089007211a47898f1907ea011427580430276355475c8e9d027a367c01f80df00e61b5436c86f10dee0ed421a84290741022602280891c4a025c0828e7c812f00e42418f18811300e478c80d700723c647898045027a367c23f8f1b1c96069a01ccf1303560a940ab8d9f02fe389401c80d909d6141c27b8eb91e3607340a78f1703323a7404481f1072601140c18f11072a294c784408981b200e40cc8e9d011210b40e6805b0086327464f871b0e321c5c881905117fa17b404b82df060a03540e28f08833306641b1414f9fee053a0d5c2a100860a9402281571b3e05fc712803909d63274283850109ee141475c8f1b00c607343f3820503323a74083819082ff010c152804502ae367c64e8c9f1e6e05fc2e281ab1dbe00f428384f708720c7c75c8f1b1e2e0b2c16080df039a11140428f091e0e0b845de41ab854a010c022817f1e6e171464e8c9f059e0c7a0a7c2a509ee3c6c1738f1481873fdc78a40459e26011471281b11d7206ac74e81c7036e0a940ca84eb0086327464f80c31b3e00fc06f81ef0e36440c03984031e32115421f831e8187011471281b7054a010c0ab8f19027a39f422a8c9d193e10fc7e684811e3502560218454808b3c4c02280d901b6030c6cf4045854a025478c814f1cfa01140ca84eb0086141c75c81c90e324144668414f87c202562078e7d012a053c0d3ce9d054a13ac20185530db21bdc21a813b1d7102562078e7d032a025478a83f5034e10a421684231e2d069e02283ef029d02560d38eb9008a065415284eb06de10a404a436f834e3ae40228195054a13ac1f98095812a1b8c37b836f03dd103e2418f15054a01140ca84eb081e025437186f70392080475c440f885a3fdc78b43f3885a3fe478b43ef8aa6036440143e182823c62082c10510a10e8e2418f14874305fc71242a5808611620a7c13d1b3d035e2418e7c8187053c75c4093829639f2021c0d701d603bc7128d9f0072010c0398c6301863c7c07a8f0901de367c0758e25008617b451d8558808703cc75c836f0db21bdc0798eb901d6389407a8f0901ae010c729819d03da0e5478840438daa41440618f1f01de367c0758e25007203cc75c80f51e12035c06383a10126010c15243a1832a06640c18e9c854b0a9476f82a1085e3c1a1b7c1cb1e210b9e24581411cf9030e0618f1905ce3c6c06383e285cf03cc75c81cd01d638940778d9f089a035c07a8f0905ce3c4c02d892522060e84631836f1fca3fdc78b88dd0542410a1d0c5531b3d030e78980f51e120b9c0778d9f00b603ac712803900fe03cc75c80d70806085436980c31e3611340e6874e818703bc0758e2501e63ae47898d9f0072100c10a86d301ea3c240778d9f00b603ac712807f01e63ae40618a9b1e21030e06380c90186112c2238f151e2e3fe42198ff286df01fc6cf803913862aa21b0cc21183e1a3a189c6250d560f02176d043126e119a174c62707c10ad615a8c4d0e690b6e0e0828313990abe193864f18b233bc2fa87f8853f450c3a190f5064e0e143cb884705060c0c1b582af02de07a4302428583ca139207bc0f7110a0a8a0adc49919b903763b984e88147329453140138cee19b401284290542004c61880a3048e0aec15f8f89101e0a142068ff709b61524861842707e6109420784b9089601145d080dc8147184c30786070c220e82009c60f192219e401285c300262f3416d40138cf219dc3078607004a170c5a780a300260b6440784111fee136c25c84891a860fcc20f841d0aea0fbc2a583611539028e0518013a0be004a051c0d30cf219dc01284290b860b644078411081a136c25c840f0a92109c1f9841f00c2112c02282ed0efa105c7e8818e804b189c1c280a7004a028c0ad83a30422296c42980d3053e0ba20adc0a317860e143028107004a056c63285ff178a40f20adc15b0ce6028c5e183850c0a041c0448627062609fc4d183c706de35dc5ec431381462f0c1c28605020e02246ad88d10061056e304803102b6028c5e183850c0a041c4d183131aee40f2189c0a317860e143028107011209fc564865102b61824648860d0c1600943138185082a1adc4b0859682b718340518bc3070a1814083802518ca17fc42d903c814708046a6402583fe0e14012808d86b21acc60e4025811a0924012862713460e143028ddb1786041c2cb80a318ca196c0ad8313194d196e3368d77207d028e032895c811b02341c285c303fe2f0c302810701462f6a012c025011b02344d1402583fe009232cc1eb0e8a1c541cd8bf11a8117d611b8745121517962f2811722861d0c81990f50ece201c3ee45e5899e029c1c28bc3038207a436d40ad83d202b22c1c727176d14c62df86230dcd12ee26986ed17ca1cbc0f486dc8923188c3328aab0bee40421eec0df0f990e86313853d0cea186a1cbc4d71b7a157a1b1c3b7085a064c4df80948653020c3f84187830e)) (q (ReplayFast.packedGroup 6 0x36e147810514aa132c31480b714ba20140708a6501b6288c44f847b109e271c50d85c9050e08fc12f4105820a0a3c08288e50b8212b40968763090a048682e8966820b293c52380e7816e2b4a072c747161a0392070c0b71911036e06788770996036c52780e103d212b40fd87630a1626442278fe5086628ac0148a4709a2118424783e514b225b428f82651ab9038632080e081cb12b481d40e1805218c449480cf085221cc43a866b20362b2c3f787f90f4e1d141cc82e50cba1344523866708c23c0c75a84bd091e110c1dc85b302ee05c43b68a1b06fa271c5978309077d036e49481eb019e217c06bc4d11c31033e35686af149e288c24f80b70c9e1fdc39b80cf12522e542698a46819f1ab452780cf0d5a29845218a470cce035c30e86eb01b329744028025165d035e3568a610d5e288c5278929045a1fdc39b89de819f1a0433f80cf03d204ac0de816f07a2291a067c295148d030e32787070fed02ae22f8ba2812f133c1c280a705b61e5a04ac3e70a2a1532039c4c71ae101a66eb82731e8d017e6a38dd6809708dc3bd40478b3e01161c48b1080870114021824d0636011c2f08a05135e295411e8c811ea6191a023c045008608fc02389c71ea6173a023c043008a08fc2de80ce808b02dc021ca1306361f7c126818700862f0464083fb191e1e644dc86711f6e2a543a2873b0e7a0a0c552913705720cec195819d06e20dfc4b4404397160c6c12687df030e32041fd825b14c500ee4ff8b7880732d942698b78801f032417c85708013002475c8039001e060a01ccf13008e367c0048eb90086100c8c98f18801f01147f280210072394c0238d9f00123ae40218c9d193e003c4fd855301c2389478480c3036606ec073400f801e3c5c02580451fca00cc78983b70072394c0238d9f0076002475c86d30daa1d3437883df0326148c74e801903b60634100848c8097010c1de404780123ae40ae80091d7205f478c800903323ae2022c0091d723c540228f1908fe060a022c0091d72051c73e8f1500123ae42458182808313f422940099e2600240e6800f1e2e00e4729804b0082389426980d8808300240238f15008a0102023c09701ae01a2020c0410072394c7898047001207340078f1700be302488180728097025c02580690082003c78b8f13076e00e47298047001211140e680db1c4a035c78a805f181202ac8818c1908320f4c039c073012a367a06bc043193a327c06b40db876e10b444b89bf0831035e7f280210066030c22a843d06da1a040d68191040a02a2061c43f00c62dba055c041001e3c5c0048445039a0214030805f21d1025e025800f1e2e3c4c1db80090072394c74e84b70a8e1c2c03d8193085210b41e98e250aca367c1e680e50196048a025c0391ca63c4c0238009001e3c5c0258e9d01f6065c25b80c30241012e0348f13001207340078f170072394c64e8c9f054a13ac06c8e250156037c0718d9f1e12012c16b831f0596025a055c2a500d202ac73e814b01ad036621684b481af13ac020800f1e2e002422281cd010a367c02d83dd032a3552055c069054a140428284eb0072394c7898047001e3c5c0048043193a03e47c680d9032a38942458f151fca00cc010819101560c640544045808a318a04bc1ad21a501a60078f171e26002401c8e531e32035c74e809703c2327464f847f1e2a3f941f883c300d22f5206bc0fb032e12dc3e280c39092151a020c0430082367c04a8f491e2902560228008808301ac7898057080a318c78e83f11e22156c1798f1e801301040078f170012110c78a84471e3e025478c80391ca63c4c23583f11fca28ec35284791e3a02dc56f4097807207a40b340959e323c4c200809680133c4c0048f1f00823c6404a83f508023c5404bca3b1e3902560048f1f1e22072c0208f191e36003c78b80850072394c02180971b3e00ec06f809505d61dcc0f18e9d032e035a04bc0091e3e3c440208f1b03d200e402180db020a025c17580c30ee5041602080611e2a3c6401c8e531fca3c4c23c846b114d036e78d804103d200e406d80e31c4a3c24043810d018707940b3409780123c7c78881cb001e3c5c04290e920a21d3c38b8097039600e4729819d121202240f682a11e120e4c2aa400980123c4a04ac05b209e0852004cf1105e6072c0208f19001e3c5c04280391ca611ac04a8d9f0186002404b80d9885a1f8a061c00f1e2e02140208f191e22072c17980951b3e00e4729840b1c4a036c216900321d1025e2058e24812b016c20180df209e025a020c0411e35017e06d80df171e3892020c0430f8d003e7fb805f1c4a010475c80391ca606747898047001e025421480d91b3e318c1f7405f88720252020c00f028e39f402f8f1b1fee122c78a400f801e417c712400f9e3200e47298043011e01040a78eb901b606740618f1b001e3a740f188f11e2611ac0498e7d1f1a13ac03840939c9604ec296837f11b2115a007c14f1d72030c78d80391ca6067478c809303ca003c37a8104801f1c6c007414f829e3fdc0bf41998902060e1638f1a82ff3c641d1817d828639f2061cf1908fe030a0a7cf191b3e3c4c09ec40300ad04ee6aa888b0a59048e021845281b310a4206843901b23c4c71286e30dee048c74e8ff70275048e01c8e53092a03ec21a8bc9024504ee09d81e307c5) (q (ReplayFast.packedGroup 6 0x5407889a1039226e418989bb0656076c31e89ad06ae135c270834b02823dca0edc015092e26b20e4c97d01ce045c00a89ad1c66052609589a081e304ac073c1f1039200544d680e71332269c26989b7188e1ea48a4822d1b8e26e2073c0f103920dfc0f884cd0c5225f43118015135a0f044d3866701ce26e418980571376118424e84bb029228b44d781d70ca611f20a4cbc3014e07a40e0816f0291039e00a89a701ce26b20e4c0f1039226e405b8015122626b44d3820f00ae193c3fb83d109a61cdc7bc81da839303c40f8863d06560e9c1ab80d10d0211dc2d3837281e3005422889870cd207c4314897d002a26b426580f1137202dc107864f0fde1fb481982150d9a08dc0a889af047e227c4dd862d208214942948ad70392015a10ac1f101e226e410780b712fa261c193898f19de08dc10a81510085085600a864f0fee1cdc4c3897d135a0abc4ef8912841f005453440f183e225f44c38327002a26b40788237066a1d0c7d58979131e088c10a40f183e225e40f88151135e261c00a89ad131e083c078891303d632a410ac8f71375083e4be8987145a08fc54a41f1802a07c44dc89ad133a02dc32787f70e6e269c26984ec8413047460141f1934225f400a89ad03e2263c1048913023a2eec3cd873d069a31744c3420983e2263c35989a108ba015c312801512fa188c4d682091376198c31a81ef0ace266440a83c10abe26dc4c386ed064e166c2fd420983e2263c426821c83e3269c4be8015135a26840f886e5122507c64be86230cce015c0f886ed0b6600544d689a100ae134c5ba899908ba128c6ba9031136634344d78cc5145a1e4480a829c83e300544d689a109a6128c3ad40958c6e0252044c1cb011107be1e98aa281e718a445240c78d6a031a020c0f30081060e41d818283db20ec53f41e58052298a0f0c66d111a2c820edc4a917fd072624e840883630cf41c540c7818e083a00ac9a7002a244c0e4898702ee06c44dd84610c82316c4dc87890c6202dc2688c6c839307244d081b11376275400a89a70cce316c57289b9136a1ab470c89d50c823a5c65081ed01b907264be8015122632bc0e441c5823a117c83386328363005448989a7038a263c0d8898702ee0e245f441b1934e0cac62d89b9016e06ac644802b06fa282a00ac1db18b626e40d88057051e268400a89bb038a02dc0d587ef12fa1e4c368899903c226bc02185991336029c1b341e198b626e400a81e1137506c61008015137606ac3f7897d0f2606c44d341e1804a07920d8c057051e26842538015137618b432281ef0a8a398c8538a51135d0056356805703c226e4318897d002a2684253901b0fde40cc3c98cc50da226bc4cc8aef1f6608dc3668986802b07140f089b90c62187402b89a70d5a19ac23084a120361fbc3f69149206600542d98864802b26e44be80152002261c0d8804283df199c26484a71c22353c08b809b03db113c60241e198a2076e0f081db051e26847e38a0b1025079605b8a0b191107861ab89b883b713241c28357137202dc0ed8627004a170c1f689bb1d0632220edc357137202dc14789a1135e076c4cc8c070e41076e1ab89b9016e26bc4db86650a2226320e2c1db12fa071414789a083b7316c4dc805712fa07144d084ad0942076c0c581250b321ff41a98f7483b7015c250897d041a1ad411b81db137608bc11a898683b725f40e289a1095a1314106884d03f60ab20e2c1c50393316c4dc41c588d21c8c4c084690e4618c40e280b70c921fbc3c987a7039213241038383134e0d04268833e83a30f4c02b41c9991226ea0e2cc2d039207140918a0a8393131c74141c5936e282c0098e80837719643cd41b78c3a0f3a0d9c5b5171106c63668ad7046e143414c41ab816e19320d3c355145d02ae3c987a7015506762db8c40833329743328de6832f1aac31c88e88327189c66c419186f6409431f86970f6613740f1820912d9061e1ba833a8307132c5d6417f973a0e24566417d97ae05c668583f919fd059e76c8ed507f236120b2c4290315053e263831882770df429f410f86561302082c5bf0dcd035e0c38c84819f290441d81268187125c31085f0805302dc52e81050186286c0148a3f148e117c43886c701b2033c49481770c62192c3f787a701ae12f2082ca470cce29940828a5d165e2ed2082c10514ca02dc32687ed1f563234523410594ca02dc32687ef0f262974082862d0186286c0148a3f1456129c0b283d3146a009409d859d021d04ee532862d0186286c5238029147e24a40bb893b0f52452405b864a81872974061837b005204ec53080b710ee193c3f787f70f261e9c39b814f02ce036437c835f14c9059e09d8a470052298405b864f0fde199c823414f805204ec53080b70c9e1fbc3d380c3149e28fc523845f146a09ec4c18ed114c9030e014813b14c202dc52386670c3a193c3f786eb0052298405b864f0fee1cdc3f787a70f26288c52786c701b224a437c8a650c82033c061413b816e291c082832b0276170c1be814f14ca00ac326414f816e291c33381050c4e00a451f8631068a192c3638f4b0fdd04ee05b8a470cce2cbc32341238c4e124a082c029147e126c65887ef148e199c4028f4a81b7297405b8bea805300a452380db0cce18c41058eb481b7041452e80b70cca201406d8b01149d) (ReplayFast.packedGroup 6 0x15fc0c288e111aa26ac06984be835b0204042807f0106068c19a833b118617dc08b85af030606b212bc37b0cda00040408085015e2ebc39488e104ae240a101c0010c8a01fc04185b9056e04ae11e812a836b224c3f79139103a00a400041af8a2616c20d0ca5d103a223a050c001001b02dc4c5400180022284050800d10b90286050887502a708f407340a190ea028418380e68143080c47f808100fe020c15987390e2626940d181af074e230a006c8ff001a02140a986ab04c20684415882d10423e743d7873f103a028441141a182a623fc13086ab000206840da88cb1136269438690f5103a028444141b5800222840a9826111fe23840408085134a1c3480a8b3d097d0686040808500fe21ac43181a1149d054e0a981b484c3316c47f415384060004040808500fe054c46d88a3034307ac23081a082a702040428153134a1c3480a825795322352101c00d106906d647f8c5b11c106be35888e0835b16dc45d415380022282006c8ff0002316c00640b58cda186c1b983c7022a119a006c00d00da02d4040808302a6240c45088930c6a279a0a9c0b511c2034e26b8902816b02d400680810106034c1ab8ea081a71aac31c8bec816b1aac31c800d17da02d418086ab0cd618940d681af0d1e10ec21140b5801a1aac31c8081010a020c05a8bed1d4902d600680b50d5619ac31281ad035e206434740b58d5618e4042807f01062fb4717400d85ce36ac17580d300fe0214720808501a601fc175800d1c8e0b9c1828e44801b0bac03f808501a602d43fd852d1c260b9c722848b1c86003403f80850106095c717400d80fe0214006800b017202ec2a0856d1c5206d413040d385ce02d417581530a5e034c1848c650bfe080a184c08300fe14bc2968e0f1c623fe4245875c840740f4019810722262f0c21040d381a6080a0a9c0b5071a054c1738e4d05d6020403f8e1d1c3e385c182c69911c6134c46d42e7816a0bac040807f0106138c0f187fb1c2a0e3441b84e0816b0bac1738313016a0f246ed8ea2816b021403f80831c5e0a442ee8e411c8e3f2c05a430180fe020c1ab8e2a816b02d472242eb814e0b9e45d8081010a020c47c88d50b6e145a0a9cd77040502d634c89028003000447f808d896240ba000c8e111fe40bc03e808100fe0d642578819011a21ac45488bf08ba000447a8883103a1d4c3aa87950e263a3c36881a3119a22dc04c882a800340bc25788bf11520d64359862500fe020c46d84e103de135c2b388b70eaa2074441837b19260ea40a9882b023a000472b408da05e12bc40c83590d660bac03e83590d6640bc25782e70f5e1cfc40e830111ea0dec3d387b7092a023405a88c8811b134c23083590d6640bc25782e70f5e1cfc40e830106f61c543d4875f0f2a1254040807f03460c144779031011a2092182c6251a1a015c74786d1105e0f0445c42eb85ce1ea43af879510ce21a423084d31d1e056c175886c86030b9c3d4875f0f2a220443d845f09a63a3c0ad888705d710ac47742e7810a3e7213dc6450085089e05b827a806f089c01b42e18d1209445cf42db965e2972119c233149d0b5e33890110e7a0c9c19d8989047a2742165cbfb170e00947ea42c19822304c3474227844e089442d42b9847a090c50242ab848615ec15542ad8932015a153c65710fa100c1fe8f20854b305464b429d890a0a3c090429596d226d2096c5b5136904863b188e50b8204b4090427d86760792050c64106fa280c5e28e1903c6028434b427b9e1e00a2132c4a100ad097e405878a821b17fc086423584da3642119c6cd152108be24e85f0845b252c74f421d822e083c680421586aa063a062c11d04860cec06285830e95083e12180e683e316d45da41db8e4a02ba0e4c3810026185a0b3c4c9062905265cd8166802b04ac078804b12e625f400a89ad0c4609f425788fd1376182c81d8057150e2662073c0f102560d344c380e7022e25f400a89ad12f2076a095c04b12e625f400a89ad01ce045c4dc8e33134202dc2908f0f180a26bc0928237030d012e0788381109a012c1af89ba809700544d684d70c6a012c4dc849f13c1012e02581e901e20e043598d2c809703c44be8015135a039c08b804b22860cec19b8987046e17cc1a68729137226dc4dd8bb51c662d7c52f89a080971d2c07880e7022e012c4898015135a1c4c0cf816f0e6e269c0bb8fdd09e2261c47989ba81e3012c4898015135a039c08b898f01e204ac5058149034b291461a4149825603c4505837d136e3a0461685b3009625f44c78015135a244c0f580e7022e1c44389900b0ed60cec1cd82370606049416e8ca1020e2142095c04b12fa263c00a89ad122607ac0738117130e31244d340f192fa039c08b80f11abe261a078c98f002a26b4025891301ce045c4be8f25186a05bc0f581a5136e19941198ca112e5012e02581490256261c07880e7022e25f416a88371d060a0c2e48491136d05260e489b8809703c44dd804b180e26bc331899901ce045c4be862320221bb42fc8727073e0522025c0150256261c03680f10256261c4db8e810b8626ec331837f01ce045c4be862320222ed437486e7064a26e438f900b17520cec02589b2825703c4073811712fa19a41938e83202103c600a89ad12fa039c08b80f1025626846dd898683b736ec4d040f181ce))))) (q (q (q (ReplayFast.packedGroup 6 0x186c2318c39058a014c80440b58a320a6411b807f005202dc12b82a113d101fe04e866d0c4e1464321832b0c3602d403f883d022b048c58640a9822e149a03fc07f00521464144829880ff027433686270a32190c195861b053201fc04e866d0c4e1464321832b0c3602d414c85c10996118c33686432012014c125826705ee249c05440b5816a045426380310c86027428c88d302560dfc10081cf1f0504ae014803104ca02dc095803113dd04ae5e98922822b00c4321809d0cda189c28c832b0c3602e617680ae816b00c401480b7016a02bc11b827080ff01fc4e580b8816b190c04e8031005219b431385190656186c00687f7016e170405a807f0172272c29e40b58c8a2bbc11b8257142a40d401d85670af901061a98f7e8063190c28c809d0c4e170c0208115098e00c41be832b016a098442d4123848e08c208ac02506fa19b4313832b0c36280c3b785a68083048c04e80af008200a405791190c86146404e8627065608dc33685c30c362ad4132800d0fde40cc05b813f0aba0b9c228812b0cda0df43228c9b022a06147ed87e118950b9e6b18845173104fe321809d0c4e0df42e1813f021e1f4c228413f805202bc88c86430a32096c04e883d0c4e0cac123866d06fa099405b812b0f7a2af444e83c5028a04fc2ba88d913f904ae5b490410de62f4c3d141238f1a027604e85c10a3200a400687ef2066048c6a886cc824702740918025139e0b9c014864502550b9e0148123013a009405b8257059b273c161c5b9153d0276014800d0fde40cc04e80af046e1b3453d409d805200343f79033015e08dc366809d0f262a04368805682470274014800d0fde40cc16180af046e0ac2009c4c70026048a161c5c10a32354415bc09d005200343f7903305631b342e9409d8052146400687ef20660a6411b809d05620cec08b88e5001a1fbc81982370d9a02dc6118256856300a400687ef2066146414c82370d9a0adc3138643048e2c3415886771fa6186a15bc0b710762104448887f04ca2cda158c5190532091c11b8029001a1fbc8198b0d056e1984009800d0fde40cc36686c1036f02dc0db409d813a146414c8029001a1fbc81982370d9a225415842b78a32189c32182b70c350276014800d0fde40cc28c8299046e0b0c3f084cd0b82410c804809d0a4e1162161c265005200343f790330a320a6411b86cd184613fa15bc619064a0ce2159c66d06560bb45e84289846e02dc138c9e904ad098688c844084b7092464880ae835b128c0d686fc84af06dc2f385f321dd09562548b3a8003000435c4203800241da0f1c00107d505e6000817883bf000487440178002005a0eacf6515c63dba0dacd4d018106be0778455214e2bba0d3c5bd04b5031634880c4834303145ae88d716da291c3558057074e316c1ab8843166a2d64215857716c20fc41f281a1034e065c5458dbb023a256c0128731161d069e55c831b184a3d0a0d0cc5b034e00bc4d540c5818a316c5ac40c580ae03142c380e6818b2db452381a1166a015c25183d70a4606b429986fd13ee01e457a895b018a039a0d6c3d70bde19bc29541ab984a2ae20d0c8f716d9066e5988955023a1aa20c6c0b7030f291c4fb8f0f16b903ee1a8813f028a070a026c64b0fde40cc026833b1816034a026c64b0fde40cc3668931009a29f2069c0b70c961fbc81986cd15122b6c53b40c98d5a19ac32089d50656328464c810f0b4e09c458340a1819207da04bc09720562472026c11d030d01061a98c7d0d3e252200ec0af1ab627cc14c400581de00147bb8f4901423dba002cfd90042034c2058fd9003a013407d80411eca338c0b28f7502ba378427b800503720f040f1903c82cb0fd402b40fb9cbe38f40ca88010336077c0c68eaa80833f64010804101a73f947b740419fb2007402089071d5501062058e3d1fb2007c00d8f65009a397c0208ecb214e03ec0698f750296378474484290599034e24a846b07ea197c3f18165128d01060ae80411eea26444a040a188fe3dd40a5848b1d1102167c18590810730ec19d40818c7a28f203ec117012d002e0558aa08003002c00080b711f22b3c3eb91491315002e000800b0102021448181ab0fde1e9c26188d48017239c00588ef01421fbc3ea91390e1e034c042808300fa068428981ad0b5e17242dc85b71932217445d86ad035d01f6473800b11de02843f787d50f4e1ccc38780d3010a020c47c8875040601f4289885d0b5e1e1c1be85b710de22ec0d7c02515d106b60428083035d02ee1498b0c81730cac5e282d506f21a0442581d480ff19ac28c86270c82175413483a51ab9002e05087ef001606b403f400b81421fbc005807f8f4e01f60408085118624ec46a400b800202843f787330cd601f4005813711ce2f4452f846304fe23e443a820310b9002e55e82690c820d2c314866b1a22000413280d307260214041800b1e7a1f3c79d815f05123afc1ca8f3480171a4400580b90176021403f8c3105a20d6c1be81b51c82384c1c8825521fd06d60008081058644644378a5f11be0f4446641ad8002099405087ef227202dc0408083064a0cac0d68a5f046e33bc1b5886081a7028445087ef0faa034c53841ad90da207444340d3836a1fbc3ea87a720661ccc387866d0c4e02040428b1910ea23e4101885d0b86095c11b81ad106a) (ReplayFast.packedGroup 6 0x1862cb80ce803302dc00687ef20661e4c00c809300c2028452e80b3823a0f5429040a18032003457f87ee80c3018c00c80610cca037437f8a5c80c3018403180190a46003405f87ee8127018403180190a4600343f780bf0cca03744cf8a5c803302dc05080930032071c01440198c8a079400687f90e8a0184002864100c62adc0498b3b03d60e641cd82e50fea1c743f790330fda02dc00c8119169603c45a388c10a260c2c5d5862f02262a043668241070e2b5c11c826d0a9e15442e683bb0405024e031802912a6018c00687ef206602dc00c861d04ca03ec6a78117012602cc05a86ea8127018400c80931852138c70c4093865619043408a03178a0f6c168817514420d440a281991396446417e80931ac50666002831b04ca20cc07340fb80c6190400687ed0fde006407d811386fa206c0d8810e81f740cc07d823702d2143449a824512c503ee36689348033027400c80fb001a1fbc30e8199001a1fdc39b80610032044c00281af16762adc4ef8063016e2544519890c835f00343f78793198a006207dc06300c21914089856a81bb19bc332823114b902fe322861d0dd616d441381e4816719a42f9866514320bbc19b40a180c202dc0318a4b017d018e06e80a1004a02bc11b800d0fde40cc05b806301ba028401280af048e0e14030864105aa0cac3508031103639e415f80b304d619fc07d40dd81ba061e396816b8a36003206ec061001a1fbc3c9861d003203747e3816b030e379c5a541878f261f0c7fa891716c905ae59d854516b1044e253825481bb0184050800d0fde191430e8fc1140203743758bf501562d7206ecb4101562d6a06cc3490dd5028630e8061001a1fbc03680d8813727e4073406380f60372030c06102260e1460d826513aa02dc33584c90d5a0c543228641003208040c38599035e1f4c0318c730f7607dc04d832b02b205540b540638d5a275405980a100c506be1c28c1b0992080433586ad062a006468d815902c2026c5eb8cff0f760fe41f88d0a830f1ab40c38f7509ee38620c3c66b09921ab418a859882270184356800d0fde1e9c0898e1906fe280c268816f049e044c03086ad001a1fbc3c980b700ae061c59a86d11f662c3a089c00d0fde018430e80d98226286437580d91381056e42c90488227056c0d7800d0fde40cc05b80af046e044a0d7c859001a1fbc30e81af139e0b0c37541af82b6170442c8631001a1fbc819861d0d9a08dc37587ed206a11745d28ad682b7001413d4061801a1fbc30e806102b6094c59a415b80c206bc3568e1909a2027400687ed0f3a1fbc05b861d093600a45e9825300ae056c4ab406180c200a40da85b9169625946578028838f09945e941b593de32bc49141af801a1fbc03081af0cde00a44b78b730b7a317c4f741af80c200343f7861d0dd6199c0c641138512095a06ec61d0dd6095c50c406184ca018203dc20b0d9a1b02030c1130d5a19045f38859001a45243f789d5016e0a84322861d01ba170c01881b50b2e2c9437586ad0f6219142cb83f1085206bc68b865d09fa0f8c76d8f8f1d663cfc6f58f9700c2071c06f85a10772110c10c841b1e5a01ec13582df03c506d630e85eb0dcd03760898859001a1fbc30e80dd0e5a1baa06ec5c5036a04ac08986ad0c822f9c4ea80b70542191434886ef089e1e242c78c9901ba13f44f58f81110a3b6c0e58f5501c62a0c7f741b5898e2d3a095c6ad18e627542194113816e1ab432080c906fa044c13286970bb6043c2ae86ef1a35031e333893e800b083400280c7032604ac26283810d5e19044278031036a0d0a106c20d025505a632280af010a3b92095c005018e0a84357807f197500ee01d84a52069031e00281690256031c1308538818f001428c884f018e32f2095c00502d202643208627045223940958473024108a68218237000a05a42e086410c4e19ac114824b00a6402426382a5000a05a404c86af056e32ea152c00502d2026432086270d5e0dec19942538cce1baa109c4a717a505a6367885913d226d2002c169000906468ac800c800b001442740bf92be00a45e98b42800b00141098191000a0b1c6a680bf186d0016002819107021abc2ed81b585f20eb20c8c19104a60d4c0da425399460646002884f018f221464b4005800a031c0c882b3117906460c8868d0d16031c016801b04a62d3c0c54191818e0014152835e818f0014606838113aa031c06a802d00360b8462982c9186502f660687b31a6a031c4e24005909e0b9c00288551905001631f86af1dc206445f3801905ce00343fb873718de134405b857318620d4c7b78005017a375454883fd09d90646357872903210b9e7f88c6e8567303431f843309be30da144c9c10d9a308a05ac0b5126616e448c40b5864e02d462b85b9122102d613280b51236275c48f42718b722592133c09d0b2d0986322809d0109091631b8958846302dc12b41cf8b1a2ad20d3c245034d05e605b8581172102260e582e501121bdc0bc413f87fa015a095c0550171048e23183ae817319ac7d240b592422f4c4f6409d8c86189c28c809d0cda0cac30d807f054202d405c85c10a3214f404e807f05420acc05ac09d0a320a64091822505aa00343f790330052146414c82370676045c47280b48247146405a85c1099601fc14c82a1013a19b431386430656)) (q (ReplayFast.packedGroup 6 0x4960018c4a8243000c7c2411980061f4a089c003144d0436001857e8217000c1a241098006227a082c003086d040e00183c081f7000c18c40f98006077207ac00302e503c6001810881db000c18f40e9800631da06fc00318f503760018bd4818b000c30d40a180060cac0368205014e1adc32080a0811712140904079a00a1f22031d0350dd5014600184c90d6a0e042e2804d0422029c4c9885304a204ba016c063005a01e482a802d00c601e406283830d660374174834d06aa07d4028808b161d01461c186b305d20ec44a1810b00a1022e5ac8057011607bc59a40dd81ba150403180790b26318206ec06300f231842bb834d01ba2d945ae8a471516140c07340dd80c616345b040c586aa1acc8178383042a05741d5405181d2014203cc0791571025e0df836905b101e6523806318b60d5c04b805701ba000c03180c501be2d645b686630a4600b4270807519c212747b984af0ca62cd40d381ad13ee084403c40df89c220e206ec06318b62d640628b6d0aee020459a83d71545035e50780e6812f018c62d8b5d00ae00b404b89f7004a2c3c06b85b716c9035e0318b590342188c117409781ae025c5b682a1072600b40d580e7047a1da40368a8a81af316c03140978d22022e0d0806280ff08f41838623185d018e5b2806301ae2dac0168097004a02bc11b8385001a1fbc3ea9033148e2c3c36685b7066a2a2c1928ba9013a2d82031c0d716d600b404b808b070a170c5dc82a116da19ac031812700fd035e5b58097005a099402b800d0fde1f543e180b716ca2d742da89a90d2a14445708b0e812f3f1c5b5861d19560642045cb6b012e00343f787c3016e022c08182371a1e2d92045c08b16d6025c00687ef0faa1f0c05b802d03662d92045cb6b012e148c0028b6d0116291a04bcb5d012e2dac0028b6d0c3a02dc32687ef01ae0d6c0ad40d796ba025c01680ff1515034e82881de812f000c2e1802d16d600940578237148e00145b680b712722a2c336857f08a100ce04b829e805b00b45b58c5b006500fe1eb8056805b256c0168b35195e291a016c03301a600343f7802d031608dc01f8a310b762f7a01fc0a91a0100b6019802d095a235c4c8402d81ae034c196802d0a4600cc256803f0319035e54580d3001a1fbc5239033041e1b32069ca4700662d7406980d71076039206bc0d30066062c124824711ae11d2069c087031608dc00687ef229240cc19a85f30c3a27dc0828b0e810f191413381ec807f2be44c84033806600fc5ac8ab912b607ac0438b6b001a1fdc39b8057093a13ca067c0b703b637140a84087951600cc55c895b03d632a40d0403f807e00cc55c8b5912b607ac043807500ae127427787bf0e8a30941cd403f807e2dac31e832b193635541ab834a810f00fc34881a116d500fe00687f70e6e09940198ab916b2277c4ad4033810e2d64067803f00662dac00687ef090e056a067c0cf0d6a291c01f803316d600145b6866d06f62ddc04540cf948e00fc0198b6b001a1fbc819800516da18b40c58237066a034c192837b18fa02ee112893716f5022e4fb899b16b90136001814e807f08ac06b80cf009a02ec04584d1061e00fa06bc0cf00662dac00687ef15162d942da8aae819f00cc0148b6a809b00cc5b580bb0026062c11b800516da18b405b804c8177021c5ac408b96ca00cc5b5800516da00343f68fab0cc61a6c5b0809d03e22d72043c4eb00662dac002807500662dac05b800516da127c634406b824a062a01fc03316d602dc5428327033500ce523834d18b62d640198a8b1b7604744ad403d8c061caa019c9791669003e001837d065619b43208bc50176186a001c6270c4a40343fe800f00ae000c34286270c4a18a43418cff07ea12846858b1d08161f22001c6270c4a000c80687fd1a35006e07787c68007003c0b08157001e136c205868300061a1c16e800f0d0a189c33d8cdf190a0b045f9815d18d6070c10d401783ca0ae4073400f810e003c8068bd6801f003c00b900d19c6000c6698cf105ca189c343867b0c4a057c1d68c7900860e54150830c801f003c31386250b32325200bd00d17ae346c07d8056801f015c80680f10c4e00d47f24003810e189c31285990006006c06e810c8007000c02b86270c4a003c2ca857917ae03b47ec8cff00420a6c68583f51a360584671400fa01a000c31386250ade003c3fe8bd6801f03b47a4400381ea1154035900d07e203d400d86010bfa000c18e91bf001d000e313806b1fca00d480686251fee18a402b80fb007e12cc3fe8c950d0a1a0c3e48003197e085c2838c7901be13dc69081cd1a2a111401e83b3004200cc07a805b00361a1c33d89a302620d8400b80d7019d005e65f86290032338c0a68c3f01f2005c101832905be1774692406b80ae4034035808b02e103ee203840319fd00fe67c84051a3500f601f803d191503c60be808b81160a045e5408b87ee0ffc5e340878c4e18943fe401b8036022c0168087125a3052067c5ff0c0217f433d862506420be40078697019d035e343867b06a6035c18b81f9075503761a98ce281af189c312824d01ad033e17d8d248097090c02540bf970a172c5c640b587121e82040c4af0101002e26a800a812f045c04b40a197f21d02049c4d509d901fe12d86270032190414c807f048e165c1628b4d0ef1) (q (ReplayFast.packedGroup 6 0x348a480071132187401e81330dcd00f605b8f53191100660528007170a011c0428019000e01cc003896e8033001c54b8047010a006400380b70c9a1fbc81986450c3a257c0f280ab1df231748a186b516362d0c08b803c803302dc3268381003202ae003864512be07943d28ac2810b02140038005016e19343fb873704ca1e0c2764047816e001c02380a50c9a1fbc3d38065015602cc58c816f005a2dc458980be816702ac02380a5016e001c0148a970c9a1fbc89c9033127201f462740ab81ce011c0528065016e19343f79033000e01b400c8a5513f22812052c005000e2e32023c6450086061c016800d0fde44e4819800714aa01f400c80bf0156129c02b4019800e2a5a007c04706c9001600c8005001e02cc1478085800e2dc2002c00f0166001c5b88019001e1914002804304ca033400687ef0cd602dc07386ad019202142e2876d0b32113c09589d50d5a035464c82f905fe172417e80a505a6429c3778856814b0b3c20580f6810b001c30e872d01b1003e00c800f00d608dc042809d01ba0064052809d001e01ac11b80b3001a1fbc81980db046503760168667001a1fbc819861d160e02e603d86ea801f02cc00c800f01720072007c34f024e003c49340b9846e006400687ef20660a3c11940039d62000a059c00d0fde40cc00c80b30172027404380af046e036c03d816a81b70cac1be838b021d02e60598005000e2b0c05c801904ca00343f78469016e001c30e8a55017e2a5c06c82af0e5902e6003895f04ca00343fb873713be02e2067c4d3005902e60028007158502ce00286450086029600691490c3a02144f48150810b021c00c40158d9a08dc00a40598c8a02e2025c0850a7100de2cb81ec802b033c0574007800e16ec01b80290b0a0052003c03702da0294003804b051e0322025c04b00b1001e025800714f600343f787a7000e05b4650816f02be2c52052c007014901660038a7a806f006401b800700b202960528663164d029600385230e5a26d202cc00d0fde1f0c05b80590bd217bc00687ef07b211b406d4037800e2c240b54007800e006402b8029001a1fbc3c99033016e148c30e80a501ba00dc2da80b317ed037600c800d22921874253897b0dce16d45a540a5800e049201bcac112f61baa003c16d025a03b4265816d025a20f4014800d0fde171400382371a02045c5628cfb201211940528036800f05b42e2812d0cda0df4195883d016e148c32282dd0622029414982c5000e40ec0ab856900ae03740ac817081db1714195837d0cda03b415e837081db22ac6ec80ed12b905c61f8858f03a904b6096804b805200343f7903302da012c366412d805205c41218859025a26120b8c0b7001a1fbc3e18d0f153d001e2658b4f000d02ce0598b4a824b00640b685c50c8a133c1c280a702e22f0c0e081ff03c204920b8c029001a08743f740cd985603320b6c227001a1fbc3e180b7047e343c50641618c3a1bac6448a1e829b11a400c8294828b404c4954033952a08dc019412f8b8e0462090c6230ffd041e0b782830a2d02fe0b08081168619b41be80bf0b8a1db402b807316e2127452a8623020e0d343558b8d0f0604bc0168b7108c22794090816c825f07a480e8be282432dc42ce8396820f2dc45c5802d148a0f4205fc05700e629543968b710c460884016407380ae04845c183e500e6041c25586b118e901ce1be866d0b8a01cc08583f10b1e15e42eb80bf1f2904861be832b0cda04842e2807302162e2c5c6802b00190486321802d16360cac3368413025e316c2568b8b016e09942cc8f96820f2e0c3968b8b016e00343f787d5020e2c1c09d8b8c820f19945808b70810305840408057020e04845a3851318b62d4400c8b3909f10486018814516a1041e0b080810b860cac33681070242073c5e84121832e175c59c863d065619b41ab828d02423dc2083cb3b16a2003401880190fda2d4c59c8fab19ee00b2040c5c30cca20f41be866d022a05340408c7d069a2c6407982830b2e05bc5a6827f020e06244d581d702e50206124811502e220f423a832b022a0df41c5810f065604540b8837d071620f458681751d4614d4040417580ea13842eb805701ce170c1be866d03ca165c0bc86b70a6e3e6c3b6854305f623ec4b88f4c821f20f4320800f024e043a0b9c02d00ea05cc59482fb0b5905ce03a802d065600343f787ed22921e9c7d58b4502e61a6c2098b1e82e700b403a8b451d5e28e20a6c14d022a170c33680f3069a165c7c58450829b170c08a837d0656039c1c5817305ba0534205859705450536195866d0c7a015c090840b13860a8c32a814c82e71e3414887f282e3170c1be832b02e105861be832b170a2d2c2e1811502c205c61238293203231f41314161907a2c340b9818302c2045c5cb81e504ba05c20b9c5c306fa19b40b9828b08a105ce41e8b9703ca02bc0068265046e09243f787f70f4e1cdc0b8811702e6259423a8b79045a00b20b9cb0d043d05c668c800c82c312bc81d4115907a0cac336811517a1057e364802c82b708dc0dd402b805600b2074c5c5098e03a20a8c865005903162ab85610189053e7b18f5f096e3a9a0a6c2a710660a5c5b388cf07ea08d20a2c5c31a1902e604e806080fb1b348a1823700f9000e00180b88193000c064411180060442097c00313b5) (ReplayFast.packedGroup 6 0x46c05482ab03c905c62878011035207920b6c0a90b6600140b5c07b12ee00f20b4cf6700ae3dc20b0d0530059057e6a280571cb902a60548065011a028a0accf9d00c10546093824303c905160a280e6808b13642698044829b135c0958b9480af0fe402b406f80de015a0a4c3ff00ad05162c0805682870fdc02b4133880a015a096c3e500ad04ae24e8056825318d40ec4113895a0a7205ec0bd02250446197811081270aa40944087897a1ebc397873f102a178a042c623024901760498087010201746504001800207ac042400183d6015c2c380011bc5042e76286551dad00e60a48056806300c41438038814f17140854097845e015a01dc057070a01ac2da866500762a4424e8c27005900ee05384cd070a04ac01d8a4f071209dc6548223060607a44089139012d04ae2da8032815f40cc89c807c80eb16d4332805900ea02ac05784d71abe045c12f400180020512093c0011715049600082d6823f00040bf40a38002028a08dc0011721043e00089f481fb000445840f98002329207bc0011f4103b60008aec81c700041fd40e180021e1206ec0010fbd036e00085a481b3000417d40d58002278a066c0011fa902ee0008bfa817300047f140b780022402059c001120902be0008a6e8157000455f40a580022b3204ec001161502560008a3681270004559408980022ca2043c001162d02160008914810300044a7407b800225a203ac001144901ae0008b9680c700044de406180022df202cc00115a1012e0008b9c808f0004596404580022e0201ec001154900ee0008a66807300044c44031800225d2015c00116a100a6000801d00262fea00ec001170d006600080271f662e2a00ac001059500460008a12801f1704526400d81c60222003c5971481001626380f88003006404e802d00320044002801d046e00043228061001a1fbc81991490c3a01ec4324001802200142348001000e02fc0364005801e00145b4800d0fde40cc0088019016e19140358265208208dc00a400f802211a400380bf001d005601d8c0b04f9003e0078019065631f41bd8b191d7a35541a8860901760a62008c019013a00a400a800f18fa303c00c80e706a600441a38265005603f40608147028628a2015c6450096062a014c02904ca00aa014c00f001a1fbc0028a8d0c3a018c00c86eb0de614240149033150223143668237013a003c01880188057039c0028019001e00343f78015005202dc5e98a8d206600ac2e089350d9a27e411b8923070214245cf809d006305a44688353026e2d22015c61d0f461baa00ac265008a00145468015001a1fbc81980190c3a00c40168005151a000400687f70e6e1fbc00c861d00c600f449b845f0c5a0a6428680930fca293c1938a90802b06540028001001a1fbc0078393003202dc0168045007200ac08b8015046e02bc14c8d5b129a234201ccb69001a1fbc8198038808b003c000801900da31f40128e87057602ba00ac029001a1fbc81982330d9a2a9c00a8a80807b285437540398c3a00c601280af046e02e2015ca8d016e18740318d4f05b6058200ac4a5001a1fb47d587ef0f4e1e4c6228d0719ee1c24589400f800a0a54015800d0fde40cc3228005000200640f28039158e00c42db8a6d15620054012800f156d00e6015800d0fde40cc0008019000a00c401c8025007702bc11b807a8073001400c8001005600c432281e5001a1fe43a287ef227240cc00780470072168c00a8b528073001400c8001005600c4042400f800a0064000802b006219140f28469008a003c2e88e33152100c632281e50d6e00343f68fab000e00c405f832b08d200e401e803b008b1dfc4b5403b801a1fb47d580b700761ddc03a839c8077392401d8962807b16dc081897116562c5401dced3005900e61be802d00721fa2015c6450002039c015805903ca276401e803b206a38d402282cd00da09c44914045801a1fe43a280b715760114414859f141900f602c803d13d1016605b8c89005700343f79033000a039c30e8a1500b10006002800100562854073861d001a1fbc81980598dd617cc3328a1118ae29aa015c02b000200640028025010e09943228b5312d638d40f2402b803202bc11b8001000a191459581e518e22da40db4001816e198c3168001005627a4137402b80b2131c00c85c1000200ac82180738f5a402202cc0190c8a2bba023c0590051000601580b70c9a1fbc81980190b86000400980af046e011c33680f3010201cc6444081816e1bcc6444047803200040098046800300ac000802901c2020400785d1151d003e05b864d0fde44e48198c5d064e2594007893c81030064014802b016e19343fc87450fde44e4819805901020064042c6c1010e2a02040c0150b462ada02cc935002a254a000c019000e020401480e7005602dc326803100b210a43fa871d195e259441889630b960bd412c82651a9e2f7469d80950236047c000405980b2015a039c64504fa32cc0f24059816e001c014808104261e8c6444047815e08dc05b864d0fde40cc316866300f609ba018c115006100ae05b801900b202bc0238237005224e40708385016e1934360832b0055011e0238059803200940148059016e1934042807306560dfc0154085816e0064322825d127101ce166814d1501011e4f480e0807b021c00cc019000a)))) (q (q (ReplayFast.packedGroup 6 0x2eea00cc1e5007a00ac00c807b0cd200540bd4019807a19a402e802b0c420054338873d0e7e006403e81e480330064093803d002a079407e8a9480330054015862100ba00f4012866903ca19c439e8080800b017400c801d03ca00ac2e08005007a02a48a1874b0e4e1174047401980ba0794263801d0d6a00ac093801900f6014401e80fb01fa01ac01f87ca80a3049c0f2845d0152450c3a58727007e11c200cc12703ca1ad402883830032081c00880fd007a01ac40482b480bb039c02e801d0056188400a800b0096198c338873d00da0194061806080db0794015801d00f6317404e803c80bb07940158621002a002c02586630ce21cf400e8011047a27e419d803d014602a4036401d83ca0174150801d00f6029400a80f91abe3c9401e80b9001e002c05381a500c1017600a801d005601ec0f2806b0cca00440a984fa80670e243318671016a1cf439f80ac803b0054052801d0096002c0f2807f007a00cc0f28015152a07940a98010803b079405286910cc600ac310801500fe00f408f801d01121bb46af87270196017200ec03d0bca035c0084015802a0072041c03d013a003a014c03d00c202940b080db19510056014806b0b7216cc0158011002a018403d8087007a02e404880a503ca028c5dd815b0105024603585b9013a0042043c01500520184015809103c900a603585b900220054014807b009a00f401680a5005611740bb809b00961364043409b8056190435681c503c9013600786ad0099024e00584c70d5a037c05e85c101c5024607c8dba8103026c008405d80561b840e88cd4801700b402e84eb03ca002c00e86690c461ffc80a808902b2104c035405d83ca188c0058669003a3f9c02e801103ca026c005405d80c200b423086ad001607941938623011219a4335805d02ce01ac09384130a2202048a187490e861c7c80a86bf0b52311c31585aa8103018402e80cb01110176030802d08c2002c0f28623003a01ec0bb8d5f022e028c395860b0f121344063400b801600f404486cf00ba0074040809306fe01ac01680e703ca19943118531047a1bb480583351f6e1cbc2fc83251d15020602e831b00220794073807b0c4608f417880910162320202ec6cf01b9002e01e809d0016079400e805d019232840b78f2500f6036c0cf405d80ba01ac0f286230cca0074376872f01120204016841302b1020608b800b06fa00b443784130b86049c62a8283098a12b439581fb0c320dda02ec02d03ca188c005806b0cca007408e81070826020402e4107803a0df465081071789047600580c8822b3db475484b71ed103561ab80d51baa04547b780571ec90456421867f0cfa316c03c40d5908619fc33e8c5b06ae035403c8dcd02663d7203cc07908a103561ab81430292372a068c15f1cb5027606a864316320a841a6809306560d4c068809c81ab0d4c1a68c7d0542024c61e409d9aa60d2a007c00f01760354093861f0016012c37586e70f6e402c3ca81e5013a03e4015803f179d0276052800b00f6187c0a68061013a116c01684d9148a031a04ec4c5041e162a007c1e5001e0274025400f8c4601ac06a802b001e1ffc37d800b00f6012c27d813b046e1b7c08d400f8056002c03d80f90096328400780db04120182007c45d001e1e6c047c2ad08dd003e00e84c702de002c03d85c30e2a1cf40d1827d011e08dc220800f20b9027600586230cc60df4336806b013a1ffc19581150df62ea408d409d80d6007408686b70c2d020604e811d0101044e7ab80571eb103ce49b8330819700b4214828f022e02240158201099201ac00a841301960dfc07981c30f56023c3818430819701ac00a802b022e18847e3803d0ffe022410084c9202a1bec829816f019606e40de80110d16310c1438127033a3eb45d240f386fe01ac07981bc8123024418d80dd17de0bc2086c52308d202fc03d80a50096188c332803d06ba044c00e867081ff054454a407f801603fc052809300fe0792050c62303c9008e01180a102e204a4025800b06fe02840b8812e814319b408680a0825300b4044806b0826049c288861f06fe04a46e183250f561c7c191819c82e319f400580188233410c007407f86560dfc0168667002a01fc07340a18016010a049c00b0021008e036800b8142024c005837f140600b40b7864102e2049c03585110cfa008c70c40a186fe002c16a828306561a8408c81730b923ff2049c00b06fe0cac32080930cda171426780a7014105ce0b8812700d616d4288861f1555008e34b84d10b9205ca005c02d08c20dfc5e2800b194200b40c2816f004605c4093828300d6144420a81750fb61cbc7d7808882eb0674044400b805a01840b88127001605d402586630c3e3cc20bac00b009641e4035400b8016022408190210d6d002e02580890056125c0054171805a0794311806b0cca009400a808908261bb43978dc302e2012a0b9c757011105c6016806b02e6170c0f2801506fe04640b84173804a02220b8c4130cca23b40ac41618d2200f408f80a50bca0792079c16f02c103a654a803c8027046c2cb81450026038c0c984f518dd004e07180130b86019405480d90bae349c079802d1ce201ac35d84211f32104c04440e382e616442bc80e3070203a405380d90bae349a071c5790236049c05480e302e105ce09380ed01ce) (ReplayFast.packedGroup 6 0x1dbc4ae84e5005600340e98f42800b007c00980070002063c017814703e607f401d8067169204442b18269006e0b1c478903d0009006e0038163003606e40038451174e0a14267843f00f2001200dc4510026001c000802302c604dc09c81032079001e0098041003e03bc6a6801302ae006c0038043002a052c008840b01ce429c01f802105c63bea021c783001e3b22013c027001500f671b80571c7100867428e5b1c6e04d4761401f803e008401e80e71f260004228804312ba270c135851d0a7900f60108048805b015c13c8f42804f372c13c8f408043004c0a5802f0696184c7c9803c803f136c1f88013031e3e4c01e814101a230040108017005e177c2288af30852007c24a8a2100721d640e583cb005a10345d38bc900a100860108012803f004c7c98c01003e00860a38346803f012c00980210536013c7c98c010012177c3b784e508a210a402a80d10492009c0298015002e011c01c81cb00a20134073801f1725014625a87771c7d013604b84d719821622025c4db0093164c00040478bae188459c8ce480833e4c228815d0816055c02040459e86015c7a0404196fe0122018c031002500e60898dc8801b015c7a08f6308920032015cd591ba6122c6e640138082004a012c0f10261007e004806900be152c656401388a2009457980130fb2007c4c88044804b009400983f1008d0096009802b004a19f433f8079008d004e01c802b004a19f433f86a300f2004a01cc039009613847b9404b807201dc1f8812d1ed5011e0238dcd027a3d72023c165027e372a022c2ad02562cea021c5c10b25000606a8000801f003c5f1404196c6000201ec181000100ee40f800080731e3c00040379d460002019cdab000100c62588000805f18f4000402b8c760002014c58d0001009e007831a804b176400040238ca6000200ec357000100460088952802f000424a80390aee19540858bbf00ae3b0a00ac4af0001004607380010022316c59d4011801e00041ab812b156e07ac008801516a61a9c067800f02562adc0f58b950f6e1ee43df90330ebe1d843a29137073627bc0008577147e2d2c5198b43017e1634158828d168e09b40f34015801e00041ab812b156e07ac31e86910c6a053465484d70f721ed4540875f1f5619b419587bd071e157c1a5814b01aa031459c4011800213ac3c78ec716a608ec444400f80020d64000902f02020004046895d01810016002802c80173bf477d80571b190016002814e800f000474a842a800b2f8402b81148007316c000c00700161a440f280030002003c002806b00220094086401183ca188c00b802c801f1144001800700161a44007802880170044005801500c1002e00080051076002c059401580020014003804b01ca002a008c00700020044012801c802313ac0008007000a0044011883b0e8e2c3481d8495002a10345e4802c8047002c023401188520072003c00700210076005804a800f001c01640198ede138a003c0cd000d005e005804b0112118400b400783ca001c005801909b2012a00cc667024240540358c470111005e26c8018800f001c03f8017000a00042e084cb066204640394017800a00dc0004007800e012c00581e5007a199c1938001000a40445758a94800f00f4050878080030004001801703ca001c00e8027005602bc3db802300b202ac3ba8e588047000400b8023000e009c01585c5000a049c30f803a805700740f280ed01fe009c0938001000a079400b861f0046000c0038385099a01ac03a80ed003a00cc0314027800a0a3c00b401d802e008c01e4017800e0074013801700f61fac0164027803a0004001811e803b000404140178096000605d80008023000c0524001824e00040f2820f01d1000600580070006013403f806b0176049c30f86650dd61edc030812b0006049c052800109e5001e0218003800a000c003800b0996042400b81270022009c04984dd00e21eca00bc4cb021218fc335809901e60cc4472811910760414239808a8023000c003863f0d5e002c00284cb02122fb4035824d002e1ff42cc8eeb006201ac003800b000a132c0848017024e1ff4001863f0d5e2fb412685991dd6043c281803c800f00b400380a903ca0194008804b09b205aa008c09d002200ac00e8667000e02a40018643008200bc07b8085012900be00180070c86010433380a903ca188c0928007009613640b6402b800a0a3c003401d8b7e199c00380030c860104054808503c9005600284cb0b8a2bcc4728079024615a2003c0030c86001c04e8040800f039c00380150b8603842d981e50c4619c439e803d13f2004200ac0070b66079400a80e880333f14035401582a2039a003c4510006190c00284cb000e1464198807909b600543a38a79013e116200ac353005e139401680451eda3d8c02b8dd2802737447b080571ed5001e3fe859906a600b402284e11eed000e00a80030026165c00384508007000c00a85970032175c06c801d07d214ea00ec11b028a165c0968f948033046c0a28597002a410c14d800708a2039c09680a91cda3dbc3a88155121e09d2003c1ed0009000e00a800500161abc2e080070996072430a86090006369a00ac57903ca049c0738a3300d5001605b801d00320dec002835f0095001600c807f000a01840158621002a198c37687270146)) (q (ReplayFast.packedGroup 2 0x2574005802d004d00360038001003e00a4004856302c600340684009801209cc4ae89c3006a3f94022400d80de007c00380010ac6157409c805b09ce114422c842901d605a401c803d1666072c17980d3112d001600980050036050400f8007000200a40ca818f005e00ec033856301ea2d5c00b80390016) (q (ReplayFast.packedGroup 1 0x242b18016800b002c00f8013000e00040148015000a372c008803f001d002e00f8013000e00040148015000a063c01780090aae158c006802500aa) (ReplayFast.packedGroup 0 0x74000803300060062000c03101ce353400f8013000e000401480051af2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34094 : (runProg 6 (evenMask 217) (s34094,get4 s34094 0) p34094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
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
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h56 h64 h76 h84 h90 h91 h95 h98 h100 h103 h104 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34094 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),Z5297,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1832,Z6100,Z1832,Z1832⟩,⟨(R u121 Z2951 121),(R Z6893 u98 98),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4383,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5548 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u43 Z2196 43),Z6359,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3203 126),Z7220,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4724 u56 56) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1177 u95 95),(R (R Z5704 u100 100) u117 117),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u104 Z2491 104),(R Z6628 u98 98),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3441,(R Z7539 u98 98),Z3441,Z3441⟩⟩,⟨⟨Z623,(R Z5102 u84 84),Z623,Z623⟩,⟨(R u126 Z1541 126),Z5852,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2676,Z6787,Z2676,Z2676⟩,⟨Z3656,(R Z7792 u95 95),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4059 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z830 1),(R (R Z5348 u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6164,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6939,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z290,(R (R Z4459 u56 56) u120 120),Z290,Z290⟩,⟨Z1076,(R Z5582 u117 117),Z1076,Z1076⟩,⟨(R u43 Z2250 43),(R Z6416 u95 95),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3258,(R Z7333 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R Z462 u12 12),(R Z4933 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5745,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2548 121),Z6702,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3500,(R Z7605 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1649,Z5878,Z1649,Z1649⟩,⟨Z2729,(R Z6809 u95 95),Z2729,Z2729⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4140 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z878,(R Z5380 u90 90),Z878,Z878⟩,⟨(R Z1975 u98 98),Z6228,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7003 u95 95),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4577 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,(R Z5639 u117 117),Z1110,Z1110⟩,⟨(R Z2320 u46 46),Z6488,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3322,Z7437,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z576 76),(R Z4992 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1375 91),(R Z5775 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2613,Z6733,Z2613,Z2613⟩,⟨Z3550,(R (R Z7689 u28 28) u98 98),Z3550,Z3550⟩⟩,⟨⟨Z703,(R Z5197 u90 90),Z703,Z703⟩,⟨(R u65 Z1698 65),Z5988,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2815 126),Z6832,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z943 u27 27),(R (R Z5414 u90 90) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6292,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3124,(R Z7138 u95 95),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4663 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z5680 u100 100) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u109 109),(R Z6560 u28 28),(R (R (R Z2448 u103 103) u107 107) u109 109),(R (R (R Z2448 u103 103) u107 107) u109 109)⟩,⟨Z3375,Z7494,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z592 76),(R Z5047 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1461,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1461,Z1461⟩,⟨Z2648,Z6760,Z2648,Z2648⟩,⟨Z3611,(R (R Z7744 u28 28) u98 98),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),Z5258,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨(R (R Z2877 u103 103) u117 117),Z6865,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z801 76),Z5302,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1839 u40 40),Z6116,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2955 121),Z6898,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4400,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R (R Z5562 u109 109) u117 117),Z1044,Z1044⟩,⟨(R u43 Z2206 43),(R Z6368 u95 95),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u126 Z3207 126),(R Z7255 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4905 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,(R (R Z5714 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u104 Z2500 104),Z6644,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3447,(R Z7578 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z637,(R Z5113 u84 84),Z637,Z637⟩,⟨Z1557,(R Z5859 u117 117),Z1557,Z1557⟩,⟨Z2686,Z6794,Z2686,Z2686⟩,⟨Z3666,(R Z7812 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R (R Z5356 u90 90) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z6180,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6965,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z294,(R (R Z4483 u100 100) u109 109),Z294,Z294⟩,⟨Z1082,Z5586,Z1082,Z1082⟩,⟨Z2259,Z6428,Z2259,Z2259⟩,⟨(R Z3263 u95 95),(R Z7355 u28 28),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1245 57),(R (R Z5750 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2579,Z6713,Z2579,Z2579⟩,⟨Z3512,Z7615,Z3512,Z3512⟩⟩,⟨⟨Z680,(R (R Z5171 u84 84) u109 109),Z680,Z680⟩,⟨(R Z1654 u95 95),(R Z5918 u95 95),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2740,Z6814,Z2740,Z2740⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,(R (R Z5395 u90 90) u109 109),Z909,Z909⟩,⟨(R u7 Z1995 7),Z6244,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3092 u64 64),(R Z7045 u98 98),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4587,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1115,(R Z5648 u117 117),Z1115,Z1115⟩,⟨(R u126 Z2390 126),(R Z6504 u98 98),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3328,(R Z7450 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z580 76),Z5002,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5781,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2629,Z6741,Z2629,Z2629⟩,⟨Z3568,(R Z7705 u98 98),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R Z5206 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z6000 u98 98),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R (R Z6839 u28 28) u95 95),Z2825,Z2825⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z961 91),(R Z5513 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2136,Z6308,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7154,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4684 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R (R Z5685 u100 100) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u109 109),(R Z6576 u95 95),(R (R (R Z2453 u103 103) u107 107) u109 109),(R (R (R Z2453 u103 103) u107 107) u109 109)⟩,⟨Z3384,Z7501,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5054 u56 56) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1471 u30 30),(R (R Z5834 u109 109) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2656,Z6765,Z2656,Z2656⟩,⟨Z3616,(R Z7748 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z758,(R (R Z5265 u56 56) u120 120),Z758,Z758⟩,⟨Z1788,Z6048,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z6878,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,(R Z5309 u117 117),Z808,Z808⟩,⟨Z1876,(R Z6130 u28 28),Z1876,Z1876⟩,⟨(R u121 Z2959 121),(R Z6909 u98 98),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z267,(R Z4408 u117 117),Z267,Z267⟩,⟨Z1051,(R (R Z5569 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u43 Z2212 43),Z6380,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3211,(R Z7270 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4917 u84 84) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1206 u56 56),(R Z5730 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2512 57),Z6660,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,(R (R Z7588 u28 28) u95 95),Z3454,Z3454⟩⟩,⟨⟨(R Z650 u109 109),(R Z5125 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1579 u27 27),(R (R Z5866 u56 56) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6798 u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3707,Z7830,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4109 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z5365 u90 90) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6196 u28 28),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6979,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z298,(R (R (R Z4502 u56 56) u100 100) u120 120),Z298,Z298⟩,⟨Z1095,(R (R Z5605 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u76 Z2287 76),Z6452,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3302 126),Z7379,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4971 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1279 121),(R Z5762 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2585,Z6717,Z2585,Z2585⟩,⟨Z3524,Z7631,Z3524,Z3524⟩⟩,⟨⟨Z689,(R Z5181 u84 84),Z689,Z689⟩,⟨Z1658,Z5956,Z1658,Z1658⟩,⟨Z2745,Z6818,Z2745,Z2745⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4184 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5401 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R Z6260 u95 95),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨Z3102,Z7091,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4636 u109 109) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1121,Z5652,Z1121,Z1121⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,⟨Z3341,(R Z7464 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z584 76),(R Z5017 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5786 u56 56) u120 120),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2637,Z6749,Z2637,Z2637⟩,⟨Z3591,Z7716,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),Z5233,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,Z6008,Z1720,Z1720⟩,⟨Z2842,(R Z6844 u28 28),Z2842,Z2842⟩,Z3794⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4296 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z974,Z5520,Z974,Z974⟩,⟨(R Z2161 u46 46),Z6322,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7172,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4704,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6594 u95 95),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3390,(R Z7514 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z603,(R Z5066 u84 84),Z603,Z603⟩,⟨(R Z1495 u95 95),(R (R Z5840 u56 56) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2661,Z6779,Z2661,Z2661⟩,⟨Z3632,(R Z7753 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z783 u12 12),Z5275,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6060,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2943 57),Z6885,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R Z5336 u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z6144,Z1893,Z1893⟩,⟨(R u121 Z2963 121),Z6925,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z271,Z4420,Z271,Z271⟩,⟨(R Z1072 u117 117),(R Z5577 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u43 Z2244 43),Z6404,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3231,Z7309,Z3231,Z3231⟩⟩,⟨⟨Z446,Z4923,Z446,Z446⟩,⟨(R Z1229 u84 84),(R Z5739 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2535 121),Z6692,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,(R Z7593 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z654,(R (R (R Z5145 u56 56) u84 84) u120 120),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5870 u56 56) u117 117) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6805,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3713,Z7842,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4122 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z866,(R (R Z5374 u90 90) u109 109),Z866,Z866⟩,⟨(R u104 Z1954 104),Z6208,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3045 121),(R Z6994 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4531,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5629 u56 56) u109 109) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2313,Z6468,Z2313,Z2313⟩,⟨Z3317,(R Z7413 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4983 u109 109),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1312 u28 28),Z5768,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2608,Z6724,Z2608,Z2608⟩,⟨Z3533,(R Z7650 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z699,(R (R (R Z5190 u56 56) u84 84) u120 120),Z699,Z699⟩,⟨(R u1 Z1672 1),Z5968,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2781 62),Z6828,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3760⟩⟩,⟨⟨⟨Z88,Z4232,Z88,Z88⟩,⟨Z921,(R (R (R Z5409 u56 56) u90 90) u120 120),Z921,Z921⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),Z6272,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨Z3119,Z7121,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z335 7),(R Z4646 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,(R Z5665 u100 100),Z1126,Z1126⟩,⟨(R u43 Z2413 43),(R (R Z6536 u28 28) u95 95),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3355,Z7472,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5032 u109 109) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2644,(R Z6754 u28 28),Z2644,Z2644⟩,⟨Z3606,(R (R Z7734 u28 28) u95 95),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5244 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z6028,Z1729,Z1729⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6850 u95 95),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,Z3806⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4312 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z982,(R Z5538 u117 117),Z982,Z982⟩,⟨(R Z2186 u98 98),Z6342,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3199 126),Z7195,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5696 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2487,(R Z6614 u98 98),Z2487,Z2487⟩,⟨Z3424,Z7520,Z3424,Z3424⟩⟩,⟨⟨Z615,(R (R (R Z5080 u84 84) u90 90) u109 109),Z615,Z615⟩,⟨(R Z1499 u95 95),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2668,(R Z6783 u28 28),Z2668,Z2668⟩,⟨Z3645,(R Z7767 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z790 76),(R Z5290 u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1822,Z6075,Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z6889,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,(R Z5299 u117 117),Z798,Z798⟩,⟨Z1833,Z6104,Z1833,Z1833⟩,⟨(R u121 Z2952 121),Z6894,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4391 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5559 u109 109),Z1023,Z1023⟩,⟨(R u43 Z2198 43),Z6360,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3204 126),(R Z7240 u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4727 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1182,Z1182⟩,⟨(R u104 Z2495 104),Z6632,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3443,Z7548,Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R Z5107 u84 84) u109 109),Z625,Z625⟩,⟨(R u126 Z1542 126),(R (R Z5854 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2680,Z6789,Z2680,Z2680⟩,⟨Z3661,(R Z7799 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4067,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z6168,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6948,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z291,Z4467,Z291,Z291⟩,⟨Z1077,(R Z5583 u117 117),Z1077,Z1077⟩,⟨Z2253,(R Z6420 u98 98),Z2253,Z2253⟩,⟨(R Z3259 u95 95),Z7336,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4934 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2560,Z6708,Z2560,Z2560⟩,⟨Z3501,(R Z7608 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5156 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1650,Z5898,Z1650,Z1650⟩,⟨Z2731,(R Z6810 u98 98),Z2731,Z2731⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4168 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z879,(R Z5381 u90 90),Z879,Z879⟩,⟨(R u7 Z1990 7),Z6232,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7016,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4579 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1112,(R (R Z5640 u56 56) u120 120),Z1112,Z1112⟩,⟨Z2321,Z6492,Z2321,Z2321⟩,⟨Z3324,(R (R Z7445 u28 28) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4994 u100 100) u109 109),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 Z1376 91),(R (R Z5776 u56 56) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2619,Z6735,Z2619,Z2619⟩,⟨Z3563,(R Z7690 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z704,(R Z5201 u90 90),Z704,Z704⟩,⟨(R u65 Z1700 65),(R Z5992 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),Z6833,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z954 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u121 Z2117 121),Z6296,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7145 u98 98),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4671,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R (R Z5681 u100 100) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u109 109),(R Z6562 u28 28),(R (R (R Z2449 u103 103) u107 107) u109 109),(R (R (R Z2449 u103 103) u107 107) u109 109)⟩,⟨Z3376,Z7497,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5048 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1464,(R Z5831 u109 109),Z1464,Z1464⟩,⟨Z2649,Z6761,Z2649,Z2649⟩,⟨Z3613,(R (R Z7745 u28 28) u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),Z5261,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u43 Z1770 43),Z6036,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u57 Z2935 57),Z6866,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z802 76),(R (R Z5304 u56 56) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1843 u40 40),Z6120,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2956 121),Z6899,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4404,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1046,Z1046⟩,⟨(R u43 Z2207 43),(R Z6370 u98 98),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3208 126),(R Z7265 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4907 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1199,Z5715,Z1199,Z1199⟩,⟨Z2503,Z6646,Z2503,Z2503⟩,⟨Z3449,Z7581,Z3449,Z3449⟩⟩,⟨⟨Z646,(R (R Z5115 u84 84) u100 100),Z646,Z646⟩,⟨(R Z1574 u27 27),(R (R Z5860 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2691 u56 56),Z6795,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3670,(R Z7813 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4091 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1930,Z6184,Z1930,Z1930⟩,⟨Z3018,(R Z6972 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z295,(R (R Z4484 u100 100) u109 109),Z295,Z295⟩,⟨Z1083,(R Z5591 u100 100),Z1083,Z1083⟩,⟨Z2280,Z6440,Z2280,Z2280⟩,⟨(R u126 Z3291 126),(R Z7360 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4950 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5751 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2581,Z6714,Z2581,Z2581⟩,⟨Z3519,Z7616,Z3519,Z3519⟩⟩,⟨⟨Z683,(R (R Z5174 u84 84) u117 117),Z683,Z683⟩,⟨(R Z1655 u95 95),Z5942,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2741,Z6815,Z2741,Z2741⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5396 u90 90) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6248,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7046,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4623 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1116,(R Z5649 u117 117),Z1116,Z1116⟩,⟨(R u126 Z2391 126),Z6508,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3331,(R Z7451 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z581 76),(R Z5008 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2632,Z6744,Z2632,Z2632⟩,⟨Z3569,(R Z7708 u98 98),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),Z5222,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1706 u98 98),Z6002,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2836,(R (R Z6840 u28 28) u98 98),Z2836,Z2836⟩,Z3783⟩⟩,⟨⟨⟨Z141,(R (R Z4283 u90 90) u109 109),Z141,Z141⟩,⟨(R Z966 u84 84),(R Z5517 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2151,(R Z6310 u28 28),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7155,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4688,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1143 7),(R (R Z5686 u100 100) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2454,(R Z6580 u95 95),Z2454,Z2454⟩,⟨Z3385,Z7510,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5055 u56 56) u120 120),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5835 u56 56) u109 109) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2657,Z6766,Z2657,Z2657⟩,⟨Z3618,(R Z7750 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z774,Z5266,Z774,Z774⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6052,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2940 57),Z6879,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R (R Z5310 u56 56) u120 120),Z811,Z811⟩,⟨Z1879,(R Z6132 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2960 121),Z6911,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z268,(R (R Z4411 u56 56) u120 120),Z268,Z268⟩,⟨Z1054,Z5571,Z1054,Z1054⟩,⟨(R u43 Z2213 43),Z6392,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3228,Z7274,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u56 56),(R Z5734 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2518 57),Z6664,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,(R (R Z7589 u28 28) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5128 u84 84) u100 100),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1606,(R (R Z5867 u56 56) u120 120),Z1606,Z1606⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6799,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3708,Z7831,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4110 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z5369 u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1949 u46 46),(R Z6200 u95 95),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3029 57),(R Z6984 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1097 u30 30),Z5606,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6456 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u126 Z3303 126),Z7393,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z493,(R Z4975 u117 117),Z493,Z493⟩,⟨(R u121 Z1280 121),(R (R Z5764 u109 109) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2586,Z6718,Z2586,Z2586⟩,⟨Z3528,Z7632,Z3528,Z3528⟩⟩,⟨⟨Z692,(R (R (R Z5184 u56 56) u84 84) u120 120),Z692,Z692⟩,⟨Z1659,Z5960,Z1659,Z1659⟩,⟨Z2772,(R Z6820 u95 95),Z2772,Z2772⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4186 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R (R Z5404 u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z6264 u98 98),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z3114,(R Z7097 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4638 u56 56) u109 109) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,(R Z5657 u100 100),Z1123,Z1123⟩,⟨(R u43 Z2402 43),Z6526,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3351,(R Z7465 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5018 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5787 u56 56) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2640,Z6750,Z2640,Z2640⟩,⟨Z3593,Z7727,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),(R Z5239 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z6014,Z1723,Z1723⟩,⟨(R Z2850 u56 56),(R Z6845 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3801⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z976,(R (R Z5524 u100 100) u109 109),Z976,Z976⟩,⟨Z2166,Z6324,Z2166,Z2166⟩,⟨(R u126 Z3195 126),(R Z7180 u98 98),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4706,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1149 7),(R Z5691 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6600 u95 95),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3413,Z7515,Z3413,Z3413⟩⟩,⟨⟨Z605,(R (R (R Z5070 u56 56) u84 84) u120 120),Z605,Z605⟩,⟨(R Z1496 u95 95),Z5841,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2663,Z6780,Z2663,Z2663⟩,⟨Z3633,(R Z7763 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z785 76),Z5276,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6062 u28 28),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2944 57),Z6886,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3931,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1894,Z6148,Z1894,Z1894⟩,⟨(R u121 Z2964 121),Z6926,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z287,(R Z4439 u109 109),Z287,Z287⟩,⟨(R Z1073 u117 117),(R (R Z5578 u56 56) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u43 Z2245 43),Z6408,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3232 u64 64),Z7313,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z450,Z4927,Z450,Z450⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5740 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2541 121),Z6694,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3471,(R Z7594 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z657,(R Z5146 u84 84),Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5871 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2720,Z6806,Z2720,Z2720⟩,⟨Z3715,Z7852,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z868,(R Z5375 u90 90),Z868,Z868⟩,⟨Z1960,Z6212,Z1960,Z1960⟩,⟨(R u121 Z3046 121),(R Z6998 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4543 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,(R Z5630 u109 109),Z1103,Z1103⟩,⟨(R Z2316 u46 46),Z6472,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3318,Z7416,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z573 76),(R Z4987 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5771 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2610 u98 98),Z6725,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3534,(R Z7654 u95 95),Z3534,Z3534⟩⟩,⟨⟨Z700,(R (R (R Z5191 u56 56) u84 84) u120 120),Z700,Z700⟩,⟨(R u1 Z1674 1),Z5972,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2789 62),(R Z6829 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4236,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u27 27),(R Z5410 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2083,Z6280,Z2083,Z2083⟩,⟨Z3120,(R (R Z7129 u28 28) u98 98),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z336 7),(R Z4647 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,(R Z5666 u100 100),Z1127,Z1127⟩,⟨Z2415,(R Z6542 u28 28),Z2415,Z2415⟩,⟨Z3357,Z7484,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1447,(R (R Z5824 u109 109) u117 117),Z1447,Z1447⟩,⟨Z2645,(R Z6756 u98 98),Z2645,Z2645⟩,⟨Z3608,(R (R Z7739 u28 28) u95 95),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z733 71),Z5246,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,Z6029,Z1732,Z1732⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),(R Z6856 u98 98),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,Z3808⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4375 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z983,(R (R Z5539 u56 56) u120 120),Z983,Z983⟩,⟨(R Z2187 u98 98),Z6348,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 Z3200 126),Z7204,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2488 104),(R Z6616 u98 98),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3425,(R (R Z7523 u28 28) u98 98),Z3425,Z3425⟩⟩,⟨⟨Z618,(R (R Z5081 u84 84) u90 90),Z618,Z618⟩,⟨(R u126 Z1530 126),(R Z5849 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2670,(R Z6784 u95 95),Z2670,Z2670⟩,⟨Z3649,(R (R Z7769 u95 95) u98 98),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z791 76),(R Z5291 u109 109),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1826,Z6076,Z1826,Z1826⟩,⟨(R u57 Z2948 57),Z6890,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R (R Z5300 u56 56) u120 120),Z799,Z799⟩,⟨Z1834,Z6108,Z1834,Z1834⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4392 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1027,(R Z5560 u109 109),Z1027,Z1027⟩,⟨(R u43 Z2200 43),(R Z6362 u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3205 126),(R (R Z7249 u28 28) u98 98),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4732,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1183,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1183,Z1183⟩,⟨(R u104 Z2497 104),Z6638,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3445,Z7566,Z3445,Z3445⟩⟩,⟨⟨Z628,(R (R Z5111 u84 84) u117 117),Z628,Z628⟩,⟨(R u126 Z1546 126),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2681,Z6791,Z2681,Z2681⟩,⟨Z3663,(R Z7800 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4075 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z5350 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6172,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z292,(R Z4472 u100 100),Z292,Z292⟩,⟨Z1079,(R (R Z5584 u56 56) u120 120),Z1079,Z1079⟩,⟨Z2254,Z6422,Z2254,Z2254⟩,⟨(R Z3260 u95 95),Z7337,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4946 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,(R Z5748 u117 117),Z1235,Z1235⟩,⟨Z2567,Z6710,Z2567,Z2567⟩,⟨Z3503,(R Z7609 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1652,Z5906,Z1652,Z1652⟩,⟨Z2735,Z6811,Z2735,Z2735⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4172 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,(R (R (R Z5393 u90 90) u109 109) u117 117),Z882,Z882⟩,⟨(R u7 Z1992 7),Z6236,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z7024,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4580 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1113,(R (R Z5644 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u126 Z2386 126),(R Z6500 u95 95),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3325,(R Z7446 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1377 91),Z5777,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2620,(R Z6738 u28 28),Z2620,Z2620⟩,⟨Z3564,(R Z7693 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z705,(R (R Z5204 u90 90) u117 117),Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z5996 u95 95),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2818 126),Z6835,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,(R (R (R Z5416 u56 56) u90 90) u120 120),Z956,Z956⟩,⟨(R u121 Z2119 121),Z6300,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7148 u98 98),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4676,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2451 u103 103) u109 109),(R Z6565 u28 28),(R (R Z2451 u103 103) u109 109),(R (R Z2451 u103 103) u109 109)⟩,⟨Z3378,Z7499,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2651,Z6762,Z2651,Z2651⟩,⟨Z3614,(R (R Z7746 u28 28) u98 98),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z749 71),Z5262,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 Z1773 43),Z6040,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u57 Z2936 57),Z6867,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z803 76),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1871,Z6124,Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z6900,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4405 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,(R Z5565 u109 109),Z1047,Z1047⟩,⟨(R u43 Z2208 43),Z6374,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u126 Z3209 126),(R Z7268 u98 98),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4911 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1203,(R (R Z5728 u109 109) u117 117),Z1203,Z1203⟩,⟨Z2507,Z6648,Z2507,Z2507⟩,⟨Z3451,Z7584,Z3451,Z3451⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5119 u84 84) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1577,(R (R Z5861 u56 56) u120 120),Z1577,Z1577⟩,⟨Z2694,(R Z6796 u28 28),Z2694,Z2694⟩,⟨Z3675,Z7827,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4095,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R Z5361 u90 90) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z6188,Z1931,Z1931⟩,⟨(R u57 Z3019 57),Z6975,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z296,(R (R Z4500 u100 100) u117 117),Z296,Z296⟩,⟨Z1088,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1088,Z1088⟩,⟨(R u76 Z2281 76),Z6444,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3293 126),(R Z7370 u98 98),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4966,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5752,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2582,Z6715,Z2582,Z2582⟩,⟨Z3521,Z7628,Z3521,Z3521⟩⟩,⟨⟨Z686,(R (R (R Z5175 u56 56) u84 84) u120 120),Z686,Z686⟩,⟨(R Z1656 u95 95),Z5950,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2743,Z6816,Z2743,Z2743⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5399 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z6252,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7072 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4627 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1118,(R (R Z5650 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u126 Z2393 126),Z6512,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3333,(R Z7454 u95 95),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5009 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1391 91),(R Z5784 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2634,Z6745,Z2634,Z2634⟩,⟨Z3570,Z7714,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z5231 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1713,Z6004,Z1713,Z1713⟩,⟨Z2837,(R Z6841 u28 28),Z2837,Z2837⟩,Z3787⟩⟩,⟨⟨⟨Z157,(R Z4291 u90 90),Z157,Z157⟩,⟨Z971,(R (R Z5518 u56 56) u120 120),Z971,Z971⟩,⟨(R Z2157 u46 46),(R Z6316 u95 95),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7156,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4692,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R Z5687 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6588 u95 95),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z598 76),(R Z5059 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1481,(R (R (R Z5836 u56 56) u109 109) u120 120),Z1481,Z1481⟩,⟨Z2658,(R Z6769 u28 28),Z2658,Z2658⟩,⟨Z3619,(R Z7751 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z779 u12 12),(R Z5273 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6056,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2941 57),Z6883,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z5311 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,(R Z6136 u95 95),Z1885,Z1885⟩,⟨(R u121 Z2961 121),Z6920,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z269,(R (R Z4412 u56 56) u120 120),Z269,Z269⟩,⟨Z1060,(R Z5573 u117 117),Z1060,Z1060⟩,⟨Z2242,Z6394,Z2242,Z2242⟩,⟨Z3229,Z7275,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z431 65),(R Z4919 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R (R Z5735 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u57 Z2521 57),Z6666,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3458,(R Z7590 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z652,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z652,Z652⟩,⟨Z1614,Z5868,Z1614,Z1614⟩,⟨(R (R Z2716 u84 84) u100 100),Z6802,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3710,Z7832,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4111 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,(R (R (R Z5370 u56 56) u90 90) u120 120),Z859,Z859⟩,⟨(R u104 Z1952 104),(R Z6202 u98 98),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6985,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1098 u30 30),(R Z5613 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2306,(R Z6460 u95 95),Z2306,Z2306⟩,⟨(R u126 Z3306 126),Z7404,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4976 u56 56) u120 120),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5765 u56 56) u109 109) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2590,Z6719,Z2590,Z2590⟩,⟨Z3530,Z7637,Z3530,Z3530⟩⟩,⟨⟨Z693,(R Z5186 u84 84),Z693,Z693⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2777 62),Z6822,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4188 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),Z6266,(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨Z3117,Z7100,Z3117,Z3117⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R Z4639 u56 56) u109 109) u120 120),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1124,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1124,Z1124⟩,⟨Z2404,Z6528,Z2404,Z2404⟩,⟨Z3352,(R Z7466 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z586 76),(R Z5030 u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u91 Z1427 91),(R Z5818 u109 109),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2642,Z6751,Z2642,Z2642⟩,⟨Z3595,Z7728,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),Z5241,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z6020,Z1724,Z1724⟩,⟨Z2869,(R Z6846 u28 28),Z2869,Z2869⟩,Z3803⟩⟩,⟨⟨⟨Z164,(R (R (R Z4303 u56 56) u90 90) u120 120),Z164,Z164⟩,⟨Z977,(R (R (R Z5529 u56 56) u100 100) u120 120),Z977,Z977⟩,⟨(R Z2183 u98 98),Z6328,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u126 Z3197 126),Z7181,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4707,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1158 71),(R Z5692 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2482 104),(R Z6602 u98 98),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3415,Z7516,Z3415,Z3415⟩⟩,⟨⟨Z606,(R Z5071 u84 84),Z606,Z606⟩,⟨(R Z1497 u95 95),(R (R Z5844 u56 56) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2665,Z6781,Z2665,Z2665⟩,⟨Z3642,(R Z7764 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z787,(R (R Z5288 u109 109) u117 117),Z787,Z787⟩,⟨Z1820,(R Z6068 u95 95),Z1820,Z1820⟩,⟨(R u57 Z2945 57),Z6887,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z5338 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1895,Z6160,Z1895,Z1895⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6929,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z288,Z4448,Z288,Z288⟩,⟨(R Z1074 u117 117),Z5580,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u43 Z2247 43),(R Z6410 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3233 u64 64),(R Z7322 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨(R (R Z1231 u84 84) u120 120),Z5741,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2542 121),Z6695,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3472,(R Z7595 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z663,(R Z5150 u84 84),Z663,Z663⟩,⟨Z1643,(R (R Z5872 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2722,Z6807,Z2722,Z2722⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4128 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z875,(R (R Z5378 u90 90) u117 117),Z875,Z875⟩,⟨(R u104 Z1965 104),Z6224,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6999 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4544 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R Z5631 u109 109),Z1105,Z1105⟩,⟨(R Z2318 u46 46),Z6484,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3319,Z7427,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4988 u56 56) u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1369 91),Z5772,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2611 u98 98),Z6727,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3545,Z7674,Z3545,Z3545⟩⟩,⟨⟨Z701,(R Z5192 u84 84),Z701,Z701⟩,⟨(R u1 Z1677 1),Z5980,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2790 62),(R Z6830 u95 95),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4243 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z940,Z940⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6284,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3121,(R Z7130 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z337 7),(R Z4648 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1128,Z1128⟩,⟨Z2425,(R Z6548 u28 28),Z2425,Z2425⟩,⟨Z3372,Z7490,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z590 76),(R Z5035 u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1458,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1458,Z1458⟩,⟨Z2646,Z6757,Z2646,Z2646⟩,⟨Z3609,(R (R Z7741 u28 28) u98 98),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,Z6030,Z1734,Z1734⟩,⟨(R (R (R Z2875 u103 103) u117 117) u120 120),(R Z6859 u98 98),(R (R (R Z2875 u103 103) u117 117) u120 120),(R (R (R Z2875 u103 103) u117 117) u120 120)⟩,Z3823⟩⟩,⟨⟨⟨Z194,(R Z4376 u100 100),Z194,Z194⟩,⟨Z986,(R Z5543 u109 109),Z986,Z986⟩,⟨(R Z2188 u98 98),Z6352,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u126 Z3201 126),(R Z7217 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4722 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2489 104),(R Z6620 u98 98),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3427,(R Z7524 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z620,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z620,Z620⟩,⟨(R u126 Z1535 126),(R (R Z5850 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2674,(R Z6785 u98 98),Z2674,Z2674⟩,⟨Z3651,(R (R Z7773 u95 95) u98 98),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z795 76),(R Z5294 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1827,Z6080,Z1827,Z1827⟩,⟨(R u121 Z2949 121),(R Z6891 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,Z5301,Z800,Z800⟩,⟨Z1838,Z6112,Z1838,Z1838⟩,⟨(R u121 Z2954 121),Z6897,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4399,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5561 u109 109),Z1032,Z1032⟩,⟨(R u43 Z2202 43),(R Z6364 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u126 Z3206 126),(R Z7250 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4904 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1193,(R Z5713 u117 117),Z1193,Z1193⟩,⟨(R u104 Z2498 104),Z6640,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z631,(R (R (R Z5112 u56 56) u84 84) u120 120),Z631,Z631⟩,⟨Z1556,(R Z5858 u117 117),Z1556,Z1556⟩,⟨Z2682,Z6793,Z2682,Z2682⟩,⟨Z3665,(R Z7801 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4076 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z5352 u90 90) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z6176,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6964,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z293,(R Z4473 u100 100),Z293,Z293⟩,⟨Z1080,(R (R Z5585 u56 56) u120 120),Z1080,Z1080⟩,⟨Z2256,Z6424,Z2256,Z2256⟩,⟨(R Z3261 u95 95),(R (R Z7354 u28 28) u98 98),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z473,(R (R Z4948 u90 90) u117 117),Z473,Z473⟩,⟨(R u57 Z1242 57),(R Z5749 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2576,Z6712,Z2576,Z2576⟩,⟨Z3505,Z7614,Z3505,Z3505⟩⟩,⟨⟨Z679,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z679,Z679⟩,⟨(R Z1653 u95 95),Z5910,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2738,Z6812,Z2738,Z2738⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4176 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z897,Z897⟩,⟨(R u7 Z1993 7),Z6240,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3079,Z7026,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z320 71),Z4582,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1114,Z1114⟩,⟨(R u126 Z2388 126),(R Z6502 u98 98),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,(R Z7449 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z579 76),(R Z5000 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5780 u56 56) u120 120),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2623,(R Z6740 u98 98),Z2623,Z2623⟩,⟨Z3566,(R Z7696 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5998 u98 98),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6837,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4267 u90 90) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z958 91),(R Z5417 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6304,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7149 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4683 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2452 u103 103) u107 107),(R (R Z6572 u95 95) u98 98),(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3382,Z7500,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z595 76),(R Z5053 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1470 u30 30),(R (R Z5833 u109 109) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2652,Z6764,Z2652,Z2652⟩,⟨Z3615,(R (R Z7747 u28 28) u98 98),Z3615,Z3615⟩⟩,⟨⟨(R Z754 u95 95),(R Z5264 u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u43 Z1779 43),Z6044,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u57 Z2938 57),Z6870,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z804,(R Z5308 u117 117),Z804,Z804⟩,⟨Z1873,Z6128,Z1873,Z1873⟩,⟨(R u121 Z2958 121),Z6905,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,(R Z4407 u117 117),Z247,Z247⟩,⟨Z1049,(R Z5568 u117 117),Z1049,Z1049⟩,⟨(R u43 Z2210 43),Z6376,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3210 126),(R Z7269 u98 98),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4915 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u56 56),(R (R (R Z5729 u56 56) u109 109) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2509 57),Z6652,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,Z7586,Z3452,Z3452⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1578 u27 27),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6797 u95 95),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3677,Z7828,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4099,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R Z5363 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6192,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z3020 57),Z6976,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z297,(R (R (R Z4501 u56 56) u100 100) u120 120),Z297,Z297⟩,⟨Z1092,(R Z5596 u100 100),Z1092,Z1092⟩,⟨(R u76 Z2284 76),Z6448,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3294 126),Z7377,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z484,Z4968,Z484,Z484⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5761 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2584,Z6716,Z2584,Z2584⟩,⟨Z3522,Z7630,Z3522,Z3522⟩⟩,⟨⟨Z687,(R (R (R Z5180 u56 56) u84 84) u120 120),Z687,Z687⟩,⟨(R Z1657 u95 95),Z5954,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2744,Z6817,Z2744,Z2744⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4182 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2071 104),(R Z6256 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7075,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4630 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1119,(R (R Z5651 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u126 Z2394 126),Z6520,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,(R Z7461 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z583 76),Z5010,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5785 u117 117),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2635,Z6748,Z2635,Z2635⟩,⟨Z3589,Z7715,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5232 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1714,Z6006,Z1714,Z1714⟩,⟨Z2839,(R Z6842 u28 28),Z2839,Z2839⟩,Z3789⟩⟩,⟨⟨⟨Z160,(R Z4292 u90 90),Z160,Z160⟩,⟨Z973,Z5519,Z973,Z973⟩,⟨(R Z2159 u46 46),(R Z6320 u98 98),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 Z3181 62),Z7168,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4699 u56 56) u120 120),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1146 7),(R Z5688 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6592 u95 95),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3388,(R Z7513 u95 95),Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z5060 u84 84),Z599,Z599⟩,⟨Z1490,(R Z5837 u109 109),Z1490,Z1490⟩,⟨Z2660,Z6773,Z2660,Z2660⟩,⟨Z3620,(R Z7752 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5274 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6059,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2942 57),Z6884,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5312,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z6142,Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R Z6923 u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,Z4418,Z270,Z270⟩,⟨Z1070,(R (R Z5574 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u43 Z2243 43),Z6400,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3230,Z7300,Z3230,Z3230⟩⟩,⟨⟨Z440,(R Z4921 u90 90),Z440,Z440⟩,⟨Z1222,Z5736,Z1222,Z1222⟩,⟨(R u57 Z2522 57),Z6672,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3469,(R Z7591 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z653,(R Z5138 u84 84),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6804,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3712,Z7838,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4114,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R Z5371 u90 90),Z864,Z864⟩,⟨(R u104 Z1953 104),(R Z6204 u98 98),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R (R Z6993 u28 28) u98 98),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4523 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1101 u30 30),(R (R Z5614 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2310,(R Z6464 u98 98),Z2310,Z2310⟩,⟨(R Z3315 u120 120),Z7407,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4979 u100 100),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5766 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2607 u98 98),Z6720,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3531,(R Z7645 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z695,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z695,Z695⟩,⟨(R u1 Z1666 1),Z5964,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2780 62),Z6826,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3759⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4208 u100 100),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z917,(R Z5406 u90 90),Z917,Z917⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6268,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨Z3118,Z7115,Z3118,Z3118⟩⟩,⟨⟨Z334,(R (R (R Z4640 u56 56) u109 109) u120 120),Z334,Z334⟩,⟨Z1125,(R Z5661 u100 100),Z1125,Z1125⟩,⟨(R u43 Z2407 43),Z6532,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3353,Z7470,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z587 76),(R Z5031 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5819 u109 109) u117 117),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2643,Z6753,Z2643,Z2643⟩,⟨Z3596,(R (R (R Z7733 u28 28) u95 95) u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z5243 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,Z6022,Z1726,Z1726⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),(R Z6847 u28 28),(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,Z3805⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z980,(R Z5534 u109 109),Z980,Z980⟩,⟨Z2185,Z6340,Z2185,Z2185⟩,⟨(R u126 Z3198 126),(R Z7194 u98 98),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z387,Z4708,Z387,Z387⟩,⟨(R u71 Z1161 71),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2485 104),(R Z6604 u98 98),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3422,Z7518,Z3422,Z3422⟩⟩,⟨⟨Z609,(R (R Z5075 u84 84) u90 90),Z609,Z609⟩,⟨Z1498,Z5846,Z1498,Z1498⟩,⟨Z2666,Z6782,Z2666,Z2666⟩,⟨Z3644,(R Z7766 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z788,(R (R (R Z5289 u56 56) u109 109) u120 120),Z788,Z788⟩,⟨Z1821,(R Z6072 u98 98),Z1821,Z1821⟩,⟨(R u57 Z2946 57),Z6888,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z828 1),(R Z5339 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,Z6162,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6931,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z289,Z4452,Z289,Z289⟩,⟨(R Z1075 u117 117),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u43 Z2248 43),(R Z6412 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3234 u64 64),Z7325,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z460,Z4932,Z460,Z460⟩,⟨(R Z1232 u120 120),(R (R Z5744 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2547 121),Z6700,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3498,(R Z7596 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5153 u84 84) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1646,Z5874,Z1646,Z1646⟩,⟨Z2723,(R Z6808 u28 28),Z2723,Z2723⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4136 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z877,(R (R (R Z5379 u56 56) u90 90) u120 120),Z877,Z877⟩,⟨(R u104 Z1966 104),Z6226,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3055 121),(R Z7000 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4559 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z5636,Z1108,Z1108⟩,⟨(R Z2319 u46 46),Z6486,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3321,Z7428,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z575 76),Z4990,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1370 91),Z5773,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2612 u98 98),Z6731,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3547,Z7683,Z3547,Z3547⟩⟩,⟨⟨Z702,(R Z5195 u90 90),Z702,Z702⟩,⟨(R u1 Z1678 1),Z5984,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2792 62),(R Z6831 u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4244 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u27 27),(R (R Z5413 u90 90) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u57 Z2089 57),Z6288,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3123,(R Z7135 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z339 7),Z4651,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z5670 u100 100),Z1129,Z1129⟩,⟨Z2437,(R Z6554 u28 28),Z2437,Z2437⟩,⟨Z3373,(R Z7491 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5044 u56 56) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1459,(R (R Z5828 u109 109) u117 117),Z1459,Z1459⟩,⟨Z2647,Z6758,Z2647,Z2647⟩,⟨Z3610,(R (R Z7742 u28 28) u98 98),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),(R Z5256 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,Z6031,Z1735,Z1735⟩,⟨(R (R Z2876 u103 103) u120 120),(R Z6861 u98 98),(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4380,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z989,(R Z5547 u117 117),Z989,Z989⟩,⟨(R u43 Z2194 43),Z6356,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3202 126),(R Z7219 u98 98),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4723 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1174 71),(R (R Z5703 u100 100) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2490,(R Z6622 u98 98),Z2490,Z2490⟩,⟨Z3428,(R Z7535 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R Z5086 u84 84) u90 90),Z621,Z621⟩,⟨(R u126 Z1536 126),(R (R Z5851 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2675,Z6786,Z2675,Z2675⟩,⟨Z3653,(R Z7778 u95 95),Z3653,Z3653⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5295 u56 56) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1828,Z6092,Z1828,Z1828⟩,⟨(R u121 Z2950 121),(R Z6892 u95 95),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34094 ok34094)
