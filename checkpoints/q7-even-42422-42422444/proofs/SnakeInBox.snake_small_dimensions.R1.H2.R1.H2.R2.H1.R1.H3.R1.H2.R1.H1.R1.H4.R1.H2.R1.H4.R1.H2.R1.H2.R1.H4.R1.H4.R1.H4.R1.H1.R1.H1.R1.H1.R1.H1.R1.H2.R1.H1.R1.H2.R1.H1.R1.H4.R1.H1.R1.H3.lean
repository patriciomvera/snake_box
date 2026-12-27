import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s11864 : Store4 := (node (node (node (node (node (lf 548871) (lf 58829979607107) (lf 3424627) (lf 11812167728)) (node (lf 10403094675) (lf 66526963769369) (lf 112158239719448) (lf 10403094675)) (node (lf 11476967587) (lf 13355992209000575352874) (lf 102262634922036) (lf 11476967587)) (node (lf 12550824083) (lf 3260687) (lf 125351037141064) (lf 12550824083))) (node (node (lf 11074183301) (lf 112713566560397) (lf 3539325) (lf 87970996813846)) (node (lf 5838675991) (lf 53332690034719) (lf 85769960456220) (lf 5838675991)) (node (lf 319523) (lf 1007715) (lf 8053751860) (lf 319523)) (node (lf 104466155454618) (lf 3391797) (lf 8053932104) (lf 104466155454618))) (node (node (lf 1155085) (lf 114912791199888) (lf 9060679752) (lf 130857453863016)) (node (lf 120409073868947) (lf 15504023779) (lf 85769960816668) (lf 120409073868947)) (node (lf 1351106279510458380) (lf 958549) (lf 102260353433658) (lf 1351106279510458380)) (node (lf 175926222913568) (lf 3227975) (lf 119853210615892) (lf 175926222913568))) (node (node (lf 1302663) (lf 53332287348821) (lf 94566053412888) (lf 1302663)) (node (lf 6375596059) (lf 9076870067985174806694) (lf 94563772039212) (lf 6375596059)) (node (lf 4362477613) (lf 2023647) (lf 125351037157440) (lf 4362477613)) (node (lf 97926681079912863791333380) (lf 3440993) (lf 125351439925334) (lf 97926681079912863791333380)))) (node (node (node (lf 1597573) (lf 981897982156300426) (lf 3424633) (lf 82472499068936)) (node (lf 12013756563) (lf 12765696389844703002698) (lf 8053768216) (lf 12013756563)) (node (lf 1351717) (lf 16040911055) (lf 5637734452) (lf 1351717)) (node (lf 1387172460461588500) (lf 3244315) (lf 119852807929928) (lf 1387172460461588500))) (node (node (lf 1122439) (lf 114362968211596) (lf 9329000472) (lf 11140792358)) (node (lf 13745439023113) (lf 14967070879) (lf 85769021095964) (lf 13745439023113)) (node (lf 126455515504774) (lf 811059) (lf 119853210615860) (lf 126455515504774)) (node (lf 4362592315) (lf 3522869) (lf 112158239801420) (lf 4362592315))) (node (node (lf 95118293049477) (lf 6107603027) (lf 8053751815) (lf 95118293049477)) (node (lf 15944730714125) (lf 15504007331) (lf 94565113954348) (lf 15944730714125)) (node (lf 96768634470540) (lf 991351) (lf 981886981401952314) (lf 96768634470540)) (node (lf 14161584323) (lf 3391829) (lf 126450683084884) (lf 14161584323))) (node (node (lf 1695903) (lf 53332287348809) (lf 7113965592) (lf 1695903)) (node (lf 10671579287) (lf 8121032805) (lf 94566053740588) (lf 10671579287)) (node (lf 4362477585) (lf 1827007) (lf 7114326080) (lf 4362477585)) (node (lf 98531217821735768226848774) (lf 3391845) (lf 8053932118) (lf 98531217821735768226848774)))) (node (node (node (lf 1335435) (lf 44535388921925) (lf 3539321) (lf 9127526408)) (node (lf 46731190542357) (lf 122060489244874) (lf 8053850136) (lf 46731190542357)) (node (lf 6778429477) (lf 202317522141232) (lf 8053653556) (lf 6778429477)) (node (lf 1396180759832051734) (lf 3277089) (lf 8053768264) (lf 1396180759832051734))) (node (node (lf 106507) (lf 14966972619) (lf 9060286516) (lf 127556100358206)) (node (lf 1269787) (lf 1585320401457315872) (lf 85768350105628) (lf 1269787)) (node (lf 102816082665643) (lf 2023635) (lf 8053850164) (lf 102816082665643)) (node (lf 4362592287) (lf 3391803) (lf 1026932873280389196) (lf 4362592287))) (node (node (lf 81605370723245044590002182) (lf 14698569923) (lf 8053850123) (lf 81605370723245044590002182)) (node (lf 87971467575444) (lf 13134604255219359170596) (lf 94563771875372) (lf 87971467575444)) (node (lf 7449468967) (lf 13872496543863466164312) (lf 8053653568) (lf 7449468967)) (node (lf 15235375299) (lf 3539285) (lf 125352379449428) (lf 15235375299))) (node (node (lf 5436219409) (lf 66526426882073) (lf 102262634922008) (lf 5436219409)) (node (lf 53330676293661) (lf 8121032777) (lf 981879283881033772) (lf 53330676293661)) (node (lf 97318457409680) (lf 3260675) (lf 126451891093568) (lf 97318457409680)) (node (lf 57730333745221) (lf 3359083) (lf 1026940569861783642) (lf 57730333745221)))) (node (node (node (lf 7158066364012550996100) (lf 1495239061920104516) (lf 3416479) (lf 82473304375316)) (node (lf 83418980732527781374738436) (lf 999919527894007962) (lf 8053932056) (lf 83418980732527781374738436)) (node (lf 125905692565637) (lf 1007735) (lf 5772050484) (lf 125905692565637)) (node (lf 11585104751532957909018) (lf 3391789) (lf 8053850184) (lf 11585104751532957909018))) (node (node (lf 1155211) (lf 5436448841) (lf 6443040775) (lf 13288276038)) (node (lf 120407194837147) (lf 7181475939) (lf 85769960734748) (lf 120407194837147)) (node (lf 837765199679471754) (lf 1728691) (lf 8053932084) (lf 837765199679471754)) (node (lf 35738356162593) (lf 3440961) (lf 6443155540) (lf 35738356162593))) (node (node (lf 1433745) (lf 12544308436063486623812) (lf 8053932043) (lf 1433745)) (node (lf 2214846491) (lf 127558718603428) (lf 94563637723180) (lf 2214846491)) (node (lf 12819226795) (lf 1007723) (lf 6443139136) (lf 12819226795)) (node (lf 46734412161093) (lf 3490139) (lf 119854821228630) (lf 46734412161093))) (node (node (lf 14027071633) (lf 66526426865737) (lf 5771952152) (lf 14027071633)) (node (lf 10805821596) (lf 1908964) (lf 1026915280154820652) (lf 10805821596)) (node (lf 434227) (lf 3383707) (lf 112158239719496) (lf 434227)) (node (lf 50033081294923) (lf 3457393) (lf 8053932128) (lf 50033081294923))))) (node (node (node (node (lf 77978150488493595035746308) (lf 120410416455883) (lf 3252619) (lf 936845487771353136)) (node (lf 12013707411) (lf 66526426767385) (lf 5772050456) (lf 12013707411)) (node (lf 11476983971) (lf 13355992207350703931434) (lf 5637668916) (lf 11476983971)) (node (lf 1387172460461703204) (lf 3277077) (lf 126450682986568) (lf 1387172460461703204))) (node (node (lf 13221666949) (lf 114362968260804) (lf 3383707) (lf 10067050518)) (node (lf 84023517438318590189256710) (lf 53332690001999) (lf 981870486714056732) (lf 84023517438318590189256710)) (node (lf 385063) (lf 1007699) (lf 6443155508) (lf 385063)) (node (lf 104466155389082) (lf 3424565) (lf 112156629172300) (lf 104466155389082))) (node (node (lf 80999653353768227677749252) (lf 14027440272) (lf 8053653515) (lf 80999653353768227677749252)) (node (lf 8043618172539877081226) (lf 15369789635) (lf 1026906485001322524) (lf 8043618172539877081226)) (node (lf 1351106279510409228) (lf 958517) (lf 102261024522298) (lf 1351106279510409228)) (node (lf 1597507) (lf 3457357) (lf 119853881704532) (lf 1597507))) (node (node (lf 1433735) (lf 48934106603593) (lf 5637570584) (lf 1433735)) (node (lf 10805829787) (lf 1908841) (lf 94564443127852) (lf 10805829787)) (node (lf 401453) (lf 2023615) (lf 8053768256) (lf 401453)) (node (lf 125907840311491) (lf 3490145) (lf 125352379449430) (lf 125907840311491)))) (node (node (node (lf 1138823) (lf 981896882577490058) (lf 3449251) (lf 87970057289736)) (node (lf 1220629) (lf 12765696389844703002650) (lf 119853881704472) (lf 1220629)) (node (lf 29140078338083) (lf 16040911023) (lf 5771952180) (lf 29140078338083)) (node (lf 4228177943) (lf 3277083) (lf 6443155528) (lf 4228177943))) (node (node (lf 1237127) (lf 14027448523) (lf 8053260295) (lf 8781541985277836836906)) (node (lf 18143619768329) (lf 122610177917086) (lf 85769960620060) (lf 18143619768329)) (node (lf 1400875) (lf 679987) (lf 119853881704500) (lf 1400875)) (node (lf 35738356244527) (lf 3359031) (lf 981896876067078220) (lf 35738356244527))) (node (node (lf 112710479093893) (lf 5704933443) (lf 8053751819) (lf 112710479093893)) (node (lf 1279039888305635340) (lf 1876069) (lf 94566053478444) (lf 1279039888305635340)) (node (lf 95119165653132) (lf 974951) (lf 1026922977675739194) (lf 95119165653132)) (node (lf 15235326147) (lf 3424597) (lf 7114326100) (lf 15235326147))) (node (node (lf 1695919) (lf 66526963769431) (lf 8053489688) (lf 1695919)) (node (lf 1318945) (lf 7047258185) (lf 94564443144236) (lf 1318945)) (node (lf 532529) (lf 135255903944894) (lf 8053850176) (lf 532529)) (node (lf 48933703852103) (lf 3424613) (lf 119853881753690) (lf 48933703852103)))) (node (node (node (lf 1335443) (lf 44535388921869) (lf 3219847) (lf 107761535320076)) (node (lf 46732801155093) (lf 122060489244826) (lf 125351439925272) (lf 46732801155093)) (node (lf 29140078338053) (lf 202317119488048) (lf 112156629106740) (lf 29140078338053)) (node (lf 1396180759831953430) (lf 3195179) (lf 119853210615880) (lf 1396180759831953430))) (node (node (lf 221195) (lf 16040714443) (lf 8053489675) (lf 111063828348996)) (node (lf 85231410240267290920763402) (lf 1585320401457250336) (lf 85769021194268) (lf 85231410240267290920763402)) (node (lf 102815948431523) (lf 2023603) (lf 125351439925300) (lf 102815948431523)) (node (lf 4228341807) (lf 3522875) (lf 1035940072535146572) (lf 4228341807))) (node (node (lf 1187979) (lf 14698569875) (lf 125352379449351) (lf 1187979)) (node (lf 87971467575436) (lf 13134604253569890156580) (lf 1026915279751872556) (lf 87971467575436)) (node (lf 11879702699) (lf 1693419988264583272) (lf 112157300195392) (lf 11879702699)) (node (lf 1613893) (lf 3359067) (lf 126450951569492) (lf 1613893))) (node (node (lf 10805715085) (lf 53332287332425) (lf 7114063896) (lf 10805715085)) (node (lf 53330676293657) (lf 991337) (lf 981879284820557868) (lf 53330676293657)) (node (lf 11879694480) (lf 3449251) (lf 8053932096) (lf 11879694480)) (node (lf 57730333810761) (lf 3457387) (lf 119854821359706) (lf 57730333810761)))) (node (node (node (lf 1409392645) (lf 1495239061920104460) (lf 3441021) (lf 87970862596116)) (node (lf 10470203538) (lf 1826911) (lf 774704904928591900) (lf 10470203538)) (node (lf 94569074278532) (lf 974947) (lf 6443139124) (lf 94569074278532)) (node (lf 11585104749883086422042) (lf 3457325) (lf 125352379449416) (lf 11585104749883086422042))) (node (node (lf 1269899) (lf 6510223437) (lf 6443040779) (lf 114362765934666)) (node (lf 102814874558611) (lf 7181492323) (lf 981870487116922908) (lf 102814874558611)) (node (lf 1417261) (lf 135255098540210) (lf 102262634971194) (lf 1417261)) (node (lf 175926223028272) (lf 3522881) (lf 125351037157460) (lf 175926223028272))) (node (node (lf 1695889) (lf 12544308436063486623764) (lf 85769020735512) (lf 1695889)) (node (lf 6375612447) (lf 1044961022799544484) (lf 94564443029548) (lf 6375612447)) (node (lf 12819226791) (lf 1007707) (lf 7114227776) (lf 12819226791)) (node (lf 42336097181701) (lf 3211615) (lf 125351037239382) (lf 42336097181701))) (node (node (lf 14027202705) (lf 66526426865689) (lf 7114129432) (lf 14027202705)) (node (lf 10805821584) (lf 61030076604459) (lf 1026915281094344748) (lf 10805821584)) (node (lf 3959857203) (lf 3195149) (lf 5772050504) (lf 3959857203)) (node (lf 58829174317131) (lf 3482023) (lf 125352379498596) (lf 58829174317131))))) (node (node (node (node (lf 1204357) (lf 120410282221763) (lf 3375481) (lf 1007704)) (node (lf 14161191059) (lf 1794139) (lf 7114227736) (lf 14161191059)) (node (lf 12013887651) (lf 1957999) (lf 7114063924) (lf 12013887651)) (node (lf 1387172460461703188) (lf 3227927) (lf 7114227784) (lf 1387172460461703188))) (node (node (lf 188423) (lf 114362968260748) (lf 9060286488) (lf 114359544709146)) (node (lf 86871553228934) (lf 12913148743045081579550) (lf 85769021030428) (lf 86871553228934)) (node (lf 843815) (lf 1007667) (lf 7114244148) (lf 843815)) (node (lf 102816283967642) (lf 3473717) (lf 112157300260940) (lf 102816283967642))) (node (node (lf 95118293082253) (lf 1728595) (lf 9329115208) (lf 95118293082253)) (node (lf 1286173) (lf 15369789603) (lf 1035913684256079900) (lf 1286173)) (node (lf 97318390292621) (lf 8121147495) (lf 102262635135034) (lf 97318390292621)) (node (lf 13356277955) (lf 3490125) (lf 119854821228628) (lf 13356277955))) (node (node (lf 1695879) (lf 66526426882133) (lf 5771788312) (lf 1695879)) (node (lf 12819112095) (lf 8121032807) (lf 1026915279752036396) (lf 12819112095)) (node (lf 35737416605713) (lf 1958111) (lf 119853881704512) (lf 35737416605713)) (node (lf 125907840311429) (lf 3514795) (lf 126450951569494) (lf 125907840311429)))) (node (node (node (lf 1335431) (lf 981897982089117834) (lf 3473785) (lf 108860778528776)) (node (lf 46732801122323) (lf 12765696388194831515674) (lf 119854821228568) (lf 46732801122323)) (node (lf 3557138469) (lf 131407076245678) (lf 6443040820) (lf 3557138469)) (node (lf 1396149972701069334) (lf 3490077) (lf 125351037157448) (lf 1396149972701069334))) (node (node (lf 1368199) (lf 14966989007) (lf 85769960259595) (lf 127555160834096)) (node (lf 18143619751945) (lf 53332690018385) (lf 918820093944234012) (lf 18143619751945)) (node (lf 58827831877675) (lf 111830139851395718072385586) (lf 119854821228596) (lf 58827831877675)) (node (lf 35738356244511) (lf 3424567) (lf 981896877006602316) (lf 35738356244511))) (node (node (lf 112711552966797) (lf 5704933395) (lf 119854821228551) (lf 112711552966797)) (node (lf 1279039888305586188) (lf 55531981545509) (lf 837764096744439852) (lf 1279039888305586188)) (node (lf 96768634421388) (lf 974935) (lf 1035930176930496570) (lf 96768634421388)) (node (lf 13624729795) (lf 3473749) (lf 8053850196) (lf 13624729795))) (node (node (lf 7600842271574581133446) (lf 53332287348761) (lf 102260353220632) (lf 7600842271574581133446)) (node (lf 35736342732825) (lf 860261) (lf 1026915279752052780) (lf 35736342732825)) (node (lf 11879694508) (lf 3195139) (lf 125351439925312) (lf 11879694508)) (node (lf 44535120453641) (lf 3457381) (lf 119854821277786) (lf 44535120453641)))) (node (node (node (lf 1597587) (lf 42336231399437) (lf 3375485) (lf 111060070252556)) (node (lf 46732801187861) (lf 122060489179290) (lf 125352379449368) (lf 46732801187861)) (node (lf 55528894341157) (lf 958563) (lf 112157300195380) (lf 55528894341157)) (node (lf 1531963) (lf 3244331) (lf 119853881704520) (lf 1531963))) (node (node (lf 352267) (lf 1712209) (lf 8053587979) (lf 114362363281476)) (node (lf 85232590831888008332066826) (lf 1585320401054597152) (lf 85769960718364) (lf 85232590831888008332066826)) (node (lf 102816082649251) (lf 1859795) (lf 125352379449396) (lf 102816082649251)) (node (lf 12819325103) (lf 3375425) (lf 112158239965260) (lf 12819325103))) (node (node (lf 1187975) (lf 119860928987282) (lf 125352379449355) (lf 1187975)) (node (lf 86321998758028) (lf 128108474179749) (lf 94565114052652) (lf 86321998758028)) (node (lf 16040468655) (lf 1693419988264583256) (lf 112158239719488) (lf 16040468655)) (node (lf 42336097181763) (lf 3391835) (lf 126451891093588) (lf 42336097181763))) (node (node (lf 11879456909) (lf 66526963769429) (lf 8053587992) (lf 11879456909)) (node (lf 53330676293649) (lf 860233) (lf 94565114314796) (lf 53330676293649)) (node (lf 11879678096) (lf 3482023) (lf 112155823800392) (lf 11879678096)) (node (lf 48933703852041) (lf 3285391) (lf 125351439925344) (lf 48933703852041)))) (node (node (node (lf 10000375941) (lf 1495237412451287052) (lf 3473789) (lf 720657310145576980)) (node (lf 10000416900) (lf 53332690034775) (lf 981870486713958428) (lf 10000416900)) (node (lf 125355869642914) (lf 974931) (lf 125351037141044) (lf 125355869642914)) (node (lf 102816351084699) (lf 3522861) (lf 126450951569480) (lf 102816351084699))) (node (node (lf 1400971) (lf 6510223433) (lf 9060565064) (lf 13959364688)) (node (lf 120407060603027) (lf 7181459523) (lf 981870487788011548) (lf 120407060603027)) (node (lf 24741897609229) (lf 991349) (lf 102262635036730) (lf 24741897609229)) (node (lf 175926223028256) (lf 3547567) (lf 7114244180) (lf 175926223028256))) (node (node (lf 1433739) (lf 12544308434414017740820) (lf 85769960259608) (lf 1433739)) (node (lf 2080595991) (lf 125909249589412) (lf 94566053642284) (lf 2080595991)) (node (lf 16040452263) (lf 1007675) (lf 8053751872) (lf 16040452263)) (node (lf 55531042054213) (lf 3244383) (lf 7114326102) (lf 55531042054213))) (node (node (lf 1812111379) (lf 66526963769417) (lf 8053653528) (lf 1812111379)) (node (lf 10805805200) (lf 13355992209000575549514) (lf 94566053920812) (lf 10805805200)) (node (lf 483379) (lf 3211535) (lf 119852807913544) (lf 483379)) (node (lf 58829979623499) (lf 3359091) (lf 126451891126374) (lf 58829979623499))))) (node (node (node (node (lf 1335429) (lf 927853687049044106) (lf 3408249) (lf 81372987424776)) (node (lf 10403111059) (lf 52232909840411) (lf 8053751832) (lf 10403111059)) (node (lf 15235113123) (lf 7449960551) (lf 8053588020) (lf 15235113123)) (node (lf 11363716796102272647188) (lf 3408153) (lf 8053751880) (lf 11363716796102272647188))) (node (node (lf 581639) (lf 112713499443340) (lf 7113736199) (lf 96768029491236)) (node (lf 18143619768341) (lf 14967070927) (lf 85769960554524) (lf 18143619768341)) (node (lf 95668720124038) (lf 811091) (lf 8053768244) (lf 95668720124038)) (node (lf 1564735) (lf 3506485) (lf 112158239785036) (lf 1564735))) (node (node (lf 112710479126669) (lf 5839167571) (lf 112158239719435) (lf 112710479126669)) (node (lf 18143888236565) (lf 15504007363) (lf 85769960898588) (lf 18143888236565)) (node (lf 96768634470564) (lf 8121147479) (lf 102261024538682) (lf 96768634470564)) (node (lf 13624713411) (lf 3375445) (lf 125351037239380) (lf 13624713411))) (node (node (lf 1433759) (lf 48934106603545) (lf 6442876952) (lf 1433759)) (node (lf 14966595743) (lf 860263) (lf 94565114216492) (lf 14966595743)) (node (lf 4362477613) (lf 1958079) (lf 119854821228608) (lf 4362477613)) (node (lf 112163408068740) (lf 3539297) (lf 126451891093590) (lf 112163408068740)))) (node (node (node (lf 1597575) (lf 1679437) (lf 3506553) (lf 114358336749576)) (node (lf 29139004497941) (lf 120410684874907) (lf 7114326040) (lf 29139004497941)) (node (lf 6778363941) (lf 202317522337840) (lf 7114129460) (lf 6778363941)) (node (lf 1396180759832051750) (lf 3522845) (lf 7114244168) (lf 1396180759832051750))) (node (node (lf 1630343) (lf 13893198023) (lf 94566053412875) (lf 12751405118)) (node (lf 10330573015638421454868) (lf 1585320401457315920) (lf 85767679016988) (lf 10330573015638421454868)) (node (lf 90068884478223274941366282) (lf 2023651) (lf 7114326068) (lf 90068884478223274941366282)) (node (lf 4362592303) (lf 3359035) (lf 112158239883340) (lf 4362592303))) (node (node (lf 7527046280383705464964) (lf 6107619411) (lf 119854821228555) (lf 7527046280383705464964)) (node (lf 720662262378037388) (lf 13134604255219359170628) (lf 94563637657644) (lf 720662262378037388)) (node (lf 3154468903) (lf 2023655) (lf 102262635315258) (lf 3154468903)) (node (lf 14161633475) (lf 3490133) (lf 125351439925332) (lf 14161633475))) (node (node (lf 2214731789) (lf 66526426882121) (lf 102261695397912) (lf 2214731789)) (node (lf 53328528777241) (lf 8121032805) (lf 94566053756972) (lf 53328528777241)) (node (lf 97318457409680) (lf 3227907) (lf 125352379449408) (lf 97318457409680)) (node (lf 48933166964745) (lf 3506533) (lf 1026940568922259546) (lf 48933166964745)))) (node (node (node (lf 1597603) (lf 44535388872717) (lf 3391869) (lf 114358605185036)) (node (lf 46732801122309) (lf 120410617757850) (lf 126451891093528) (lf 46732801122309)) (node (lf 125905692565667) (lf 958547) (lf 112158239719476) (lf 125905692565667)) (node (lf 11585104751532957909034) (lf 3260715) (lf 119854821228616) (lf 11585104751532957909034))) (node (node (lf 614411) (lf 53331750395977) (lf 9060401224) (lf 114362497499206)) (node (lf 102815008792731) (lf 1859683) (lf 85768350122012) (lf 102815008792731)) (node (lf 783720904639398026) (lf 1859763) (lf 126451891093556) (lf 783720904639398026)) (node (lf 12819325087) (lf 3408193) (lf 119852807929940) (lf 12819325087))) (node (node (lf 1302673) (lf 48933972254741) (lf 125353654681700) (lf 1302673)) (node (lf 87971467526284) (lf 127558718603460) (lf 94566053576748) (lf 87971467526284)) (node (lf 11745452199) (lf 1693419988130267224) (lf 5772050496) (lf 11745452199)) (node (lf 46734412128323) (lf 3473755) (lf 8053932116) (lf 46734412128323))) (node (node (lf 11879587985) (lf 53332287332377) (lf 5637734424) (lf 11879587985)) (node (lf 87046200935750735069642768) (lf 1908966) (lf 94566053838892) (lf 87046200935750735069642768)) (node (lf 1466419) (lf 3514795) (lf 112156629106760) (lf 1466419)) (node (lf 1663051) (lf 3408241) (lf 125352379449440) (lf 1663051)))) (node (node (node (lf 13221601413) (lf 1495239061920055308) (lf 3506557) (lf 9932832788)) (node (lf 10470203524) (lf 53332690034767) (lf 85769020932124) (lf 10470203524)) (node (lf 125355869642884) (lf 974899) (lf 7114227764) (lf 125355869642884)) (node (lf 104466155454634) (lf 3375413) (lf 126451891093576) (lf 104466155454634))) (node (node (lf 1663115) (lf 6510223377) (lf 8053653511) (lf 122059750096976)) (node (lf 120409073885339) (lf 7181459491) (lf 85769021292572) (lf 120409073885339)) (node (lf 1351106279510458404) (lf 958565) (lf 918836586618650682) (lf 1351106279510458404)) (node (lf 1441187619047604256) (lf 3227973) (lf 8053768276) (lf 1441187619047604256))) (node (node (lf 1695883) (lf 12544308436063486509076) (lf 94565113888792) (lf 1695883)) (node (lf 4228112411) (lf 127558718357668) (lf 918828890037256236) (lf 4228112411)) (node (lf 1450033) (lf 25502367860) (lf 6443155520) (lf 1450033)) (node (lf 55531042086981) (lf 3408225) (lf 8053850198) (lf 55531042086981))) (node (node (lf 1812127763) (lf 53332287234073) (lf 112157300195352) (lf 1812127763)) (node (lf 2885984291) (lf 13355992209000575549482) (lf 102261695397940) (lf 2885984291)) (node (lf 12550824099) (lf 3244303) (lf 6443139144) (lf 12550824099)) (node (lf 58829979639883) (lf 3391859) (lf 11812118576) (lf 58829979639883))))))
set_option maxRecDepth 524288 in
private def p11864 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7d431b4029805e00a4306861103d6183a30cc31f0309182e20383a10da90cb61a8832d0809182602682288747101c030c3a1030500ae030805501f600aa053c3a3075d00ae0158029014d181e1238258880705e420140ad876e02ae0b581c081531b5c0c140a7815202ac303802b0052029c30440ab805602a4014860a815302a405580ad0c3102a630d80a90c4119c605f80d081bf019402a824281bb037406f86708ddb01a402d80fa8dd7074419d402180420b721ebc3f307ad1b2e1f8839e87eb0d141a8431d863a0c7c365417581ca05d217fc2ff07e91ba618382bb05111b9e026814881fb0d0c07e46e586860dc433381828dc70ef4191825a86970d2c15d86548dc300fc01d82948d8b08ec181405f80be014c01f80390d891b7e1b682b08dbb027406a46db84ea108a36cc185075210441aa46d787da0e9236ac179030903f607e866e8da30d2436846d385720b42368c33d0ce60bcc1a946cf8492096a366c24704ce096a365c25b0d1b06141e8c3a907a10fe61fc83fc85a71a3416946c987fa0dd418846c786ba0ef20cbc35d032d1b16121822486ef0ddc12d469f8d3e0dc2361c6b104b10fa619e8351080e0fa41de832105a1065e09684150826065a082c105020e0cea360c17f0676041c0d2405780ae090203dc07b048105be0a9816e85170924145412f857204ba35fc17500da00ec0d246bd8ce6192a35dc1670cb5064e1ba840c831b063418f81928d73092432c436d87c6106a0bac03d02b201b2044c089018503a606e80b306da0092043c0e9010e02920b6c17500b205b21dcc66707711ade02680d6813f0bcc17685348137091c130825a800b027c002809a8d6b0ff41ba83128d6705e41d481828d630f3c20d46af809a1ab605f80d48d570ff41f982fc8d530994350825a8d4f02fc14946a582ee0612351c2c500311a861e7840f06a91a7e1e5825a8d3b101c1aa469b81e60ad234cc31b059d1a5e16282c300311a5613a825b04b2022c0e980d7045203ac11a82b48d2719e40de469182ce0502347c26508451a361f983fc8d170d7c18c83548d1310540bd841303351a1e33983508d070bfc341468582f6066a341c03700621082211c67306a9108611d821a819700cc01880f10195107e124828c85570a14155441d8392079a20cc24903d1105e03d8172881705ec0cb440383060e841db81ba880305f40cc841308290836106800287f70eec1af41cb86be0eec0de41c98396072419d430388360f8c15742ff878a106a17ec35906050b4e1ac82fe85130d6417e41e986b60a22097c33f05a502ce01980b2816b00d409740a3806602d2021c0310085009e01381e8804b009405143f5847608620c3c343030d06161a1818483130d0c0c4425f8682097a12ec34104b9096e1a0825a83070d0c0c14353867a0d4a0cbc35d032d0a361ad828c85170d6c145419b86ba066a0ccc35d03310d5e19e835684b30d0412c42cf867e0b3a168c33f05a10fae2058400875b102c1d643e588160faa1dec419082d0e6620c839886df100c1b743bb877a0eea1d9c3bd07650ea61de83a8873b0ef41ce438f877a0e3a1f1c3e507c50f661f283d8879f0f941e743c587ca0f121c6c3e507190fce1fd83f287870fec1e143ed87f60fb2196c42306590fc621183f087230fd41c8435f88420d7a20dc41f06bd105e20b835e87fb10741af437188360d7a196c3fd0659000e1b8800286df0dbc001466f868619ba127c35b049d199601e8664809f00e40274207807e081a105c03f041504e601e8138826f00f409b40a5805602921cdc3a507070fec1cd4381829601d40b9405187020142106c3f50705082601f8208825300fc106402d805a04a2340c05b02e50ffe20c83ff065907160e281e686db0e141c4411f8006014408f836c877f100c1df424f849e0a74145467d80ce19f233fc16103810ec620c83b08cfb015c0b9467b8042027233cc409077119de33b84690a3e024424f46778cee023c04984b28cef121404a845a8ceb0d4c339c35f080e106420b437786ee0f3a1eac41907a910262058408879310641e443af868605ec0c2437986f20eba337c17b03050e4e0978051023e0e4a209c423075d0dee209837a8cab0cb41af865507f90dfe1bf80508783100c1e0438b845601b21c2c4030709049e016812686fb0fd41c5411f88260df208ec11d000e047a1fcc30f06eb0dd41fc4415882a0d7a061c03b01850dde1bb840e8cd7011c11443b58cd60eba1d0c41907410dce2048373077206ea159c35f056619bc20b437986f20ed2338c1bd03220ed41d5c423075519be20c83de87470e8c0de8373077119b60c280fd86be03f41d14355867a0d52200c40106590f2e20583ca878f0f1c1e9c42307a519ae21184048cd306840d1817f026d199e20583a28ccb055c09b43e1855e102420583e08cc70d04131824704b119860d081a5007a04040ac81368cbf00fc11781cd041919761af83eb01fb102c20d4085810a095207cc0fd00ae03e232dc35f0376105c20c83b68cb30d6c0fe82890caf0d7c1e9865588461052180c35b03fa0c02329c33d06a60b44328c40707d310641f4464f827e0d7c1cd83fb083919361ad81fd0519192e19e834906a919260b383128c8f0d740be81a9032d19161ad829d049e0a221a8c33d06a1190e11c823d0b5d) (ReplayFast.packedGroup 6 0xdc212ec343030a1b64333822b06e108fe06880d500e603ea119c16709f908ae1ad83590be508a6208868a844308a4113420f817e08141b083690d821c04334420b882a0f4c32641f382fe0b1419d41e1868616bc2cc83fd03fa0f0c11c8218838707cc10c418d81620a32023c04700d905c60e08027811603ac06840018002009c0e181d303c20d0c0b8849b0952129411e827302ce063426341e189ce12cc2c2855b02ce175c17883fa8387074c1a185cb097e05c604a83a70da9009e00081c703a60d0c01f802702e207341058207017e18ac03582330cd207bc30881370202069c18b80d505c6022c0e183a7065613f40e8c10d0e41070e273855b0bae059c1a2837282e3074c0fb8221018205c437b81c3013217ca0e1c31d01160354058870509e215942ca8167047a0636178819282e316142e185d706b6050613e80e986921ac2013c001038e0d0c2e58027041602fc31582930bba184412280d50bf2022c3544027804e03041ad85ea81330d6c34e4051877a0edc0e040278b96074c0fb8221018217ac1248371082a0f2c1e9863904b9000600080510132009c26384fd0ae6025407881670cf1009e13a871d093612940b3802706320c941aa8407081a10441d083750776060c0dd8109034e0b7416f832f05c60dac182830e8133139c259855b0bae059c2ce83fa80a3172c25f8095065617e2019c0950da9000600080bf05260cd419c866105b900061a181f70cbe1a940008209041601ac02d822b0466005c0e881710e1e014420a83d30e4e0d0c01983450db501461ad84f10aca16ac0b3823b0c0500ce27385c30ab616942e9835b02ce08ec17286b480031a941a181f700021cbc2f940018e0e09d400084f10aca059c013831906460c941aa840708220f5c1cc83a1077601040c181bb028204240d3812b0e520b72013c34306e210242ce8356800309d4107865f018a0b2c1a18195007e07dc1ad824906e210543468409075a0f2c1e983f504b6191420f81e90116025c0468093016200cc074829f054202cc068838906fa03ac1e083bf023608fc11e802703c2070c000812900a201ac11986690e06069c04c818c8e0f0d0c0fb85c306b610541e987068df30b8c16d46a5868607dc2e585eb09ea15a41ad8167082a0f4c20f80b106860ef41db83710cce15a40e0865b01d6069c06886a5034107261a781c887f703c41a181c107f61be41db459d85c60bc417282d705821672398c3470d610186329840706520182054c31f01511cbe1ad841507a61c9a396c72309e51cae0d281a102b204da343c33d0d0d0fee07883fa8e530cdc0cf46a581161a92359c3430d651c0e381813686e70dcc1a945e582be1c921a2c345068e1792393c5f90bd219142f9471986820ef2381c2c50e051b7613981dd04b11a76124868c87ff05e41ff869c8d8702c40d146a3822a1c622ddc2df05b2079435141758b76171a060c0c1040602fc3158293066a0ce433081a105ba056411081e5026e034c023800d02e9162e13282790b151a361a086c287470e8c3254047808e1b721f4c68d07d11c9607581c08e470454390c17903051bae0e786ea805f00bc1af471f84ca09d42ed46b38d660d7a38ec095063912be13584ae8d9703c40e5432b8e260c7618e832a8b5309842d442fd8d960bf2060c25301820a4a38dc04102990e9e1d383a9079e0d7c191825c8d630d0c21146958d62097a117c6950bed07360e6822f040d12de13284b68e330d6415c865d05a10e8e0bc83a2845304a411582288e2f0cf419f85348d2706a4349443d805210f2339c3470ce51c5603380690e291a1605886848d57091c1f543ef81260612007c00f07dd16ee13585ba8d2b09842f14639883e022c05880d487df019409443d7880e103c1e483e30d290c5e1a782c105c10c561e783ee820f041c18a831705fa0f5c1464107882a1aac1e986388203041c08082d88e2b04e400b81288e2709d413285dc87eb0b941fa432b86aa101c1d083c906551c460e982dc878f19141e3809a8e1f0d3c09382e08e1b0e8c1ab470b85d2054230cc3bd06e2101c333861906a51c2619386aa819b03c406647078c8a16f2382c249083e0f1c12c46798daa0ee61dc81c087f7070433c8352837f0fec0df470382020b72380c06300311aa61a386a88c17182c32546938d26192a37fc1e502320b7237ec33d0682148237dc1e504511aae1ac86aa886300a421846f986320ef237bc27304ea168237ac16b0d691bce0a981728d9b0cfc366461d812a03c430e46f184e609d413085908ddf09ac24146cd86b21b32195c25b06560612344c35d0d111b3615c86aa89ff0d741ac84fe8ce709ac211427784ea09dc235466581e2046a00dc07d003503a603f80e88c231844027863d800e002409b806b040d18e6193828c8c6f02fc14a462b817e188614983390349184602c805b026e005c103460f84760aba306c34306ba0ff21f4c0930d99064e189819306ad0db60ef812e85930bd4179859a83930cec0e48267859200620fac27507d107be081866483db07b42ac82650ad507b6130826b0ab907ae133826d04e217320a8c67306ad053e124825882370db415a40df82360b72064c0eb07c60ad2014c0df005102660a8814f0c55006e00d80c9013100be1d48188805300bc01481eb03de07b431e41eb8c72)) (q (ReplayFast.packedGroup 6 0x7c60d383a503460e0c095813e83db15742ab8503099e156c0f68347022a0ba41a886510da507be19f842283d70a0437741e986b21aca0f3c1e106e107960bc83ee83c305e41a683ea83b705e41a686aa823708ec08d41d582220752005c1a70015075639086d70da507260ff8201023d070e1ad835909e105661ad83590bdd02961d08386808f195c12740138386029439581a50342001c006801302b206dc02341c3854e080c14a419381260bc2072c0bf01c9062e14e82b0830b0d641a0865d06d905fe1ac841a820f08ec34d40df85e605ac0c940c982ce1b2200fc01f01a903060ec868c801f024c1f440038686006a000c00f0006000437e80c10a2e1484298853904760d6413b81068183000c00780010dfa03040a0827501be0a6c064817186b21af2064c0c90a29037e05f82930672037a0a0c51f0a320d6433940c984760d240f040c1800214bc1ac851b0dfa0302000c343001e000c05f80c90282061400085730aaa158c1ac823b04c2041a000c00f000602fc0648141068606140b8823b00020d641de83b7020e0984277816702f20704013825c820f0ef41ef80bf02360abc075829b01a6188430882948003003c00180bf019205041a1818502e208ec11985e904c2000414d82af02fe041c1f3400180020a520b8c34309be05c42da41858686175c27481710ab905fe15783df07921b8a0a0c0c90686000c05f84f70bf205c42b541378462081a06fc1a50342056409b40c9800602fc00780df01c209d402780c8819f022c06840c984ea033c11d860b0c96022c20780c901a1033e067855281c30d0c05f80e104d616f42ab817109c1037e0078003017e0d0c1a480df028209942ee855f09d605c61ac817902ce0ef412e83b702e105061a18423009e0d642b440df800602fc1a484e30ab216e40b3817901be04f61aa86d90822041e04583bb0e4a0342074c1d90cc5038602780cf0ab5013e1a180bf0c1608a404583bb009e034400380eb0e5606f419c81a7052e18f40d140c18a4602ce1a3868e80370dc433381d08007003c00180210166030428b85110a4214b429c824903fa006a060c00300420d1437e86bc81670084289850d0a62146c06085288007003c001401b83b208dc12c821907860f32001c195018a006c001834301c208ac1de841b06be0f7c1e283cf075202cc2cb85f3089a113c27985ad04e6076411b868d04be198c08d82af0432092c126809701b607ec152810707b902ce1a1835f0752106c1ec83cf018a03a402a82490686065412d8099011a025c0ec81d7088610fc26e85a10cb2193415080b30712041e1b7810b0e4103a6124834306be0ea41de83f709be16d42bc827302f202641a581d30b660b0432185550e42192408486f881c30d0c13a817f080e192a067c35901d103060ec807d86920792001c18b0392062c1a1835f0752106c1ec80e904f21c4c2bb859309b610e421d81fd02f20d24124841f04ba060c32c865500fa025c08580e1057a000a00dc1c3010a0d0c20d83c5018217142c385d7089213a422585a702f208dc0fe82190436076c0ea80cf04fe0d0c1af83a904ba060c085813d020e01f4106801a819f17141a180850836169c2eb81fd078a086c020817906be0ea408d80eb0e42061409e808b020e02c406740c1810a079c06081410af903061a183bd080e10541f8835f0752106c1ec83c501d209f426c858502f20d240fe818306a6042417181e903a60b6c16086e9018107a60fe8219043a0ab409e870903d1079e0a08574838702141a185a30b9a15fc2e085cb069207f4211841b077a0f1420381c306a50796350814e800702cc1be800283c30f841aa41c383e2070a039c6570515013e06880d500e6013a0e4c5af0b3217e40ec81e0826f1c0c09b8007002e079a0bfc3c9077a0d6c191835902fe09620c5c35b06b217aa0c0c2290752060c192831f084505fe2d581d90b2904060f182dc8183160c13e85c8810b0d6c1ac85c280cb012c37d402b8012012c0f28220801706840d1800b02fe088a010c0210a2209a42984021847e09dc13e8508801f003c05f802b06d206840d18339066e060401e8297041e012c0f2802101a900ae0608636801f003c0f181e50056021402f8029053e0b7c03280130202072417b402980aa10f4218802906b210dc398844080cb0a7c16f819f06c607aa015c00f00ca00ac014842480cb078c0f2828d00aa0a7c16f801303d60d8c0328623031618ba005c03b00160c3a0f5c01304aa07ca09ac29f033d015602a86f103de121c0f585be80ab04d42c5805484470cac16f41358b72037e2e6826f0afd029601d80110e55021e13a86bc80c701e4335400f801e018a02ac59904c6177a007c055001d018e06f806280cb021c05280670cd1018e11080650072012c199836300c6067a032c22106ae00e402581f305bd003e032800f0486088a031c70300c604d416f4357866a0ce412a82dd0176198206fc01700120b0c06f426984d2149a1a2c35b06b214aa195c063026d08fe23382710a45039611f81a101ca034218bc33d02a10c3e0d081a3007a0a7a178c17904b90b9601d803d034507be140826b04fa11e20c5c1a70316067c0f7862885bf0a7c00c80bb0e5507860f085ec853f05fc0c08018851b00ec01c80d484bb0d0c33641858686061412e86670632) (q (ReplayFast.packedGroup 6 0xa414f420d805216ea0f9c0290d7d01b6014806c803300a400c40a7814e08da055c0f1015507be17186f480a30dc433387210daa042404580230d6e057c028414581e2046a053c20d03e6029c10381ef028a14420f7c34704ca081c0f740a7840e164417482210a15023e076808f014d04d60d4816b0269038e014804d0d6e18240de80e301a9071e18281c6831b01340de80d503ee06320eac2ed03a908de2c0858700221422113c04d029508861fe83ed04421a640ef42218442095c38541f3844e081c2cd81f3062d021e1a48207010e1a1a0f9c1f30b3508ce11d863a840f0d6406f83590b0a0c942c7800f08f506ce014862b0d4e04cc112407780ee1bca0c7c247040d048e0be81230366063a114c315059d008e026814c803f008c00f422785da0b22112c25304a200620a2c2ed0289088e11d831284430cf430c421d856e1c4210cc2c105b907c611e866482bb03ac0e5409183e20574048808f0a4107c6243845d012a11aa093c1a9024d039e07380fa82b70cf41a1852c805b056c01641bf86ba06fa06fc5390a5e147c13a850501be088429741c98a720864191852f0a3e09d418c81c909fe0d4420783e3068a022c11181f10a2a101c1e4825903a60ad411a821d093e024423442238a0a14bc07580f10ce2127a110c23d0a1d0876304800084330bd4287420f812a097a102c20503c6089a106c33f0682160204fc20d04de027a106c20d04e209ec2bd420d88ee099423c420b806a0e4a052c07701f5028605080a4840f0d0434f40c7818e1b7a101c34903bf0cf433a41c7834e0daa0a2c11106860ff41af83ed0752071c16840af84c2051202bc06900ad0076069801d01a1029604780af014a1b520b7c3430cb5051612381df04b101ce1ad834100e501d603a814502dd04e60d08138840305541864105820a04e20ffc04501ad07d62ae84a7012a141a0f9c2650b1903861a380e083e308ec15a41ed8c960ed4323401b8582006a008c2ef0021043e29a810f0995071e1948182834b01dc0a64199898202542e6411588d6045424a415d896a024c250412d82f604b40cd413586ba196a00dc10305c1005e09981a48023044400d400d84720c4a003c01700220034003813480fb09d403e4157821a043c29a412782fa0662081c10302ae049a09bc1c7026d01860ae802c8037018418d801a80c301841a940138686004a0f5c1310001038e071803b00f20e2a0f3c23b0565026e1d783d1013501c603881c083c302fc0d041db82f606620e4c37706a1070e0be81a9031d06f6026822683630d0c38b40dd86b20d2a06cc0d901b906be1dc83ae83030d0434a417f804610720b8c2c5022e0b620b2c01901760c3a09fc12d027d0566095840a822702f4089415186861bf205cc0b905250506086866e827b0134112412f86861a22089c2530525038619e868e816705ac1fc40a982d6141a04fc2790506120a043c08704f209942c440878b6e09bc2be405181d60142027c33d0ce5012e04582f0808f0d64105401b81520b42005c2c704cd000600580010036011c2e385f506b20cf405985da8037011c00580010036012c27c8359067a02cc276404b808e0004005801b04ea013c0258159067a021a025c0bf010a14cc2f083470095021619e8170809f0cf42b6835901661582025c17902ce04f200dc51d067a173c1ac801b09c9011e00580010ba2000429a85f709f617ec1a080470be20d641de83b706e2199c20d83d90ade115422981790e420974089810b011602340b386bb038206bc0d880eb01ea034405881c9083d011e1a08359077a0edc20d83e3079e0dc42b7845508a602fc2f18261048e026c0f0808b012e023415e82bf01a20dbc07581bd056207040d781b1054605941bf401386920ffa005c00b0026011c025808506b2013a042c4f50bba045413283a2809f0cfc1b880b30cce1c8c275404b8016004c023833f0a5e148c1ac80b2808f0cfc2fc84f70a620bb435140138b961734271851b028216e2005c085008e0cfc09782750016004c0c0811503861c2a009c047010a04bc0058275067e00041a2809f02a1002e13a833f017e0384027831d0452004c04583bb0672034406a829701d6012c102800b0379038605f8275067e038426485250c9608a420383bb0792026c04580d101d619fa097c047067e076c115817f06e2199c1f281e704c217a42778115025e095c0c441e7867e08ac0bf83710cce1cb40f38099059a1c820f3c33f04560dc4333872d04921c840f0811509dd05fe115833f0a4e14b413b853902fe0a741e783d90dbe0a2c04d80eb019f02c406741db810a011c05f81e703b613f41198179022a100c0f8818283b7011c0f3833f06b20ae41b886670e4204540ed84ee83cf0cfc29382770a720d34123835905721a3432a81df02ee004c28b4085808e021413a833f03ce07ac26884d5068e091c1ac82b902f20ba419641eb822a0ba41a481f483cf1414070c34906b207ba042c047067e158c2b98507048e0d6415c81e6808f07b402380e10109050608a82b905d20d1c3294085810a0cfc0a0826b0a3216f427082e90d45050619f870a81c307b4023833f02820384009817703d60ba4385870d06b204542734013817e004a023c33f0b7e13a42eb852106b20454023816703e5011e05880bf008e17120f9c4030e42) (ReplayFast.packedGroup 6 0x19c02a8093006e020c03380e501161814178403780ce124424380370136122201bc035092a019c2438091011a025404b80370012118409f8498806f0d740ca80670902126401b846101ee01fa01bc03106ba019c1a1837107960d7c1d980fd090e05ec142842b025a065c08581ad0146122402a83890c0e075c1b74035859600dc01a8066806f00dc24c409388ba03e4002861c806f0b2c033834306b20d7c1dd83a9076600dc05e80830126031408481150187022c01440bd80ce092c0004037800a03e405e80c2806b120424a8499090e04440c240318026116421a8031085a0d6401a841b071a032c2284035868610ca018c43308a200c42178343006e00d422c83590d9a11540048683088d00c621a8031006a07441d283830d21024e0c480fd08e2024c2a240c580ce0ebc041401985e201c200bc0190442005a061c0910c3502f606c80c4814b000404882f0813b07cc0cf408982d6088a041c47101e611b41a3821700cd02061ac83bc80ff0d0c0b780fd06be057c08483b302b2051a032c2f3040e019203ec14b01ad01e62a8816709b901c606f83590da214c2026c3c907aa0132028c34300a1019e2358463039203842324065844a0502031c0f500e20ad2015c12500550136124807e805301340148226806717341a485cb05e600ca02fc3590005004602f80110232018c0b682f90c59018e179805f82da05f408e810f0c4d00ee009817c80570154314402981aa04ac3424023875e0e7c209817b044e008c095815f033606bc05880eb04290056183801480170aec091400980121adc10a8081001619ec113400b8016002435b8215010200ec0268029022e078c10281bd0dd6067438a80888053002435b8215010200ec0118029005608dc16e81e3003204cc02f40298046054c0048215001602fc0c681048017002435b8215010200ec1988333065e1bfc014800b0419017e33e80c28053002435b8215010200ec08b8253065e1bfc19983310017002c17b4015802615cc0d4854e8013013402f86ed00f20024094801500ca018c0b881bf005202f408980b901aa0da405280fb010601f437340638c120b5412f401580be039c08981208013005400481e300c603ec033809d01c501e609e8079019d048608b825e819f090c09e408f811e14dc06781bb05e1033607883bb071e070409080cc811f023c0b085fd06b205941b8408f811e153400081610bfa0d642b880510a6d023e2b88537011e06a40e5c343004b0d7420a81cb06be104c0758024811f13142b881a90a6e023c24b41a5808a06940ff4025875200920ddc3590bf905961e581ba82c30d0c29b415781d6046a080c02b0201043e087815709f5043e088810e820308dc0808164827f058409f41dd86861b1a0b1c163027d05060098590827f043409f839b028104660b5816309a5045e08c81170031049e12781268183091c13180c083b70bec18841c3821a03f2006c2f5001900be1a1802e80d701ac3404115822a11820a5c14b00ee05320dfc1710032046410641bb8b3e179c2ea80e90b6505260af81be819f175404a84c4807b02140ee83210646081c36e82eb045100e601e8039029100961d780cf03b5004617480250022037a0c8c2f705b1063620b828f027905f60b5816309ad05a62d485ae829f08bc2e841398bee130c078856e824f130425a826109710216175808482470c1c12b412182be1c6a083c35d06b2153a07bc1a908e102e615480b881e7094413282750a8d036606c80f701e6130207bc47501b2129a077c5a10af207f42cb40ed8d7611d2062c0c508b9027e321809e81b303bc076856a818b12440788474816b0d6c1ae8548813f15e411d8598810b0d041fe83ed03ba0b3c193868c80ff1b3c0a7808b031901f602c813880670d640ef4013813e004a012c3590405004e04282f306920d4420383a1020e004c135845e8027021408384730026116c179834906a2101c1d084850066037a009c13b084e0bcc1a4835108220eec20283ab080e0f541d880c5002611bc0be81a9024e1a4c0e181ed024606440dd80d9024204ac05a807f02be05a41ca83970dce082c1c2837d072211fc01280a301ee07e4322401381be121421482f306920d4420783e3080e0e8439086d504ce0964084808b091e0954245835b049201f410e8012820f0bcc1a48351080e0e84042810701be19dc36a4107820e0bcc1a48351080e0e8404280df03a2096a083c08501be09a4179834906a210441dd840f07c6101c1d0808504960794083426b83a2037a134c08505e60d241a884070742037c0f2855a84cf0444390425f804601dc1134107890a169408385ca84b7117c0f284e684b3173c0f2849283671b840d9420d84a608320e4c3590391039e03c80e684a70b0c129425786b20b4a07ec35d01f9071e14d81c6849f093c13a84ae83e706dc0da81f2831b074c0c642558ce21ab4075804905620a6c0d941758e3e05d2129c1e305ad09462a0826b0a85093e25b84b0849b0c2c184806c842f18143584215809a034a050c0ef04da0282005c34f00160cea109c53d03521542108c215042e084c1088612842f18cc10b8614842b185c31d82150c69092e39086d50212022c11fc6b70bca008a11cc381028d08961a381de805300a4112400b8052002a11bc0290d2d059601481648443)))) (q (q (ReplayFast.packedGroup 6 0x940068179001200b41ac834308360f3c12280dd006a049c04780af0c0e013c0e98218803f1b540064015801a00240078359002a07f400d4015801200341a1835907fa0fcc00d8015060a0d9c1448301064e04ac3618046802b0d640048013001a0d0c00f829b002a0dac0d3800b0175007e1ac841b07b210640098031015200b200dc2f101420254043401780f200840664011810a0a6c09382ae80170074005400180020026007800d00120754008400b8de20262004c02b004e0034007801700b601a40358147029a04ac02480090016023a004c009069e086412681c50035005e0158017006e053200bc017003e00ac01980090186009c022824100da02dc04f80c70c7500de0158017003e00cc11c800901860034007815f00f601d401c803f034e00dc01e403f86860d6405e816f03fa08cc051403d80120dac03e820102fe086201cc07500ee0674069403380b207ac0da8147013a0554199836a80570034007810903d1009e029805d02e600e200fc01f03a60a6c0068343001e002401380a101720262013c35903fa1ae417f8032803f003c00f81fd00120d640138041013e086c1e180c0804f007c00480cb004d007e004800d0686003c1ac801f011a0c1c04782c105ae027c0f740278422015c0624017801a003c004804d002e01cc053836906ca0d8417281a3034204ac098833902ee0cdc03680b3008a07dc0e6813701aa006c16e808b011e04240c382bb05f9005e02680bf0056009c01f8335039e005a00fc023001200341ac803d0119005e00b8117003e0b7205fc04d017d001600280550c3d033600e868c819708c406140c980f2043403340c78c7e0a1c31240c5845a0aaa00cc07105360062061c2850411009e1498026817f0a5401340b3852e009a056c299004d029e154802680e70a9c013404d817e009a025c35d080100360e48071010601e4006804b01e21c64056400d801a013403c81c90d5e022c0538021031d0136013807902a2003403880a700420a74039804b009a0f7c157818b046a03ac09e86b703ee022c1e340a981e2079a006c093001a0f24059400d81520fdc003c00d000d02ce053807901d2001a00cc0210c1d004e00c801300e102ae1a183bd076e02ac05940c182a20ff205ec65b011902ee01980310d9600b2009c013033100460098010811f004c04740b9802605a204fc013013d02d600981068123004c04840b3802607d2054c0130151029e0098526814b004c29d40a3802615aa050c0130b4d026e00984de8127004c28b408d80261552044c0130b5d021e00984ac810b004c26040838026141a040c0130a0101e6009852080cf004c27440658026135a031c0130a7d018600984cc80bf004c265404b8026128201ac013097100b600984b4801f004c06f81790bd2175c00780348057044c013402983ee0096148802680470bd4003401d83b2001a008c03500560044013835b006a14d40c985d0802300b400e854b0ade00940d6835d0bee178c29a81b10ba200a404d80fd08360774045810907c60edc01180630b62055c00840258a6a00742a5856f0362009200ec56f036202fc00085fb06b2017c0d3804b0366057400e404b80be06dc0da85fb06b2115c000804b0a69017e2fd835908ae000405f853503c2068c19c81eb0d4e02e4025c2a700da011402586ac805b14d427d805f0bf5004629a809b012e0234123856f02f60d740d88453002213ec35b80d10b6202c436281cb0dca1a3409782a3035603fc0eb802c809f06c40278139023500f61a180b2805f19bc1d78109018500ae29a85f70bc602842614027802608ac015802f0b5a171406085d88047009c011402f8b8a00ac01785ed00ce0184004803d0be101860308001005d018601585ed047a019c00a85c502b600bc05a80850be2002427985670d7603240e38302805f056c01780130456159c2f6802b00c207c2017c4a3093a0d0c25d84bd005602041fb823d02d60bd4189401182760042014c175029d009e0458028800f019428880a70aa2081c01780070a7a084c03f40078686081c2a883fd06ea0fcc00385790b42009c07786e9011e0b042cc82ff0112074c17182d6804f020c2558343040e106c1f18007017e166404f805505e2009c15a402f80f2137408685510686081c1af80fd0d76193c1d480930a79001e04184ab0aa20d0c2228207010e14f41af83bb073a029c00484dd00f21aec33f81a701d6001c045810d005d001e06b80d10ce2010405d8691028604ac08480070201021e04184ab014e00240e184dc8107020c04a85868107144410382f0802b004c00a407386b60a7403980c7031d019e13e806184e61712005c343001500c6009855c805b00c408f402b8b2e0bcc043402980520de411f4015869e023c1738333005600b40818061033e0bdc31880150c8100de1a7832f032100d623a8037006a125201bc037091a0d6c03380830146002422e80a5005e04241a1835f019a1242052c0090121028e01b848d06b6019c1a18481077a0fdc0b5800d08f9020e24c806708c2028c0b18082814711840b38037091a0d6c033834301460d7c076864f0752024e0d3812b0126060a051c10d00cd024e0bb819e806f024c033834309320d641af83a9006e020c19c817704ba060c04580910212029433880b9034a03ea049c4870922) (ReplayFast.packedGroup 3 0x6e409781db0841004e1ae815106e2199c337813b019100461ae841508260dc41e583fd0786002c378801d02361b140c0820f05fe087c303868d01b601bc14d809703ee07ec152824507b602b41bd80b1025a010a006c35d02a2023401186f4801301c400380a30c1a0dd40068088800f002400880070126000c04d401186b2003a003c03b02da18042ff83fd06ea001a004c00f06b200240318081068602941fe8375001b05ac0034009801200341a1800f06b200541af83a90036004c00881f70daa0024006834306b202ac17f801d005900461ac8009002600341a1835f0752106c1f1801f015608ec00886b30212)) (q (ReplayFast.packedGroup 2 0x191c0958009000e085437380eb02910026041815106ba06a435d805e800b02440024007800e0d74004815108360f8c006809300f2005c005801d048a006401482fe801b001c0a88009013e003c006801100aa0d740bd825d011600c40a883fd06ea0f0c08d814501d600b4009806701a2035c03f80b10082) (q (ReplayFast.packedGroup 1 0x3600181c30011002e0048343026a000e00480a50016018405a80028017001c05a80508013002400080808013020c0d4815106ba105402584130162) (ReplayFast.packedGroup 0 0x280010012001c001835d068610541af84130752002c006802f00c9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11864 : (runProg 5 (evenMask 217) (s11864,get4 s11864 0) p11864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h54 h56 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u92 := (R (R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91) u96 96)
  have u108 := (R (R (R (R (R Z2289 u100 100) u106 106) u107 107) u112 112) u124 124)
  have good : Claims4 f s11864 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1888,Z3837,(R (R Z6495 u28 28) u92 92)⟩,⟨(R u65 Z418 65),Z2261,(R (R Z4857 u76 76) u124 124),(R u65 Z418 65)⟩,⟨(R u65 Z843 65),(R Z2743 u54 54),(R (R Z5338 u90 90) u124 124),(R u65 Z843 65)⟩,⟨(R u121 Z1280 121),Z3386,(R (R Z5666 u100 100) u106 106),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z69 65),Z1957,Z3879,(R (R Z7192 u28 28) u92 92)⟩,⟨(R u27 Z503 27),Z2405,(R (R Z4950 u90 90) u124 124),(R u27 Z503 27)⟩,⟨(R u27 (R u20 Z919 20) 27),(R u57 Z2942 57),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u27 (R u20 Z919 20) 27)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3564,(R (R (R Z5703 u100 100) u117 117) u124 124),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨Z247,(R (R Z2080 u112 112) u120 120),(R (R Z4506 u100 100) u124 124),(R (R Z7768 u28 28) u92 92)⟩,⟨Z644,(R u121 Z2535 121),(R (R Z5040 u112 112) u124 124),Z644⟩,⟨(R (R Z1100 u30 30) u54 54),(R u62 (R u57 Z2971 57) 62),(R (R Z5542 u106 106) u107 107),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3645,(R (R Z5761 u106 106) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z2243,(R (R Z4782 u76 76) u124 124),(R u71 Z327 71)⟩,⟨(R u7 Z720 7),Z2665,(R (R Z5268 u106 106) u107 107),(R u7 Z720 7)⟩,⟨(R u20 Z1193 20),(R u128 (R u127 Z3243 127) 128),(R (R Z5619 u96 96) u107 107),(R u20 Z1193 20)⟩,⟨Z1735,Z3760,(R (R Z5803 u107 107) u117 117),Z1735⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1921 u117 117),Z3860,(R (R Z6754 u28 28) u92 92)⟩,⟨(R u65 Z430 65),(R Z2316 u46 46),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u65 Z430 65)⟩,⟨Z864,(R u127 Z2868 127),(R (R (R Z5353 u90 90) u100 100) u106 106),Z864⟩,⟨(R (R Z1314 u28 28) u30 30),Z3445,(R (R Z5672 u100 100) u107 107),(R (R Z1314 u28 28) u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1976 u110 110) u118 118),(R (R Z4036 u76 76) u117 117),(R (R (R Z7593 u28 28) u92 92) u108 108)⟩,⟨Z548,(R u127 Z2443 127),(R (R Z4998 u100 100) u117 117),Z548⟩,⟨(R (R Z968 u84 84) u91 91),(R u57 Z2946 57),(R (R Z5390 u90 90) u112 112),(R (R Z968 u84 84) u91 91)⟩,⟨(R u27 Z1554 27),Z3570,(R (R Z5723 u107 107) u124 124),(R u27 Z1554 27)⟩⟩,⟨⟨Z290,(R u57 Z2089 57),(R (R Z4581 u106 106) u124 124),Z290⟩,⟨Z657,(R u121 Z2548 121),(R (R Z5204 u90 90) u117 117),Z657⟩,⟨(R (R Z1126 u94 94) u118 118),(R u57 (R u27 Z3022 27) 57),(R Z5564 u124 124),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u65 Z1694 65),Z3708,(R (R Z5769 u106 106) u112 112),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z331 71),Z2247,(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 Z331 71)⟩,⟨(R u71 Z742 71),(R u56 Z2677 56),(R (R Z5275 u106 106) u124 124),(R u71 Z742 71)⟩,⟨(R u20 Z1199 20),(R u128 (R u127 Z3247 127) 128),(R (R (R Z5634 u96 96) u112 112) u117 117),(R u20 Z1199 20)⟩,⟨Z1790,Z3776,(R (R (R Z5812 u107 107) u117 117) u124 124),Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1925,Z3864,(R (R (R Z6844 u28 28) u92 92) u108 108)⟩,⟨Z453,(R (R Z2342 u110 110) u125 125),(R (R (R Z4887 u76 76) u112 112) u124 124),Z453⟩,⟨(R u20 Z879 20),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u20 Z879 20)⟩,⟨(R (R u27 Z1364 27) u28 28),Z3472,(R (R (R Z5678 u100 100) u107 107) u124 124),(R (R u27 Z1364 27) u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u71 Z2018 71),(R (R Z4266 u90 90) u100 100),(R (R Z7739 u28 28) u92 92)⟩,⟨Z599,(R (R Z2477 u46 46) u64 64),(R (R Z5014 u106 106) u112 112),Z599⟩,⟨Z1051,(R u121 Z2956 121),(R (R (R Z5401 u90 90) u112 112) u124 124),Z1051⟩,⟨(R u27 Z1559 27),Z3591,(R Z5741 u124 124),(R u27 Z1559 27)⟩⟩,⟨⟨(R u7 Z317 7),(R u121 Z2126 121),(R (R Z4667 u112 112) u124 124),(R u7 Z317 7)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z2582 u54 54),(R (R Z5238 u96 96) u107 107),(R (R Z701 u94 94) u110 110)⟩,⟨(R u7 Z1148 7),(R Z3092 u64 64),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u7 Z1148 7)⟩,⟨(R u65 Z1704 65),Z3715,(R (R Z5777 u106 106) u124 124),(R u65 Z1704 65)⟩⟩,⟨⟨(R u7 Z344 7),Z2252,(R (R Z4824 u76 76) u124 124),(R u7 Z344 7)⟩,⟨Z774,(R u56 Z2683 56),(R Z5288 u117 117),Z774⟩,⟨(R (R Z1232 u96 96) u120 120),Z3323,(R (R Z5645 u96 96) u124 124),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1832,Z3801,(R Z5826 u124 124),Z1832⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1945 u46 46) u54 54),Z3875,(R (R Z7043 u28 28) u92 92)⟩,⟨Z462,(R Z2347 u125 125),(R (R (R Z4899 u76 76) u117 117) u124 124),Z462⟩,⟨Z909,(R u57 Z2938 57),(R (R (R Z5373 u90 90) u106 106) u107 107),Z909⟩,⟨(R Z1470 u30 30),Z3528,(R (R (R Z5691 u100 100) u112 112) u124 124),(R Z1470 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u56 Z2042 56),(R (R Z4485 u100 100) u112 112),(R (R (R Z7750 u28 28) u92 92) u108 108)⟩,⟨Z629,(R u57 Z2512 57),(R (R Z5027 u107 107) u124 124),Z629⟩,⟨(R Z1075 u117 117),(R u121 Z2963 121),(R (R (R Z5413 u90 90) u117 117) u124 124),(R Z1075 u117 117)⟩,⟨Z1614,Z3616,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1614⟩⟩,⟨⟨(R u71 Z321 71),(R Z2157 u46 46),(R (R Z4715 u117 117) u124 124),(R u71 Z321 71)⟩,⟨(R u7 Z707 7),(R (R Z2608 u118 118) u122 122),(R (R Z5248 u100 100) u106 106),(R u7 Z707 7)⟩,⟨(R u71 Z1169 71),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5610 u96 96) u106 106) u112 112),(R u71 Z1169 71)⟩,⟨Z1723,Z3739,(R (R Z5794 u107 107) u124 124),Z1723⟩⟩,⟨⟨(R u71 Z369 71),Z2256,(R (R (R Z4840 u76 76) u100 100) u107 107),(R u71 Z369 71)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z5299 u117 117),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3341,(R (R Z5661 u100 100) u124 124),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1873,Z3829,(R (R (R Z5848 u112 112) u117 117) u124 124),Z1873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1899,Z3854,Z6515⟩,⟨(R u65 Z421 65),Z2262,(R (R (R Z4859 u76 76) u106 106) u107 107),(R u65 Z421 65)⟩,⟨(R u65 Z849 65),(R Z2744 u54 54),(R (R (R Z5342 u90 90) u96 96) u106 106),(R u65 Z849 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3417,(R (R Z5667 u100 100) u106 106),(R (R Z1310 u28 28) u30 30)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1971 u110 110) u118 118),Z3881,(R (R (R Z7253 u28 28) u92 92) u108 108)⟩,⟨Z515,Z2406,(R Z4983 u96 96),Z515⟩,⟨(R u27 (R u20 Z922 20) 27),(R u57 Z2943 57),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u27 (R u20 Z922 20) 27)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3566,(R (R Z5710 u106 106) u112 112),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨Z268,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z4507 u100 100) u124 124),Z268⟩,⟨Z651,(R u121 Z2541 121),(R Z5045 u124 124),Z651⟩,⟨(R (R Z1102 u30 30) u54 54),(R u62 (R u57 Z2972 57) 62),(R (R Z5544 u106 106) u112 112),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1659,Z3675,(R (R Z5764 u106 106) u117 117),Z1659⟩⟩,⟨⟨(R u71 Z328 71),Z2244,(R (R (R Z4789 u76 76) u90 90) u106 106),(R u71 Z328 71)⟩,⟨(R u71 Z733 71),Z2666,(R (R Z5270 u106 106) u112 112),(R u71 Z733 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R u128 (R u127 Z3244 127) 128),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z1744,Z3762,(R (R Z5805 u107 107) u124 124),Z1744⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1922 u117 117),Z3861,(R (R Z6783 u28 28) u92 92)⟩,⟨Z440,(R Z2318 u46 46),(R (R Z4879 u76 76) u117 117),Z440⟩,⟨Z869,(R u127 Z2869 127),(R (R (R Z5354 u90 90) u100 100) u107 107),Z869⟩,⟨(R u27 Z1358 27),Z3446,(R (R (R Z5673 u100 100) u107 107) u112 112),(R u27 Z1358 27)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z2007 71),(R (R Z4041 u76 76) u124 124),Z7672⟩,⟨Z551,(R (R Z2449 u107 107) u112 112),(R (R Z5000 u100 100) u124 124),Z551⟩,⟨Z1023,(R u57 Z2947 57),(R (R Z5393 u90 90) u117 117),Z1023⟩,⟨Z1555,Z3572,(R Z5728 u117 117),Z1555⟩⟩,⟨⟨Z291,(R u57 Z2091 57),(R (R Z4583 u106 106) u124 124),Z291⟩,⟨(R (R Z676 u30 30) u46 46),Z2560,(R (R Z5206 u90 90) u124 124),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u57 (R u27 Z3033 27) 57),(R Z5575 u124 124),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u65 Z1695 65),Z3710,(R (R (R Z5770 u106 106) u112 112) u117 117),(R u65 Z1695 65)⟩⟩,⟨⟨(R u71 Z332 71),Z2248,(R (R (R Z4797 u76 76) u90 90) u124 124),(R u71 Z332 71)⟩,⟨Z758,(R u56 Z2678 56),(R (R Z5278 u107 107) u112 112),Z758⟩,⟨(R u56 (R u20 Z1200 20) 56),(R u127 (R Z3263 u125 125) 127),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z1823,Z3778,(R (R Z5819 u112 112) u117 117),Z1823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1928,Z3868,(R (R Z6993 u28 28) u92 92)⟩,⟨Z456,(R (R Z2344 u110 110) u125 125),(R (R Z4890 u76 76) u117 117),Z456⟩,⟨Z881,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z5366 u90 90) u112 112),Z881⟩,⟨(R (R u27 Z1366 27) u28 28),Z3519,(R (R Z5680 u100 100) u112 112),(R (R u27 Z1366 27) u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u71 Z2019 71),(R (R Z4307 u90 90) u124 124),(R (R Z7742 u28 28) u92 92)⟩,⟨Z620,(R (R Z2478 u46 46) u64 64),(R (R Z5017 u106 106) u117 117),Z620⟩,⟨Z1054,(R u121 Z2957 121),(R (R Z5404 u90 90) u117 117),Z1054⟩,⟨(R u27 Z1564 27),Z3596,(R Z5745 u124 124),(R u27 Z1564 27)⟩⟩,⟨⟨(R u71 Z318 71),(R u121 Z2128 121),(R Z4685 u124 124),(R u71 Z318 71)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z2585 u54 54),(R Z5241 u96 96),(R (R Z702 u94 94) u110 110)⟩,⟨(R u71 Z1158 71),(R (R Z3093 u28 28) u64 64),(R (R Z5604 u96 96) u117 117),(R u71 Z1158 71)⟩,⟨Z1712,Z3733,(R (R Z5779 u106 106) u117 117),Z1712⟩⟩,⟨⟨(R u71 Z362 71),Z2253,(R (R (R Z4834 u76 76) u96 96) u117 117),(R u71 Z362 71)⟩,⟨Z777,(R u56 (R u20 Z2684 20) 56),(R Z5290 u124 124),Z777⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z3333,(R (R (R Z5648 u96 96) u117 117) u124 124),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z1835,Z3806,(R (R Z5833 u117 117) u124 124),Z1835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1948 u46 46) u54 54),Z3876,(R (R Z7072 u28 28) u92 92)⟩,⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z2401,(R Z4933 u117 117),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z911 u84 84) u90 90),(R u57 Z2939 57),(R (R (R Z5375 u90 90) u106 106) u112 112),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1472 u30 30),Z3531,(R (R Z5696 u100 100) u124 124),(R Z1472 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u56 Z2044 56),(R (R Z4487 u100 100) u112 112),(R (R Z7754 u28 28) u92 92)⟩,⟨Z631,(R u57 Z2518 57),(R Z5029 u112 112),Z631⟩,⟨Z1076,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5519 u96 96) u124 124),Z1076⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3619,(R (R Z5755 u106 106) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z2159 u46 46),(R (R Z4747 u76 76) u117 117),(R u71 Z322 71)⟩,⟨(R u7 Z714 7),(R Z2610 u122 122),(R (R Z5251 u100 100) u112 112),(R u7 Z714 7)⟩,⟨(R u71 Z1172 71),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5613 u96 96) u106 106) u117 117),(R u71 Z1172 71)⟩,⟨Z1725,Z3752,(R (R Z5796 u107 107) u112 112),Z1725⟩⟩,⟨⟨(R u71 Z370 71),Z2258,(R (R (R Z4845 u76 76) u100 100) u117 117),(R u71 Z370 71)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z2735,(R Z5301 u124 124),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u57 Z1242 57),Z3373,(R (R (R Z5663 u100 100) u106 106) u107 107),(R u57 Z1242 57)⟩,⟨Z1874,Z3830,(R (R Z5858 u117 117) u124 124),Z1874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1902,Z3858,(R (R (R Z6555 u28 28) u92 92) u108 108)⟩,⟨(R u65 Z422 65),Z2295,(R (R (R Z4864 u76 76) u106 106) u117 117),(R u65 Z422 65)⟩,⟨(R u65 Z854 65),Z2825,(R (R (R Z5348 u90 90) u96 96) u117 117),(R u65 Z854 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3425,(R (R (R Z5668 u100 100) u106 106) u117 117),(R (R Z1311 u28 28) u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1974 u110 110) u118 118),(R (R Z4002 u76 76) u100 100),(R (R Z7357 u28 28) u92 92)⟩,⟨(R (R Z541 u76 76) u107 107),(R Z2427 u63 63),(R (R Z4987 u96 96) u117 117),(R (R Z541 u76 76) u107 107)⟩,⟨(R u27 (R u20 Z926 20) 27),(R u57 Z2944 57),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u27 (R u20 Z926 20) 27)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3568,(R (R Z5713 u106 106) u117 117),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨Z287,Z2083,(R (R Z4508 u100 100) u124 124),Z287⟩,⟨Z652,(R u121 Z2542 121),(R Z5049 u124 124),Z652⟩,⟨Z1105,(R u57 Z3020 57),(R (R Z5549 u106 106) u124 124),Z1105⟩,⟨(R u65 Z1689 65),Z3677,(R (R Z5766 u106 106) u124 124),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 Z329 71),Z2245,(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z329 71)⟩,⟨(R u71 Z739 71),(R u56 Z2671 56),(R Z5271 u106 106),(R u71 Z739 71)⟩,⟨Z1196,(R u128 (R u127 Z3245 127) 128),(R (R Z5628 u96 96) u117 117),Z1196⟩,⟨Z1757,Z3763,(R (R Z5807 u107 107) u117 117),Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1923 u117 117),Z3862,(R (R Z6841 u28 28) u92 92)⟩,⟨Z450,(R Z2320 u46 46),(R (R Z4881 u76 76) u124 124),Z450⟩,⟨(R u20 Z875 20),(R (R Z2874 u117 117) u120 120),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u20 Z875 20)⟩,⟨(R (R u27 Z1362 27) u28 28),Z3456,(R (R Z5674 u100 100) u107 107),(R (R u27 Z1362 27) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z2012 71),(R Z4115 u124 124),(R (R Z7695 u28 28) u92 92)⟩,⟨Z557,Z2459,(R Z5010 u124 124),Z557⟩,⟨Z1032,(R u57 Z2948 57),(R (R Z5395 u90 90) u124 124),Z1032⟩,⟨Z1556,Z3575,(R Z5730 u124 124),Z1556⟩⟩,⟨⟨Z293,(R u57 Z2093 57),(R Z4641 u124 124),Z293⟩,⟨(R (R Z678 u30 30) u46 46),Z2570,(R Z5233 u124 124),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u57 (R u27 Z3034 27) 57),(R Z5579 u124 124),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u65 Z1698 65),Z3712,(R (R (R Z5772 u106 106) u112 112) u124 124),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z333 71),Z2249,(R (R Z4817 u76 76) u107 107),(R u71 Z333 71)⟩,⟨Z770,(R u56 (R u20 Z2679 20) 56),(R Z5279 u107 107),Z770⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z3319,(R (R Z5639 u96 96) u117 117),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z1825,Z3780,(R (R Z5821 u112 112) u124 124),Z1825⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1931,Z3873,(R (R Z6995 u28 28) u92 92)⟩,⟨Z459,(R (R Z2345 u110 110) u125 125),(R (R Z4892 u76 76) u124 124),Z459⟩,⟨Z882,(R u57 Z2935 57),(R (R Z5369 u90 90) u117 117),Z882⟩,⟨Z1447,Z3521,(R (R Z5683 u100 100) u117 117),Z1447⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2030,(R (R Z4463 u96 96) u124 124),(R (R Z7743 u28 28) u92 92)⟩,⟨Z621,(R (R Z2480 u46 46) u64 64),(R (R Z5019 u106 106) u124 124),Z621⟩,⟨Z1060,(R u121 Z2961 121),(R (R Z5406 u90 90) u124 124),Z1060⟩,⟨(R u127 Z1594 127),Z3614,(R (R Z5748 u117 117) u124 124),(R u127 Z1594 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z2131 u106 106) u107 107),(R Z4687 u124 124),(R u71 Z319 71)⟩,⟨(R (R Z703 u94 94) u110 110),Z2602,(R (R Z5243 u96 96) u117 117),(R (R Z703 u94 94) u110 110)⟩,⟨(R u71 Z1165 71),(R (R Z3094 u28 28) u64 64),(R (R Z5606 u96 96) u124 124),(R u71 Z1165 71)⟩,⟨Z1713,Z3735,(R (R Z5781 u106 106) u124 124),Z1713⟩⟩,⟨⟨(R u71 Z363 71),Z2254,(R (R (R Z4836 u76 76) u96 96) u124 124),(R u71 Z363 71)⟩,⟨Z778,(R u56 (R u20 Z2685 20) 56),(R (R Z5294 u112 112) u117 117),Z778⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z3335,(R (R Z5653 u100 100) u106 106),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z1836,Z3823,(R (R Z5839 u112 112) u117 117),Z1836⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1949 u46 46) u54 54),Z3877,(R Z7078 u108 108)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z2402,(R Z4944 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z912 u84 84) u90 90),(R u57 Z2940 57),(R (R Z5376 u90 90) u106 106),(R (R Z912 u84 84) u90 90)⟩,⟨Z1490,Z3534,(R (R Z5698 u100 100) u117 117),Z1490⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u56 Z2047 56),(R (R Z4498 u100 100) u117 117),(R (R (R Z7759 u28 28) u92 92) u108 108)⟩,⟨Z632,(R u57 Z2524 57),(R Z5032 u117 117),Z632⟩,⟨Z1082,(R u62 (R u57 Z2966 57) 62),(R (R Z5530 u100 100) u124 124),Z1082⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3620,(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z2161 u46 46),(R (R Z4749 u76 76) u124 124),(R u71 Z325 71)⟩,⟨(R u7 Z716 7),(R (R Z2611 u118 118) u122 122),(R (R Z5256 u100 100) u124 124),(R u7 Z716 7)⟩,⟨(R u71 Z1174 71),(R u62 (R u57 Z3131 57) 62),(R (R (R Z5615 u96 96) u106 106) u124 124),(R u71 Z1174 71)⟩,⟨Z1726,Z3753,(R (R (R Z5798 u107 107) u112 112) u117 117),Z1726⟩⟩,⟨⟨(R u1 Z392 1),Z2259,(R (R (R Z4847 u76 76) u100 100) u124 124),(R u1 Z392 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z2740 u54 54),(R (R Z5308 u117 117) u124 124),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3384,(R (R Z5664 u100 100) u106 106),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1879,Z3833,(R (R Z5864 u117 117) u124 124),Z1879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1920 u117 117),Z3859,(R (R Z6738 u28 28) u92 92)⟩,⟨(R u65 Z424 65),Z2310,(R (R (R Z4866 u76 76) u106 106) u124 124),(R u65 Z424 65)⟩,⟨(R u65 Z856 65),(R u56 Z2826 56),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u65 Z856 65)⟩,⟨(R Z1312 u28 28),Z3433,(R (R (R Z5670 u100 100) u106 106) u124 124),(R Z1312 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1975 u110 110) u118 118),(R (R Z4033 u76 76) u117 117),(R (R Z7512 u28 28) u92 92)⟩,⟨Z547,(R u127 Z2441 127),(R (R Z4989 u96 96) u124 124),Z547⟩,⟨(R (R Z964 u84 84) u91 91),(R u57 Z2945 57),(R (R (R Z5388 u90 90) u107 107) u124 124),(R (R Z964 u84 84) u91 91)⟩,⟨Z1553,Z3569,(R (R Z5715 u106 106) u124 124),Z1553⟩⟩,⟨⟨Z288,(R u57 Z2086 57),(R Z4547 u124 124),Z288⟩,⟨Z653,(R u121 Z2547 121),(R (R Z5052 u117 117) u124 124),Z653⟩,⟨(R (R Z1124 u94 94) u118 118),(R u57 Z3021 57),(R (R Z5552 u107 107) u112 112),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u65 Z1692 65),Z3707,(R (R Z5768 u106 106) u112 112),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z330 71),Z2246,(R (R (R Z4792 u76 76) u90 90) u112 112),(R u71 Z330 71)⟩,⟨(R u71 Z740 71),(R u56 (R u20 Z2673 20) 56),(R (R Z5273 u106 106) u117 117),(R u71 Z740 71)⟩,⟨(R u56 Z1197 56),(R u128 (R u127 Z3246 127) 128),(R (R Z5630 u96 96) u124 124),(R u56 Z1197 56)⟩,⟨(R (R Z1760 u100 100) u106 106),Z3764,(R (R Z5809 u107 107) u124 124),(R (R Z1760 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1924,Z3863,(R (R Z6843 u28 28) u92 92)⟩,⟨Z452,Z2339,(R (R (R Z4885 u76 76) u112 112) u117 117),Z452⟩,⟨(R u20 Z877 20),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u20 Z877 20)⟩,⟨(R (R u27 Z1363 27) u28 28),Z3458,(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R u27 Z1363 27) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z2016 71),(R Z4247 u124 124),(R (R (R Z7737 u28 28) u92 92) u108 108)⟩,⟨(R Z569 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z5012 u106 106) u107 107),(R Z569 u28 28)⟩,⟨Z1046,(R u121 Z2955 121),(R (R (R Z5399 u90 90) u112 112) u117 117),Z1046⟩,⟨(R u27 Z1558 27),Z3589,(R (R Z5736 u112 112) u124 124),(R u27 Z1558 27)⟩⟩,⟨⟨Z296,(R u57 Z2095 57),(R Z4643 u124 124),Z296⟩,⟨(R Z700 u110 110),(R Z2581 u54 54),(R (R Z5237 u96 96) u106 106),(R Z700 u110 110)⟩,⟨(R u7 Z1141 7),(R u127 (R u121 Z3055 121) 127),(R (R Z5582 u117 117) u124 124),(R u7 Z1141 7)⟩,⟨(R u65 Z1703 65),Z3713,(R (R Z5775 u106 106) u117 117),(R u65 Z1703 65)⟩⟩,⟨⟨(R u7 Z336 7),Z2250,(R (R Z4822 u76 76) u117 117),(R u7 Z336 7)⟩,⟨Z771,(R u20 Z2681 20),(R (R Z5283 u107 107) u124 124),Z771⟩,⟨(R (R Z1231 u84 84) u120 120),Z3321,(R (R Z5641 u96 96) u124 124),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1827,Z3782,(R Z5824 u117 117),Z1827⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1937,Z3874,(R (R Z6996 u28 28) u92 92)⟩,⟨Z460,(R (R Z2346 u110 110) u125 125),(R (R Z4896 u76 76) u124 124),Z460⟩,⟨Z897,(R u57 Z2936 57),(R (R Z5371 u90 90) u124 124),Z897⟩,⟨(R Z1469 u30 30),Z3522,(R (R Z5685 u100 100) u124 124),(R Z1469 u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2041,(R (R Z4478 u100 100) u107 107),(R (R Z7749 u28 28) u92 92)⟩,⟨Z628,Z2507,(R (R Z5022 u107 107) u112 112),Z628⟩,⟨(R Z1072 u117 117),(R u121 Z2962 121),(R (R Z5410 u90 90) u124 124),(R Z1072 u117 117)⟩,⟨(R u127 Z1595 127),Z3615,(R (R Z5753 u106 106) u107 107),(R u127 Z1595 127)⟩⟩,⟨⟨(R u71 Z320 71),Z2151,(R Z4688 u124 124),(R u71 Z320 71)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z2607 u118 118) u122 122),(R (R Z5245 u96 96) u124 124),(R (R Z704 u94 94) u110 110)⟩,⟨(R u71 Z1167 71),(R (R Z3097 u28 28) u64 64),(R (R (R Z5608 u96 96) u106 106) u107 107),(R u71 Z1167 71)⟩,⟨Z1717,Z3738,(R (R (R Z5784 u106 106) u117 117) u124 124),Z1717⟩⟩,⟨⟨(R u71 Z368 71),Z2255,(R (R (R Z4839 u76 76) u100 100) u106 106),(R u71 Z368 71)⟩,⟨Z780,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R Z5296 u112 112) u124 124),Z780⟩,⟨Z1235,Z3337,(R (R Z5656 u100 100) u112 112),Z1235⟩,⟨Z1871,Z3827,(R (R Z5841 u112 112) u124 124),Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1950 u46 46) u54 54),Z3878,(R (R (R Z7133 u28 28) u92 92) u108 108)⟩,⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z2403,(R (R Z4948 u90 90) u117 117),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R Z916 u84 84) u90 90),(R u57 Z2941 57),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3563,(R (R Z5700 u100 100) u124 124),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u56 Z2050 56),(R (R Z4505 u100 100) u124 124),(R (R Z7760 u28 28) u92 92)⟩,⟨Z635,(R u57 Z2525 57),(R (R Z5038 u112 112) u117 117),Z635⟩,⟨(R (R Z1098 u30 30) u54 54),(R u62 (R u57 Z2970 57) 62),(R Z5540 u124 124),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1630 u30 30) u64 64),Z3635,(R (R (R Z5759 u106 106) u107 107) u124 124),(R (R Z1630 u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z2162 u46 46),(R (R Z4780 u76 76) u117 117),(R u71 Z326 71)⟩,⟨(R u7 Z719 7),(R (R Z2612 u118 118) u122 122),(R Z5266 u124 124),(R u7 Z719 7)⟩,⟨Z1182,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R (R Z5618 u96 96) u107 107) u112 112),Z1182⟩,⟨Z1729,Z3759,(R (R (R Z5800 u107 107) u112 112) u124 124),Z1729⟩⟩,⟨⟨(R u1 Z398 1),Z2260,(R (R Z4855 u76 76) u117 117),(R u1 Z398 1)⟩,⟨(R u1 Z817 1),(R Z2741 u54 54),(R (R Z5336 u90 90) u117 117),(R u1 Z817 1)⟩,⟨(R u121 Z1279 121),Z3385,(R (R (R Z5665 u100 100) u106 106) u112 112),(R u121 Z1279 121)⟩,⟨Z1885,Z3835,(R (R Z6493 u28 28) u92 92),Z1885⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11864 ok11864)
