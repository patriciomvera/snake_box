import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s38138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 1071984264059093004) (lf 57349)) (node (lf 125905692565637) (lf 109962706092076) (lf 1071971073274806334) (lf 125905692565637)) (node (lf 57729259970569) (lf 7822320309438543102010) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742821) (lf 1130517867088445482) (lf 7315742821) (lf 7315742821))) (node (node (lf 1138699) (lf 11543863340) (lf 96762929217558) (lf 1138699)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 1008916274808094792) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 1103496271203270726) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 864793392096739386) (lf 7453250307880231714852) (lf 1187977)) (node (lf 9224227824150619963546) (lf 8412724198492798189612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16510501062) (lf 1103478674856214536) (lf 16510501062) (lf 16510501062)) (node (lf 3244301) (lf 7305649318299359805448) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 116558702215196) (lf 1044936280431722544) (lf 1286173)) (node (lf 55530505150531) (lf 1035953265466703924) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930162274341) (lf 111058526748694) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473723) (lf 7010429357724455305228) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597573) (lf 3441009) (lf 7453250299084138692628) (lf 1597573)) (node (lf 126455515504774) (lf 15301640244) (lf 909835982286176326) (lf 126455515504774)) (node (lf 936859236700815496) (lf 9150593969139103825978) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407076245678) (lf 1103496269726875696) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017453136196747268) (lf 15033491552) (lf 130855440302102) (lf 81000834017453136196747268)) (node (lf 3288702993) (lf 136354877866086) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 9150593979034708475980) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284664) (lf 1103509466014089296) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 954868683179196480) (lf 7453340379872779288612) (lf 14161240211)) (node (lf 4228309039) (lf 7113982004) (lf 4228309039) (lf 4228309039)) (node (lf 1558297154224209946) (lf 137997836812296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 7674638242969750470664) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 900805692213329948) (lf 8560226095687728234544) (lf 4228112411)) (node (lf 117111747322053) (lf 954868679756480566) (lf 117111747322053) (lf 117111747322053)) (node (lf 56631493189671) (lf 138004682457114) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260741) (lf 828747003226963980) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 8191246162823429537812) (lf 4630585349)) (node (lf 1417261) (lf 109963645616186) (lf 130856782643288) (lf 1417261)) (node (lf 120410416439491) (lf 8486421113790339317824) (lf 120410416439491) (lf 120410416439491)) (node (lf 974899) (lf 138002266783818) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 102263909990452) (lf 765696604954247194) (lf 385035)) (node (lf 12550824083) (lf 1026915279751790636) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 1035944469642133588) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986733119) (lf 630578720528236552) (lf 7986733119) (lf 7986733119))) (node (node (lf 954848892909928580) (lf 1035940073541779532) (lf 882806693175001126) (lf 954848892909928580)) (node (lf 12953575609) (lf 1026926274868150324) (lf 12953575609) (lf 12953575609)) (node (lf 15101321423) (lf 1130507969470382092) (lf 15101321423) (lf 15101321423)) (node (lf 3227941) (lf 1071961174046130184) (lf 3227941) (lf 3227941))) (node (node (lf 15101075615) (lf 7084387479601361141788) (lf 1044942878038360132) (lf 15101075615)) (node (lf 1630279) (lf 112157300195382) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 134706147655716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244369) (lf 7010528436916257636364) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 891802890870751254) (lf 13221798021)) (node (lf 130304007577765) (lf 112163608428616) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531337228) (lf 9150593972437638709312) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056371) (lf 1130525565012131902) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 102263909990454) (lf 7453376403172240179226) (lf 1695879)) (node (lf 32439015923739) (lf 7822338316140471222316) (lf 32439015923739) (lf 32439015923739)) (node (lf 1744981) (lf 1117015860944126048) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 74772696449032) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 123154362876000) (lf 936839987864404006) (lf 50031738707987)) (node (lf 5033746499) (lf 1117004865827602484) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1103478675661520916) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 8191264170624869285896) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 7822320292945868685340) (lf 127555697705048) (lf 11208532131)) (node (lf 1646665) (lf 1117015860944044086) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1130517866820010022) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490139) (lf 1044936278015803404) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548869) (lf 3457383) (lf 936830091722407956) (lf 548869)) (node (lf 125355399856260) (lf 125355869110316) (lf 7674737355146901635140) (lf 125355399856260)) (node (lf 57730333745161) (lf 8043699252721969889338) (lf 57730333745161) (lf 57730333745161)) (node (lf 893005) (lf 1130531061228175402) (lf 893005) (lf 893005))) (node (node (lf 614411) (lf 1138742) (lf 12348751894) (lf 614411)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 9150611991234194735176) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 1130525565549002822) (lf 16712130791) (lf 16712130791))) (node (node (lf 1712273) (lf 918836583665713163) (lf 7010555471708161441828) (lf 1712273)) (node (lf 12685107373) (lf 1026915280154820652) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769429) (lf 1103486371437723656) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 6494001586253917896712) (lf 3162383) (lf 3162383))) (node (node (lf 156132597514252) (lf 126454307012636) (lf 8560145030894435418160) (lf 156132597514252)) (node (lf 55531042086981) (lf 864793387331960886) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304034852) (lf 138003608223766) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277119) (lf 7674512144379207122956) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3539313) (lf 855785094202769428) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 12482723894) (lf 1071971073811677254) (lf 90067113590792198824411146)) (node (lf 1044949476249731208) (lf 7527172407557188288576) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047094321) (lf 1103509463866605616) (lf 7047094321) (lf 7047094321))) (node (node (lf 112711552966797) (lf 1138794) (lf 6493992588950267789338) (lf 112711552966797)) (node (lf 864788446912544912) (lf 918828887084269612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223437) (lf 1117004865827848268) (lf 6510223437) (lf 6510223437)) (node (lf 2056379) (lf 16443621464) (lf 2056379) (lf 2056379))) (node (node (lf 46732801122323) (lf 1008911878707740736) (lf 7674737337554715590692) (lf 46732801122323)) (node (lf 106115691405471) (lf 918836583665713204) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410684874907) (lf 1130531058946473992) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 855785093397463048) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 1008892084880834588) (lf 882809992917844030) (lf 6375858207)) (node (lf 117111478853765) (lf 1035933474257109046) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643271) (lf 1103478676735262756) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227975) (lf 1071941383104970764) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 1071967771921301524) (lf 2483200005)) (node (lf 26941055082509) (lf 125356808634426) (lf 26941055082509) (lf 26941055082509)) (node (lf 981896882577490058) (lf 8412670166292385923136) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13651122103079349665842) (lf 138003608961118) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647215) (lf 116557292929076) (lf 792718202718519322) (lf 647215)) (node (lf 11363716796102272647188) (lf 7527109346167288709164) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5704933443) (lf 1008926170412744794) (lf 5704933443) (lf 5704933443)) (node (lf 25636356158) (lf 5682263782215928414216) (lf 25636356158) (lf 25636356158))) (node (node (lf 1252030385236402182) (lf 981901276059746388) (lf 101166210547750) (lf 1252030385236402182)) (node (lf 106115557171377) (lf 918844280247222324) (lf 106115557171377) (lf 106115557171377)) (node (lf 1008928926708908190) (lf 1130514566540247052) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 882780299661443080) (lf 3260711) (lf 3260711))) (node (node (lf 12953297041) (lf 8412553052910864777244) (lf 108863999901766) (lf 12953297041)) (node (lf 12027628456416746422278) (lf 1026937269984591926) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7047274597) (lf 1130500274633703462) (lf 7047274597) (lf 7047274597)) (node (lf 3424597) (lf 828759097855049740) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 10470121500) (lf 909818389160312854) (lf 188423)) (node (lf 130303739076749) (lf 126457259802696) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1116998268758081600) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 138004682752062) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7600842271574581133446) (lf 112155286749195) (lf 8191291202118238208026) (lf 7600842271574581133446)) (node (lf 1414162721943142426) (lf 918828889097732140) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12544308436063486623764) (lf 16846274677) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3482023) (lf 6272586614173472079880) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044043) (lf 7010555475006696325162) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 1035944469373550644) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 1130517865612050452) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 8560226073697495678984) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 8412670146501176623132) (lf 7305793463174249873470) (lf 11476983971)) (node (lf 40136939708425) (lf 126450951569462) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 134706147672102) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244383) (lf 7453376395475658784780) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 6493947549655459119124) (lf 286739)) (node (lf 10846928735012479320070) (lf 442420) (lf 8560199085085080240196) (lf 10846928735012479320070)) (node (lf 128107132035271) (lf 8265096210403906191418) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 138001058758704) (lf 7315497005) (lf 7315497005))) (node (node (lf 1663115) (lf 12885426187) (lf 999903577189629974) (lf 1663115)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 8412670172889455689804) (lf 14966989007) (lf 14966989007)) (node (lf 13872496543863466164312) (lf 1103496271471706186) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812111379) (lf 981886979388424203) (lf 7674638258362913259556) (lf 1812111379)) (node (lf 12684992669) (lf 102258474139700) (lf 12684992669) (lf 12684992669)) (node (lf 1549304248956297300) (lf 1103490769484300296) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3293455) (lf 7674593206973476683784) (lf 3293455) (lf 3293455))) (node (node (lf 10537361549) (lf 8043555121041219354652) (lf 7674737344151785357360) (lf 10537361549)) (node (lf 97926681115941660810297348) (lf 981886979388424246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497435301) (lf 1130494776270176282) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440961) (lf 1071938084570038284) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3539315) (lf 7674701299961603538964) (lf 1335443)) (node (lf 102816082665643) (lf 14227767350) (lf 8560226109981379395658) (lf 102816082665643)) (node (lf 58829979623499) (lf 8412616123096857378880) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317119488048) (lf 134702926594110) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 7527046286980976582794) (lf 16644137080) (lf 6494001596149522546714) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 1026915279751774252) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573321) (lf 981901274113589332) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056381) (lf 134706148212840) (lf 2056381) (lf 2056381))) (node (node (lf 10182981059645083369476) (lf 918844284475113544) (lf 999889283538681892) (lf 10182981059645083369476)) (node (lf 864796144299262110) (lf 1026922976333217844) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1126020317460381850) (lf 1130484879725854732) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293467) (lf 936849886690279432) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 837755296490635292) (lf 104465953390654) (lf 12819095707)) (node (lf 125907840311429) (lf 981894675969933366) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 1103490771363348516) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162443) (lf 738667310608580620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 999880487445659668) (lf 10000343173)) (node (lf 11068532859376786243596) (lf 112163071557696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928820162635) (lf 8265123235300205346880) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007251) (lf 1130511271360757822) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 123154631229492) (lf 101165405241370) (lf 1302673)) (node (lf 65424633159703) (lf 8043645201829859950636) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 1035947768177016922) (lf 14698586323) (lf 14698586323)) (node (lf 141303889002688) (lf 7453151213295266594824) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12416360585) (lf 1117009264881107028) (lf 7453340380972290916390) (lf 12416360585)) (node (lf 141300197695665) (lf 109958276907060) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556818520) (lf 1130525561656688652) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195179) (lf 7453376393276635529224) (lf 3195179) (lf 3195179))) (node (node (lf 1843393) (lf 7527136358968959959068) (lf 936859785516154954) (lf 1843393)) (node (lf 12027736546106338197510) (lf 1008926169741606966) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755017) (lf 1130507971215212582) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178841) (lf 7674638245168773726220) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1368199) (lf 954848891969896476) (lf 882798990016725014) (lf 1368199)) (node (lf 8707709976289488486540) (lf 119860458373196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 9150503904843137646664) (lf 130306155323533) (lf 130306155323533)) (node (lf 958549) (lf 1130517868833275972) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 119856096297014) (lf 130852219191322) (lf 5435957261)) (node (lf 103916399648923) (lf 8412670155297269645356) (lf 103916399648923) (lf 103916399648923)) (node (lf 134154714497172) (lf 1130484879457419272) (lf 134154714497172) (lf 134154714497172)) (node (lf 3178761) (lf 7453178234893030866952) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 136347495776267) (lf 792726998811541546) (lf 120409073885339)) (node (lf 14161600707) (lf 1026940568519524404) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 138004682407956) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 8560289124092278980616) (lf 3506485) (lf 3506485))) (node (node (lf 15235113123) (lf 8412724189696705167388) (lf 7453376422963449479230) (lf 15235113123)) (node (lf 57730333745223) (lf 7822284280641524072506) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930564976683) (lf 138001058709546) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408225) (lf 8560181039900245147660) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 1071946881200062484) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 13690830900) (lf 1071971073677459524) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 8265123232001670463546) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040902862) (lf 1130512369932877872) (lf 16040902862) (lf 16040902862))) (node (node (lf 42334217805837) (lf 13691347020) (lf 108857557303318) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 8486484170782192386124) (lf 16040714443) (lf 16040714443)) (node (lf 141303956300009) (lf 1103509465611436106) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10403094675) (lf 102263910383674) (lf 909828290805055524) (lf 10403094675)) (node (lf 4362592315) (lf 116553870131252) (lf 4362592315) (lf 4362592315)) (node (lf 1794139) (lf 1130514566271811592) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 7453250292487068925960) (lf 3227925) (lf 3227925))) (node (node (lf 12684861581) (lf 9150359765465805717532) (lf 909823887658270768) (lf 12684861581)) (node (lf 125907571876035) (lf 102261695397942) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 1130507970409906202) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 909804095509020684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3424633) (lf 882786896731209748) (lf 1089541)) (node (lf 783720904639398026) (lf 15435874358) (lf 130855843070032) (lf 783720904639398026)) (node (lf 99740291179273090748661770) (lf 7822338327135587500096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958547) (lf 134703463465030) (lf 958547) (lf 958547))) (node (node (lf 253969) (lf 954857684640038923) (lf 6494019610548032061466) (lf 253969)) (node (lf 3557187619) (lf 900814488306368556) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322191048) (lf 1008922871877861460) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007277) (lf 6493884492663606050824) (lf 2007277) (lf 2007277))) (node (node (lf 10537312389) (lf 981896874993221643) (lf 7305703377987562766374) (lf 10537312389)) (node (lf 175926223028272) (lf 918839882200645684) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338079) (lf 1130494775330652172) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 7305766411889671651336) (lf 3440925) (lf 3440925))) (node (node (lf 12953313437) (lf 1026906483658768412) (lf 891820490707484740) (lf 12953313437)) (node (lf 8412634141899923931268) (lf 981896874993221686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 1130517866685792292) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457357) (lf 7453232280287582666764) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 84668301131798) (lf 11074117765)) (node (lf 95119232770189) (lf 125357211287616) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 9150566950839874437184) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023635) (lf 1130514569895690302) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 136348502523956) (lf 855768597501820954) (lf 1433739)) (node (lf 16711688377) (lf 8043681230626878980140) (lf 16711688377) (lf 16711688377)) (node (lf 1728707) (lf 1026943867457142880) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 1071938084301602824) (lf 3227907) (lf 3227907))) (node (node (lf 50029859676187) (lf 1117012562409111559) (lf 891803991590617126) (lf 50029859676187)) (node (lf 1597507) (lf 1008918473160097844) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 137998641578004) (lf 15101321425) (lf 15101321425)) (node (lf 3375405) (lf 8560181037701221892104) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 8412580074508629049372) (lf 999913478834339920) (lf 2885984291)) (node (lf 15503794375) (lf 1117012562409111606) (lf 15503794375) (lf 15503794375)) (node (lf 8121032777) (lf 1130512369261789222) (lf 8121032777) (lf 8121032777)) (node (lf 3359067) (lf 882806691430170636) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 85769020735499) (lf 130853292556310) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 136353133035596) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697804) (lf 8265123239698251857992) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007253) (lf 1103509465208782916) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 126452897726518) (lf 7453232293481722200100) (lf 9731940489)) (node (lf 105015911211163) (lf 8412697176895033917484) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577716423) (lf 1130493675550572552) (lf 16577716423) (lf 16577716423)) (node (lf 3293449) (lf 1071941382836535304) (lf 3293449) (lf 3293449))) (node (node (lf 8043492070650799079562) (lf 10469425180) (lf 909820589123387434) (lf 8043492070650799079562)) (node (lf 1613893) (lf 1026943867054456884) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 138000520839190) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 6124985642184786214924) (lf 3424567) (lf 3424567))) (node (node (lf 55528894341157) (lf 11543150636) (lf 7674755366246876266558) (lf 55528894341157)) (node (lf 57729796874309) (lf 8486367067296275890234) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630362445917274154) (lf 1103490771766001706) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3539297) (lf 8560226075896518934540) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3359079) (lf 747678904554274836) (lf 90117)) (node (lf 94569074278532) (lf 116559775957036) (lf 999903577189843006) (lf 94569074278532)) (node (lf 57730333810761) (lf 8043681238323460374586) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742797) (lf 138000118513706) (lf 7315742797) (lf 7315742797))) (node (node (lf 106507) (lf 425995) (lf 130853695258646) (lf 106507)) (node (lf 4228243495) (lf 14227947604) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 9150593976835685220424) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 1130517868967493702) (lf 974951) (lf 974951))) (node (node (lf 11879456905) (lf 864793387331960843) (lf 7674611236765148987428) (lf 11879456905)) (node (lf 9224218816401005428890) (lf 8486511174787770613804) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16510599366) (lf 1130500272620437512) (lf 16510599366) (lf 16510599366)) (node (lf 3260685) (lf 7453223270889304653832) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 130854233178160) (lf 15944730714125)) (node (lf 46734412161093) (lf 125351439925300) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 138002265882646) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 7231790286609372577804) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138823) (lf 3457393) (lf 1071950179734994964) (lf 1138823)) (node (lf 1035923583015338118) (lf 15435874356) (lf 8560199086184591867974) (lf 1035923583015338118)) (node (lf 8560226109437932765320) (lf 1026922976736215098) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407076245678) (lf 1130517867491098672) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 15301959780) (lf 114355115524118) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 16643981418) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465225) (lf 1026932872340865100) (lf 5436465225) (lf 5436465225)) (node (lf 1121531563521933496) (lf 134706148016208) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 945853788618653843) (lf 954868683447631936) (lf 855774095059959844) (lf 945853788618653843)) (node (lf 4228309023) (lf 136347495350324) (lf 4228309023) (lf 4228309023)) (node (lf 1558295504352788506) (lf 1103503963624030216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 792708307113869320) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 918820090991247388) (lf 999895880608448560) (lf 6375596059)) (node (lf 125907840344261) (lf 981890277923356726) (lf 125907840344261) (lf 125907840344261)) (node (lf 65427854647335) (lf 1103473179177041956) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342661) (lf 7010456379322219577356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 7674755343157132083220) (lf 1409392645)) (node (lf 26941055131685) (lf 116560715481146) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 9150503900445091135552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 134704134553680) (lf 811091) (lf 811091))) (node (node (lf 647179) (lf 105557411659787) (lf 7231916395095520575514) (lf 647179)) (node (lf 102266595197074) (lf 1035922479140749356) (lf 102266595197074) (lf 102266595197074)) (node (lf 1008921229187940496) (lf 1117009263874359380) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 25636552798) (lf 8559919828922833928200) (lf 25636552798) (lf 25636552798))) (node (node (lf 10256632915856606773254) (lf 112157300195339) (lf 891813892429758502) (lf 10256632915856606773254)) (node (lf 141300197744825) (lf 1035933474257109044) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321375) (lf 1103490769752735756) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 7305793433487435923464) (lf 3162407) (lf 3162407))) (node (node (lf 1286289) (lf 7379535384781250838556) (lf 130855038550084) (lf 1286289)) (node (lf 43435608825923) (lf 1117004865827602486) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870068535266164902) (lf 138004682539044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342673) (lf 7453250294686092181516) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 1105931) (lf 909817289648668694) (lf 7231862348606289805445)) (node (lf 103915728511117) (lf 116561655005256) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 1026926275271098432) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 1044939575007182910) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 105557411676171) (lf 7674755346455666966554) (lf 1433759)) (node (lf 1414164371814629418) (lf 8043699245025388494892) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48933972369429) (lf 9150621013826612281444) (lf 48933972369429) (lf 48933972369429)) (node (lf 3350935) (lf 130851010691080) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 123152416636939) (lf 1071971071664193574) (lf 85231410240267290920763402)) (node (lf 5570650179) (lf 981901273039798324) (lf 5570650179) (lf 5570650179)) (node (lf 6913040483) (lf 1130507970007253012) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 8560199052099731406856) (lf 3211569) (lf 3211569))) (node (node (lf 11476967587) (lf 8265042150715703230492) (lf 15973417048) (lf 11476967587)) (node (lf 44535120453701) (lf 1035953265466703926) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 134701315194918) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539291) (lf 7453340366678639755276) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 81369766215700) (lf 155659)) (node (lf 1026915284114751620) (lf 126455380754476) (lf 891820484265033796) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 8412634134196832010298) (lf 114912455614661) (lf 114912455614661)) (node (lf 892973) (lf 138004682588202) (lf 892973) (lf 892973))) (node (node (lf 1155211) (lf 12483387450) (lf 127555697704982) (lf 1155211)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 1103509465343000646) (lf 2040055) (lf 2040055))) (node (node (lf 14027202705) (lf 918836587893719098) (lf 7231916400593078714404) (lf 14027202705)) (node (lf 12685107357) (lf 9150611975841031946284) (lf 12685107357) (lf 12685107357)) (node (lf 66526426865737) (lf 1130507969201946632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 828753600028393480) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 10469851164) (lf 7453367408067613327408) (lf 1279038238836817932)) (node (lf 46734412128261) (lf 900822184887795766) (lf 46734412128261) (lf 46734412128261)) (node (lf 125909316706469) (lf 134705744510998) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 666609716570521612) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3359091) (lf 909828289731313684) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 12885426230) (lf 999907975236354118) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 7822320312737077985344) (lf 1663051) (lf 1663051)) (node (lf 202317388120144) (lf 130853695823920) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 6346382602072256233604) (lf 16643981319) (lf 7305649328194964455450) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 954857684640104492) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223433) (lf 8265123246295321624660) (lf 6510223433) (lf 6510223433)) (node (lf 25502318700) (lf 16846274648) (lf 25502318700) (lf 25502318700))) (node (node (lf 46732801187861) (lf 1008911876090232843) (lf 891802892078989348) (lf 46732801187861)) (node (lf 864796144299262110) (lf 954865381221548084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1126021967331868874) (lf 134706147426312) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195163) (lf 882806691161735176) (lf 3195163) (lf 3195163))) (node (node (lf 1302683) (lf 1026906483658752028) (lf 891817192172601406) (lf 1302683)) (node (lf 125907571875973) (lf 105560230330422) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777095) (lf 134702523777060) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 828752500785184780) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 936830092259754004) (lf 4630683653)) (node (lf 11068532859376786292772) (lf 12483117114) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981897982089117834) (lf 8486457142587358347328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 127555697811560) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 119852807651339) (lf 855785094605422618) (lf 81605370723245044590002182)) (node (lf 1387172460461588500) (lf 8043618180232095678508) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107586627) (lf 9150593986731289870426) (lf 6107586627) (lf 6107586627)) (node (lf 17249018081) (lf 7010429355525432049672) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632915856606773254) (lf 981901276328181844) (lf 999900283486847014) (lf 10256632915856606773254)) (node (lf 12953559225) (lf 954873077803057204) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 936825696159399948) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8191237149027105013768) (lf 3309863) (lf 3309863))) (node (node (lf 15100780689) (lf 837755299711893532) (lf 999907981276201030) (lf 15100780689)) (node (lf 98531217785703672605851654) (lf 1035944469373550646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 101166210785318) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 7010555458514021908492) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 774704900767711243) (lf 936839987327189014) (lf 319495)) (node (lf 6936768500368374268044) (lf 13422641224) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 7822338331533634011208) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 1103490773510832196) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 112159514787894) (lf 8560226083593100328986) (lf 1187857)) (node (lf 105016045559987) (lf 9150503889449974857772) (lf 105016045559987) (lf 105016045559987)) (node (lf 12544308434414017740820) (lf 1103458883646619656) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3514795) (lf 6493947543058389352456) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 1035953267681312868) (lf 7305703380186586021930) (lf 102815008792731)) (node (lf 14161584323) (lf 116555346772020) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 1130525562193559572) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 1071971069650927624) (lf 3391797) (lf 3391797))) (node (node (lf 12013854883) (lf 8486457122796149047324) (lf 7453367415764194721854) (lf 12013854883)) (node (lf 48933703852103) (lf 136347495776310) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093896) (lf 138004682555430) (lf 136355080093896) (lf 136355080093896)) (node (lf 3277151) (lf 7674737324360576057356) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 7453178241490100633620) (lf 548883)) (node (lf 10847144907794593103878) (lf 12482723892) (lf 936856480538820676) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 8412670162993851039802) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676941) (lf 1130507971886301232) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 12886040640) (lf 130855037599766) (lf 1155085)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 954875278302806092) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583272) (lf 1130517869235929162) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 981886982677020730) (lf 792723700276658212) (lf 1812127763)) (node (lf 864795044787617948) (lf 105557411676212) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1549304248486494280) (lf 1130512367248523272) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3326223) (lf 747672310840082440) (lf 3326223) (lf 3326223))) (node (node (lf 12684861595) (lf 8412490002516081475612) (lf 891809489148756016) (lf 12684861595)) (node (lf 97926681115943859833552900) (lf 1008908577555300406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041039229124) (lf 1130496975293464602) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473729) (lf 765688905285681164) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3252619) (lf 855765298966937620) (lf 1597587)) (node (lf 102815948431523) (lf 14630469686) (lf 1071971074080112714) (lf 102815948431523)) (node (lf 58829979639883) (lf 8486403099391829803072) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657384043480219696) (lf 138001461477438) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7527046286980775231620) (lf 837764092583575563) (lf 828753601236353050) (lf 7527046286980775231620)) (node (lf 1466419) (lf 94565113954348) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 9150566961834990714964) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 5460866824533992112136) (lf 2105589) (lf 2105589))) (node (node (lf 10537312403) (lf 1026930675263766600) (lf 828755801064947750) (lf 10537312403)) (node (lf 105565935485086) (lf 1035930175722176564) (lf 105565935485086) (lf 105565935485086)) (node (lf 1826911) (lf 137998104707084) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 101164197281800) (lf 3326235) (lf 3326235))) (node (node (lf 14966579355) (lf 864776894657511452) (lf 999903583229689918) (lf 14966579355)) (node (lf 125908377182341) (lf 1008916274136809526) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 1103492970386636836) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 6272640659568023879692) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 130851816538132) (lf 11074084997)) (node (lf 97318390292645) (lf 116561118134336) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 8412697187890150195264) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 1130512370872401982) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 125353386082356) (lf 1044936278955327514) (lf 1433745)) (node (lf 11437512784544503578662) (lf 9150449846254446313516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 9150621008329054142554) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 7674512142180183867400) (lf 3162371) (lf 3162371))) (node (node (lf 1515657) (lf 1008926169741606923) (lf 7453367402570055188518) (lf 1515657)) (node (lf 17248559289) (lf 1117002666804314164) (lf 17248559289) (lf 17248559289)) (node (lf 193520556818512) (lf 1103509461450686476) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244331) (lf 7674737322161552801800) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880251736208) (lf 7822284264148849655836) (lf 111063023157322) (lf 1008911880251736208)) (node (lf 13490512067) (lf 1026940568519524406) (lf 13490512067) (lf 13490512067)) (node (lf 8121032805) (lf 1103489671985922086) (lf 8121032805) (lf 8121032805)) (node (lf 3227993) (lf 792710506137124876) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1630343) (lf 954848888546885643) (lf 909820588183601174) (lf 1630343)) (node (lf 8707709974640019669132) (lf 123158993305676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 8043735289215570313288) (lf 130305886822541) (lf 130305886822541)) (node (lf 958517) (lf 134703328460868) (lf 958517) (lf 958517))) (node (node (lf 3288473609) (lf 123154362794038) (lf 6272640672762163413028) (lf 3288473609)) (node (lf 103916399583387) (lf 954857686116761644) (lf 103916399583387) (lf 103916399583387)) (node (lf 1098995421161226388) (lf 137997836271624) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211529) (lf 7674539163777948139528) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776339) (lf 136348770959466) (lf 909828291207708714) (lf 102815008776339)) (node (lf 15235342531) (lf 1035947767908483124) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 137999044263958) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 666609712141336588) (lf 3522869) (lf 3522869))) (node (node (lf 8338730055520019054755) (lf 9150593952646429409308) (lf 7674737351848366751806) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 8043645209526441345082) (lf 48933166964745) (lf 48933166964745)) (node (lf 58830516477995) (lf 1130507971483648042) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440993) (lf 7674755338759085572108) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 828753600833699860) (lf 1138821)) (node (lf 95668720124038) (lf 14227767348) (lf 1044942872669519940) (lf 95668720124038)) (node (lf 128106595131529) (lf 8486484160886587736122) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040902830) (lf 909823889604427824) (lf 16040902830) (lf 16040902830))) (node (node (lf 80999653353768227677749252) (lf 14228185172) (lf 1044943972181000214) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 15301689444) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 9150566957436944203852) (lf 14966972615) (lf 14966972615)) (node (lf 141303956185273) (lf 134706147967050) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 1116994970222804999) (lf 936849888569327652) (lf 12013707411)) (node (lf 4362592311) (lf 119852807667764) (lf 4362592311) (lf 4362592311)) (node (lf 52232909840411) (lf 1103496267042521096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326229) (lf 1071950178929688584) (lf 3326229) (lf 3326229))) (node (node (lf 846763051944411276) (lf 85765531271196) (lf 8191264192615101841456) (lf 846763051944411276)) (node (lf 117111747289283) (lf 1116994970222805046) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074085041038983332) (lf 1103492969715548186) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178821) (lf 76971719704588) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3449251) (lf 7453376399873705295892) (lf 872488965)) (node (lf 837765199746654346) (lf 868406) (lf 8560289163674697580624) (lf 837765199746654346)) (node (lf 113813212455107) (lf 8043699256020504772672) (lf 113813212455107) (lf 113813212455107)) (node (lf 958515) (lf 138001998348358) (lf 958515) (lf 958515))) (node (node (lf 385041) (lf 981879282806915083) (lf 7231889373497756303386) (lf 385041)) (node (lf 3557187603) (lf 954857684640120876) (lf 3557187603) (lf 3557187603)) (node (lf 8265082710607389065360) (lf 9150593983432754987092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007229) (lf 7305541231908302716936) (lf 2007229) (lf 2007229))) (node (node (lf 14295474325) (lf 981896878281670732) (lf 7453277330577507614758) (lf 14295474325)) (node (lf 21475369022) (lf 954868679756480564) (lf 21475369022) (lf 21475369022)) (node (lf 6376087631) (lf 1130496974353940492) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 7453340364479616499720) (lf 3490077) (lf 3490077))) (node (node (lf 15100797085) (lf 1035913683047727132) (lf 909834889216999492) (lf 15100797085)) (node (lf 8412670170696942895236) (lf 1008918473160097846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394310) (lf 134701180977188) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 7674593209172499939340) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 999883785980035094) (lf 13221601413)) (node (lf 103915460059277) (lf 126456722931776) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386436) (lf 8412724209487914467392) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023603) (lf 936853183950094398) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 136347495333899) (lf 8191210137324945391642) (lf 1695883)) (node (lf 16644571321) (lf 8265042159511796252716) (lf 16644571321) (lf 16644571321)) (node (lf 1728659) (lf 9150612004428334268512) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 891787497707847688) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442067) (lf 1117012562409111563) (lf 8560181054193896308774) (lf 50029725442067)) (node (lf 4765294659) (lf 1026932871938015284) (lf 4765294659) (lf 4765294659)) (node (lf 17248821471) (lf 1103472078591655956) (lf 17248821471) (lf 17248821471)) (node (lf 3391789) (lf 1071965572092706824) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 8486367050803601473564) (lf 1044949475108126800) (lf 2886000675)) (node (lf 15503777987) (lf 1026943867054456886) (lf 15503777987) (lf 15503777987)) (node (lf 13282196222757368004680) (lf 1103492970520854566) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391835) (lf 909828289194442764) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188989884648439812) (lf 85771235967004) (lf 891809487940616214) (lf 1188989884648439812)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 981894677043822664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 134706147917892) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 7113981963) (lf 828755800930730020) (lf 1187981)) (node (lf 102816351084699) (lf 8486484153190006341676) (lf 102816351084699) (lf 102816351084699)) (node (lf 135254830104774) (lf 1103473177297993736) (lf 135254830104774) (lf 135254830104774)) (node (lf 3326217) (lf 6272631650169745866760) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539944263818) (lf 102265050841116) (lf 999892582073565226) (lf 8043618172539944263818)) (node (lf 42336097181763) (lf 1035951066443415604) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876069) (lf 16845832214) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 6272559594774731063308) (lf 3522871) (lf 3522871))) (node (node (lf 10773132750418740527108) (lf 11543167020) (lf 909831584239665214) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 864793390150582330) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355929156955920744490) (lf 1130512369530224682) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375461) (lf 999876089399148556) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 765693303332192276) (lf 155653)) (node (lf 125355869642914) (lf 119858310889516) (lf 130854635110462) (lf 125355869642914)) (node (lf 48933703852041) (lf 8265042167208377647162) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 1130525563669954602) (lf 7315742765) (lf 7315742765))) (node (node (lf 221195) (lf 1138740) (lf 104465953177622) (lf 221195)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 8486529204579442917448) (lf 6376005711) (lf 6376005711)) (node (lf 974903) (lf 134703462678598) (lf 974903) (lf 974903))) (node (node (lf 14026940553) (lf 864793392365174842) (lf 765702102512386084) (lf 14026940553)) (node (lf 9224227823600260169882) (lf 1008900881645305900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135254830104774) (lf 134702523547656) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293453) (lf 7674584199774221926408) (lf 3293453) (lf 3293453))) (node (node (lf 1279038238836817932) (lf 123155772080156) (lf 7305766433879904206896) (lf 1279038238836817932)) (node (lf 55530505183301) (lf 1117018059967332404) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 138002668584982) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 7305577262904345001996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3482023) (lf 7453277320681902964756) (lf 1204359)) (node (lf 1400875) (lf 868404) (lf 936857580050448454) (lf 1400875)) (node (lf 1044945627757707400) (lf 9150611983537613340730) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315726385) (lf 134701986283568) (lf 7315726385) (lf 7315726385))) (node (node (lf 95118293049477) (lf 15436144742) (lf 999913472794427414) (lf 95118293049477)) (node (lf 106114751783085) (lf 94561624293420) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 9150611993433217990732) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410180968632) (lf 138004682899536) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1220629) (lf 981890277923356679) (lf 8560145024297365651492) (lf 1220629)) (node (lf 96111964126363120197550110) (lf 864793387331960884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 1130525561388253192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 8560081958509419560968) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 954848888547082268) (lf 1044931877553242160) (lf 4228112407)) (node (lf 112713432342661) (lf 1008911876090232886) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400238713586335814) (lf 1130494776941264932) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3162439) (lf 7453178237092054122508) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 909808494495481876) (lf 2483134469)) (node (lf 26941055131661) (lf 119859250413626) (lf 26941055131661) (lf 26941055131661)) (node (lf 927853687049044106) (lf 8043735284817523802176) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 138002669437008) (lf 811059) (lf 811059))) (node (node (lf 385031) (lf 109960223064116) (lf 7305703371390492999706) (lf 385031)) (node (lf 1387172460461703204) (lf 94565113970732) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728595) (lf 8412724223781565628506) (lf 1728595) (lf 1728595)) (node (lf 25636552766) (lf 1071933686255026184) (lf 25636552766) (lf 25636552766))) (node (node (lf 1252017190627065862) (lf 1117004866834595916) (lf 909828290939273254) (lf 1252017190627065862)) (node (lf 12953575601) (lf 105560230330420) (lf 12953575601) (lf 12953575601)) (node (lf 14967070927) (lf 1130512367516958732) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 7453367386077380771848) (lf 3211559) (lf 3211559))) (node (node (lf 1581213) (lf 7527109337371195686940) (lf 909835988728627270) (lf 1581213)) (node (lf 56629748359235) (lf 981901273039798326) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 1130496976098770982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 765688908372852748) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 9060139019) (lf 90165859352598) (lf 1105927)) (node (lf 130304007577741) (lf 123158724870216) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 9150611986836148224064) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 1103509464806129726) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 109960223064118) (lf 909811793030365210) (lf 1695903)) (node (lf 1414164371814629402) (lf 8265060173910305767468) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972254741) (lf 1117018059967381604) (lf 48933972254741) (lf 48933972254741)) (node (lf 3416479) (lf 6051225685288554807304) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 1117015860944044039) (lf 999890383050309670) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 1008922871206674484) (lf 6644392003) (lf 6644392003)) (node (lf 7181475939) (lf 1103490770289606676) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 936823495189987336) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 900805694495195164) (lf 1044957171689521246) (lf 12013838499)) (node (lf 48933166964805) (lf 125351439925302) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020816129425608) (lf 1130525563401519142) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162463) (lf 7453367388276404027404) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286731) (lf 3228009) (lf 130851815997460) (lf 286731)) (node (lf 125355869642884) (lf 11543593004) (lf 8560181070686570725444) (lf 125355869642884)) (node (lf 128106595147973) (lf 918836585679126586) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693645) (lf 101166881873968) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269899) (lf 12885426183) (lf 909831583300042774) (lf 1269899)) (node (lf 11745452199) (lf 14630600794) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 1117002666804592712) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 134706147934278) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 954865384644313146) (lf 7305703376888051138596) (lf 1204243)) (node (lf 12953559213) (lf 1035922479409578028) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769417) (lf 1103489669972656136) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 7305658325498614562824) (lf 3244303) (lf 3244303))) (node (node (lf 156132597465100) (lf 136349911810076) (lf 7674728336952530599984) (lf 156132597465100)) (node (lf 97926090784102505085681668) (lf 918836583665713206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 15972868118) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375425) (lf 8191020978444014092300) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3391859) (lf 1044936278552674324) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 13422362678) (lf 1044943972181147718) (lf 90068884532267570048622602)) (node (lf 50033081294923) (lf 8043681241621995257920) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317388120112) (lf 134706147754032) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 7526974222789667537028) (lf 16644104312) (lf 7453223280784909303834) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 981879282806980652) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553310987325458780586000) (lf 8412697198885266473044) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105595) (lf 138004683014238) (lf 2105595) (lf 2105595))) (node (node (lf 10182836931262867980292) (lf 105560230330379) (lf 909817290588504100) (lf 10182836931262867980292)) (node (lf 105565935583406) (lf 981886979388424244) (lf 105565935583406) (lf 105565935583406)) (node (lf 1126021967331868826) (lf 138004682309640) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244315) (lf 891813890416492552) (lf 3244315) (lf 3244315))) (node (node (lf 1564831) (lf 1035913683047710748) (lf 909831590682116158) (lf 1564831)) (node (lf 125908377247941) (lf 1116998268757737526) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 1130507971080994852) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 7010501415318493364236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 8560226080294565445652) (lf 4630814725)) (node (lf 11068532859376786292748) (lf 136351925076026) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1679437) (lf 954868681233039424) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 134705745166440) (lf 2056437) (lf 2056437))) (node (node (lf 1187979) (lf 119856096297012) (lf 909828290133966874) (lf 1187979)) (node (lf 30239992635415) (lf 837764095804915756) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586579) (lf 1026940568922259546) (lf 6107586579) (lf 6107586579)) (node (lf 17249018049) (lf 7231790284410349322248) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220745) (lf 1008922873824018516) (lf 1044936279760633894) (lf 1220745)) (node (lf 12953559217) (lf 981894675969933364) (lf 12953559217) (lf 12953559217)) (node (lf 53332690018385) (lf 1103496267310956556) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 8560172030501967134728) (lf 3326247) (lf 3326247))) (node (node (lf 15101075613) (lf 9150422815860589019164) (lf 1044943977549987910) (lf 15101075613)) (node (lf 12027736542807803314182) (lf 116555346772022) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121032807) (lf 134702523793446) (lf 8121032807) (lf 8121032807)) (node (lf 3490133) (lf 7305703363693911605260) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 85765396856843) (lf 91265370996758) (lf 581639)) (node (lf 8707709976289488486564) (lf 136352864600136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 8265060189303468556360) (lf 130306155323589) (lf 130306155323589)) (node (lf 991349) (lf 1130512371275055172) (lf 991349) (lf 991349))) (node (node (lf 1140957193) (lf 116553870131207) (lf 1071971070858887194) (lf 1140957193)) (node (lf 105016045559979) (lf 8043735273822407524396) (lf 105016045559979) (lf 105016045559979)) (node (lf 117112149942421) (lf 1130480481410842632) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 7231817306008113594376) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 125351439925259) (lf 7453277332776530870314) (lf 102814874558611)) (node (lf 15235326147) (lf 1117009263874179124) (lf 15235326147) (lf 15235326147)) (node (lf 7181459523) (lf 1103509461987557396) (lf 7181459523) (lf 7181459523)) (node (lf 3424565) (lf 999873890375893000) (lf 3424565) (lf 3424565))) (node (node (lf 15235080355) (lf 9150539909450900865052) (lf 7674728344649111994430) (lf 15235080355)) (node (lf 57729796874311) (lf 7379562422871689527354) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080077512) (lf 1103478677137915946) (lf 136355080077512) (lf 136355080077512)) (node (lf 3318163) (lf 891789697939456012) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 693635712381304852) (lf 548899)) (node (lf 10847144912192639614982) (lf 12885426228) (lf 8191291225207982391364) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 954865382698156090) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676909) (lf 1103489672657010736) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740152582149) (lf 13422911560) (lf 909835981346619414) (lf 24740152582149)) (node (lf 16040452263) (lf 15033253984) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 9150539935839179931724) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583256) (lf 134703731114058) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3422773267) (lf 1026922978950807610) (lf 8191147092427720228900) (lf 3422773267)) (node (lf 1564735) (lf 109955995058228) (lf 1564735) (lf 1564735)) (node (lf 1549304248956297288) (lf 909801899371872264) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3178773) (lf 6494019600652427411464) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 8486276978811053899804) (lf 8560181059691454447664) (lf 86322065875085)) (node (lf 97926681115943860034904068) (lf 1026922976333217846) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041039229092) (lf 1130500273828397082) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506497) (lf 792710503452557324) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3375481) (lf 7453367392674450538516) (lf 1597603)) (node (lf 102816082649251) (lf 15033172022) (lf 130855440416842) (lf 102816082649251)) (node (lf 58829979607107) (lf 900825485704495168) (lf 58829979607107) (lf 58829979607107)) (node (lf 974965) (lf 134703329247300) (lf 974965) (lf 974965))) (node (node (lf 139275) (lf 864785690750451723) (lf 7453232287984164061210) (lf 139275)) (node (lf 3691421747) (lf 1116987273641361452) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 8412724220483030745172) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105581) (lf 6051162634893771505672) (lf 2105581) (lf 2105581))) (node (node (lf 14295408787) (lf 1035937874518523976) (lf 7453250308979743342630) (lf 14295408787)) (node (lf 105015844126878) (lf 1116994970222805044) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510338139) (lf 1130488178260787212) (lf 6510338139) (lf 6510338139)) (node (lf 3375389) (lf 1044936277747367944) (lf 3375389) (lf 3375389))) (node (node (lf 14966841503) (lf 900805692213346332) (lf 1044939579503476798) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 1117002666804314166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941351) (lf 1130514568150859812) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342667) (lf 828753600296828940) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 855768595756695574) (lf 13221568645)) (node (lf 103915728511147) (lf 119859653066816) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 8486484164185122619456) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 909831586185822270) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 126452897726516) (lf 7453340374375221149722) (lf 1695889)) (node (lf 11437512784544503578646) (lf 7527172396562072010796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 1117012562409242714) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 666607517547266056) (lf 3187075) (lf 3187075))) (node (node (lf 12349243528) (lf 1026940568519524363) (lf 7674728331454972461094) (lf 12349243528)) (node (lf 17248559281) (lf 954875276826345524) (lf 17248559281) (lf 17248559281)) (node (lf 193520556769360) (lf 134706147459084) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260715) (lf 891787498916200456) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 8043645193033766928412) (lf 1044946176573243466) (lf 1335331)) (node (lf 127007083520195) (lf 1035947767908483126) (lf 127007083520195) (lf 127007083520195)) (node (lf 7047258185) (lf 1130511269750145062) (lf 7047258185) (lf 7047258185)) (node (lf 3277145) (lf 1071953477733056524) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1188959098322862084) (lf 981870486713761803) (lf 936842186350477334) (lf 1188959098322862084)) (node (lf 8707709976289488437388) (lf 125358016593996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697860) (lf 8265096218100487585864) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040053) (lf 138001863344196) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 123151745204235) (lf 828753601907441700) (lf 5435957257)) (node (lf 105015911276715) (lf 9150539918246993887276) (lf 105015911276715) (lf 105015911276715)) (node (lf 134154714382484) (lf 1130488177992351752) (lf 134154714382484) (lf 134154714382484)) (node (lf 3227913) (lf 693629115311538184) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 94568469331996) (lf 7453340383171314171946) (lf 120409073868947)) (node (lf 14161633475) (lf 119853881704500) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 137999849668630) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 5682263784414951669772) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 1026906484061798428) (lf 891817185730150462) (lf 1351717)) (node (lf 57729259986953) (lf 8265006138411358617658) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630362445917470794) (lf 1103489672254357546) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3490145) (lf 909804096448970764) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 7453232284685629177876) (lf 1204357)) (node (lf 1035923583015338118) (lf 14630469684) (lf 130855037763652) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 981886980462428218) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407076245678) (lf 1103492971191943216) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 14228217940) (lf 936859778536783894) (lf 81000833945388945089052676)) (node (lf 35737416605713) (lf 136354743648356) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 8412724216084984234060) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315284712) (lf 138004682850378) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161191059) (lf 900825487650652224) (lf 1044936279626416164) (lf 14161191059)) (node (lf 4362592303) (lf 123151745204276) (lf 4362592303) (lf 4362592303)) (node (lf 1558297154224275530) (lf 1130517864806744072) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 7305703361494888349704) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 837755296490618908) (lf 1071967773800349744) (lf 1302559)) (node (lf 125907840311491) (lf 900825483422728246) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1130514567479771162) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 130851279126540) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 7674737328758622568468) (lf 1409359877)) (node (lf 837764100167843978) (lf 16643981366) (lf 1071978771064275024) (lf 837764100167843978)) (node (lf 120410416455883) (lf 8265060184905422045248) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 111063023394890) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 94565113888779) (lf 7453250302382673575962) (lf 647185)) (node (lf 3959873587) (lf 981879282806997036) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 1026937270387376212) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941693) (lf 7453115184498247565320) (lf 1941693) (lf 1941693))) (node (node (lf 14295408773) (lf 1008918473160097803) (lf 1071953479477887014) (lf 14295408773)) (node (lf 21475369008) (lf 981890277923356724) (lf 21475369008) (lf 21475369008)) (node (lf 12913153249393756454942) (lf 1103478675124649996) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 7674701293364533772296) (lf 3522845) (lf 3522845))) (node (node (lf 1581215) (lf 85769020948508) (lf 936856486981271620) (lf 1581215)) (node (lf 8412670172895966150788) (lf 1026932871938015286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 1130525563267301412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 747674509863337996) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 130852218683414) (lf 11074183301)) (node (lf 103915728511141) (lf 12885770304) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386380) (lf 8486511185782886891584) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056419) (lf 1130517868430622782) (lf 2056419) (lf 2056419))) (node (node (lf 1302663) (lf 102258474139655) (lf 7674728324857902694426) (lf 1302663)) (node (lf 1531963) (lf 900814490588217388) (lf 1531963) (lf 1531963)) (node (lf 14698569923) (lf 1035951066711900256) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 909801896485765128) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 1026943867054456843) (lf 7674755353052736733222) (lf 50031738724379)) (node (lf 5033730115) (lf 1035940071326974004) (lf 5033730115) (lf 5033730115)) (node (lf 17248821457) (lf 1103473178103300116) (lf 17248821457) (lf 17248821457)) (node (lf 3457325) (lf 7674755336560062316552) (lf 3457325) (lf 3457325))) (node (node (lf 3422871587) (lf 864776897476165660) (lf 130855843856464) (lf 3422871587)) (node (lf 15503843527) (lf 1035951066443415606) (lf 15503843527) (lf 15503843527)) (node (lf 136904835916005) (lf 1130514568285077542) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 936849886958714892) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1188989885118226438) (lf 1116978478555529244) (lf 909823886718533654) (lf 1188989885118226438)) (node (lf 4228259887) (lf 123159530176596) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027648652) (lf 9150566955237920948296) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 991351) (lf 138004682801220) (lf 991351) (lf 991351))) (node (node (lf 11879456909) (lf 9329000502) (lf 7010528450110397169700) (lf 11879456909)) (node (lf 9224227824150620029098) (lf 981879283881033772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14899888326) (lf 1130494775062216712) (lf 14899888326) (lf 14899888326)) (node (lf 3178765) (lf 6493992579054663139336) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 105563585773596) (lf 909828291610361904) (lf 8043618171440365453450)) (node (lf 55530236715075) (lf 123152416636980) (lf 55530236715075) (lf 55530236715075)) (node (lf 59930430971941) (lf 138001460477974) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359035) (lf 6493920523659648335884) (lf 3359035) (lf 3359035))) (node (node (lf 10773348923200854310916) (lf 102266124582956) (lf 936853182003937342) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 9150449853951027707962) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1103492970789290026) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 1044912086343942156) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 909808493555531796) (lf 286725)) (node (lf 1026915284114751620) (lf 123156845821996) (lf 1071984267414536254) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 9150485882748046737466) (lf 57729796874249) (lf 57729796874249)) (node (lf 893029) (lf 1103509463463952426) (lf 893029) (lf 893029))) (node (node (lf 352267) (lf 1105974) (lf 111063023042582) (lf 352267)) (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 1026930673317609544) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 138001997561926) (lf 7986798647) (lf 7986798647))) (node (node (lf 1450129) (lf 900822189384204346) (lf 828759099465662500) (lf 1450129)) (node (lf 12953559227) (lf 9150593961442522431532) (lf 12953559227) (lf 12953559227)) (node (lf 53332287332425) (lf 138001058430984) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 1071946880394756104) (lf 3326221) (lf 3326221))) (node (node (lf 156132597514260) (lf 125354795368476) (lf 7453340386469849055280) (lf 156132597514260)) (node (lf 55531042054213) (lf 136347495776308) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 16845045782) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244351) (lf 7453151215494289850380) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3506545) (lf 7674638249566820237332) (lf 1335431)) (node (lf 58827831877675) (lf 16643981364) (lf 8560226107782356140102) (lf 58827831877675)) (node (lf 1044949476249747592) (lf 9150620990736868098106) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315529777) (lf 1130525564072607792) (lf 7315529777) (lf 7315529777))) (node (node (lf 112710479093893) (lf 15436177510) (lf 122052099637270) (lf 112710479093893)) (node (lf 106114751766673) (lf 900814488306352172) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 1035940071595622476) (lf 5436448841) (lf 5436448841)) (node (lf 2056411) (lf 134705744511064) (lf 2056411) (lf 2056411))) (node (node (lf 29139004465171) (lf 981890277923356683) (lf 7674728330355460833316) (lf 29139004465171)) (node (lf 106115691405487) (lf 900822184887795764) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245001371) (lf 1103509461182251016) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 1071953477464621064) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 981870486713958428) (lf 130853695586352) (lf 6375596055)) (node (lf 125908377215173) (lf 1026926274868150326) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400238713586335782) (lf 1103475378200330276) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3211591) (lf 693631314334793740) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 8191264177221939052564) (lf 4630618117)) (node (lf 24741897609229) (lf 123157785346106) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300426) (lf 8265096213702441074752) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 679987) (lf 16443179096) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 112159246352436) (lf 7453277323980437848090) (lf 647199)) (node (lf 1387172460461703188) (lf 1116987273641377836) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 210014640521278) (lf 666607513118081032) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1252030384766599174) (lf 1117004867103031372) (lf 936849888703545382) (lf 1252030384766599174)) (node (lf 17248559295) (lf 1116998268757737524) (lf 17248559295) (lf 17248559295)) (node (lf 14967070879) (lf 1103492968776024076) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 7674728314962298044424) (lf 3227943) (lf 3227943))) (node (node (lf 1843357) (lf 8264979100320919928860) (lf 936857586492899398) (lf 1843357)) (node (lf 56630151028807) (lf 1008922871206674486) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 1103478676869480486) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 1071950179198124044) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 10469212167) (lf 101166210138134) (lf 73735)) (node (lf 103915460010125) (lf 125357748158536) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 9150620994035402981440) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 1130531062570352702) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 112159246352438) (lf 1071967772323954714) (lf 1695919)) (node (lf 1414164371814563866) (lf 8412634126500250615852) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12544308436063486623812) (lf 138001997799494) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3449251) (lf 6125012661583527231496) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897477251082) (lf 1117015861950873696) (lf 828759099868315690) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 1026937269984591924) (lf 13356277955) (lf 13356277955)) (node (lf 6778806339) (lf 1130514567077117972) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 8191291192222633558024) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 8486421093999130017820) (lf 130857454469224) (lf 15235063971)) (node (lf 57729259987013) (lf 1117018059967332406) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093924) (lf 1103509463195516966) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211615) (lf 7674728317161321299980) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 6272586620770541846548) (lf 548875)) (node (lf 1368103) (lf 136350985551916) (lf 7674755369545411149892) (lf 1368103)) (node (lf 110514274869385) (lf 9150503897146556252218) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693613) (lf 134702523875376) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 12886007872) (lf 104459510726678) (lf 1400971)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 8265096220299510841420) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 138004682817606) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 981886982408585274) (lf 7453277329477995986980) (lf 1543675923)) (node (lf 12953559197) (lf 1116987273641803820) (lf 12953559197) (lf 12953559197)) (node (lf 1549291054346960968) (lf 1130511267736879112) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3260687) (lf 7453232278088559411208) (lf 3260687) (lf 3260687))) (node (node (lf 10537361557) (lf 7379472334386467536924) (lf 7453376415266868084784) (lf 10537361557)) (node (lf 97926681079912863791333380) (lf 954865381221548086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 16846274582) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408193) (lf 8559955859918876213260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3424627) (lf 7453340371076686266388) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 13690830902) (lf 8560289158177139441734) (lf 90068884532267569981440010)) (node (lf 58829174317131) (lf 8265042170506912530496) (lf 58829174317131) (lf 58829174317131)) (node (lf 202317387923504) (lf 138004682637360) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 7527046280383705464964) (lf 16643981323) (lf 1071946881602715674) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 1008900880973856812) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912858317001) (lf 8486484175180238897236) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056429) (lf 130857453920360) (lf 2056429) (lf 2056429))) (node (node (lf 10182981046450943836164) (lf 918844284206678088) (lf 936838888352776228) (lf 10182981046450943836164)) (node (lf 105565935583390) (lf 1008908577555300404) (lf 105565935583390) (lf 105565935583390)) (node (lf 1126021967331803290) (lf 1103463281961631756) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277083) (lf 909828288926007304) (lf 3277083) (lf 3277083))) (node (node (lf 1826975) (lf 1116978477548339228) (lf 936853188446388286) (lf 1826975)) (node (lf 117111747289221) (lf 954873077803057206) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288199) (lf 1103489671851704356) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 7674584201973245181964) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 1071971070456234004) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 109964048269376) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921925) (lf 9150539929242110165056) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 16846274744) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 123154362794036) (lf 936849887898239002) (lf 1187975)) (node (lf 34638307581975) (lf 9150422824656682041388) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745107) (lf 9150612001129799385178) (lf 1745107) (lf 1745107)) (node (lf 17248821441) (lf 7305577260705321746440) (lf 17248821441) (lf 17248821441))) (node (node (lf 1515669) (lf 116555346771979) (lf 130854233096230) (lf 1515669)) (node (lf 12953526449) (lf 1008916274136809524) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 1130517865075179532) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162411) (lf 1071964472581062664) (lf 3162411) (lf 3162411))) (node (node (lf 1843345) (lf 7379562406379015110684) (lf 130855172767814) (lf 1843345)) (node (lf 12027736546106405347334) (lf 1117009263874179126) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047274569) (lf 138001058676774) (lf 7047274569) (lf 7047274569)) (node (lf 3539285) (lf 7453277316283856453644) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122439) (lf 864776894657298443) (lf 130853024088086) (lf 1122439)) (node (lf 8707655931444491223180) (lf 116561923440716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 918844282260521032) (lf 114912724033677) (lf 114912724033677)) (node (lf 958565) (lf 1103496271069052996) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 119855827861558) (lf 999883785980543002) (lf 3288473613)) (node (lf 105016045559963) (lf 8265096202707324796972) (lf 105016045559963) (lf 105016045559963)) (node (lf 134154714497220) (lf 1103463281693196296) (lf 134154714497220) (lf 134154714497220)) (node (lf 3383707) (lf 7305604282303086018568) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 1117018060974129252) (lf 7674638261661448142890) (lf 120407060603027)) (node (lf 13624729795) (lf 1008926169741606964) (lf 13624729795) (lf 13624729795)) (node (lf 7181459491) (lf 1130531059751780372) (lf 7181459491) (lf 7181459491)) (node (lf 3473717) (lf 1044909887320686600) (lf 3473717) (lf 3473717))) (node (node (lf 12013887651) (lf 981870487788011548) (lf 882809986475393086) (lf 12013887651)) (node (lf 44535120453641) (lf 7527136375461634375738) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930565173323) (lf 1130500274902138922) (lf 59930565173323) (lf 59930565173323)) (node (lf 3342687) (lf 8191246158425383026700) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 7453223277486374420500) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 13422362676) (lf 8560226106682844512324) (lf 10847144912193109417990)) (node (lf 128107132035269) (lf 9150539925943575281722) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906480301) (lf 1103490772168654896) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217707533) (lf 13690830859) (lf 936857579513495574) (lf 42334217707533)) (node (lf 16040583343) (lf 136354475212896) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 8412697194487219961932) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988130267224) (lf 1130525565817438282) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5570256915) (lf 102261695397899) (lf 8560081973902582349860) (lf 5570256915)) (node (lf 35738356244535) (lf 112155286749236) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449987481672) (lf 1103492968507588616) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195157) (lf 7305676339897124077576) (lf 3195157) (lf 3195157))) (node (node (lf 10537312397) (lf 774704904928591900) (lf 7674755358550294872112) (lf 10537312397)) (node (lf 117111478853827) (lf 1035930175722176566) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003056068993060733092) (lf 138001058578458) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522881) (lf 891789696731103244) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7674728321559367811092) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 15301640246) (lf 1044949469739286608) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 9150485886046581620800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958563) (lf 138001864130628) (lf 958563) (lf 958563))) (node (node (lf 139271) (lf 954857688062918700) (lf 1071947981114359834) (lf 139271)) (node (lf 3959857203) (lf 837764092583657516) (lf 3959857203) (lf 3959857203)) (node (lf 123709085524113) (lf 8486511196778003169364) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 6272523563778688778248) (lf 2105533) (lf 2105533))) (node (node (lf 117108525670547) (lf 1117002667811340360) (lf 828759099599880230) (lf 117108525670547)) (node (lf 1581121) (lf 900825483422728244) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 1103472078054785036) (lf 6510338127) (lf 6510338127)) (node (lf 3391773) (lf 130854232850440) (lf 3391773) (lf 3391773))) (node (node (lf 1302685) (lf 918820090991263772) (lf 130854635896894) (lf 1302685)) (node (lf 7822338331541218279556) (lf 954875276826345526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 1103496268921569316) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 7305658327697637818380) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 909811792090447894) (lf 10000375941)) (node (lf 97318390292621) (lf 123158187999296) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 981890278997311552) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 1103492972131467326) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 9060565044) (lf 7674701303260138422298) (lf 1302667)) (node (lf 11437512780695877238806) (lf 7822320301741961707564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794259) (lf 8486529217773582450784) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 8191020976244990836744) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 119853881704459) (lf 7674737338654227218470) (lf 1269787)) (node (lf 9445602264933595545776) (lf 981896874993221684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490641) (lf 138004682342412) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 8191246156226359771144) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 8265006121918684200988) (lf 114361558040656) (lf 2617548835)) (node (lf 13893181639) (lf 119853881704502) (lf 13893181639) (lf 13893181639)) (node (lf 66527500738633) (lf 1103490771497566246) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342681) (lf 855785093665898508) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740205138888510980100) (lf 1008892084880637963) (lf 93464394285078) (lf 9740205138888510980100)) (node (lf 1433647) (lf 13691076684) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 954873079279550536) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007269) (lf 1130525565414785092) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 125353386082358) (lf 7305658340891777351716) (lf 5436219409)) (node (lf 105015911276699) (lf 8265123224305089069100) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967005383) (lf 1103472077786349576) (lf 14967005383) (lf 14967005383)) (node (lf 3260681) (lf 8559982879317617229832) (lf 3260681) (lf 3260681))) (node (node (lf 6862900449933387776138) (lf 10469408796) (lf 7674755355251759988778) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 1117012562409111604) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 138000118136854) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 6051198665889813790732) (lf 3408183) (lf 3408183))) (node (node (lf 55528894275619) (lf 1035913683316555804) (lf 8560181067388035842110) (lf 55528894275619)) (node (lf 48933703852101) (lf 8412580091001303466042) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630362445917470762) (lf 1130511270018580522) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3514795) (lf 1071967771384430604) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 7674593213570546450452) (lf 1335429)) (node (lf 126455045701766) (lf 15033172020) (lf 8560289157077627813956) (lf 126455045701766)) (node (lf 1044949476249747652) (lf 9150566947541339553850) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040706222) (lf 1130514568956166192) (lf 16040706222) (lf 16040706222))) (node (node (lf 81000834017446539126980612) (lf 15033171975) (lf 111056580591638) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 15435907174) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 1008918473831350348) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812360888) (lf 1130525566220091472) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 918839882200645643) (lf 7305766427282834440228) (lf 12013756563)) (node (lf 4228341815) (lf 125351036895284) (lf 4228341815) (lf 4228341815)) (node (lf 1558297154224275482) (lf 134699301928968) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 7453277314084833198088) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 864776894657495068) (lf 936845485422542896) (lf 2080595991)) (node (lf 125908377182403) (lf 918839882200645686) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 1130517866014703642) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 6272586616372495335436) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 891794095985967124) (lf 2483101701)) (node (lf 837765199679471754) (lf 105565599039546) (lf 1071984268622495824) (lf 837765199679471754)) (node (lf 120410282221763) (lf 8412634137495366893632) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 134703731900490) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 102263641554996) (lf 7674611231267590848538) (lf 253963)) (node (lf 12550824099) (lf 1008900880973873196) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 9150611997831264501844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058959936815292) (lf 7674476113383164837896) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 117108525670533) (lf 1026932874287022156) (lf 855785095410728998) (lf 117108525670533)) (node (lf 106115691389105) (lf 1008911876090232884) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 1130500272888872972) (lf 15101321435) (lf 15101321435)) (node (lf 3195173) (lf 855758701897170952) (lf 3195173) (lf 3195173))) (node (node (lf 1843359) (lf 1116978477548355612) (lf 107764488273988) (lf 1843359)) (node (lf 8412670172896167501956) (lf 1035940071326974006) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8781695141208057757862) (lf 1103509463061299236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211601) (lf 828755799320117260) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 765702099425329174) (lf 13221666949)) (node (lf 97318390243469) (lf 136352327729216) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 1008911876761583680) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056403) (lf 138001460691006) (lf 2056403) (lf 2056403))) (node (node (lf 1433735) (lf 102258474139659) (lf 8560172040397571784730) (lf 1433735)) (node (lf 34638576050203) (lf 9150485875051465343020) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 936823494652641288) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 1035951068658057312) (lf 909818390100131878) (lf 50031738740763)) (node (lf 5570601027) (lf 112157300195380) (lf 5570601027) (lf 5570601027)) (node (lf 140752589668560) (lf 1130494775867523092) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522861) (lf 909801897425715208) (lf 3522861) (lf 3522861))) (node (node (lf 6644097059) (lf 9150449837458353291292) (lf 122058139484248) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 123152416636982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 1103496269055787046) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473755) (lf 101164465717260) (lf 3473755) (lf 3473755)))) (node (node (node (lf 900799099506311300) (lf 11543085067) (lf 936845484885409814) (lf 900799099506311300)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 8412724213885960978504) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 1130514570432561222) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 136348502523958) (lf 7305676355290286866468) (lf 14026940557)) (node (lf 9224227824150620029082) (lf 9150566939844758159404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16510599378) (lf 1130496974085505032) (lf 16510599378) (lf 16510599378)) (node (lf 3195149) (lf 7010501413119470108680) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539877081226) (lf 109961632350236) (lf 936849889374634032) (lf 8043618172539877081226)) (node (lf 46734412128323) (lf 1117015860944044084) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731139018789) (lf 138001997414422) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 828743704692031500) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 105564659515436) (lf 8560226103384309628990) (lf 125905692565667)) (node (lf 48933166948361) (lf 7527172404258653405242) (lf 48933166948361) (lf 48933166948361)) (node (lf 893035) (lf 1130514568553513002) (lf 893035) (lf 893035)) (node (lf 3424613) (lf 130851279667212) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p38138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec04e53e790661d1a9f2c1431aed4f8e07980ef19d94f8641986f4a7bf1a9c68c92d11a254f2603593c8a7bb01a40a253db9bba4b446ec53d980d24e729ebc0f701954f5616292f905c94f4e42b877ca7a3039419a53cf8d4e024496884471a8a119474153cd8ce60b149858692a797054c67f53c9807a01d29e3c8450dfd499e32486ab24ce20aa9e2c6ef0d8d4f0e92987faa78303fc9dfc05901554ef6043806b03b64ebc9ddc22b0e8a4ee64228750a73701ac9d7534f8e12210c37e47138116013c05546e3891a4d3a370c7af01961b8c38946d58e861d2c36a86e10de21eb49cd46db8db64ede38680caa76b032c384870d0daa1b6c37887a927374e6c03c53b390661ea29d8c06b00da37629d7c1db04254d3e04586a7269d4eb6018823ea757387c9688e18a7534b4474453a780ea00140a1529980a64a623b1c8450ec54e9604893a3891a03a29d0c8330e414e7e39088330e194e76065870d0db61c840a547678dc21d9a9cdc00907954e6604280871b254e5e07b80f31a394e5602c8202a727022c0cb9336a723210c38e536380d24d8a9c7c075271b032c99cd3390de14e2e149938980e2086a9c3c81b0e5d4e16354833f06594e0e20a8500a6a74d4c3a15381833e050a9bfc19126cd4df60a98e4ea6f7177c10453798daa1c740a2537790861d0a9bac8450e554dc635886af0d5209c413a808f051e4dc29b9c27526e3078c11f47a590861e929b7c48300da068c9b6c0cb0e1a1b6c3d483c8a6d706b4354936985120d14198535ba6b6393a9b3c6a90d4e05ee046817aa6cb0cfc19880d105514d8e089936181961c349afc6db0e4205129aec6a906694d6e354834106594d66391881b0e914d5e0a1807526ab1c749a9c8430de11c5e4228716a6a3113421b420d811e08329a7c465088d4aae04892aaa69b1c940ed821126971b843a5534982a634b29a3c6c90bea4d1642c9343909620429a0c74b01961b84388420d851e08ea102c205003e083299fc1db04214cf60cf8d8ea6770a8c06587612673210c384533780ae02aa99ac6a709161224999ce8f25a23a72998c6a901ba037c19a532f8d520cd40da92858cbe4a12996c6a9265703440698334a65301c4149932783c2086a411c62d0dd31ba441153258cfa1b14991d2550d214c86144928aa63f015493c531d8a6613fa98dc5ff26331a0c42ac6c50ddf21543778847908e1aaa98bc6a90d4e4c56046817ea4af19f492b53138936157a197c65f0caa1402196c32f01c60cb296fc50d0956176496f477b8cf20e8427746ed8dda1dea97cd2f90ef907b60f581ed0cd11bae375883ea62305740c3530f906a1bbc42a930d8cfa1b1a985c8370ed7212c3b552fd8d56154c97e8848a61318fc363530783ce00da372c7db0dca2164982c6850d8d4c0e37793018f1a0cea3bac8570ee94bfe2a787c725fb212c3f8476d8cf2133c09d84f08dcf1db419d86e70f214bee42a92f990ae1da297bc2c7255b1aac956876ca5b30cec3c786e510924b6234ac66d0d294bd636686750d160b64350482f905e19223e4c83b0f911f663ec88570e694bce3f087f70f054bc642b87d8a5df1b9c3bc82d4a5db1aa417f8301057e08e2975c73925d320ec3b652e7861e1afa11bc28f046d200e3558847109a1bbc37387d910061ffc28e85830b0a18fc1af804d0b4e075c26652e5851a08e2971c613075a11d2266c4c7099a0e3400b879b10861b4a970c6c30c56215442b881ca5bf1a4496ec54f098720e441d87f2897312e406a84c2a5b719dc27752d98c121aaa96bc01d00660eda96ac1e503c64b2a969c2ff2596023c0f1828f04714a1e1b79286a5a3024424a836f08954b0e9618f6507da3d52352c6cb0d494b0e9618f6907e23d4a967c6cb0bd94b36421876086071aa41848302a5971aa418152c981a203542a452c78d161a8a962c30d0d7d4b0e20183eb1eb14b06039868d07bd000600480050002120c1f583c9028a4afe3d592bd90361c8a95dc073092a4ae61ef85af8b5216bc33452b7835e152295ac0db01c200da959c607256319bc2c492af8d561ffc956c83b1099079e0f281e70cd113f634684fd00e612541ef52ab892e112a954c68b0d394a9e24f80e8a54b195c33184fea5471b3435252a18d121a8a94fc5350aa51f9642187e4a53b033c06e81d2a5372b4c1848bfca53301bc20e807ea52f156494ac49109814a4e157929181c6074a947c06f020601fa946c06f083601fa945c10725130d3c15752878122125422152858caa13fa281c5030cb213f2941c55d0d7d155e2ab86bea503124426080d10a9149fe68c851b1a4949f627f84fd0d1a49ea939c09106d249ca93dc48f00e6102c1b383dea4f301bc082841900fd49de0d785590922152293ac06f091e104c1ef527388c6123422152718d560ce4424884b0f1d49be18886bea4db10c4301926b8a3a49a635587d924cf215c42352658c0610c42fc52638cda1a4c2c288370ffb212c3fe424b8c22092c930c6ab0eba2094427525f8cbe194492ec6170d7d496e2188522a4b312c425b80e8a4af1a4c3629255906a494e42b8854a4a304840bc524f8cc619642e085bb249b0a5410d524b8cda1a0434a44d589a6135401b5249857a0c5c171422383d20a3411152478c12116a922c29f0c16092a348c66d0d21490e25384ab1941) (ReplayFast.packedGroup 6 0x14ee0ed86190b3a14ec9a04161a9660a5c13b80e701b2146c353816129a2396472e844b06b253b20b0d4b3052a0a2c13b80e701b2146c0d180850d4e0584a7592d108960d641b49415276952be1f49434a76b068c04294af1c463a0c73880f309160fa49da54af8346021403380f5090a53b4a578dd8a9d7019c7498ddd01ea12140ed94c1a82a4d020b0d4b30522037c28d81a302c152ce30f94ad8caa197c24e8504a8031aa4047823f004e1ac435786a9011e08ec11f80e903c653f29b7c01307910586a7593ea82bf057c0b0936f295a0a5ca008e60a95b4a143549401066a39829b7c15d02be021403394c126de1284a7f827705160a5c14894b31be652b470980ed007609149a7809aa9f300a4074536fa982021435386af29f2024424c844708960d641b4847d012653fc13b829729664dbca6854ffa9ea53e6a60851b250a1aa472c94cf852e0cd2a60c51b0d4e1aa416f94cf004e008c01480df01c208fca605401810a1aa416f8e05011e50fc14894fb047e379474b81d503c60a0c6de803f2802501c74f540180ce03d42409341019616743858623108a127436b94011d1153d624c861ea99f146c0af80850d520b7ca7a94cf011e50fc148823f03aa53ec73f94f9091e187aa7ec0ff04e953ee354808f052208fc01a86a70932112aa7cc0671cfe3a4c6ee849d01ea1214141862329ef16749a054f585be146c0ae815f010a4a1403386a7091653ac2508109092653c46ff94e70122111c076803b01d2113404e8277269d53ae245851b010a4a1435386af1b6a024424c8447089600d41ac836908fa53ac07d94ed01d20a447004db580ce1aa46ff8e93011e50fc14880f51b6953ce13b861ea9e3124ca77c2910c3d53b6042936f81ea0fbc9b754eb8d5209dc13e80e9047e03f46f74db5847e0fbc6ee81e3050636d499cc0cb007e4ce2942c1af250953a66ab86e31d4952ce7308e5d1a82146ca5954e79c0a34ec700851b0dc637faa72c25f2729538e16f8168a9c3002403b54df9b12146c6c154dd9d5a146c99954dba8d237eca068e0aa9b353641408e53281a39a2a6cd4691be637eca0694c8a9af20cc39094cca9ab20cc36c54d3a99239a2999c6a7266553463538e531cc24b4428d8e58a99f4fac28d8e04a99b019c0a254cb81a2038c15654c98502382aa63c533298b0f04a1b54c380820fa403b54c1889637faa5fd3e10f8152f614082df002600540b48435045d52ee1fa93b580ce4ed2a5cc0e301ba086aa5bce8f090e3a72a5ac709019552ce3718e58a963524c13e8df2a95f076c9a054ad8d4e12242458e5925a2394aa55cdeb050639a29d4d3a91d2d4d069a08212a86703940719432905b212c4168648a9531aa4a53c319145152960ed82df048208a2a46c31b2919528e35386a917460c7c5f954a18c3e4d6aa4fc1130289525e0339496a93b0b7c192549b81ca038c30f538da71a01f29bcd3790de15266033807ca92f00fc03a54958b3a188aa32ce0b28ca370aa49c28104f2384aa06c5b70c45357e01d803d1a7250346af549180ce01042008076a7fb1a9c9fe548f8b5a188a9abc067274e1fb43a582110022001c9ab53a780ce1be439293a6a91b1a9c354831917211e2640d8788a917034407182aea9130c7c481548784820aa2a42ce13059e35e2a41c25f05615206089819f010e0b7c167816328be4e84396547f8fda1d5aa3dd47b1b4151960f19464a8fb039c260547b85be382a3cfc8330f3d51e60f18270a8ef1e2c3d75475867e0abaa39c08b0d52095c11d54718516187a9a7d34f019551be02c825928db078c101546b8e16032aa34c08f287d519ea20833ca8cb1aa4047825304794fde02e93f6a8c7019c076809b00ee51869f08700a8bf044c0a1545d85be08a2993c071264d516e0438228a607050c981822ca85f19b4a175459851209b2a2bc31906715156142823ea8a71904363543f8d5250fa3bfc84b0efd514640d8754a89f041c157544d8f161c1aa25c7570fda1c12a24c0fd04be0aa2a23c287055d511633e92df8a6a4b7aa21c08b01fa097c9df544190721e42a1fc1e9051a08faa1ec287043550ee34994398d5620dc4258848a86f195432f84faa86b032c99cd33900ed50ce30f8da0a8630a2ca0346eb8dd61f32993c287264d130e2618550a85f19f4349535fa6be1d4a3edc84b0fb550b620884bca857050c981d3a10ea51df6981877c907320ec41c54298e22032aa0fc6a91496507c18f8a3aa84f0a5c9ad47c790961f1aa12c673056e0b1aa0fc6a914962894a0f9423856e0b92a10c6850d89507e3c2879910c21b143428a3aa8370cdc354941f28354b363a792cd05454eee0ed93bb267d507e18f8319175550762de85c1093a187aa0dc31b17315066117875310661d1ca0bd3af282b167430c5413856e0b12a08c08d0d5208f411d803101c64c5aa06c08d0d4e1aa4a06540f811a1a9c354803b007a35046b1940d823206540be540b857a0c7c172539381f64e4aa04c297280f124c30f527fa4fe33d2a02c49f0c3d500e24980e8a8030d8400b53ffa7e20cd29fec48b09124f6a9fdc0f90e254fe614b861ea7ef0784101533781a2035c99b53d58ce64f529fad35b27e70a5c99753f181ca187a9f7c47f0c3d4f5615b93d4a7db210c3a753eb8d4e37fc9688dfaa7d31a9c22393cf089a)) (q (ReplayFast.packedGroup 6 0x54de9fc8e68a71b057c2d1952f0b464e3473455359afa044c0cf9360a71b5484a7985a32a4254ac35393f91ca64e3496884811cb14e362d1808500ce35f472f819f080a4e32a97c6a72a5d54ce06587090e1a210c41986f10f5254c6a7083c8aa5f49dc72e552d87de120c033861f04ee0a5c1488df31ba2076ca9683c906b20d84a928e58aa5b1eb43f6874b282a084aa95c3c1065d54a607e93ceaa4f1a9c93b936b1cb9549635395238122112a998d33101d154862d1815f2a3f127c734474387de019c1b083c88b47057c2d180f501e639d43a18e86a79f01c414380e89d0f1a9ca3895109ceb1a9c93b8e229c07353ca398e009007382ca398d568e87168c07a94f502bd168e0af8e0305020b7c2d1842b092e39d43a1874faa0e4cca3a1c0910d4e057c24b844b06d24b447368ce706b2111c226842b0a6602146ec874324ee3a0a3a1c1db0082019c1fd80790de21bcc42188450e861d3c3ce8213045e08a41c785690c0a17244014e759cea057c2d184971c06120c74395071ce30244353849708960da41ac9277010a019c6f08e7103b601041f480790de2210c369801702263612743c6a72a22057a73ac6a702be4a142d184970a92152c048844b06d20d64223844d25a2380c14081a1010a019c06587090e1a210c41986fd0f7a1ea43908e751cda0104743951727d23864a0d93cf048a027aa0dc3fb09594fa604886a708960da401484470d5e0a1ca6080e901fa11f2743c5a301221a9c0af849708960da496892850a92111c22683591c060a0404281a100ce032c38488430f7a1c3441987a91cea39b4020870b108a1b5c37e854b03b6005c0ad93e91d0e10142564e7580ce0f241f983e91ce9168e70181a102be168c23f950f283639fca8f8e9d281b0a54a06551f9b060a04a808ddca837057c70185a305be10cc353928508fe1524354941b03a22feaa87c6a7090e120c93b8e928b47168c7018281010a068403380cb0e1a20cc390815f29d2527ca83950ea93f019ca4f8d8eaa330a1c30f550f82be53a47018281010a068403380cb0e1a20cc390951703b6530ca578d8ea9ef019ca7b54c383420214a6154e98936127c74745a382be168ca748e9d2a1b127ca8354e99c060a0404281a100ce032c38688330f521c2c42287510e5652f4a8f82952a19168ea8c8e03050202140d0806701961c3441987470e1621143a882df02be14cca748ddd03b608bc11493af0c0a15a42fa85a31023204442588590d8553a67018281010a068403380cb0e1a20cc3d4870b108a1d443958225062a057ca5e94e929ea543c14c941507a1547e7018281010a068403380cb0e1a20cc3d4870b108a1d44395815f297a53a4a87551982be5464a758e9caa33380c14080850342019c065870d10661ea438588450ea21cac0af94bd29d2543c145950daa1a0f22a87c06729ea0f241e883f30b3a188c75554f58922127c75254e980ce5462701c1a102be021435386a92a1e10ac0488497088e112c226803506d2380ca1f94fb047a090499986a725a2120c73e94e929660104a30809ea87f1a9c21593eb090649dc7004e038d4e125c048844b06d24b4418a80671c0650fca7d94ab01961c2442186f12965380e35384970122112c1ac842b00ce4fac70187a910661c34065827729ea5322a8ed49f1aed546ea3483611c07019c1e483f31c0554661f783c8aa2f019ca4f8d74a90b019ca4281491af1545624d9513820e03a2a87c15f2a0a1a9c74e950f0902544693b8ea4aa1f382c047943f1bd60c54a5581a1010a530c6c7550b86c2542ca86c3f31d55542e03383c8aa131c2442186f1292e5192a82c49f2a0a541e14a861eaa0b127c0d094eb29fa53bc6e295039aee54061679356a9ff121c2418dff29e23a4aa7ec27d05063722a7cc49f03420214a778dc5298635daa76c0670d5237646fd808f052208fc0ea82129b6b37fca788db4a9d7127ca3854c3822639de16793d882bf057c73b8eaca8e70a14a3954c181221a9c246810b29f2112a73bc6a71cee4b44a1b4e69a6b639a2a59c0671d1e530c73e53b58076027a73bc51b02be3a7229dc34f1c81058606a82ae82bf021403386a702be058429d809125a21264a7d844b1d1238141b48e7700820fa49da8e9f0dc6354407694f504ee0a2c14a8e271bca09140ed822900f250669f08752a76b021403380f50906187c13b82971cc20684a1a453b82c2057c04280671d2e14ec24993b504ee0a2c14a82970522389c6f28e611c0a03cc0ed81a1296610cca0c54b3892652be03394c0a76b501c29d532f81e6121ca5d453b82c23a5c04280671d3e03d4240853b01ce09dc14a8297052237947308e0503b60684a60453b8a76187a6dec48100ce0d846de4dd580ce36f61f783ca8a77058474b8e9f0a764cbc730453b82c2127474483ef06c2036c24080f5010a019c0d0853b1c0a0a04065870d10661ea41e586db8b3a186a29dc0670d5250fc11f8de503c60a0c99c8dbc82c3058425094b305220a54145827701ce036428d81a3010a1a9c9da92d1088e1b8c231844b06b252bca7380670c32167436d853b1bb11b6e033848b0db63752a73c0f301da34fa6eac0670f521d1c1e583e9275e3752a57c51b0346021403394e727d637dc076803b091652ba9dac291052a0a2c13b80e700ce37fc70f8ddd01e6) (q (ReplayFast.packedGroup 6 0x1d0e08a8e131bde53ec3a14c1b9baa4cf460d94691baa4d6c73ed4d3267139d60af808500ce548260dcc1b267a306c73e8e75044a4ce61f7808500ce032c38588450e561c2442186f102be055c03c80051cd251ec0b44e7da6b652aa73ac6af0d62045407380db0d52306c705823b047e078c13a8035010a019c06587090e1a210c41986f10f5239d4a858e9c9ceb0f04353844908d252ca60dc0e7250a1aa424f8c1b066a3a1a60dcc1b250a039c9ae4dad85be291260dc49901ce036c1f78115010a019c3548c1b1cea08fc0f187431ba2384c6d6827b26711d0e1f78115010a019ca7e8742983712640738115010a019ca498c1b019539d624c8115010a019c6f78df304fa1d0e73a80ca822b4a1408a8071050e1d0c23f8e7d29b6187c734933502be4a1435386a91d5a0b7c74789132a2939f673e847f050e0f042439385298251c4a5b5385a7d23a4a73ec47f09061204999940d27d239fa3a1c7431cfa06849b595271d0d39f63a18115050e54ac73e8e83294139f6a958743022a0a1c04280671cfa3a0ea9a8ce9892612747414c1d8196538438546c185be1b023a1c7430342067c9b58d7c8e8733a408a8287062a30743a14ce9983a0454143808500ce33a473ed4d901961c3441987212a0e527a71dc0672a3933a660e811528d2021403383ef1c76534c0658e690e1a20cc3d4870b108a1cac08a815f010a4a1403393e9079233a400994e29c77546408a493b88a624ea60ecc1d270a39f49ad849d1c7539f660e935b1bab197c32a83c1093e141260ecdd5183a0684743849b1ca5307660e8e69022a51a460e94d3010a019c0658e7d1bab3754944c1a1033e35f26eacc1d1cd20454a348c1d29a6021403380cb0e1a20cc3d4870b108a1caca63828700e2057c94482df02d2004c6ea859d04414a26a348e05092e33a638688330f5251a4a8d8dfe983b0454a34815f010a019c35386a9093e126424e8e8719d2394c6738dfb1d1239fc16f82810d83307406585f10be61b0438588450e5651340b44e878342068c7304ce9810a019c74380cb19d24a241408e32a5130454a348ce91be13a1e674849907de39d47194ce981aa0454143928898371b6c3d7c70d10661ea438588450e5636f46ea85a31cb1045694286a926d204523a1c61f1cd1045e13f933e822b0454a9c8743022a39742498e68822b1d0c08a847f1d0e045c99a8eac822f11fca38411583421d0c0428067022a53d4a3894ab01961c3441987212a2e04543a194f528e252ac35394c324ee361208ac7af28e237ac0d0808500ce1d0c3d794712956032c08a83c1022d16860858e6c822f0684042806701961c2c42287b30ea21cac0af86a70d523a94a84933302160b7c0ed94bd086e244c0b38229089a02640c082410162355a08ad4ab0cba19542e28e8f0e1621143a8872b0342057c04286a70d523ab4674950905be076c60e81690452306c3608117022a18142d092668f5f1d0c3d794ab2a3d54d6747848f1d49547e0d0808500ce032c38588450e56057c35386a91d5a33a47529509091a3a7416f8c1d02d217c42f986c1289b045c08a92668f5f039c0d08743010a019c24c8493093a3a4c6f08e8306c20a0c065870d10661ea436d83d08e8751343a187af010a019ca8f9471295654d2a98c7a729c321143d947438e86513623f8483090251c4999474383420214033874328e252ac9b7c0cb0e1a20cc390949e9cdb023c14280e8888f02442234d4580ce0fbca26474383421ebc04280670936127c24b94ab01961c3441987a91a8a37643a18ddc9a8b35141f794e89a8b02140d0806701961c2c42287b30ea21c2442186f1093e126c24b815f1a8a39fc73694e1086d351604281a100ce032c38688330f521c2c422872b02be351416f936f02d1351604281a100ce542406547af8f5e35149d495312a7351c473453a98d4e121424093a8aa633514a3894ab010a068403380cb2a623aae2028eaaaa631c2c422872b0e12210c37881a102be0214033950905be54860b4800500ed529603380cb0e12210c3788079000e4d026a2c7af1a8a394c24e8e689a8b1ebc033815f1a8a11fc04281a12956032c73ec70b108a1d4439581a1010a4ccca8494bd0e1621143d9872b034211fc06a80db02be02149999509086e0b7c226844f08a6059c73e8d570302016c0564d45834211fc07380db010a1aa424c849d1cfe376414180cb0e121c2c42188450dfa1cac3a887b31cda10dc00494bd1bf651cc11d8d450482027a736c28301aa036c042844d089e114c7368d4528e6016c6fd94a5015d538603394e08f5f0214033848307de1ebca3894ab2a6239840d19520aa631ebca3894ab07de120c042806703425486065870d10661ea4a26c3c906b20d84a928e9c8f5f1ebc7308dd1034639a4073848302be021403384991cb20d84a2686db1b7951363d387a9108a20cc3d9870d086e032c229827f1a8251cc6f947af8906021403381a10f5e52ac065870d10661ea438488430de20fbc241938d80ce54c23d7c4990342039c06d83ef0906021403386a91cea032c14082831b6a37141b0947304760f2469c82410f5e114ca2693b49ceb019c385870d108a20cc39587a90792168e0d0815f010a004c1b0816905be36d20afc15f0b464e3407980f52a5e4dac73a538daa42168c73493f92719) (ReplayFast.packedGroup 6 0x36c033815f0e86359c043803d2869370e35480e701b61a9c942817f006208fc0868dc31b9306946c74dc3a99203d423f80671c1636e60438dad81961c3441987211b4b37ac0338d8f1a730b3c0a14d35822a3682674c28b02ce187a60dc6a70d5e023404580911a6a11e449d8d9c921f0a0c6e24829811a05fc01295128f67045494280ed01ea353c9bf8d9e8f5f1e9437846e1811a1b823a1c115250a1a9c3548d9d1bfe1b869d6817e8b4706940d48d8882bf019c04486e11b790456942811501d603cc07a815f0b46539c711808b26b60a5c24993308b474dac0afc5a302be39a2360c8290f321e5c19e415f8d521a9c0af8dad022a03cc2d18e2f022a03b440185a3822a03d4079815f250a1a9c35486c1092651c42d18dad1c251b0608a80f501da03cc075815f250a1a9c3548e231cba353c701828b05be022c48780e902cf127ca564115822a4d6c08a816708fe4fe208ac1670d4e045499a8d3919d104560b38115052a4fba08acc1b0f5e059c06380c900ce04543608dd11ca635f408994cd0e3a1c8c421881b0de21d2403a93af008216743d946c18f5e0b7c354815f0d4e291208acc1b0e861ebc0b386c109160454a978e60822b059c24584870d8204540af82df1b4a39c4a874da5844a1ac435386af0d523a5c37182711aa209145654c1b8f5e059c23f86c102be1a9c3548e5d2a0e0b7c6f08c1b1b091d0e0b3847f2a0e04543608e230f5e059c3538da50e86122493b8e269b6b5234a514da582ce1b0408a84870916387c7388e268f5f059c3d7933519d235c63538d39a4ee3ab2674c6c11d491ebe0b387a91be61ebc9f584892a0a38123d7c48b29fe50fc70247a988fe53ba2d1ce231bde0a44a00416782ce4d6c9f9816799d239a469c8ce90d82369404280670f5e04542d194692962032c38588450ea21cac0af86a70d520b7c489816902ce004408881810452090412282431d4a35c46ab8dc300ba1ea269cc6c11b4a021403387af022a168ca3494b101961c3441987211c7533a63608da5010a019c3d781150b4651a4a5880cb0e1621143a8872b052a33a469c8e5d0926188ca06859d0b5a394ca5d8e669a730a54360815f010a1a9c35482df122605a40b38011022206041148241048a090ca038d691a9e36e4a83805d01aa02aa674c29528d238042498623281a16742d68dfb297638223d9d27b1ca11d8603380748e13023c065870910861d84354934103aa523411e824105451ea607f80aa8b471b042d18da529560214033936e8b471b046d28115010a168c67487b3292636d469c87a91ba134e6042806701961c2c42287510e561b0467487af02be1a9c35482df122605a40b38011030208a41208245048652bc69c4db58d82369404281150f66524c2d18ce90f5237823d9c6c11b4a168c67487b329de37ca3d9cdc90d8236942d18ce90f5e09f4a7793eb1b8a37541f0808500ce032c38588450f661b04674815f0c3e186406994f7097a00549a84da5834254bc74345a38b4636d408a94930f5e057c04280670d4e1aa4065870b108a1cac3a88df71ba20b7c489816902ce00440c08229048209141218d399a724f046d24df78e1a20cc3a3849300ce505a6dac6c102be1a9c3548dad1cb9168e0af808500ce1a9c6e4849329e253cc6f981a10196375438583e107d221146fb872b0f6649cc2d1861f1b6a034c21b844d097937263d786c10d5237847008e5d0506023c148823b034209046e447af822a38bc3d783150d82045471184932a6d3516378807c8f5f045471781150d82388c2499507022a384c0d0808500ce53f43d746c182be1a9c35486c108fe120c24093a926661d3c9fc8e1925a239646ee8d452a093866241848126664ea40af86a70d52394c73f94fb1b5a50fa6a2cd8319cf0b7c60dc2cf17211d0e35393aa8d831b049ad86c1183651a4a69808500ce057c3a18e690342032c38588450f661d44395870910861bc46734c1ba5121b047348d45011e1b04a55808500ce032c38488430de21d0c60d93331c323aac03c4e19810a019c065870b108a1ecc395815f00720024002803b086e05946e48d57089a060412080b29a8b1b04a558d449b930214033815f291a4cea6a2c08500ce032c38588450f661d44395870910861bc4360874302be339e0ab93331c1651eca5e8e75094e10da60dc1150d8238ba3d7c0cb1b921c34419872129091b0694286a9299e1d0c08a815f010a019c35386a90f5e306ca3495072962127c24c849d1d0e339c73f8e891ca61b046fd4c1ba5121d0c3d78c1b010a35146e894ef04f61ea46f94d45810a019c3a187af04fa032c38588450f661cac38488430de2306c0af86a70c32351416f8e7502d2004c00884a729ee10dc9ed4d458e86306c30c859d0c3e0a44042806701961c34419874729da37542d584071c11306e042806701ce127c24e8e871bb2394c14180cb0e1a20cc3a386db1bb2019c9d794ec8f5f04540428e131c32068424e94ef281a37bc6e494fd0f53076ca5747438e864d6c3a1933d0e861ea4a348e7c8f531d0c60d808500ce52ac3d4933d01951ea638688330f5235123a1cc1b27f2306ca838743034254b23a1c3ef022a02140338743292654ca3a1c1150e861ebca7e827b1ba11ebe60d83ef010a019c0658dd529f60a44a4a87ae9bab02146e294152949)))) (q (q (ReplayFast.packedGroup 6 0x53f435886af0d5209c423c88fd05be24c47118d4f048a2b345658431159124c624089311a7e03dca618d329263120416f86a901e2114ca618ac9048a35e247ed4fd1bde34ec70080ef0e571204a7c472380d653f40d0872311fa0b7c0ed89191d3e120408080851c4e03dc065870b108a1cac3a8822904821c4c9c981811ad604440b148fd92323812391c6b10d4e1abc354827108f21c8c16f893111fa388c74f82450a362b2a498cd511233146c489c153121f1ac435683571b6923f635386a908a62b2460482450a36389a391c6a70d5234ec7028e010a361c8a0a5d4fd0342021405f8cfd1a3a33fc681806b01ee120416f81db01961c2c422872b0ea208a41208245048633b467c808b00b24e4c07d8cf1015604440c08162812b0254a19814b121e39a23a7c1531c65052e4878e9d012a06bc0a5416780d652020a5c655121e059c1e0809501c6035c32e86a902960894a39823f006a1d3c3d988fd0b7a49d23a7c3c10e9d052e70582df02961a9c35494dd1721243ea4d809490071a9c3548b99172210c45c64167812a06bca1b409582ce36840b38e6902ce02543d9474f8d5e11e43a78deb059e200a47ec103004e007c20a807e90071a9c752880329ba114c5dc48298216123c0744095812a023c3548285047e009c414801f020603a41eb807e9053059ca5586a9012a023c142823f004e51cca5b943711e220a46ee8d831d26352407894c29053023c14286a90476090411f93b103aa08940428d8f1d4a200ca328e8f022620a2478c10b11c312440744167812a059c142861e91bb03c49ec482986c2011422980f1013e005ca6a87008e9f1abc23c86a70d52537c6c28d330e47114c604831f177114ee9a7809e812b025429d92891b4114ee29d8d9929d6168a29dd4eb1d0d02569cc853b1b421d3c7348e9d0e96025221ac2cf1bd502563d98103012a37ac1678d8e8297052c6da834f1c9d052e28d94df059e379204ac2df0d4e1aa446e88e117222e642198d8f086a044c6f581db2986052c3918721103620cc36e87550e5a005c11481630072025412081810156355a3d9c0bf1a591d3e705853b817e1abc14594310a76507c6cc8d9d19ea36446b98d9f00de040c167874f093a03a404587b3183514eea18828b0d5e20a43a780730782127431185ab11e2545404583d908f214ec72c952f1cce350472f8453080624c229dc6a70d520b7c47089131232242c18d84310a762412478d43105161a9c35788eb020603a4045847911e23964a688e5d12763502478c6a70d520b7c47089131232242ca6f8431059e3772475c0bf0d4e1aa467e8cf31a1649fc6734829a8620a2c05f86a70d5e33fc6f98dff1b8a35dc0378103059e1d3c24e80e9011623f447887b388f210c4475474f8caa197ca7585048e971d2c140827f1ba11d2e4878df28e873904225c51b1c91045614582ae817f02fca1386a9250a0cd405fc115250a1a9c35480bf1b3202340bf80330e86396422584991cd11d0e08a80bf1b321a9c354808d250a05fc01280310e8637449268e688e87022408a80bf1afa366435386a9011a4a140bf81191ac64d9c0c087431052503c9e486f3108a1bfc3a581a71cc254bc9bf8d4108a602723a5c743017e04546be8d990d4e1aa4046928502fe04646b1882927921bc4421871d021a5332386c4992a0d02fe35380bf25a20cba05fc0bf1b9202fc3d994691a6a1a9c354808d250a05fc086874310525324a9580670e96360c6ff80870e1a032c23f874e8e9702fc3d994691a6a1a9c354808d250a05fc08687431052532403380890e96032c24484812a223ab2386d4d70e191ece05f8dc90e8602fca558d35105235a405f94ab0e8634d43d98489090235c475247b381121a9c354808d250a05fc086882900ce36b23a5c70d10661c84a668d8e817f059ca8381670e864a1435386a91b2a02349b3817f0302046430f82910e9602fc0d285a31af235646bb803d26fe49dc6c38d331b0a091420294628e971d0c0b38d95011a4a1441486a70d5205fc08c861f05220434a7e806719d21d2c6e28d751bba021c0a2871d0e46210c40d86f10e1e1ecc065474b82ce18640b386a7250a33a43a18d95011a20a4354817f0232187c148810d29fa019c2ce9503275e021c0ed874b29ee1fb437c87251b861ece353848124ee1eca674c74302ce3654414861f052253f40338ce91b8a357c6f2808727fa4e3a674c74302ce3654414861f052253f4a81861919d2076c04380670b3a53dc9d784890e9636243f682cf274d3656a7e81151b2a36440798d731aff0694a804d699bba33a6a808d8290534a149bf94e68f671ecc6f093c91ad11d0e6748e6919d24a143a18d7f050e20a469a4d7f99d252ac3a192850d4e1aa469a808d02fe20a4086828500ce363c7058deb034a0b3c9a68da490531a9c35488289acf021c9ec47438e8653d4a628e828e87038406d8ce9250a1a9c35487431a6a05fc018943c8e87359ca7485a319d252ac07a847f01ce036c94280670d4e1aa469a817f0062043411f874308564b449f58dd91afe021c167939c8e8711fc0338db90e85370e69c8d828e8711fc07380db00ce1d0c6e28d7701120b3c065939f27c9359e07380e101b633a494286a70d5234d40bf8031023208fca648dc3043a1674a6284971b920fbc07a847f01ce) (q (ReplayFast.packedGroup 6 0x33a60829298844701c41114ce7817e349260dc0bf1a41302605f8d1c972302fc68c4acd817e344a565c0bf1a1d2b2605f8d02927702fc67f4919817e33f2487c0bf19e51fb605f8cf48f6b02fc6854763817e34a23aed2cd04551d5e30986be8eab3b440c18ebc8ea320943ae4747a0561c7607993c88e0b11c494144a38c2e09b2225c08703420b7c48c816280f31d8c3a8407580ea01e41e1c153235901e603c90c7227645b483e808503420b7c089806b0506076c16783c280f301e4251870b0896076c043827d034a0b3c38e8fa5048a08ac38287528e5f034c31047218ea620cc390837a8e3b0b3c0d281db010e01ac13e82df0e8d128e13e9135216a41a47dc808703420b7c0898245045a1d5c3f6873102c6060c0a6901c80f301e4251870a8e27185c23a470b82a645ca251c4a30de91c1641990cd00d61c84389815120251bd60a990cc8947076c043827d05be08bc3a988330e420dec225c153210d0dee0d0806b089501e685a9069022601a40d0913505be03e413e807903021cba03cd069022601a40d082df010e058c39688330e42517c0a9872880eb01e41bd9151230e43548ba8f3b211a044c0cf80f303b6021413d806b00ea032c0cb902e828b044c0cf86f110861c74a6640cb822601f60cf80f300d64de49e44075828a4ef4115859d0ea61d4441988450dea1c2c03a807d019601041e384a2828b03cc035808b0482090c8908059015603fc8fc814523f61c7420288431a890dee03c837b227644d478790b520d2021c16f81a102261c140b1818100ce09f407d872fa6be021c045822f045a076412093bf21f11c1616f808704fa1cbc40d8755045e08b40ea81d904824e5487c437b85060dec39482cf20ae41f476e9073010a0b7c0ed822f0ea620cc37a80f3029e4f24803437b85060dec77890c720ae1bfe07986fe80f301e448787290f6a44ec89a8f0f216a3ee413e808705be03cc01d8245045a1d5c3f687050136060c498c14f20391ed616787b520ad243e03c893100f202140d0837b227644d478790691f7209f416f806702260914981437b83420214035828306f645b483e82df03b61d1e08983c3a85608ba1bdc28300d602141bd82df03b608bc3a988330e8e4cfa1bdc283034241cc4878f1880f345448c390d522ea3cec8468fe300d609ec04281db01e6067c089803b048a08ac9de87530ea21d5c2ce8833108a1fb436c86f50e161c1400b80790196027c1bd83c30947128c8f591f124f647e2498d0b5218e3e9485e806b0506020c12293ba92332374117490f81e64d5a47ec54909ae14c246ed4510e5d1ed6042806b05060b3c83e8edd20e63e6407982df03b600ec117875310661bd403a4787821212f2395c28300d60684a4e933f0e8e20cc3c34729a28a1c8e16790868dff06949ab432fa6d6025210dc78b0f6905fe4218728812b1bfc72080950dfe38ca04ac0950dfe06ac19786a70d5202340bf80250062086c14a8e4e865f02540ab86550dfe507c356832f0d620d5c35381ab26fe1abc32f87230e5611e493b84fe8e9f020c0778249008a026a37fc32f012a02fc0a98d191a1602240d59367031e06049bf80bf0d4e340c67993e319da33c413e8069034a010c3a7809b0dfe2114385893b0196347424492771a491d3e05f8241048a504467f474b80e24932389c10f02851c2613985a381fa0aba197c32f00e2025432a865f287a00c43899316886b00cc1de432f812a023435386a9035605fc018832f0d525152197c095017e1d2c19786a70d5202340d5817f003a4d9c083937f02ae507c35787090e86071439185a30e9e49e423d84348e9f1abc23c8435886a3a722d1c6a70d5202340bf810d004a055ca0f86af051650c4074847908fe127c2d1872b1bfe360c7498d49010e2372395c72b1b691c8e3918d7a8e8702fc6834709869e054c6da80bf0d5e33f468c8cf3059e10c43848d2d286211e221acdb51b1e10c421a87088e5710c43844723859e373a384c709173d1c4e0d984fe812b1c8c04a8e33012a1c4a197c74f1a15025604a88fd065e054c72782951b6a50143a1432f91fa0cbc39548fd91fa0b7c04a86a70d521ecc52280bf2a1a49fa197c095065e4df40838287121e0aba197c0950f520cba489c0350779243e05f834f1a0d23f604a80bf28d233fc0a98df091d70784104480387b21402387c0cb0e1e206c3f5853c8f531274a064095812a1c8e6cb80bf02a633d204ac0951c661c4e05f81531a151c4614886228db701bc029807e812b025436d47098632200a36dce4f017e4d22225c1131a71052e04786b10d5e1aa49b9823a812b02fc0a580950e21052e0a5829127e1025635786b1012a052c04782910d5208ec11f81e304ea03ec01394fd034202143d480e90926127c24e93b10e261b6c0a9844b121d1b6e14880bf19fa49fc9cb86db0e11052ea4d80bf02961c4668c81531c81052e04a814b0e221c8c48986a724ee146c0a98e488e571ac4356815306ad1c8e353927711d51c4e05f8d031232389a388c6a724ee381428d890f017e4f2a114c70f0195052e04a814b0452054c6e74229812a052ca7e81a1010a1a9c0358723093e152447e872b05be076c3898241126208a40a987570fda1c44722893b89024f5a389c101038e1c4a498c1531c211caea7e8def1c0203dc39548fd8d4e) (ReplayFast.packedGroup 6 0x4e6c34381db00d609e40438e3d2056044438e803d0de21bcc36993ed0e2e15ac115822f04820b840558181059b04b4166812e853b36d402c80fb01e6076c13c814f053a1d149a593b90df208ac38e94991b5a09048228405015e11bc821429d899203ec0ed806b04f2021c108939b0d0e16746dc86f10de64fb438b822b045e090417080ab0302370c088803d025a1b4c09786731a0615ac14e4dc3a72236648034db981e61c74a4c8dad208a10141f9904324f640ea6dac4c9223213240a790170196418a6d6c0f30e3a1d840209034899303cc13c82431ad10b36681829d89921b7c3b4426f84de03bc14e82cd1d7936561ad83ca859b03bc0a98fda853b09bc07b80eb126201d41668b911a2e3d746ca80591a2a36b4120829d272602bc238846f0d7e0d1c7a28ed11ebe13d42728c4c9b5b24c416680b903b609e41158753274236b47974705815a1c140e94dad829e36b47684d9583b636d46ca8ed09b6b09e4781824304561d4c9d080b91b5b04449ee8edc9b4b0b74073832a859b053415082cd1261367e23880ae859b076c13c822b0ea64e8405c81532056421c08893dc84df24c416681db04f209bc75e824504561d4c9d08edd1b33067c6cbc11327b909be0a681531fb609140ed827904dd360e24e80e884df08ac3a993a11b0509ae13786bd04d50b36166814d1b2b053c7974d858c0e2032166c93100ea36141668f2e9b230a5c1984d7d86ce10341dd4d1580b203ec133819901550b3676881111a2a03ec0d681db00d609e40438315068235f412082431e06016405580af0302071c76e8f5f033e341c16882cd1b223d742378f4509ea012c272812f189a1c5419d93770da61e3c9cd856b06be20b26c8cb9126c211fc24288fd1ec1362695e93dc9afb04440ed827904561d4c9d08d7d1db936166c48d849b1f4abc2c34d8984824fec0e2829f14b9361e14b80e89b0b24c40ed827904561d4c9d081531b0740ac84381111afb067c9ee4d7b8b1e0eea6bcc09b1aeb35d43804d77a7c252623aec279010e0a8c3ae8765000e35d69f087609ae703fc23780ae9ae310148af4d6b86ce0eea6b4c1d9007e358e11594190ec1357e16e832c9ab34e849ee4d578d5635463cb833a86db0db41b5866884d301641348473015d353e34d82da926324c48a24d49a2a611bc8ae4d45852e0cca498cd351e1e03cc49890691a8300f4088819f0ec234fe3788d39a7224f7269ac153228934ce37786c29a27060c6894d2d909a1fd42a74d29882a1b6a692c7bb10993486263838309cd34763a492bd0285346626087050979344e088844a9a0f045c3a492bd1a0d343e0a791448ebb09e43ae453b810614ea266c06b2681132e26584cc9a1701cc95c485781124cba0afc48702bd1b5603686d489fb13f427f485386de4aea225c28108952146043945c909f03d4a0d484b8106518a424c675258d21162e392c290871aa4969483b820e4a4a414c073105120ce04193b4905f09fc9de407b80ce01ea03bc06700ed161e337858682c702140b1421180d6084204fc083013d028604180a08457021c1154165810a05920b4c08502d10f3603683cc879701b41e5409b8106026a21cc08908710f2603683c887a301b41e843cf80da0f3a10ac06b042908660358218842701ac109421780d6085a0a3c069028d05260348148828701a40a14437811210da04ec083013920962549246859319cc16442c78ce60b1a165c673059513ae33884ea89d319c427442c58ce60b12117c087045d1a4e33686928d2f19b434b44e78ce2139a116c0870459162633785888b0719bc2c145858cde161240dc6752551205641d882e900f20ec403477990761de23ffc83b0ffd203642588488eb7212c3ad473790961cda36cc8330db11fde419880c8fa720cc3e9474190661d0238cc8330e311ec642194b48da7210c369479990861ec23cbc7990f2d1e163cc87848ee71e643b9475f8f321d7a39ec7990e791fd63fb87f48fc31fdc3f047cd8fee1f323ddc7f70f751cee3fb873a901f209440a4809904a20223dcc8250f71200641288008dbf215c36f47ef90ae203a3c5c78b0fdd1f5e3c587d68f871e2c3e147a38f161e8a3f5c81b0fd51f5640d87d48daf211436b479d908a1e7239fc8450e7d1aae42986aa909b2144355484990921aaa418c84f0d5520ae42686aa8c9320c432446df9056192200bc6df002d1b7636e80168db31b6400b46d78dae005a369c6d3002d0c9616f81a105020c9208bc06b022d341e08980692701340e339941299ff023c9724237811e08da352c6750d4933f633a92a099f319d49514cf582124a5a221c091088502ce04580b2815f022c05745958cee1652222c091088911260488448843f01c410f421d80e20872110c071044108fe047823e8473023c11c423b811e08ea11ec08f04790bfe35482fe8d3b19d434e44f18cf213c2296c6a70a5914be353852e8a631a9c298452b8d4e14aa1efc07307bd02b604580ac8157022c05540b1811602c22c9c6770b25166e33b859a8b2f19dc2cb45998cee166227ac67909e913be33c84ee89e719e4279407f80de01fa34fc6750d3d1a8e33a86a28d4319d435043058d520c12180c6a906010bf635482fc99e702349284179811a05e20bbc08d02ed05f6046817c865f10ac1974cf1817e4f7a676c053251d))) (q (ReplayFast.packedGroup 6 0x1d4c9f093e70db201ec9cd835907c20f142ce8d4123890b8605d80f51a6a02d41708111007a35a472b834f017e03ac6ee855d014a0ac26eece5701d609942ae8d9f83324a0c15782b101ce02a425f4d6983b601ac16f822f0ea64f849d093e70db201ec1bd939b06b20f841e2859d212a350624783de85c340bc17090069a6b076c8fc82df045e1d4c9d08d349a0f133c277426584ca367a391c0eb1c790b861678d06853b0a7417091730e4637ba395c1ad06551c8e85e8d4120e50f0e0eb949726a60842170c29d0e163c6214ec32500ea076c13f816705c20a2414e83c31f4a00ec866833f0e421c8c03b86f127da1caa390c10b055d0f0e14e90cd01fa0a2419f9449215a0a2413f94871ad10a761e18ddd05390f0e6ee83c30e420674144827f292e1bc41a2826e9bbb0f0c0cf819d051209fc19f826f0de2525c3b0803b1f320cfc144944920c535c620683de8e5708ac12082aa87871cac1e1829d851209fc1a281ad04de1bc414e43c383b609fc1e1822b048208bc16e828926c9344e068832a8e570d1414485a28e4338bc88c42e185c2435439081a520ad1c860b382e10e420c92391d0e3080a43921a4c3490d7d1c8686a827f2a02415a170c075020e0b8237ac0770897518404e43c79f32344c80342e182ce0c941708074878709fc043806b0ea64ee49f093e728d61d84a4c939b08fe010401d83e1078e16747f287471fd10b8613f81db05c2423416f8e33045e06043a993e1292e1d84831803b08950b8613f8ddd26ae0b3c8d681131bd6448472a83c329063f8c170814f205d0f0e19b83c3211a1cac1a787228897510c7cc43c384fe4d5c167834f2359059e03a878902ce1bd47784167864a112c6b8872102ce0f0a713c28b0559059e0ed8d1302ce389a6b8c27f03b6060c6b883c304fe076c16f822f0ea64e841bd8e27829a401a711c729022d112e711832508961c8679d81671db9112e711832508963f8c0b38f988897388c19281530e42065c8d681db089604448154e2383020c9413f81db1ae21c86192827f03b61c8413f81db27f6090411587532742054c8d6837b210d37760d0819f211935c679d82df045e1d4c9d0837b1db91c863908fe29a6b0dec84e472185be08bc3908f989a1f113404e432580ea0c943c4c3450512513a192cd351e1e44d48a882811bba3ee40768d0f007642d471186f100ee1bf404e809b048235c48ae83e1089a0684033808500ea041c71380e708fe0aa411487890649389e08384bc9a1f42d46ee8fb90306343c80e4e1f8ab2074a192c337069e1ca41924ddd9c3e01d407e9135216a37740cb901d1c4e454471ec289068a0aba713c1111c4e112a70fc1811bbb34d47878075228a44d485a8ddd1bb60d3c2ae915d01ea387c99091509c3f510c87c81d905020b7c117875327c2387a2aec0fd10760ac42ae826304ca1afa70fd44321f200fc03b8e1f1ae2457271dc1b5065538ce71186f10ec20014003844a9c470b7c140817f27da388c008822e9c5f0d1414494489c4f07540ec94e521f1388e16f81a102c5387e1f080fd1bba376c1a782af0562039c1318d189c370a241574e19865203a2709c289036a23c22b5c1b50ad53846267877a81970d6c1e4407580ea032c8be4e0b8b3a0f7a065c075019645ca498c49f1b7115ae14b92a6819701d406590cc80eb01d4498913b22da431c7e781531e3e15ac0a790248ad7386c170c183022200ec07681db010a09fc03587610de21bcc9bb93ed0da61c5c08b939b045608bc343856b048e0b841664e09856e0b8a700c457013924c6498827b00ea380485e8fa503b60914077822b0ea64f840a98ef11c0b00ec3b04e0180ea032c7008fc29c070eec30984789c03054c78c80ef20e600ec0a2482f8de201f69c88d9880eb01d40a98b9100fa44ec4178f1e9bf700d41044df7858a1dac3c783389be7079c104482fa18e45b40a7907d204a00f44174df1a7ba4d6410c48dda7ba4af436e482f810a067c417811304fe076c46e8da59a7e01ea46ec341035a38741f08df10302066446e8da51a3137c66f9805b1be137ce07d80ad08de37c68cc83ff2315372624784ba9a3303ec68c482f81f609fc035808b232e03d441780770de21ec46e4848300e6463a417d197080a466203ec153105e44d478c807d1bdf053c8104deb9a7e525a03ed0bd022201f4839482f81f620ba6f2d3d3108d05160a287609bc30d9c1db4dd9806a0ee26eac409293137462029498905f24c40ed827902a601d418a80cb1de213240a790ad2026415c4178059007a1c7408782410de21bcc05593ed0e2e060411793d5025924c649890b49b9312146e481b52335372623f80e9052e46726e2c4e5025d370e96a82029b730a5c3104d399a721c526c3c47f208612148239049036a361a6b1c14f1fb50a763b0803b1fb509be0ed93ed045e0b7419540cb853a09bc079893103b609e4065814f1fb6091401d8d6281970a741378931105e09147c380cb1f3120be0ed8279105e08ac2ce875327c236e26dacd3f293123760b188dd045d0a761378931053a01d23aec49d0e8f0d9c1ef429d835a03cc0ed82791b6a016468a829d0e8e4e4c0cb82410eba08ac19b875327c252646d6c0fb017e38fc8e98705080a47423a3c29d1b5a4d2c37c87469b5b0a746da8059099203ec0ed82790422) (q (ReplayFast.packedGroup 6 0xafc16082eb05ea0b740d682f71a8a01cc24d86610116387c13b828906c6418c01c805b0dda34540348ec91dd23bd47738eed1dca043c04381db09ca090ca2d87530e321d043e986d9025e07f40c0837d03a636062a5850e9a2b01cc24d8e1f04ee03cc68a88fd0a9642dc3b086f10dee4fb43ea8d8103b6516c12190ae9b03403c86090bb07fe13942874d1581164a22376c08b00d242e477590b120224324861808703b6043c1ff807b0de21b4c1ae9289218d0bde17b832c845f043c0898f74816306b41a080b1045e3e54324c289066511c60d68deb033206442ac866108e209b484e846511f911c623884be899306b46f5819106c7345402c86530cc2199c32d81e7011606b419682c120c508be32d86670a0201cc0d684ff0936387c14483411a8a420a058c1ad068235140a7900d24a20d04058832c825b00f4033871d03b61bc437993ed26ee1c5c9cd868705aa1ddc376876b0efe0d8c264822f1a0604b408882e486c7021c2b492d11b02363482e864902220d8c3694d819b02415c84f86490222138c09740b1835a0d046a282bf05820bdc17582f505ba054c1a081ad250a036413b82931f3a02c483c506380e6126c3298661006e0dbc47e81c70ab602ac92e80ac9dbb1c7403b906b080a41b2058c65b0cce140427f849b0ca6198494488fd038e156c35f9093015a02c401c805b00b209048378edd20c641a40ec91f8a0df021c8375093810e11cc30b80ab00724284837cee320de417484980670e3a076c088835d0dae1bca944c07309360dbc9688445006e14fc05381d2a50b0d0493fc1ad066549e63c7833aa4a30d04926c1ad01a60cca802c24525a23b8c02187610de64f1c419809b08a6060c82b5003a01640148048ec7080a09e4122803b00ee1bc49f6945b03b64e24801524780d24d828fcc71d2832516a8f8c10f030635660cf8d590e5a058a8f5c061006d47160ec824728b501e613c82a300f2516a8cec5990c261854059519b84f20764121822aa31f039c06a821d003e01fa85ec4952179462e0d882f91d1d08de17c8236a30f17dc8bec315044a0bf28bbc7e110be1f7c40785f5056318f436142ab8562034c1555175a5d21e428b9c31f24964954363516d944e174c510515da4a61b0a8a9c4ab25c145462b18584a27704640bb51358d96206a890c5e3103544663038846a20313bc87cc6630b2543861478332a1b7134427750d58ce220c2866c0ff097d42f61b783dea16b160c3ff8812877f19cc41843b5876a00841df50ad90621ba4319509d81fe02ba84ac05b08d242461b483b6a11b0ad43b982c4a10f1f34426505b8a6a154282ac4d109e139263008e48a09319b440650478f8e1ff42c1864309cd411626884f2a0870c64173503b8106021c72e50358c1220aa817c6091c7d40ae0b8819aa04b0e9c27a50219062203c2fd436b8cc616542c9806106d60eda80ec4cf09e1405e1d68598a027174c3494fe5862a0bfa7e7c73b10993d863f787b68a9f1fc42a74f3b86f213ba797c1710a593bc61d392da9d5b15d401b4eab8a6a1482752c7cd107e1a5274fc7dd1d3b1f242744e978cfa1a52749c3a308f93a3e14783309d1320dc34a47f38fe21fcc3e3883909d218fc34a4e8789523a0e304845c9cff15d42b980369cfb13442954e7582e239c626b852c9ccf022404385f98bfe17e2730c3090d7d072ea20833a8377072c0dd80e89cbf04ec2784e5d853e093272cc12b0315395e40788309cab211c15b93d305d1394ea1c86909ca30adc1744e4f83c608e271fc089010638fa724c089010e38ba720d4390d2938fe254845c9c7b021404181889c671f7441c86949c5f15942fd4e23898e148a70fc08b01f603a21a6c40507fe0d348ae915301fe37fe02d80ac9bfb111ca91836908f937be02e82089bbb37bc0cf8ddc9bdf37bc82a81a721b537be0d281a10352416a6f5c1091c3d37760d181a1212136b69e387a69b3f03d407680f31fa1366e1b083f51a9123860d7810911c135a633b82089ac70104079840100ed35261e58d358f5e01da68ec04f015933e6249861c8e53151426b852a8e47185c23d470b8a4a33ca352c0d50abb034c30f43c599f21a940e9437b82060dce02a928c86e306941678142869b10141ff8d48864b135c29f852a85c304640d5818f02ed0a76078804708ae027a132c10b0559059e01f8076817f0dcc1b8866880eb01d4192829d01d602ec05f81671e3203d407691771f8642f46ff8dfd05c24404a21805904ca1572170c72303ae45d4839826f859e0dec9ac821082cf1c2c05fc29d017202ec075832500ea076c0b380bf01ea03b41708d9b21c63e94137901300ae4e4c0cb82650482098c1a6822b0e0a1d4c0d6814f27ce388c86a426f811600f41e28289068a06b4414826f21c21bc403d83f321c90f1686a9057059e043c68e811685c30a740b380ed01ea02ec192807505c23fcc6b183c51fc61c8e1a283c785121c821e2c1db05be08bc3a993a106f60f1a170c29d02ce02ec192807505c20f141448057068a06b49c98197029e09bc131825f22321bc401f8dad00f50f16170829d064a02ec0ed9393048208ac3a993e7022e053c39491ac85c30a7403a8723053a059c07a80b501760c9403a8d3505c240ac088803d078a46b22aecd9f069b0d541a686be878b076c03582df045e) (ReplayFast.packedGroup 6 0x22627c9d2ad1a052266120801b005a080c045808f20be41bc33b86bf0c26226404c8fb31f260b3c7e048a9844e22a27d6cfad048a4422837c88503f2228a836c5650b0941ae06c80d701220cd404a5069886217d282fd0fd20be0b3c8795063898e13a282bc091011a415a82ec4e9058e1f3e3b987cea0af13442985027803600b41015023855e09aa80cc8310dd218aa808c80f0f01403e3378823904620c2806c8311002160a803c80f0bed401613880d9019a0aba6cdc4871b35400e00d8fd5805a08227e8ce570bed3eee41886e90c5d3e76977885a9dd31dcc7744f95907e492a793c4c108f13c7e15b92f69e3714d428f4f1981220234787c4d70a613c2601d807728c220ca783c68b0d413c0e40a885a9df31ba44184e9d9d3a20aa775d08709cd394e3368e529dd321043494ee794fe29bc1c28a629dcb181498c4ee38c0a089c42393d305c53b7635986ad1db307bc0f886689da319a40f892ca9d9b021c13c94289d93427418880ac9ae30d9c6b84ec5820e0d3c1544e1b9ce2548a3d8c08909121ec26afc1b105f205da69ac6830d8934560d680e89a1f0d3c1554755820e1d060d780e8855b0a1415646ed8c0e45422c3c4c70a3d13262b28586887319b4216d43924950d9614f927086c718b41a6c6e910790bde69a83c885a301cc28142cd821203ec7c4412d89060fbc69a83ce8163146c21b4097848a026ca25945a80eb0d040d681531a8a0bdc0968ef902a6053c333865b09fe140492881ad0682351417b80b101260d8c968812d1dc60acc0cf811327ba1c7c9ba8d5f00ea010c76c4075833e044c9ee871f278e024c0d6849b00e636341a08d45012e0b347688f190eaa47c405082dd044e0cac1498074859b067c08993dd0e3e1c5c9e394e11db247c40c1812f05ba02740508671065602f4077829305123c547848247044e0b4421c83650599025e0d6849b00e6363422680971da2114c22a8ed31d9a156420584ba812f044c0cf808323e2060c16e832b04ee0a4c14480971e2a3c64077842d248d025e9ee871f278e4ee404180970136491c122842d1e3d025e04b80ef1e3e3c2421881db045504b632d86670a0206b41a084ff1a8a126c03992511b1a053c17b80b101260d8c9688153007603b41a684c9025a1d0437684531a1e01dc2028e1b21011bb601d907d200e427c1448183080a1bb2687c6f3278e03b401d809d030640323a0cd4520f212840768d450e820a4c0f58d0e8e83091480680ed0076060c3a08edc9a1f1284333865b05ee3514280832b05ba4014801412da4a202c41a684c9035a0d04333865b09fe14040a782f701260d8c19981ad0682351424d80731b1a4b440a782b3062a09dc1498289025a49dc83f412d9a2a37ac0c08d0f200e41cc09690689a2b402483a906b030604b2687c0ed007606046ba80ed0076126c04e809b08aa0914838907508160baa264c1ad06820bdc6a2905c869b02c4076803b035a196c333850109fe49441a082f71a8a053c1a684c91a1e114c24087610de61bec9e387c3013a06040e9854b095a10148784d0f869a06b41a08d4505ee024c1b192d121cd1bb61548241109513260a786670cb613fc280925101620d340d6834109360bdc049836309921bb23a0d46101351bb60d68d451bd643b2264c1c70a9111c63fa884c86c706b429f8741065a0c2c0e9434d807603b40a242eb81da00ec6f585590976060468740b1835a196c333850109fe126c03992511b1a0d0417b8d45029e054c05886ed010a067c08993dd0e3e4ee49ba8d151c3e09dc6af85191d8a0bac705834d06c603cc92384332046413c8cd84c920310d8e03981ad0936387c1448d8d204e37ac2ac84c908e2029c25f434d80e606b424d8e1f04ee382c14493dd257a1bdc39387d70e4a4d2c38f8717007a3b2438e927706c6467c1a6918c9c1703d4240924686c70d8c02d836700e606b424d8e1f051209dc6c6847122de01ec9cd83e11c153b2601e8073035a126c70f82890526351489e93dd257a1bdc6c3c0f30ec10d3601e84e507fe04bc28781810a96074a175cec50cb6199c280834109fe494437680b1033e044c9ee871f26ea357c28c814f02a60bdc68a832d035a126c03992d11c3e0a2414982770116044c0cf93dd257a1bdc04282dd05d60b0415f8d5906c6418c93b818100723b2407992471b0e1c741a6915e9d93443c8cb80f5292d0d36079871d069a01da762c1ad0682199c32d84ff0a02126c03992511b1a1bb4058819f02264f7438f93751abe1464968814f02a60bdc68a8e1f05120a4c13b93b927423b1478f8f191e1e076c19682dd28b60d8c1218f029abf357c0b44ec580e606b424d8e1f0512067c0428069068235140a98f2700e606b424d8e1f04ee0d046a281531d8a4edc07b92771ed53b160d6849b00e636346a2843309023dac78d919b09923c1a6e2c04b1b893636047828f01d13456089819f035a35146c681811ab20b74195829305123f5468a8ec50226067c9ee92bd0dee3b2401e8f909d9303cc03b83e119e936369ee92bd0dee06b46a28deb06660a4c1448d151efa3f4c7e88eb9007a03d420280769a2b4f7495e86f71d8a367c7c8803d0e3a01dc7de84051f751bb605883410cce196c27f92510a02053c0a9832d057e4e2c19681ad05ee35143768fa88e8314fc0cd81d28ddb))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc0cf8d392855026e021806f00e63b6c08780711e1a037c06e802502f24c540c0812f0e2a1c649c8870106e24f7479c80b905f2026c78b8241048a3b167628f1ca86f01cc82a85030a7e4d84a19c94d0a1a2542a15c043030604baa14c7190e590bbe06e802505dd509e03780731db6037401281a5033e3ce477782ef83260bbc0bb541f8cc613caa0dc07300e21a342e0541984f650621a6c34d0c55506613f8f14a82f092404f54158ae2164aa09c53d0f161c9a1a8d34f06930d441a442078b1e081aa08c073281f198c32b8504a81b0c6c69a54058ee60b2aa00c6670cb61412375c6eb09cd077e0ef93fd8a660b429f9c69327e34c2c16353e587e20ff47a151cb80e64f94422c84507e60fbc8eb4845a39210148e345c380e601bc2e1884523960fac7b453efa7de482c204920ca7df0ffc200922ca7c70fa41fa83f32435170e1f985c2a39701cc03788451edd170e1f783f5246d077e9f785c307e60fbc0ef93e3029e475a266c1db0999170e0ef93ef00e6170c8e58405029e471a8e5c073029e47222e1c1df0b8615648e5539b84fe4e6a8abc0e1019e12f287bc0e1019e455a7dbc29f124135d6079807300e243dc7db803f049235d441951cb80e6053c8e553ef83be4f8c0a793e4a7d719f4a17915d10694fa6987942ea7cb01cc0378f2d1e660fac79853e38b864f7e2ac82d09eb33d641f28f4ca7b717fc956537f8052006433c86770775455e23684bc865f0cbc5c85013a0265092895c02900320eec30983b6a2530f842f645c38b862282820c8370ed63f2a76bc07300e245649bf91569d9f44ac20291288dbf1b7c202840724591b7e9128409244d077e0ef807300de3b3c36f903d080a40fa36fc07303be41042ac93ac83bf170c45081df07e60fbc82885592095077e0378ed703be0f8499c93da83bf01bc9ef41dd83be077436f53df8ab24f6e76a83eb1da5170e2a585c2a777159430085848b87170c1f080e1019e13049dd53d78ae216529e5c6630cae14029ddc4ab26c2038406f806f1eca4eec7b5c6211ed54ed62f685eb0ae216629d7c5270a91170e2e185c709564ed41f993aea7930a0ca8053c1a6c222b29dfd37704254ed69b093b50a1a141c4a8936b11b219ec47f8fcb277b45743b453b589560f849da53bb8a1a141c4a8868d26d54ed607080cf00e64eea2e1c4ab07c2038406780730b864ed420493bb898248929dac3e101c2033c03984c1244d170e1f983f509560f8407080cf098248da2dfc5c30cae16fa9d7d361115a4b7696e8696a75b0f8499c4d7b805200646bd533d8b1e4cf29d5c67d0d854ea630b80a908f94e9e18c930ca73f0d8421b5399833e4d8a9cac83727271dac1624d49802a001c6a4538f808201dc9c6c38f0f3a1bca9c2c6f10f4a0f226d6cdad01394e0630390829bef0ad46fb537f80e601c403783eb080a3c329bec0730a014de6376905f05894dce06e90a3059e47f46a29238a6cb038406e807326c94dbe345936aa6cf03840679366a6d701cc2678500a6cf178c26053658a02135c2a4536185a2038406e80730a921a2c26b8500a6bf0c6c982935d86724d5e3cb8860a6a31dac163534f81be033c157534d8f9e50929a4c6150b354d060398071267f15c42e0533d8032009c104533981c2033c26053358dee1eac1f7938ca66709ec26646d58daa084a998c30905fd4cbe1ad83e507914c861e580c904254c0e95a83dea5df12741ef472f81aa1cba972c46925c30da422147318222060c0b245258a4a4c52381c1ed2711025e16f82450e06058c0028011012d1c0e398938728fe1c0c428800701354b6e05592d386161afa0b4c51b02d1025e13c8096a59b01a40d39428a58f03ec0c880aaa58b13641bb8668a587033c066836900be00da95dc27f04314ae60d281428e5310f439452a981f201fa953c831101e17d2951c80f0fbd4a86038821d005a03a294cc8370ffa160a94bc51f0fb31f640c452938cfe1a42947c6cf25894a362b28582a0bb18fc320905ca51306b46c652518bfe14d492886430c7e4a1640885f4a4bb4d6c14b861aa4a314d42ff9177232d411e30385070baa0e1c82350b78ae242da848c5950b26018484851f98c2202648cdc8310f72118285ac6070aca42d42fa51978a6a1472412cd25104945be2b485f4a2a30c4430b80a904e10e661cc83ab006d10d600e8434a27b0c6c19d510980b602ca7c9c6731f2520863ff8820a1e7173445350f18d9a206a434c88b10d2036406b833501b60364444831f0c3e46da873c571218f0f642e0469f8d9a1a7a861c125059142ee41592e9058942e6336850d1c81380e048808b005e006c7018476a16f177c2c950b18d0e15a4933507f857a41fa7dfc2491f7d42be2b1866f24cd4286048808d0a5d424e2559018a10711c42a8507f863e3b8a83ed2530d8941e609284eaa0d70574a0548a3901a20dc34b4869a0d60b6445888691146220283ac3a1098141c616390138ee6210434a48a3911241c4340866d20ea17f440688a3106e404a83ac30d0116006c047802d041209ca838d07106a20c34839c6770c2a1afa838c30d20df022c047827104d61854801505f90021dba7e5c2b5058d21a6434888a9f671a3440148a98cda0c7c92b4869a0d607144344899848e090c7e5486986960d4c1a080d9005a4e2443488891152) (q (ReplayFast.packedGroup 6 0xaba6afd2cb04a6210a6a7ca671a3b176454e4a6187120e1c5304c898b9217542e98c8a990b32242e68c848c3700ec30d45258242149268cd359029133fe0eb82830421259e07c8d1c92a313442964949836644ea490c66906da24362bc8036916f19f499186c290fb1424729486586ba113c21b4845866a0ccc18392ca8f6316ac97746df83d233fa30dc0ed1af1186609085292629170e24b93ae88e700f46c344718d1a16ea1e1c61901ce186a11bc60d0b05077e33f856325321a4a04dc2b524cd00661f081df0136006411b83f307de428c99c80190136077c11b83f307de428c9fe8559214d08de03781251dc20fac11b8ede86e306440564351898e139a1a5c7f10aa90bce36192550d290bbe0eb933285d7049480e426f88e21552134c52702f1050e101859880cb516ca3f8ecc8033026c038801907e60fa41f780650286170c8b0921303a24d3c8cf80f304f64cf489793730785050e9ef8065a782006404d83f507de0fcc03985030a664b74450401983be04940328143013601941f283eb00de09a47a385c303be04941f0826f05d601bc07080df0052006480e83bb0bba3daa175c125038e407443e895102562362137c3e1013601941f283eb00de09a47a380711e22170c0ef83f1024a037403980250a1650dc281901d0a6635ec0e881c71e0a4fa4490817903ae0c741378ef284d3077c0328125046f4f7c0a1d01d26c250cc283850b12cd019611b809b03be0f840378ebb1eca0f8c2418f4906a20bac1778065034a09a479f4065821e01bc0328143273a1c7c041808900061c5c7608f5f08d20bca177c06f01be03dc1a5426987c201bc04d8ebb1eca0f8c7a4837103be04940cf8ef505de09a2175c0dd046e077c087806f1d763d9404d848305d6037c0388f13059e0ccc79f43719d7601bc7b284ab11410d46038806f1e26037c13d834ba5163c8a175c07100de3c4c032834f06823c8c79f827b01ee0b3c0d28865273909a6134901d225509a60378d1f18360d2c35f42379d76472a103c10f27b906660d393dc8137026c039819907c221149ef93388333026c0ef812507c201cc0148019116e24340cc9193080a10248c891951db601cc0378acd1a323f34076844d040e1bcca4b933d2219081e076807320f601c489c803d004a4f1c04e809f267a06040c1910d218a091c134916b0786357c167918483330f84486937f03be026c01e807300de2b3406780290032081c087823705d6346476b827b0e3a1bc437993770e2e1cfc99e8ecf03ae084c2ce82f308e60d441dd857b03fa090405581990d7e0d4e1a98d4e86a30bcc1d685e885e7033c0148019015a0edc0c082f285d701cc0378acd07c20384067801906a21b7c4a484bb1d924a0a11bc207021e03cc09283e101c20374067807300e2019411b86df1aea3c346bf840922b6488c13d871d0de21bcc9c893c706e247dc1a082eb0f6248ba6bfc0f301c20374067807300e201948ac8d7f244209ec38e83410de21bcc9e382eb0f6248aa786c02900323c0623192731ddf41541db4d759fe210247f64237840e03cc01e83e100e635d476b871d0de21bcc9c893c70e7e4cf476782371fd610147f6423783ae00a400c8237049211340fe857b077135d60928029003235d476dd01d076d35d6231844d01e600f43b086f10de64e449e3933d1aea09ec11b8cf51ddd08de0398027013a027c0c194170482091476d90ab046e43fa777c07300ca3fbc7f487b1834e1ec2103c0f3007a01cc0378acd07c200640139099080a102484b876121361bcc9e38d191f2e455c226809f0482092410390609a334dfc07080cf003234642378ec89db701cc830911f021e0dc2486c09b00e63aec4864ec5853e0cf275dd3df275935fe079807300e242648ac91f51a7309ec6bf494987c201cc36f90f727dd2436486840507fe4822486d20b07f6489245bc34f269d21c60d293c886a31b7c23793ee85e71384097426980e6009413d828304fe46146af916a813701cc03781df1e5a3d54037807307c2026c27084e51e8609a4895806f00e6344456682f30d7e0d4c94e834b8ab60b42179c06f00e63b6c08780711e1a038406f80dd004a0d2ca1393dd0e4a4d2c1a88eef02ee0bbc1798f391e2e0a0c16781db043216743118f5a86a301bc0398edb021e4f7438f93c7005200641db844d00e23c34067808506a23aec84a846f01563d447a9825b04c6120478e941901ee4d8a1a8c04323e2060c05082dd04820c4a134c3e101361384014801900e601bc2728f43076e1134895850b0a0e3b6c087812501be06041348ebb00860d44777819b033e0c449ee871f278e02740778ec486a301bc0398d11159a064c35f93fd00e601bc7ab855b26c2259a134c3e1005200641db912b00e201cc0378f0d1db63444566909508de02a47a88f53011212041a88f1d04f603dc923819f258e3bba04dc06f00e6049406e8025286e026c75d82691dde06440bc426980de01cc092943701363aec6888acd07c2033c00c8269015a02ac438861700e6140c80e894902ba243418486bf06a6156c94e4871a03a21c2134c06f00e63b6c087819f27ba1c7c38b809b1d7604940c0812f009601247a18f01019e09a403780731a222b3406f80290032066435f835328923c7480e8fb7076e02a445b409b80de01cc76d810f0136) (ReplayFast.packedGroup 6 0x53f6957928c81371594338809b157d4b4e35492d2a9cb4bc43f794e4a9f701841dd54f9898e3baaa7bc2b51d1320b474454f58a12537aa79c18308bd53c604c818ca9db055c18054eb8a122f6aa74c1f92929539e325864f0b7553968b78b7326662deaa71c6010c0a2ac2756c59b0b2a0ec475647f78fee4edaa6fc67d294553769ae9448a9b70c2c21e81711a4a14b433382ff051e08e40e180272511536633288429dd719c47755395a72a492aa6bc2cb058e191c32084eb0afe1a4a8bed17d0d89535618a82fca9a71a341ec84faa95719fca5540b380b202caa68c1f9299f0ad416250f78712180c338884d105643dc3dd87ff08be091c6bf4d2586163492a02d4050d552b9e3008ae6955318143018aa8a99b423435554c9893203a2651cca30c1e18345744ca3961218446514ae78c0a180c57354c7813221343dd845ea98b142409593fca987016405654c1856a52c2a5ec31b1aad52ee28493fda0ba4ff29f1c31b27c552de42692ad058e1f34a5ac64709d532763018601193952ce3018601194952c60fa82c4a82b19f4a0a54af82ae39c2a56c09304e952ae2e58692a94b18340ef510da21a13aaa51c6731c8152861b78495088935466a88860a93f0c6c5e2549d85fa06c40bc54958aca18049578584a72b0ad49ca52a78aca180495354938ae252363468668a90f118c24684ef09a61344a914e618d523982a42c48d0981520ea1282c7056a2e52a40c2b517314c2e9858696a8f7548c246847ca8e7039419954718c0e077aa35c0332a4551a640987ff2519519e336866f170924de00c8936923b006448e5465a76a166aa31c285047d517e0188033047e039ca91541981c60394a0c545d83620cc2a2dc7db0a9d5156082807ea8a30494a1252578c0e495aa1ec4b501d100a6014943ca89b19d436586bea897519c34a4e2f8c0238baa24c68506361b12a1fc1b701d150f60709522a86f1f8442f86c2a8671a342e24f1f8ce63c7aa15d425261650ba810c49905225062728ce510c6e18e42fd92a30a453946423902125e23942a13c1f103c61652a0cc23f006a548a99ecb63267a2daa719c67d0a1238cc9994f058b9a4d8c782885aa82f14242858c80a52717349495221901e0c5491050b7874642daa0ac5091c814ff634a911f906e1dac3e3911ea7df042426053e38dce3f2a9efc50924954f062ee857126694ebe2ee9414a75b055c18a881505664cc29cec5ff20414dfe9a19379903e18aa9b9c4ab0c554d8e34186c2a67b49445b253398d1613ea99ac6890b7548f629a84ab24794cce2639196a64700dc160930f89b619a296ecfcb22ea0cf296dd2531bd54b1e33e8e32a577008410452a9804e037c11f529d856a42c294cd30f0d294a2e259855ea4af174c451525580c211f21d2c3a508f94106820924aa45f0ad409593f1249548ae2fc9223901e488642e86c48397072c92551f7876247c61008598a3974ba416351958cda19c45b65193835603a28c8c3b108f946164068837285d45de00c88c4a2e7141c2848c8c9caf17e42ff8e56a2d70a14157515ba5d60b2a8acc66f21ed455e0f4828d047d44e608c8140a1ff17fc87f512f8356074a895c1e3041143de30090f6a23f13a4886c647058d43fe30389f4a1ef159481050c58cfa3902855c60719c9426e283850916a5426630385ff1705425e2e49378812f09f404b507b8d524b6a830c68522e53b6e0258eda83bf172c0ef45a58d0616927d6c0f52669226644c8fac825b03d4096415f81ea057a6bfc6011afd40ee088942a9fdf0114a0b4feda7c64fba0b4c1a302d13fae2ff91769c0303c47004d5982263562428c28110a1212e01d884a9f9b19b492b4865890221922e1c1b30b8509a60d982689f6f0a2c94544c98c0213227b5c5ff22dd1bb62e486ec9bd70c6c9824da1836a35126cec1af1bd520ce07688329b2702140448d9d010e364ca7d8da09eb71a9c354817d006605ec072952303620252292c1b30a493d5e3658f069e2f013c954470b83661c2a789c447088a13441b484f29ca3190c2914e3f82e214ba692c1710a5a22ee33392ca917302140438e50912f127c14880e89107220c33985fd1a4a17f444188971e2622e478b8e3f03a2258a45ccf170a66225c33985fd010a022404188b91eae20c442387b925e2117c29083790712255c86d894e91733dac78b8533112e19cc2fe80850112020c7db903b1eb620c442387b925e2117c2908379071222ec86d88b89f6f19cc2fe92609ed73c5c4964f139106225c33985fd0112020c7b588311e263c5c4b186b51f2f12842af4f6b912e17f471f87b9077d3d6e45e8f578c2a25b27a8c08501121314268852312a53c5e04480871e2e17e278ec1e127113c5e2fe86731cad3c4e3dc845c912f19cc2fe8089010e225c30989431cae17e244bc8970ce617f44b68e571ccd225e789887f0c2e225a789c5fd010e020c0fc824f0ebe19cc3554f11a4fa157a786c7bb104d3c1641c942e9dbf0a1c1104edb89ca04c276bc031003a082217bd5330006003c17b4ecf80621aa418282fd03da0c2c26b81789d9b078410f4ec981e61b521e6c35b0799352624c87108dab352436a4ebb83b64aea6c3c05d028135fe1c484c89af717fc3048607194535e63058af29a3b175468e4ce38baa173c2ec8ce294d317345344d758206))) (q (ReplayFast.packedGroup 6 0x324e339884d0f9a55545dd8bb31a422f42639c67319be2b846498c732aae32ca649cae10ce6330c339919095c32b84308860315e52b86649860515c1337e3398c8f19762f1c63a8cab1972337c21886811c8221348c287bb07fa55aa934d2690b0d4cce2189332ab372aa4acd8ab2a9f30e0ca7c55c596aa2d8c99ecb6b08624cf2adecca12b66332c92d8ce0ab73066c07d80aeab5f2bac339830b196632ec661ccc32b123252ad3c01f006a0edaa0ecc2d070630ea992d5b710861652179c67d05e54646862850d18d631ccac48c76a2e71aac3b982c50c82390278dc4c71e35394e72986030c0a2b92729cc9f0c222c1266fcc8f0c0632e2645c5eb0b2522de2ba85732b291bae18595b70c26164c2ca839d25aa56522e8cd7916ca4dcc5a543478c16394a1a1c30b068656dc3098347074616646e180a700ba066a1a3d5b906860724ab385d109ae1ca429884c1087e0d1c34ac613014e46422e8c6132b720d0c18595b72ace4a746e18599073a0d1e1a38238868756e43098171253a1baca08859307460de42ca876d0616570c9948315064e50741a18a272136567466f93248687184cadc8171253a504437585930b2a0c2cae19329064e507418a83a306f21db433983432a962a1445b95bf098e3bac283917319163b9456f43438c2656e40b8929d28221bac2c985950616570c9948327283a559c1a1831507460de42e886730cfa569c2848695106e1f1c1a895811c81569ead385cd1525569e1e191e68ba316540fa876d0ba25076346941c8ba319f42e886c510b2216c3b58839058a1a5415a95aea53b184c01080a7076251ea66fc697106e20f43e386e906a22dbc5a68b732b0212acab748b78ce62f8466f95b3253a3382375d5bd011a5044ae2839d07460de42e3816d02e21db42f5868d2b4e1314375909b116e139c3e6883f0d2e289a45bcb6316da2d9429a88b68dd75044046839d0d1a05b4ad384c507460de43b686eb2a962a147758a970a0e29b2375d411011a0e74346816d2b4e0e8c3b686eb2b8e14242858a648dd713141bc86eb0ce643146bcc5ff1af1571e53e850d14c55716309830b0b32570ea368203057e0bf2ae0cbe10a0e2ed2adfc67319aa2bfc7728cd2a64b4c945b655bdab720d1cab346eb8dd61a5aaddc2b50d020b4aa08c16d02d605c404685750ae64ad4a089594ab731b44ab355b78cca15d4a904c2b9856311a9b2c6a90cd24d94ac9423986160bfc1808023057e08e2adac6130cee1aa4334958705824ad4a9184790116564c06e8cb781be0cca2e8ccb718ea17447e655b39996131c65d55b189d632ea84dd09b16a62dfc2838b6ca13756c484d850d169556c65a7850b16c930ae2868c2aab5f14345d75569978e142c5d954db81ae55a271fd4db1c7d3c9e0458091019a036c7934023811a008cacc55ada84e08e2ad5d59305f956a601381f3046a03a2ad3c6772b0e248495a807100e6037c30f85c4847308e4aca46ff811a00b4a9040cf85060b3c37f4029819e038401484c108e9050e01a80210ae6050a468c8d1119e5652ad2c4a909562d22ad1c53516e956862b485f6ab3f12a431554118a92504211cc0df047156762ec8a16914719b4451559b8c222d7aaccc2ff0602023cac95597811a023c18055958616564c01b816d2a41564e15f82c1006d382e0448e0aa5ef19cc97b55918c82528aa3dd47b08f5563e23d80ff098156365748b0506ca317aac5c369088956262189196ab0f19dc35482bf0aea19a2ac2c43124a10d361a68696ab0715a48c38d34ab0317fc3058afcaa9717fcaa54aebab02180c3028aeaab032c3c3088ca8aaff18fc18a85f70a3e53b611294ec8d4717743514ae98bfe2ba2abec6ef275555ee09d84f4aaf310c4a82557785660b12abac3c323b94d769ae86c4aae710c4932955f0bea089418a86430602055c92d4c3d987a51245dd54d98b2653642cd557186c650baab7c5cd0c5555b69299362aad7100c22d556981c606d497654dd978a0a7ca4f94dca16f184c85b55678cee184c9695565a8920c6c9ae55638b8e18b28cbc84725e220c440785351d56465c0ab86430c7e17ec9e29519844a5462ab0cbd10bf2557c2fa8225062a190c18081570a45557e2fa863d0d89557635b82fcaab704ac0c3555982565012aabc50d0bb2228aaaac681294548f662b923d1869554e40695518f1e0cf2aa7c29f0c5d55362e38596aa97182c5874cc19962550466049218d5200dc15f8920aa932c245828cd92a8f07e42e992638cfa498aaa2c3ad09dd550e1b4844895d318243058ae8aa8314d49b1553f899e4ce2584c60b0c0e2c229c9c3ad1a0d498ea179263106e19149c9553d80ae02aaa9dc535278954e63398fce932f27d43078996aa6f07e4503553595fe53445ec552f97b20c6c62c552d8a6a37aaa95c1f92999549e0fc8a0eaa434b2c17f828f0471472e33691caaa3f19b4720551d8bae293aa8dc12526a1546618a8300aa2f100c1fe83f1241154562618694aa1f19b441592e92a1e3f2aa88c05f0771472ea51882b0c82472a4c9c6010c0a264a558cb5b01322ac28b7d16f19bd543e09284f09fcb4c340ab8fe4a99b19cca66550d863649c2a85d16f268a34d2648c6030c023242a84c6731019541e0fc8a7e9bef0c6c6fb5505a2de4d149b1550383f227faa7fc37509f5) (q (ReplayFast.packedGroup 6 0xde41ce8239062a24a43e3880d2b02182c1a8850715b924a642c942111e72f5caa08be88adf19cc2b786ebab023c6c29a87e110be182c9b18b0c8adf21343f08f1b15190dae1e182ab189a2bcc14f918284970d0c97a86eb1ca623cc339830b04962034426884710b21f843f7836b1cea14cc36186c90c7a0c542b7436b8616394c61e95731251058eadb816306d50936572957315ed092e3758e5311e619cc1a18b05193e317c40686ab105621643af87c9053e25341258e750a6637ac5ef424b960a317c14f876d1972327c729830b2b6e19cc66484c716060894125824d03ea024c2cb837920f2066a581c67318f20c024a6c5c70bc642b42538c808dd70d0c33988f30dd617fc4068859129a38fc299936126c60ec42ee86c30d0a2f724a6c30b0c2623cc94e894d12c353641d8839d01ba037c1998238929b4a741a188f30ce61bac18586130bfe203440f894d10561f24355875f10b2559cadb85dd1b8616646498379073a131c2758239024a0c540cd8d3508d2317464d8b02929b17fc3b6894d15de311c1d8829f2ac51bae582896118be0a7c1d8860b0b8e208a1d8c613061653641d183b11e4e1baa628ca07053e295a479c34325ea05c40ab86730eda0c2c4798e53101a213442388590fc21fbc6288cab191d334e0f085c0995719cc4068859125219cc42687e1101a2164263925b1879323e6559573191d31463398c5f17be0c6cac648f382e219cc1a1956715c2334c2ff880d10b23354479892998a251245e848f38ce605c418586130bfe21343f086ab0ebe203442c881f253a055c0468e23085623cc5d289290d0a22dc3628595062a570a479d44911e62afc45b8c9b853e326a66ac673109a1f84406881f02ae324c711842b19a9257e1858cc3053e326c2b8895f116d335630985c70c5612840c8847899a705c494e8157011a19cc6648b0512c2317c26388b7053e182c40686ab109a207c3af87e10a4610ac64dc60b0c2618bc31684a10b8e11e42ca809303ea0942649caf718a20a7c2ee869b05560f0c8c14ae18eda29f23e5c81f103a4d0c92986c30d9218f48c343438986289c3b6834309864654574880d10b21f2c02444c38686012473a853309862b843398ae9101a21646398bc309524bf2639c6850d852b863398ae917c225a63428d3292cb19ccabe495b86664bb24acc80d10b21b22405c29f09523eea404c4970889130e0248e750a660c2c0b895b70686202c4048ae90a1219ccac893fd0d5604943b995b90336016c2618c72901319cc7298808901719cc3b68ae11013211c92987cb99be39d21b5d09106d614c22b7c301044a17da024c0490ade28723a5c83d1012169a2b7c0490ade2e1c1a18b6108622dfc3b6959b232a25a20eec57103b915be1a180490eda46542b7959b12c9176ea0a8b6a8adf0c2c274cb7d16b2566c1bfc84d108e1f8492987ef2ae5058e99294d9057e0b041cc41298d1a431a024c3430f9601245758163193619cc665876d19660c2c0948bd9056a0dfc27192f686ff1a14423925319aa42c49338cd30ac2177c34683d90b821b7c36286c3062a14cc72082fc825333541f08bd9025213141bf85710bbe1a341ec95870b820e2e3a5847086ff56fc0e2952e82531a1415a867310621ba442687cd12b625642bd8eeb09d242c4933838b06fe04a42b786d7101612a42ed862a8fef1fdc2ed4c6d87b2109a2b6c2b525ed058e2b68aa3098e19cc575884724a621343f08c6d0eda2bac42387ef109a1f841858ca12b7a10c4936815722de14cc0b14c6da666324a2b6c76d2b5d01261a18049150e31b42b64c9995a2330c62a4ae395c6330c64c456d8eda29ea024c3430ada31b40244c738d2e31cc16248bb83ea165a3bac5710b2d07761ec847082c756dc2ef83d90d1a170427d86df1175012654a8e5314e619cc42687e1098e496c0c082dd1ab219cc42687e124b60214218882b25d2211c3f7877524a60c2c0c082dd0cfa558415a82d7058a4bdc03581dd0092058a720c66709f534861ec850319bf14cc9d54cc39dca15a48c34c79862a56324b4c30b232d15b62b6876d0ce62b844b2c84724a619f463c456d8eda2b843398c8f109a211c3f092530fde25920b1d26d102a496c0d1856d0222058a4b2c76d19720c2cab947cb86862594acd876d213625a46618b6116a62db45bb8b87098e10c43e54cc392ca0d0c3b689692b36426c8ca8cc319be10b62168b1a99bf566c8ca8cdf1a4210b458a4d21898e0e0c3e5835108621f347ca8b208a9f131c1c184a50f960d4421887c72b46153a66fd59b085a2c5a661c96506861db4acd909b232a50e49258b1892d3426c5ac8b4f163a2dfc5b2896916dd25961a189648f970e0c25284e708b61ee43e54c7383ea55324b4c3830d0225a24b2c76d061631cc4b2867318da2bac35588470ee61fbc6618c7d17b2335457f8c9b0a0e0e0c25282b51dd6466c32182c5048e17da661c673108e494c42687e11926330c28394f899874ccc6464c9397861a1463cc5350d8531b657494f492cb0c2c3b68c730302394c4b249699d4a0d424b2c67305ba21343dd87cd0fc231b45f08ca1190625a44b295b319963384ade82b507061a1493692670862117cad881a30ade15b4021812902c7058c9c386dc98db19cc42387ef24a621343f08c930a16505c636957318f1) (ReplayFast.packedGroup 6 0xa40b8814309ce0d0c46b8ab30c161bac71f83b10a662c0a273c02902e2050c1a186eb2ace1b349b083b10b8e1a6c2ee85e30786139c28391e28dd700a434cc343061605c4adb8e7529b61a6497a83428d3f1ba43c944e9853e294a024c66d218900a60a184e916fa00a434f84e9009200a42f1814315d22d7c25490f102861db45b586711566153c5a244e9828613a45b780290d3e13a40248ae90eda00a40a185e316c62d5c33884a921e22ab42a78b3c8a730a7c52a44e98052050c29c84e9253a012430983a30bc6164c2ba857311a113a629c876d02860c2c5b2867109d114e601485390d3f0e8c94e861300920c2c2f18c3d29b114e60a1876d2b8a19c42638aa90a6a211c936925318e62c5a29bc497088d00a6014804889871c5c3d3402982861db401485c70bba14dc366956715d257142618b5916fa2dbc5a78431094e539440e862a898714e4ad18b5f16a2130c5ba453995d2287429a869f0a722d7434191528d3f56145a44537805217742e381430eda14dc5be8b3f16ca2abc2ff867106fd14de15583c30a6e2cec6bc8aab169612ac14f8e2b215914de15583c30a6e2d3459e869f155914de15583c30a6a14dc5598b51168a1a7e283829f234d14de1e184e70a0e490494084ab2471139e3388aa7166e18141bfcef911e500a60a1876d25ea0dfc94e86131e4e00a41ce84e716fa2cfc5b28aaf119e2dbc2ff86710762564c423880d0d56055c97887ef103e1d7c711842b12bd139e97a837f253a184c1858f2700520e740a1876d09ce2aac5b58b4b16c6232459d8d7909560a7c29a95930f9618ba273d2f506fe184c793802906f2050c33884e7155a2d3459e95810956153a273c4c70a6e141c27387c525e23c6c9b08157076114de3388143118a2a9c5a883b10c0a14d40ab926886ff0dfc0a1853716b115be978851e8a6f1db41bf814316aa0dfc0a18b570ce20dfc97a81432b362ce429a884724a637ac58b437fa5ea050c3b6830b089a566c29b8b7d16ca2dbc338837e8a6f1134acd8537155a2d8c5a68b3d0ce212942a7c80d103e553a29bd33d089a566c29c853716a114e6283854e8a6f10c4338919685b3196c16c44c38706129428392ff06a1050e26192f502850b6616c869e84971fd44134239ab72058e02d819a82870d0c3b6830b0472050c0b88e7529b64d841d8836b0cce196c29880910dd6058a0a1c23904960d0c3b6856f028616742b8868917ba19cc57488470fde203442c881f0d1e15ec45b88ef1cce25841f0892915a22e8c61d89250d0a31cc25486c50a7214dc315862f06420a843fb4961908e1fbc4068859103e24a45688c2d1876507428384ab23363bac3178643048a17da494d449157a31745dc48ef95da537462248b78ce62ba442687e1101a21641858c471251050e2b7823904960d0c0a1867315d2211c3f7880d10b2207c18588ef116e199c33282bf05822a2c341856926c61b142fb8533062a0894180808d12c24ce440d80730d6a2b8e1cc859292c32a2c25c896095172f54a248c5492c32ba41e18961185a30ec25485cf247d2586a248abd161a2ec2477d1970a6a10c49b18c411bd62efa45bcae31932560c62e8afa828715bc11c824b0616184c94e8961011a05ac47783a30286164cad68665116e32dc17e48ef8eda4a744b081570bfe02340148bcb073a05b40b586130ce631e454586652b26165447781f529992a2e33988470fde21343f08613253a56b418582fd0666037c75681f5151653346618bd4979719cc406884d10b21f8429a8f1b26c62f2ca248c4a80534a743098029116e164a63ccaed195e3114a4f8ee49253465c78d8535086230e46f58bb68adf08e412583430eda15bc5ee8ae90ce621343f0880d10b21a242b88c4712523c6c62b944917ad311e0ab86730d561dcc18586eb264a165415994b097bb0d0c34493410ae20c2c309929d216e0ec42ca85931e4e05ac1ce95952b8607846a285bc8dd71ad434e456f8ce61bac574880d0f1e21642b78c571d8a2bf22b7c5350add1bae3b68613253a25840ab86eb188e2f72375c6eb1af12586309830b12c13176254954e988f0e8c61ed4110b252f76406884d103e21643f08cc11e36334462b8c7b15fa2c362e788f2925332c4626952d17991a661b586670cb614c424b844500420da4adc8dc30b321ad40a786a084730d0c11c85e30b8e092c3398ae9101a207c31584a9095630a44798ad484730d0c2f1830b0cee184cab38f270d3208e40b88e3f2b6e24a46e18599073a135c9b2492999ea1a521b5d2cb21c20bfa11cc3432ace1a642f186131e4e0dac2ee85c704961db41858677253a08e40ab89290cce199415f82030b320e74ac9936505a108e694e83432ace1a642f186131e4e0c2cadb8dc30b320e7411c8b0d0cce564c9b395b4961b0c2c4a6d2cb051e49fa494c5ff0ce624a442687e1129a2a2e78d8a04929b19cc42387ef109a1f846618f1b151524a63398a03108e1fbc406881f1986312c479c29f0c590dae1a185dd0ce60dac57488f31cea14cc4a648f38686178c1b584b915d217741258673101a216449483c30ade23cc299831b24790dae1a1867306d638fc2998b030c162832581c5dd129b203442c856f98e64d8c5f4436b84961db41a185dd2ace1a6c1b586130bc619cc185929d0ade055cadb8dc30b32)))) (q (q (ReplayFast.packedGroup 6 0x2594552c509143525964b28815085a0acc2b2866f0cfa287450d84c71d1125963b68e750a662054300896502e210b43338531085639d4299881506162b945558aa515fe4f7a572cae510292bfe41b88352686494c717951926192a2e30095549017202c27846998cde1a62486c4f3033611a4789442d8eda10b22edc68d0cd217462bb890c885b10b454a85db0ba210b453e8a070993180433781f910564ba43ff84c88bb71744128860129bd174650f842d8616205421685db15fe142454585350ba219f4337860f03f24f14415884d062a4ba43f082ff058a055c323c6470a3d2c3e41b88350fb6494c7f2851e8bb720543378aff0a122c3c3078a8b0eda176a587c76d15552a2e300842d06162a2a584cb391c222cda57fc8150cde495a57ec67d253110b63b6842d03e2205457f8815085a07c43378b0915fa183c8624b09902a2c0e337860121892bfe2848a7a95cf19bc862442d902a2b9c37f876d085a2bf4576860129e910b6307842d2a5614245e24ae7902a1bfc5568ae70eda2d8a573c50908591bfe18581710dfe39d240ac76d04a11bfe2a3836a83e30c2c37f81f08a9f0ccc14b82930b7d094609b80290616153c66d8b0b197e33943028671102a199c406885904a2256e5f38f2f0a6631ca40ac54f026e00a466d8cbf19ca2c2c302830b102a09461288cce902b25bc185817105fe4b2c73a94db0a8a070c6c6454f826e2c842a78b0716fe07e4a668be086530ad4342881483e305c496588432a421b7c1858171259607c417f83291cea15140e495a88a9f07142a748278cde209a2a7cb09026e2c84185854f12b62c3c1288afe92b7153c09b8b09164219bc355877316062b9c185825091a30f6420f454f8a9e23260b8830b0cce196c79785311e32151c4ad80df119223422a7c137154605c418592cb044a0bfc18a8137164239d4299854e9643183c3008b0e8dcb14d43728f1a961b31cc9a285f6961304dc5b68af503f22314a668bce95cb174c5724b058cca11c2216c60f0cde10b40fc917296072e1ca688bea95cf183c3378b77255a54d2572c60f0cde20344239495103e1fbc316824311dd2b46a3488ee80cb09e40324ab38b962a4a467c68129ed132626484e505952316307860115e515be2b787688ebf0bac97b424da0fa207209bc13700522a4409b824d160a2df40fc860f299a2f7a126c8c5119e19bc09b830b049a1d7c57b8ae508624a9a3afcd0706f21804337830b108e20c492992f10fde200426481f916de55cc5ac424d8c0219bc423925325e21fbc12686010cde20c4415880125d22acc5688d7f0ebe07e45b74ad196b253445dd4ab395662d92462d2f5026e281c09b8a57118a07e450f48c58c0219bc46292a695672bbca688bc6919305c4185843f11912abe3ff86ec826f4bd409b480b824a4bda3e5c5e11035153e47793450d9104de01488cf026e0ec42a787cb10162abcac28a9a955f14d45ad8673101a21646f58bbc92472acc11282b1856217da405c3b115f2325c5b8867310151f2e1858c63187e314cac4867316811d7e21890f68a9f19bc01481370762233c18587cb0a9e14d45458aaf0cde1aac423875f0ee64bc449181f9248a0894abb8ab38a6a0bf4965831502ae4f14554c63f0a3d248e29a880d10b237ac590454f8052233c09b87cb07622814337854f095229c23e5c3b10f960c2c5458a5c8f9719bc1d88c3b18ae2cf456881f9106220042648d7f06f2341c6224137826e00a41858961119e1db43e589230a6a2aa45c18673101a21646f58be4955314d41288b670ce6203442c8deb1791248e5b88673101a2164a248bd28f97314c5a085350ce6203442c8c73174d094629a8671101a1f2c42c82b0826f19bc0148961026e248c29a825115522abe40688591bd62b12554c92300520c2c4b08a8b8cde2034423885925e21fbc5544251924614d409b866f00520c2c4b0829f101a1aac42388590ebe1dcc97887ef1bd62aa43b68a831e36055c59081f9248a0944112809315152aa629a85650d9255fc3614923919e281409b802912c2233c4918b7503f253345eb49238cde4a9c46281f9143904de01488cf14aa4d844ff85350eda0c2c4b081371552297209bc923026d2aa633785650f9714d4406884710b24bc43f786c91e3617dc09fc31529d904de4b08137168a31340fc8e111a0e30d41bc85d5256104de337868b0cea0c2c5298e11099e341c80e8137027e0e6cac989210f962aa459b8c330b9253a2554c5d526e52316215829f0cde1aac3af8251012620c440084c906f223142a74a8b86164b2c0cd82b3218525862ff8b0892bf37ac494d2fb299d249691188ef8aca17da46bc29f26bd233e0b888cf0d16135c29888d1a9421402467c1710cea0c2c3458f1909ae14c49b0843f119e23264649592919f1aa47689520919304e4053819a8d83533c82f906c8c671b0431948c5894211da45bd04726f1209e4188565200d1fde8ba82c68f8b12bca1e47939c464a8c2fa46eb80e6360a34cc1f9217517463b68af288b710c422d44e7856a425a1d8cae719450d0e14a87028287164c03082028053139c014817102861db41a188c91cea1a6429983b10b8e17742f185d116d255b440e44e7805205c40a1867109ce0d0c5be8aaf119e1a64ab383b10d9a177458e8b3f16f60c6c77244e78ce2) (q (ReplayFast.packedGroup 6 0x13436e496b832a05e24a2c067286925060f6821e9103023c045826b110124fe0d38206926f122c997493589064cba499c71f0e2e04c2497c08f051a03a247fc48706c20f2237ac3ff08aa1bd247cc0ad0042111247bc35b07ca13941c648e781fe123423280ad0042110a44dc89b0f1d22de2558607116d2396079807691b31bdc03b48258c12209246ad2fb2849234e6f588a1a6ae2eca44dc77f284503860958fca81bb1a2c44d88a111b21a2c47f82b501c2037449b8e1105a240744a28549024a436c1d3896f0c1a4bda450c89b0d1a196407080dd1142006446988f9126a384416889410a92436c1d3896b0c1a543a469c6590d1a226c45084ef0032234c472865911aa543c304892e91ab0de400c83ad28e224ca469c0e101ba3844168901d0a92049486d8379074e234c15a88d5127e4fc4a5548d58cb21824a8748d391ce529447b48c7a55e08da450c0e101ba2354168854921b60de48bb8e11074e231ca5288d2913722846b982d10a6619ec44d85092a2935ce34588ac85a70af418b82d29a2723bc0fa822504d92d162db8b4499c3120c7d64cdf81521c8a477c60111dd335e30b91f699ab18049464cd18c26405a661c0ef1fdd312e30a8c4a998319cca33470581fe1c1265bc2bf1d9d32d63379380995f0fec0208076995b1d2437b8761000e084a655c0852731328e0299306993f04aca124c9b80be0eda64cc1092805325e97594248eab0a2c3aa47f78fee2eca63bd41718ee143465c4c938bfe18246544c8f8a6a4c1263fc08b012211ea63dc08d012214c25d8cfed1e922ec47b74c798a022ed427f4c5d8cb2196c09140238616035c06c833300452e0e2b9839f0b25025e07780968b6b16d43344af997062be262bc1ad1d1d31562248094989715d40ff8594988f509c11f4c4182de04cc0cd4c3d9e322ebc01b4c33806e05b4acc4c2f844e4992615c53f1ce1309e15b8bd498231a349874c01811a023c9654bdfa2ce3efc87d4899913245a47e0824921f92f2e0488bca97bb06d417f4bd797ae45c47e9824722252f5e5eb824304923f125ebcfb1048a44125eac31905c92f4e9fa8094924705bc49148fd91fa14ba5e6c0471c01050e33281e502852f2e1b4803696d32da4602850b18212da62848b68978f549404a4bbf8c06542a5c1d5690a1a2e0a373c6e705892eee3399194976b126c1ef4bb386320cea5d8c3e71ea92ebe26f816f175e20242984baf8a5614b4222816f25692e1e32d93412b252e0e5d78bb30a122ed2587c03f02592afe55f8b0e96fb0c645c54b7986322e625bac03d00ed2dae5a594a714552da62868c0096bf313c18c8c1696b306d42814b5581a6344a5a8c3ed080e3cb256bcadb0a122b5a583c05b1ae52b7e56f8b070a0e2bd225dc49109752d2e18d831f147d2d1614a821c96431b0c3648683184e0c646334b0f97fa0c7c5d64b0b833606dc98a4b03815211e257fc6731ca92be6ae08bce95ef14245c74af395e630dc627850718c12bce615850b0a1230ba573c2c306d90bde03682f695cb2fc418f8ba0957f0c6c18c8b9a9557316429a8c609517046c08e866892d3070ca1f4965856e0ad45c9495b8a8e14b2494c9292891248e26f852c921b0c6450948cf96260c7c59248c98a664faa40ac3271c311efe26e8444887711e46fe843b25551bfe1c394fc8dbf1a342de461b8492186a34cc3d9084917be0fc8a0289c71ff49bc44c9838e00a21c2c5331f2d0ca65aa8385169509469ab86c483e353843df41378d121b2c2f0869c81370c6c98c402984a2026c01481f119b22c04302813719b60ca433382b30cb62de45ed92f7024a13242788cb4899319b428584e318fe42c44018cd68653026c01481f119b22c0409b8cdb06522de45ed8605085b133ca87432984a2026c01481f119b22c04302813719b619b41858cb50a1631fc5bc880d10622164407958319ae1a341ec8bdb0cda203441b877710560ad4a1792f70b8e138c19485610b82083c36f94d52b75094604d802903e233645808605026e012466d41f1813604dc01481f119ca0944284876d19790946014809b03e204dc672866d12c243120f8c1c503e2026c014825111921db4336842d0c0a538c5788ac115f214242638e330bde233a128c76d03e2026c014830b0dfe10b43028af115822be428484c70a6a0942216c66d101a012442c850917923124a968cac84a32c3c92541f18052026c09b8b0b170a19cc30281f10cce0acc5f38251199e14d44b44251813600a409b8251061605c4797895b0a62151442c951b121907c6216809b026e00a45858b850ce6181418581f1199e14d44068831108e216440792f1124510b604d813700522c2c5c286730c0a31942168be70d0a0c6c464953b199d10b604d8137005231945858b850ce6181437f8ccf0a6a203442c8deb17cd026e34c809b16fa04dc67080292a91026e21686671cbe259440a82510d322a2c30084c915de2afc57b8681098e026a545c965102a1a64264842d0cce05c4298842b1e5e14cc12885650c021a6455f86812509132630084c92a562f1a4b2c699143d205658182508d3310b43338e5f0d32094440a850916d623145e6952b15e52056128802912c22b9a34cc76d12ca205434c850914061804aa3469992ca205421682b30d322a2c4fd46998c021a624b2c76d102a) (ReplayFast.packedGroup 6 0x43ce87982d8a54f0e9c880526f875a31fa862c67d10a93c56336955280f303dc03c4efba18a37aa4b9c3a71a0d23f635380db01ae024404688fc9133022c04786b50d6e09ca449c3071801222e33792a69113185c9374885a71216f2440c5ff12e50d96305836490d3026423047f7856e1fda16cc8b105b2036406b85c710d2222c199808f011a0c14180865b1e2921a616c888911260af418b886903ea224c373888490d3036416c80d705ba0cac4498889062e0334157889911012116929944885b321a406b80d90b8e023c0468efb05b2211275cd3b311fd3ade3098f27074631fa75aceb726823ad41218eb8a68309141238efc9133022c0478898a67b187c2df53399eee15fc7c14f158d6e1a7277dc08f011a0c1c1804eb79d6e3bec1248f149d5b184c7565333806a00cc16153258c26164a98cc3ad283e3342958c60310194aa61398275255239b294cc03309ba14c47df852aa50311f423c8379085642d28f8c615076647c207ec27301fa02b2931c57503fe33428c8c5ff2a3d094618c8251176544a615d8127058d399618c889b91362eca44ecd27113a3a82419d461106527b61f783fb13d92ace095897893db4a04745489d87de3a2a194cab3024a192c3288329113a05549c18e4c913b27b444e83291b1719dc32586750ca24a642804c4981ea03cc710489d82a6227455986751a4e362c714803d01e63992194cab31192054c9518d27007a2acc33a8329119222746c58c491d4203d4732c0770de24e449198e6506820b6a624c64b0ca213fc280849b27dd27b633a834f05b522761948ab30c9619441f0850109fe126c4648153113a349c20293ef1d41257e9e785bc842b075c10a48c98cee19d42f68e4c913b19dc33a91288653192c32884ff0a66140424d83292322073c0df81d1156619dc33c88c9113a27b4624895f179127b655981d1037e073c8c883290c96194427f8501093614cc464889d24c62acc0e881bf039e071c8c883290c96194427f8501093614cc464889d0cea19e42a586770a22313c4f687d112be049c9c881471b164a642f6489d8cea19e454292b10ca61aec33c889d14a603a49f483150632290c979c23105f92326325865109fe0ca40e38ab311924bca774c6811dd2533a194c1cf03a22acc092867505b60554726864b0d72194428084ff082a156478b807f00aa38d423e84e506514c3e3d783ce9bf701846fd83baa5ff54dc54852f3825619d44c652ed8c8a0b12958d2b10cf2280a975c6770cea179a958c6770cf2541a957c4110bd94a8e33b86750bd94a763d287d0a5330f642f352638c0e498a946c7af11fd4a1607b82a2a50339e4030919aa4ff09ec716526d83ae417a63acc750256278a933c54b097d492e3d2879aa48b11a41de40f9884a109c07c923d88de37fa91cc40b082239e26d6c0f111fe114c6d65233834a081a911c60723ef158c8064caf81ea32ba8dac60129f90ca633b867906522d9a8d3c0551ad5466e33b86791ad54646325865126f92ace8c8919b0a16142455991910cee19d48d3812b22d9469e33b85d3130d2ace32586510a0219dc0e38a6515220f64559519b8cee19d484886750cee200c8cbcd1d14d9200e3258651100503e607f80f9084d465633b86752121464633b86750cf229fc2e98a8491ef012c47b5187856e089c17451858dbe50cc1ec85eca3071a1418f8854a2ef1b149e193baa2eb453484582cf2369344e14d8d12a2e314c44a4852aa2df08cc1814dd9803e37628b4c6150b291d5624f875497bb06cc5ee516785720b1a114c06701e609e41144027806a00b4013801f061656aa8a9c6a70d7d44165e383690129159e80e805f09dd0e0618f82bd05c50026124801500121d149e3873f198607f430385670702403287ec6130b3542762328057213943ee0478291193143de141821697532fe418f8ba8a1e30d3c08a50e180820d7422a938d219b03b403b50c7852208fa554c5ff1552203c2fa955f0c6e1bba554c85d106218d436246c38a6a494c9788aa90d8543169ab913ca18704242af50bb8ce22032858c02100fd425e1f284e513c142468368a9d0b922a8283cca9d2a4e289a836c5d30b9a2a626f7c1e71bdd417e13d8212a08f14640bc501795d23902803cf5b0fd93fbe336957c9fcb0d8424383ca9fa700ec03b4fc5891a562a7d6c01d1f593f0615e82e49f7f06cc0bb4fb1810e02147cf407983b2090c03c4fad80660ee2573c03500662b9a7cec7a30e0d3e5e029820904063e5630a85929e33041420e84c11e2e12e4246847a9e2715c42ee85949e0707a414693889df3040ca234ee586ee14c429685971da30da440442d780d201ac16b4913852a0882105c0611226082a767c06104150dde331852d0a620ddc4044ec99e061b1a752c49708853a26333865b09fd1f9e29e816526ea1f9a73ac5cd115139560d483211c7d394e26d85008ddb34d49e186ec9c8319b48c24e3f81ee121499d4d138aca20044078d130b0938ce9bf85f49c5f11948664e2b8d961a7270cd2f30a3d38062448485246537f613d8ec89b07360c6e1c5ff0c1229da6c1cd831bfa19cc6e14dfd94a2297452a957914b5370e406885926c637ac51c4d83944a287450c9579144535fe3428f9d260935e6a598ce5195318346544d738356023408493a292df185c15546dd86ba))) (q (ReplayFast.packedGroup 6 0x5d4a9141fd9ee603040d38147821a491a064c15718ba394c003d4d51d66051c2ce80071ee603040198d311a5e08447bc82cf1f023dfc0fe80b9034e067c7c68f7509360d0408f812123163dec0ed821326ee1bc4a4c83e11a1603220fecf73000e08447bc8f7f059e3e040fe81470b3a03040a4821905da3df419f833285db3dcca6a8eb3028e1674060810d292e3624656421985120a3c7be8f7b292e1332108d4f9028d07f687881fd017a031c0a3859d1ee60304086949927ba4af46568f790b6203260648f8e83fb031c7b9810d1a7d051e7b9810d0066051c1ef82111f12104c75981fd018e02f49ee935505d907f6019814707be08447c484131d66102c7c1804107c23dcc08681fd1f1a069c6d241fd84223e240a380071ee60094015814903fa3df4709810b1f024f3c1678f7883fb00cc0a383df04223e242098eb31ee60094015949703fa06947c082cd0ad63e42108cf7304223e3410c81a51f020cd64988f90843300cc0a394d51d6609941ef83e11ee604346da421184ca3dcc0d3848521e207f6019814707be0f847b980c1021a4f7492392bd000623620a3cf730182043423f849b092a123c7c68f871f12069c0448265248d001e7b980c1021a001c23f849b092a123c7c68f871f12069c044826527b1001e00e8211000e3e240a394551d65051e0fe8f7d292e00cc10883df0b3a03047c58147257a1bdc6568f790b6237547c741fd800e3e24012802b0292042c73b4007806608441ef859d018209947c594d51d660cd40a384051efa1c9495e81fd26961bdc7bc8077000e086219acf8b028e4af420286f7066908461f08147257a1bdca6a8eb304223de40fe8f7d066b525ca4c42ed8822102c7c794911f0507f6018828703f90846a6a8eb3028e4af437b872526960f84060821105da3df2108c8e5000e08420a3cf73021a051a176c22f004a00ac0a4951283fb3e442db821c819310247c540c5804a00ac0a480eb04ca03a42498f8881833e440608277006208740fe849d1f0a12647c38361093e3e342498f89018203240868033003a00940158d311a5e16742d68f8f07da0f2c3d3937505da0b74ac98169018a04847ba42ed84ee00c40a4823f1ef60a0419a8f8083fb030413b8025005600c40a480e905da08fc7bd82811f0208740fe932885db00ac13b8025018200cc00e80311a6234bcac984db04370874062c5b30b69030613b8f910c3e3de413f8f7b04ee00c411f8f9109323e1c24e8f8506c2127c7c680250b423e2413f8f7b04f63df41418f8101920314060810d0066007401582dd2b260be41768f750a3605a439687332766086c4328f831abe3ddc0eb86d9007e3acc1bd94d129c916867c88149092616829e4d4b51f0139de7c88d198516500a117c28b1f2107ae2d58f90833b0b3c68c90f6829305247c4819d090a06bc7c6400d850600320cec1491f1209940f58f79033a06ac0d68f731eea08bc7c08085050639da132c0f521e1094e1f180ca829343c40a481ad1f0105267b981eb1ef20b3c0ce81490e4a4d2c0f58f79059e067407193c919fe045c0798f771ef63df41298264aa073b6411f550188c612f2a5cc6f12931525e07990f1a9aa3aca4fec0f3292d07ae7c894b903c207a47bd81eb01a206ac0d68f75060a3e047bf82df21e23dec7bb8f7d04d6090c4fe54fd879a3e0a99cc72728ee0f3a4a2c0f5128949d63e18726a163127430e4df189061f049d9932e8023104c8589274801b069403482cf001a4edc9ec93e700220862006c00b001a37c20fec5ad1f1e035406880d3019a07f4759810529da536c7c441fd83b207d42db8f850b5a3e3c2ce80eb01aa00fc1fa80771b361bcc7c394fd0e7e3df412181fd267218a41b48f8908c61112a7ec10b1f1200fc2ce94f9025a3e12a7cc5b71f214d4e9a98076a9ef069c7b95329a6523dda00ac013002a4f749ac82128f5b1eac3d692bd26964f740088212a9eb10542d8918f07bd53b6037810301d153a60438281276d085e9a982168b4309ec13f8f7d0b423dea8f5d35329310db61b691eaa9cb0f2c2cf8f8ea9bf00fca6c54dd81aa01faa6dc6291ef9536607a8076a9ab054c7bf54d187d63e2aa5ac1a51ee5527e2079366899b021c2664fc588c63f12a4ac52725a15236a808f72a8e34ecc1e7546987e63e2aa33c40d0f61511ea238f4907de484aa23c3e307d23d92a1fc319148550f6a1e8ba7063e2fdaa1ec31b06322e525d4cba906360c645cb4bf589ee13e40f64af7957e2fd418c938106362bda5facae50a122e965d2831f17e90c0e1848302a873313c4ef812b168d50d668692451a2d23ae33b88eaa86700841ef541f8e3e4ee4428541d832e5042a0bd4c51521505603083bc9e1303b4784541180ae0502922c05b0cee19e492253fd80be0502922c36924894fc62848a90a7d30ca475353df865235929d1c46529414e6633a82db1c994e3602d919aa707004c1e44303860606c417e4e9f898e3a7c28e538186320c6c5c948fd8a9223f4074537f823e05da5bec31b16f94df650a950314b14dce081936780aa01fa9b2c3f924493b3e1dd80351d9d4d8600f803507754cf609594b525ed43ce267948c912b102c2c942d985b2171c87980d9005a4e241ec80db01b24cf216cc8950bb20b629abc4a90aa94d162ff934182564bda937c61324dd) (q (ReplayFast.packedGroup 6 0x4bec98242158ee6182c35541eb86f210ac66f415f844e0e020a4c6170051051e33c86be822f19c493440eb8c2e2c0a064c2971a2903162349542818304644b540b98c2e11f200ccc891909005602d8bca800b00143528f90800f034c9c44005800a3e140038015093653dc7c6401580323e240028f8500e653547598015018a3de4a4b814901723e046c68f7b018216749cd93770de237447c540c181723e040038f73034e0cd47c640b9a96a001e0038f7b011e00147c28073029202e407482911f2102e600280eb1f09001e00c8f89000e00147c28015018a3de413d94d51d66525c0338087099a4edc2ce93e1195e3e0c1b380b925de3e4205cd4d51d6600541f080c88033001c0028f8500e600540628f7904f65354759949700ce05242478f9100320b6407482911ef6021c05c93b7099a4f842ce8d6324f63e0a05ccf91000a3e14039848f0292006416c80e9052e4f22003c0b9000e3e2205cc0c11f1a00540628f7904f6525ca6a8eb301723e040028f8500e612047c88f87012215aa003cf9101823e3400a80c51ef209eca4b94d51d6602e47c080051f0a01cc003856a818300540628f7904f6525ca6a8eb301723e040028f8500e6052424284891f123e447c382972749001606080c7000903060628f7901823e2408b801504f65354759949728d21b5208ac48d0229045e2cf8218800b03047c483c1002a03147bc827b29aa3acca4b8f73022e16747c880190b8e0b641fa828d09163e340028f810ad64f2ca0d4005859e43dc3a49377257a1bc495c800511c9045e7c880c11f1200540628f7904f6535475994970032167c1fa88571f0e35247bd91eb273503061e08015018a3de413d94d51d66525c0a4814707de120c7c886d50b3a03047bd808f052203a47b9811710c6057a08bc1a503d63e02060c0c51ef25354759801504f6120ca4b83ef0daa16747c883c1028e045c06041eb834e24c47c6415f80ce54ca08bc0c51ef2021c24194d51d660fbc00a827b292e019ca5a9532818b031414a8f90818b03147c480710432052416c80e909263e42062c01505360314a6d8f8e818b0d240628f85002a052410e8117254103167c885b10292127495040159efa00547c780c502be3de42d88ede82bf3df406280730292057c0758e6c82bf057c7c482651efa03140398215002a3e3c0a48f7b010e09fc9cd934b045e07ac074847f09363e349668f7283d707ac453415f8b423df2062c0150432031208ac4172a01031608a8f85042a05247c483cb1f0e03147bd808f279e3de42d98f7329aa3acc19f815f05060d1219fc1a5068903167c282151f120d040628f79067e3dca062c115002a3e3c0a480c51f210f2e7c28f890906535475983ef04ca045410a8067079616cc7bd82af05123e049e4947129d116ce0a4934f1cd90f2e08a814901224f3c7bc8f85042a3e447b9833f29de3dea19fc48329aa3acc13280671efe0cfc7c093c9059e53a49f38eba869316b47c842619e064c9c1394115842a3e14a6a8eb31a6234bc2d08f891f22389c08a84991f0e36f4a3b86fb079600fc7bb826106923dfa2d0c01504310f2e1f794d8868b0d147c04341822a3e42176c03f059b4a3403b42158b3a0f0c7c84015802a167410a8edf1ef1085600a82d90292167c7c88f8505161baa06fc215004b00fc9a940159efe009400a80df28e90056a6a8eb300e23de400a8f81050602e2012c0251f210a361fa86d4804b0b64a6a8eb3029200941458f8901d212647c3849d1f0a36f4a3b86fb080e0994a6a94991d65086e03f918f286500460828010843300647c8421189320a2ca7641fd89060f8c6ca41479f0a09947c884991f0e5344a6a8eb311fe51dc37d9498822f3e4424c8f87093e3e34a688361011201b4132847f03d23dec13c94f726d903ae24e8f908193525c6bb40b99ee60694a4640199f1e02e400c8f7c818b0a542d692a080333e2ca4b8493003203247bd86f1018a3de414a948e81935354759849329320ffc1f98f831f0a16ac6b840c5a6ee4e6c08b859d1ee60b3c060cdb91f010066a6a8eb3029243ec03980191f0a52643d788ff1f0e35242ce8fc529f902ee1b3946681733edc7bf40159ee60b64a4b8f7d04ca3e240a4821910523e141fa80bd017202ec0608f8d11e201c47bc859f002a1eb41e540c19ee60b64a4b8f7d04ca3e240a4821910523e141fa80bd018a03041e780710b3e3de2062c3f50f5651dc95e86fb0332001403d40c1829203ac1328f8905b2525c73b8f7c804b042c68c4007800e00b400d802f01220b647c38f8f090e3e142d584112605001e0038f8501923dd4012848b090e120c7c68f871f12149c93b4025804a00ac0a480c51f1a086c7c8849f01d20b340038f85028e3de4a68802b004a3e440628f8d0eaa3df4a6a8eb31bfa16747b980c100d2086c0fe82112a6606944988f80843708647c881471ef23dcc060810d052e0a447c08f7b034a0b3c6b34219a92e08bc7be414784320a347bd808701820a1c7be94971ee60a4c7c081a5028d08660648f750242047c0188d311a5e086c7c841fd804a00ac0a480eb04ca03a42488f88818b3e440fe8f7d1ee6069c060810d05160314923821181923dd40198031010e02247bd82111f0d07f6a4b80c91eea00cc0188f9103fa021c0448f7b1f0e0a44108c499047e) (ReplayFast.packedGroup 6 0x308e30385ff1ee5303685586011539256e26b912f12b6074a5fdccd51d2d2e7e64b955a93a330341888309061a2e7c4e88c2317f530e609593e29847308c60ac5ff182a2892611c5ff27c628925fdc5ff17f527465cf8c23061a0c4460686090d7a3e247c5831f18722ce44e88f87025614cc10cc21928493e2e6068309061a0c441968c231f122e7c18f86b71efe3e347c5912105b60f0c8db4f8b981a0c241868311065a308c7c48b9f063e1adc7bf8f8d0e5210fc26b83df1f023e2a7bdcf7b0a553e3618686b70d1a42dc7c585dd0d393e2e16d8af323613e265cf8c2b0d7a308c18b8f870a66234a7c3c4d71ce214ac0ab93d509fe4a9428181f506de12549608f858b3210342ca4b9f973e30ae2ff8a24973f0c24514830d173e17fc5d54b9f8632135c732833b02ae1e342969253173d26f62ff89bc973f14cc36449b7973e2edc58b89b718562e327bfc43f064a14fc2af84b31ef5308e606831106120c346114c15939604ac60a4c358a6652ba611c6070bfe318c84c8c2313ea32f4615c12b0fed304e60980e11391303626b831106120c3435d86b10d6e3dfc6068e1118561a2c9b78d07203a206c7c083af024a45c442984690566046c84c8def17960b1c76c876b04d61e3c14d86070bfe308ca2b8c6298570c3416d8c0d061a0c2418886091efe3e0c1968e1109ae090480e84ef1856521c09284691f0a50f43008a25186a2a5455f867d0a1a41c48099480986b2df461a4f85a36246bc7eb814d1e5210147844f8389ae45c480e423f847e09aa606d055024a3dfc30483091f06302c3008c0c9f0718247c1830d0c0e1fdc61f4f8396b618045124f818d1614027bfc4d706220c244b990db073e0eb480e917110123dea06ec0dd26d53df66ff826a9ef7135c27e4f798cb614027bbc97309ae1a2c683901d10360e7c8b885dd09fa2ed428048d591aa4e9a7bac31915f93dce4fa8a2519b23394a628cbc9eab342c2804f5386120b847384c2b85c230aa171cfc105c636649ac939a9e8704d409e803691e7182c4794d1582123452644c68319113c7633c90f2887f10fc94c45f78bfe17da114c08704512ebe0188bae812f068404b4f11890e4e7a778c40729bd094e2418252842302441084ee7811654a275dc03b219938be2468e2e925f1264a77407180e224ba011c02f004516ce0cb85b28b6b063c2da4eb381063ec274ec4cf0acd39de32a865d0786170424e86a725a24fe404a4e5381fe48f2651c06f19452c869d58b209c9f0afcad44c33861630ca492c6011249389e3399172961b17fc5864e018bfe557a6cbc36f29fd32de0f48cb6975f00745d746c18c021b02663c0f31b35008e00d802295a318045684cc5a826081a60ccc19203a053c8d84c198a660b443b684cf0a0613fc346868b1c4e11349c9877b09de40741d790bd029a1d7493e8367024a053c2958e01258216d406a80e51bba365c0e88e4f183215349004c19998e33145b78ccb1832172ca154d9783a63ca484291af2196152c07a8405095a49d46cb4e27a03a05343b6814f1c4d393e18395989c4f14cc26785031c4e528473e4e278b6614cc28185b5250e37748658f29210a46b47eb8d97091203b439392bd0f161bdc29e8fd30a9a0ffc8d7927d2351384e336867316ed37262058dc88e631cc4a14903a9bab133c3b6852b02f10dc607d83709ba3017498343b980b60da423483b89b731234a804db58a4e4aaa6d2c2911c9d0d161a2944707e60fac1f28f46868b0d146d283ff07ee3d4a6d2d209080a3d0a1a2c3452415365614982209b1300a430b92d29acf15ec2f34d638d124f0499f93d7052a3c721d4c13d075213ca6afc6092b3d1bbe37793629a930e5c277436386c61a4a69fc57119a134c686d8fc51cf934be30b8e609a33182c4154d1589260322671c4cf1e2213ba66ad44117650d161a292248e7f178467e42bba18612f42af41fb8c2610fc1ce847a824f124c260400983ae01ac124804501061d1400493c70e7e1b5c3a78cc303f60aec304812725ed32b63468500991315a42d34c858c0e276262ec579047d138e30384e319a90936126862a9607134429f832506d213f2530d333017d0b2615b82c894030cb48d842378ac608da4b5c6711d3924c6267901d09de017c1dc83670a01244e34088f18cda50ea46cc67111b122de5018509116e283c47885e1140123c64788a0a91b3203480c885911b123c62e38a010bc6282430386711b0a207c42c862b11b315349b148b78a0e280a453c047071a3e7404e45858ce620c435588010ee64bb42c2480b856e202a431c80d0f1e2eca42bce1117dd1bfe30086fe905316b44894827874643f2410c5cb0cfe4f323a0d30d0c8f2164172c77f0fb6191c17247338e661d0453a47ad812609145ef4749806200d4ad38ead07751d0677387330706299a399ca611dcd1cb69e18cd481631224058472580ba01640cd432b835a074c069832a8dd7175445b46d99f9e4c4236ac11902f116d608c81ab02f116ce07d85a180ae02b200ccce3003113363048e4088ff18044134237871208da1e5c4d907b614021d0c09100e20a54a6443498122125c3a04345a88e0fec7aa43418c2e12f219fc4311fd6148219ac6070b92158c31588210b050a3630894c684ff17fcad04265874213d2117c6150b31089e32c8ef08433)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x407418f9061287240ca015c31f236100161848237062206fc0bd800521a20c24186832d000a0c2411b8311037e05ec01582552182436414082631d663e9c1868d9d029e054c877901520b2140c6ee8ef5246601a496880ed274201c4872402b861208dc18881bf02f60014864830d065a436401590d080e312249db402b829e054c80a90591dea11cc9aa9232800b025c00286b70ab2430c2a58237061a0904281848f25a200ac12a826304ba0abc13b811300e2104c98f87230575044e38e91fa80e3055c6ee825b164207640388d99214e3e6c77080ed074101c638f872727721e2c42880712405025e00285590a9608dc186850325a20f1c015d1a32332025c84040058d6e15640df90c314ce152c11b8309061a0014281802b25a20cc414b923480570b44281848f2512096c01590a70346122403887eb045221c2015c2d10a06123c944825b04f208dc1888241033e366438f8727257a4ee43c580710056044c1148f6d02a6477a089c433248208b468a815d10f500ae6cc871f26ea067c08981652482345400d802b129623340a0812b20a1096e8bd9077012f068c4fe40058ab2152c11b831104820014473825b04ce025c0d0871d16421d4c8bd89fd20ed2c86898906513fb146c24494131b311d4e0ec88510ea64f849d089fd1b3221c6770815321111c768bc912d213e0764a0f8d98812f480c8fd81a30a36122429e87e92742366484740058ab2152c11b80052406068c84785031b324b4439391fb0f1601c628d84890a79001635b8559037e430c00280ef00e2025c844827d195612248ef409780e2156411b850325a2474a038c0ef04fa068435b8559037e430c2a58237029e054c281848f00e2025c1d092d1213e3d7c438915e812f429c7b68d3922c901c6077827d03420a6c038826b03c22d149689235074241448bd8183012d0e86042851b09121c3c65580671dc1001613e8ffb1fbe053c0a980051f363b046cc80f3257a32ac37b84890e3a3fd47ff83a11f79259618c896494cf1adc4e8c55919c5259618f89b2901703b4702475f899e49f427745cba69a418a252c431167108de35b8309046e0c4429f83251efe52842814237861a0c2411b89d10482202c33d868d094a1d7c4b285cb14cd2c76a8789b08b9719b485c8d571c822ea45be85cb12e650f2533c241061a0c244e88237101612943af866d0cf6299c5928b13063e4f1482a85331ea5299e26b8a6715ef543c5c4496584820c3418489d1046e12943af896504820c3418489d1046e202c252875f0d1a2c724b2c4d714ce543c5c9475f957e0cb428c896515ee355c94d82b70ebd2bde6ab8b4692cb19cc5a38b2318323bea252c80b0cf608dc186830913a209044b28bbb16422034423878f27a62dec57b93c50a6639c40ab84a5284601242848bf096432eec5908b7b9aae2bde55f8af700912c865a380490a122cea4b2c309046e202c346896516fe2c765bd8b2f1cea2c724b2c30912ca0c444e888d994fa4d044c2480b89ae2f542968237061a0c244e88241186a23645908b5f1646202c5cd4b5f8a663bea590d29b168e299e339882b25d2514482a48d989ae14b411b830d062227441208bbb10564ba446c8a6725352366186830913a208dc2998bbb11b22d7c4ac48d9861a0c2418884d713a208dc29988d91eaa2eec40688590a0e3dcc6038fb316413dce5dd8f729eab2eec41592e919762dfc6108c9f13e523665dd88d91eaa3dce18c89589eab2eec4158cd5a5d2299a62dc1230ba130d633e866d09ae2f54296853313a234ca5eac9d1136e2f542998fee9863024c14d826a97ab0c2418889b7129214cc0ab8237061a274482a8bd491b3308446c8b3497ab2eec406882b108e213442c92e927a61cec5ea89cd166a556c60b4bd594ce0c64a298bd494cf50e4a128b46936f135c27f44a5894a2e6c31dcabf28451296a05913d253510fe18b8fc0833b06940ce4237846e0dde34584d70a7e13fa11bc309062210fc4e8830d046e284c18683090622274421f823706ee19cc18883090d6e30c44e886ab0f2e0c345f8913d171d0dde35b8c31046e25ec09595390ce61aac42693410ee61f3415a82cb267a26dc0c381f506f20e240ab8377290508de35b8c3114ce08dc18c8bb31aae1e3c3c686350c761dfc92986c7186a2f5211bcb39167e2cec33888311002129459b91210f96206c5a08b430b8e08da252d0bb0fe21294283855494cf299c618c68b09ae341c80e881b1eee3e048b88931092a0f646b84a67856e19cc53393410d561e5c5d98a5294cf19cc3558797176625f221fc6b7087e206a46cc67321051ca63388673167510fe18683090622274446c86bb0d621adc66a85dd09ae1a2c21f87291ee6151c6188f0f08563dfc2998a67144a222c5104c31a6fe3d52533c5c70ce6299c52e8c310aca293c7c38a569863316c8498c3094cf171c3398f7b1522299c25592fc9f0f12ac7194f7b8ce63dec6ab831914953dee2b28f7b148e0c649a34f7b8ce6355c84192fd236a0c641fb8a409ee7135c7bd4cd591b21ca421f868b09ae0f7c2804cb58ce219cc50d48d98d16135c35b87cb10363dfc65a842b263a206c2e387cb2242384466a8a9f15362a0c46c8a9499ab54144458a98996b1ca426b8cd50a01236646c8cb499ab1af46b8841108e90dde35e83770b31) (ReplayFast.packedGroup 6 0x1f2497887f90f2a15bc5d98b3b0a6a154429085530a1a1144584456f8a12418a0adc005062226a40ad850d0a1226844d28d0712e626ac70889a306f2133ca528fb31359056e1888237134e00144d48309133a0c340ad42e9a63e3c62171c1010db5056e2b7899e80e30bac00282370622056c18682e305d201c4089cb6f0a122d8a038ca1f0a122cec4d28319022601c2174c30d000a056c17182e917f62cfa174c15b05c608dc18682e917f62cf2174c30d046e0b8c0ad82eb05d20c44363899f02ba4b1c78d46c78ade0b8a174cb630ade2cea114c2e904523aaa0adc15b06220c3436386ff825625f2363c125203a0c340ad8a528be3181c5e4415b85c608dc092901d0d8e17c4336812b02b614722efc5df27ad1b1e2f8812b024a407431dc5ff150517c62f88125203a0c442f98509130117ce0028311130917c65fd82e28baf15c4117456f8a6a3dd228ed5531f261aac57f829b03ea1cf4112826b01260622219c6270aa90b8e092901d061210cc171866d0a3a495c598451d861210cc0028b2f05c619b428e882b04de20e425484ab25262ca459390b7166514761848311182910ce1848311086604ac4bd44738bfe272a219c30914850b8e1848311000a049480e8a430a12271c0958b2e84a304944e08b25025640745f8415b82ba29ea089cb650a6a2d8a002c15b05aa0012015cb3500562732002c15b062208dc002811304a20c24514425186320944299847305c623544df8bd902ba10cc61342e3863211cc092901d05c511ce58d899b00e22c8a171c51d137e22849d3425186320b8c092901d08e6147412889be8a3b04ac5e2851182ba3992239c125203a2eec35b8b231632142c58a928b25b22c5a171c3190fee2c6c4cd8b23262219f483e8734822744d42e3868b02b608dc18883090d6e044c299855f19c6140c20884ff09b235042ee847305ab0c6c19d88450f190b4e16982e305a911ce2398bb30f1e144458c9099217514465188a3304c625e2239cb11171e2e645c58b950ce61bfa089cf57022608ae0a7901c82270c240ad868f000a152c188824102260c6c6f5868526be216442d877f0ef211cc15e82d32492502c6bf827b03b6366438f872727721f5c1158511094b17fc85d44739bd621643b58a4312f60384509411382b60c24a53811288671e0c3c287e110c24c2428f411382b6044c98043c796be0b421d0c6b7091e4c4a1c0ca2702562a12198c15d196604ac5bb42518cfa0942179c3190fee0cec3c7878d0e6e494c98682bb96ee4c444d742af8bfe4062140c5d31a9d09563038609181508b62e393ea82b70c34184815b04aa0aec1888237045a40740928241055e0b1c3b4877327a6210417982810662277a179d42f25350aee15a82b717110abe12a8309061a0abc15d82b517110aee186830902b608b412082af25364074092825525ee0aec5fb85d70c1a215c5f642af861a0c2411b815b203a04941168255284a1da49e982af05e60cc662c815d0c750bce0ad901d024a0c3412a82b725ee0aec1798e110662183452843318c1230fa179d51d14b10aee16c85c7061a056c683901d12e6312c1cf891d1e850abe188830d12f90a0633e93f284cf2ed49e54255861a056c1168b4704aa17642e98b3712e62d0212ace41099a181c59c9393168108b680e8219829e3d5a0adc30d14a60c341848311046e00140ad822d0ce21adc2af84a10d761ac410c868b226a171c2818e89082202fc6a085dd04aa099c1318a3e84cf321480c42558ce228945a086ff166d08661868309062208dc002815b045a090412a821904ce4a6c5a3943926221ce49748c9e84cf142c5f68b3704c705740958b9e84ab0c341848311046e00140ad822d0d6e0904945825484bb312c571425b8822225212ac6b70abe1af428192a50822102c1ec85930ce21adc2af84a11af62134418873b0fc21ba412d825513be55bc4ed425582ba095212dd29b2ade2fe212ad55b1c461294512422d8d6e157c4ea8bf3167a0adc12a8c590a1630b4945822c84ab04ac5f9868b226a3d5c0a78153065a2e8c64f850309fe0c7c3b88411098a3b2c3e68c2d07fe13aa116cc3b0c124d02114c5f1189908664ef850b139d05ee2ff8c6882b708dc184853306220c340ad89c117122fc40a286852779056e0bd815b16262e8c5d0812b02ba131c2b7942482b7294c18f815b167a04ac10c415b82ba131c0ad417b92ca27544d9899f13a619cc2638685057a1b1c76488590efe1f6c1c0851d0be627720adce191f8105165c480e1164901c60ae8740805704ac60b40058d6e00140e7855f0a8214cc1848237062206fc0bd830d04820cb401591351eae053c0a9901d00e205140ad90151daa402c8258d99257a1bdc6709053195e40fc2d58d712071056e77d8159962226c40958b8e828b14cc18c8bb30f1a044e92986c880e305ec038811313662c4c5d18ba10256172a089c31f21b247f48198f3f007a03d418f82bd028a35fa04bc0610b1e35f2038c17b17e227044808905164a2fcc09580e9202a3b54805904b1d3e09dc0ad81591c1500ae35b81bf065a157c299817b0056025c4e08b89164a4a6c15a868100e22bf204bcefb05e62e6a015c02b11a600ac7ba8319137e2f640ae90d8805700ac5d689b3162619f457e82b700e341c4092812b203a2b92015c02b029e)) (q (ReplayFast.packedGroup 6 0x45c0bd818703be027c5218113028a061c28881de813f098c09584c70ce608a43b887730ed61cec3e686ab0f1e0634aad906309d60cf40778507008e1164783809f1e121c049d08d99029e054c763422982563f2c51441df830e0c4435b86b10d760c2401581170226077c4c08979056a131c4bf898922421a1c15d898683bf1adc0a283110d621aec184802b022e25ec4c08979062e49e40bd8507030e131c1f086b710360c44184802b022619cc3e3880d06a20de42f484730ed619cc15b8d0303ea08bc2b0882d137a1a1c2ff89f6830f08dc18889830d6e1ac435d83090056045c11b8a7b028a08dc1848113148a327c3b5878f03be0cea0bdc237000a0c44184802b028a044c54386b70d621aec08b8a47130a29f40adc15d02b6327a0a2c005061a295c0a28237061a29520a2c30d00e205140c38c4f099e00ac63381130ce605ec63285c91e76488a0bdc30d00e200ac0a28187189e319c089867312e630dc2e784ab02f640620c3c6b70d621aec18683090056051408b8a52828b131c1868311022600ac18486b7028a141c0c3822904c625f2114cbf917da44845c48bf7056a1a1c15d418789c201c4002823706220c34120929b13be0574555858719aa1f720a2c30d06120c4408981450dfe172a0a2c9c104a205143e79062822700ac002823706220c2418686bb0d621adc089811704522cec59e8b43167e2c940c384c716260af434382bb1682448459b84ab0a0e0b94a2d858685cb14d459e42bb8c0e42ba114c309046e08a415d4117822e206a114ca11143a284c0ae8228822f1a2c2678d071f02045c573840d17690b263378d8485770c444bb4187967a267c0ae8b24822f1a2c26784fe8227001411b831100e20c2435e8113166a26bc5bb815d16fe061c3f88553094212ac2548b5316c238445b684c7022e4a5c30380931d262e120c3cb35135e2ddc0ae87370fb60aec2c38125203a2db2089c00500e208dc5bb853516fd00ae0388005046e061c0158b7f16ee14d40388187061200ac59a8113046e2ddc0ae830d168e0b24172927885932cd418c8b46805700140388311046e061c089830d0d7a0904339802b253631640ae84332872313c2638aab0b0e1f743f092e90f920b2483184eb03ea2bcc2ef884d0b023192219c30d00e2061c120802b2536044c11b8c5902ba001463084330c0e18246329393188510ce33986c3108d0cc69f18b9a84ab3f2c97c843e805700ac038818706121fdc526402b80e20c4411b818702260c24175802b066239920e5d01d1975061e21982550226072c186818708a20494095901d14a51146a1287710e764c420c3c1cb022610cc0ae825508a2325c0c34451824a407412a81130256072c219815d0ce611442ee851d045217c2228c6b7103510ce0028309148e1adc346869d0bba09540e587cb061219cc5248a410c0e12ac29a92fc84ab0c2412a8a1285e7177440d4255861a044c0e58a1502ba2844114c3170efa10fa0e5c237061a295435b82370612072c40d85dd151219cc3038a451aae077e18b8a3283971adc596881b1636177418b8b710c0e19bc6ab4113862200144c2831112ee044c18880711319044e35b830906221f2c40d85dd12f60adc4bf89870c0e1bac97b82eb1301037634093f280e3044c06e807128561764089807101ba1fdc0e5811300e2037411b94250ee21cec15b92f706220c3430389d92622314a0e5c237061a0c440e5811301ba0adc03892f703be133c4b995450c1230a20efd4bb284a1da49e992f1056e4bdc62289d302ba08a20e5c1cb000a0c3452b41cb800a037411b81cb0be6057454341cb822601c406e942502b71da49e98c2681bb001406e8309148d037618480dd00e2044c0e5815b0a12290a0e5c0dd0612044c038830d29762fc206ec309022601c418680dd039641045c441cb899e14345f68e1112e62fbc5fb860d15ed037626783090622044c03880dd039614344e18e1112e627144e4860d1639072e74b88370ed60b1c15a89b081bb044c03880dd02b7056c19e944b0f1e19049a8415ba39618948e58697107e1fd421940dd8612044c28680dd120e072c70889730536242c48a860d1e290376184850d022601c433680dd05364b7419e878f0f221dac41c82c70596190440686930afa2e2c708897318164ac452540dd8612143400280dd022601c4336815b06761e3c3c8876b10723f2c16382cb0c82355c349857d171625cca4141cb8612023c04582d9120e09ac708897303ea242c48a860d0b09056e26784ef06f24074184811300e20c340ad818d012609543468b7d12e6072ca1e950f03be2e5a12ac13506121aec3588ae71ba23d0c76c826a83970c24708897304a9056e39c953925d220e47e582c705962e2c32089730d2615f4a41411380e219b4002823706120c3435d86b102b6044c5978b25117e2cb446082f31656133c80e813509de0de40e5850d164e38444b9839716522cc47a1860d294a20343558b330f1e1cf4346833d031a374476c8c30839711440e58b1088a30c6c58842f38a121fcc82d4113800a287c11b8311061a1a3c0388451167a044c2a8853305e515462678b1b062e072c19d850d0f2213fc5a688390d1a089c5b994ab16e1044e11b830d08a22cf4002811317f51146186807102b6057433693110db21ce439a873d0e76) (q (ReplayFast.packedGroup 6 0xa36218828c94974fd4882415d952a292c4c5815d151917462e885bc95df1a3c1404ae786ca27e2571c31120e52b7e1ce932495b317345344ab1875a4c922cbc1f50b2d048e099812295571b3c9734a938c2a4a3a534c5ff0c12329a4e0c4d51381299e2e68a8094934ba4336882a948b173451145978b2e198c27749c78b9a271c5494a438c2a09724fbc5cd13ee2a4a520c0d301ce12fa4edc5d914d126c635281268caf00741d9865713b526865538b4923f2268232bc5c7170619dc16c85930cc6197432b89b093bb0e9c4ee49fd836236424fbca231312531454049dd8b8e2e0c16c85930cc615d436c49db85b2171c2cd8595076624720a1c665028527661d690f92a89050e0a1859493ab0b8c0aa42678ae6099a4e9c0d501ca074a4d5cab1135525ae095896a93973b6413649c78a122a024a8c951092e27162689170938719e435384d10cd10e6e1d784f109de0e6c49043af89a6135449083af09e915de2bc86630aee270649084f08a2309b42888270937b538c51249b399222a0a4d8c94b09e5048e0b78122935b17fc54d49a9990212a46374969850225a24d3c4a923f1269640a890a92d325a472046478c4a55920aec31f191e14d40ae8646934714cc67144fd8a0613f41ed90bc933f1a1442a499d84e2079c288423d9db208f24cdc66f201925fe6018b8b12fe2c9a4c1caa715b225fe268950e8fb31f64291497b899e176a4b4c6070bfe321a4b2c0d325211e0e3c1896508a6113c7ec4965a376115c7ed47839fba474422a91bc862f0c4418b47098e1209b2039c0730f0517c603985f0886701cc219456f80e615ba26fc07309bd17ce03985f28db301cc36c478b80e61e2a4a5c0731ba124860398f4284ab01cc12a425d80e609721a4c07306911d2603987488ba301cc2e845db80e6176a00ac07300290db6039836c819301cc064491d80e639fa47ec07311f924560399322921701ccad5490780e63262482c0731ae51d560398754920301cc61e48f380e630ca473c07312d123860398bca902b01cc40a47c580e61f1246ac0732b25234e0399598919b01cc49048c780e63ab21ccc073073123060399288917f01cc73648ad80e63632452c0731c3d06ee03981ba914301cc470456b80e615aa074c07301d1226e0399258806f01cc01b44d580e6135244bc073249d2256218888a86730ce4112829b22a118fe775863f2a3d223e5b48c06862f185c054827285a71ba43038d130c590af615e83170d020b4a443c431216921ee3038afe90e3487c908851b21bd2186185902a8d3f3b1434f88f28497092c6af44dd80e63494797823309b9215e1cd84ee878f041c8b54073878e4bd4039482d86b60e32039c8ad00e620b23fcc67d0ff121463338f7885a3180c834422d8a32110a039c07305a24f2c299822c90834f2c2e0483f8cee1854941482d914a01cc28185331e0913362e684cc8ff3181c2e988f081bb0ad406e47f7862202a43f9c61704e91fae188861528990f1e44383c7111d1f764178eba8f9f18342b188c68e97158c3a547c78bfe18aa116c22d2835160e2b185c90b05058e02f81628687199432d86610cce17041a18b048f2b12ac2548bfe8f2307d4413478d8bc60e9c34e86b522011e2e33b86a92b0e4c8a3c1c679151613b46e8477d8aea07842ca475380a201fa3a0d2ff143d15be046919284370a04726406f8436001c037877502a633f414085b723cd0aee5be8a4e85030a048cb421d95be0aec501406f8436001c02a840f06ce01bc03f80d502a21d041ef406f881e01541b3821b000e01bc2b783df01b6039c10e8749029a40722dcc2431f5515be20780550436001c03794dd06ce15bc2dc85b72336133c3a081350ea607b401b82d923cd1d4e9ad91048e8340742b74739800a09d22b7c3bb076e184c9eb400780a607842b7800687cf0f9c9b24723a43648b41f192368e3b020c0448fa48dff4ce49ee46eb86120bf236fc29f12e917c626a84f28adf3b342b785f11d991b667a184f28d8f139402583908be3014c2f844df8d4e19a426ec4df09ba00da2b7c56f03c21a5e02982090ae23e5a2f9c66318b517c60f0937a8adf106c2b745cb835a074a2beca0f053e297a2b7c40f03c201bc766924f1f65158602982088aa31c84073810a8a4b06bc2af451d9b0e4ff42cc451180b20822239c6732ab111462f188488247137c091421b882a53d42d880350436034c10e443fa54a1b7a219c08f112d0d461f78dfc8677034407284c08663440c7d7824522210b9618382fc84cf099c95242bb8a16142456d4007800e01fa131c68b0bcd0956196959306d5094695f8d988217042c2604237916e2bba114ca35147a142451841df9e2254c447f41cb9aa234d20c3c525129213c20bdc65b0cca16f20adc0a90c2e51ea0a2c49925c1044e3048846813f55143318cd08057055c44d400580560c44038898d000a01c411b802b028a044c184809f1842056c0bd8125039505ee665815d04aa2f820adc15b1995027e038823700562a3c04f815d00e200ac1848a4c813f044c04f8071046e00ac184955b0e721cd497492f11e36327c60f409f813e05ec80e8125061200ac03881450662044a0bdc02b00e208dc54781130a22051204fc14500e208dc0158113061232cc2888c1680570514089802b06121aec35886b70482) (ReplayFast.packedGroup 6 0x3c5222eca031d8a294a0b9c15f076642dc6e1866d0b8e25e4518908702e50ece2e98a7f130e28dc4d682ba84bb09741d98a4484bb09742e6815f0b8e0ecc22e8e1114d205f222ed06d0767057c1c2825c854310c4412425d84ba0a8412e8aa5143d0a8651283b3142109764fb82a102be42dc12e42a193ee0974008815f0b8e370c15082b52aaa23441c5837911b219b428489811406269c53742a19b861a3c3368a35145e25e41148a31095234b44b58533098a534a12ec5d30a9d05f61d382a1147105ce2398a49267900460b9815f04ba0e8c2e393250aea209c30980110cae05cc0af825d096605f212ec17304ba10be4b9815e854319b435582b50ee6165c162425d82e6057c2e3825d085e291212ec5cd00222ba40b984a102be19b42e3842f04ba213441886ab2aaa15b43dd86e90ee6533c15089e713d62654272862f04921182150c0e1150109762e3815f02e610bc12e85cd00222ba425089bb05422fa2217c1dd085a0a54a0342a18cfa19b441886e9109a1f343dd88470fde494c2a585cd0b8e4eac362862f1cce06a413e8471157623b45db82a10132117421784310e1d11c62399341267a07d432283790bee1dd41218ac284bb2904a03825d02e50ece340919084bb057c2e381dd13ed05ce0af81731c220972187c9830ad909760b980110ba62584250866d108e213492987bb04ba289458f8b5b135631cc22e8533086234c45b8425d82e600442e98961094219b42678d072a1e0de418741738d1e45b400885d312c219b442392530b9a057c1d98d2117c500460af883f08e2171c30a92a7002212c425984b70b9a370c0b9838b1502262415d8a3882e7173430a815f0cda0b642e38a23142215c412e9183142620540b9483f88e2004436789d10ba6057c23884b31af61a3c8b6898714fe0aec51b447182be171c2388615071627744fb447182be20fc7088a410d1e501c23890909307049413249698ba64fc453f483f8d1e174c8b6854f94fe505c4c3447187b21a342e3847129ce16fc331865d0e0505f685b89f680e332f466c94c513e900460af868f0b8e05f40088617096627dc4ec9090802305f40af868f0022424430a89dc802305f433e8a450a9e05f434790910c2a171c33b807100220de42c9865d0aae4a92008c15f0d1e05f484886150cee0b6c03885c7107e004420c85931c6e155ca07483f8d1e05f484882db00e21d0c41f454f95b2271ca51417d82be0e140be44b58f5e3f920bec68f02be171c1ec838b02fa12bc25984b5134a308c4b4417d8b8e057c0be838b87b2312c2b8838b085905f60af83d90d1e0b6c2ce824107c219b42e3916d1af6153c2a584b7096226941968b6b13422134355880d23561f343b9883702fa10648d483cd0f561f5428784e529ae520a0bec3d907c21a644c180f91e5210d49fe83251fae05f4814884b0306432a2a7c15f07b21a3403885c71482265ca03899329ce16fc2a78cb7271126962e383431366526c4d249b386120b642e3854f25e603a20bdc6670cb61c0c0bd49a989e2352449043d5884e10a41ea83bc82e70c24019801d1216234c118817301d10d0e3298342934b2c142df8f03060526865b58a0093270f647d986671325265e34782db16d60cb48d889691366142464e8a9493272f742814983a9423f1421246578cae080a4bfc4d71f6518064bf8ac10c022b124bfc6050c1e2f924b4c66d0cfa2dac42a48c59326265a44bccd3112d210634683d910811e2e18389a48eef23145788605197910b634690e687670ad497b8987025629fa1c2c4cf1f650af642388590fde560a0afc15f13b50aee15a934082bf171c0af8aef057a312c30a8b8305b2223a0afc15f0bb20af416c868f162225a433684cf0f160aec5538ab906ca2e720afc2bd0eda057c36782bd1562341c33685d91622211c92982bd0b8e1a3c4b489cf06f20ecc4d0838527550ece15e85d9162210b20afc5d90cda2c44355877315620ecc2ec85c7057a1a3c4b489cf1622057c4c18ad515ba561456d43b383ea533cace415f8bb2171c15e868f12d2273c3368b11108e4f4c2b882d90eea4f5c1bc83b3073e1abc4bf877702bd25fe4f28c6f135247e20afc15f180a2ffcac2897e956317645164aa78cda211ca87925328922cda0a3c617028d1e2e2b8868d099e3a74683839f0f15273e2b88ab0936b03fc138497b8cf225ea4c7cb511e620fd48e3488f924240723bbcb871e390c3e56089b923f22ef215ecaef0ae20af42e3959d0bb245a40fa866d145a29ac9ed94ce857b0af42ec8a62857b2bdc577830f0bb22c444c7859d0cda203435587770f0a071c3478af915e600a415e888e931f19b44c78aa7166e2b5c58a498f8b8e19b44268b090f9a07d43ba8379267a273c4c789b515af0c6c1b2463f8c7e389a524c1f5149118fe0fa863f14930de43ba430f95ee142c5888aef0b8e2bf45168a492b3a53043ba93d70bfa184c1bc830f0a1619b4355882b0ee61e143e4910d024a08e40ab81cd15ae1a3c63b8029230e223a57ecaf715de171cace850b0cda2bf40fa8b09162317fc3058adc961311cc355908d13692bf628585090cda1dd49eb83790bfa1aac41587730f9244340e88c7495ef2bf40fa85d915ee2c24512860500912c260fa939514592bf657785c70eea4f5c2fe83790c7d2bde55c9395154d)))) (q (q (ReplayFast.packedGroup 6 0x309a596c32d01292cae33b8756965319cca0244f989f213dc0f341f1965207c44324b298902113c4274b27a7221e942459383033105860738160929b253499849ad803a26b2221d2c508852c063378b00964b0eb487e4b21a286122c8a54b1d853e282258dcb0310552c5e24b8548878f09cc1e3827489df13bc1cf8920962b03cc9c745cd989600dc10085cc962718542ba81ff0b31135633191f109a92c4678b847693bb33944ee8f6a8c6304ac84c44618f721ba423082490c612c262b48fd0813f027c553442d8c1610b2412c3ad10492c163398a209607182c2ff8a0c960319c43398b6695fb0b646af862d128e0a6c30b8aee88e32bd4095899883d7138c0f5847095ef3bac321899a93cf279c25c4af3944a07e45064af1832209c23e7c66f0f9d299e2b18a668e5b1cb4362482da49620b2577c08f011609c2013c233004d159e333856695cb13544d44adf80aa0eea053c0a724a90e9605383a495bb05b49654adba8c23aea56cd46b26292b5e01a92ba95ab0bac7e54ac581ba2f6a4fbc0050625228e08284bc90af15ec4fb44d389a6215a113c2270f19045e33a811686a3120c1a847238e46228a561c6070b0918363069508958335ec4784abb8ba6282255cc5470a051b6626786d882bf3e0c82a90db06d2057a558c0112ae12abe33690c4954f2a9c4b58844954f1a040088dc311e11a46095905d223e1a424b5c5ff12d52a968248836953f185413a4833a6160382405c83310152a1e0d980e88f1708d43c54a81869211e253fc6cf22a529ee0d38cc494e71f1423e470f8bfe1c3a26fc91d09bd0336047808b019a03648114a0f931a29e404c8a0e93bb3294667843119c917ce33285f28f9f0e243e7424b84964d5a11ccb0b13ba08e2522c60714890dfe305837e94df2abc4154a69853652b2533c66f1b1d2926a2e8e3b0a59169e2b185a6948b182c58049dd80b62772500d381174927dea598ca893eb19bc8fb49ed991a31c42188c7c80f301e431649eb85fa0ccc0d8c2fd03624b2a4f3d48508f527963a483c3157e00624eecb0b015e034498a495181ce51ca391c91312a10f9e1f3951713ba485c1f5920c87cf1c8c1f3921307da482a4eec3f707ca489a2f2c609013503f607e826c8033179400c920693b750fc57249a7a486269a4ecc6cb0d4127465da8e88939f1a0c12649c7aa0609aa05fc0bf0a01262635386af012a44144c449c58bda0a043b1498393062a8a4ddc367258126ce28d8f62932f26cc4cb840907fa100c7a3489797623fb49f288969267043c499820685330f7414c49b3932e26cc1ff83f71ed126ce7a68405242d0a6614c80e8935b00cc1dd49ab8956129c5394997932e26ac1fc83fb1edd26ae7b28401246d269e63884a919052696aa1809526e24cb4a6149a1a29e167c8e74997a436484c2038f48932b017c1dd49938b1e3b3a4c7d0f51f6a091c899415d82ba28ea4c4c47d088d0a5e14b93fe912f3fb47ac46598cc6196444b4987931e3cd48ed83ef2399260e53c8431151d25fe07393d092ef042425f497382de00da4b5c60917811d263a48a3b12d300443e647ad80221eb24a8d4eb179121160088e408e931d244228a5c922b023c04590049217181c66c48458d0200443498845106917c698c83ad24c608042f848ed9c2223665818d06918f1a3c2f548879e2e0dec13a430382760c24600830312410ebe9379263075e551241fc30906070afc11992cb06061b52412c613276a43f23f3c399045d1f362ff8e408f5b05f472047918712221a3a4c0110bfe244a38ec23303b91c3e3038a9a8deb17fc40646df8ae23c7236ec58f27510c5e3fb83c7062d195e139946304e918fe9d488e101d518be2ff882a88bb03b422e42678ae2099a26ed0a109b90c3e016830e85430f8415045cd8a9e231a2c1c6070b05165e0198bae8a9f15cc56f44b7810a1c72259c6a9122912c6345893088e317fc719445d808e1bd221cc1a30fcd10be0168e4e885b19b4aab43b38bba358a1c5c29b0f590c3e00f87488543101c4f6425d81121b72114c68b1b2d0776acb890a82fb181c2ff8be482bf271422280e522762542031c0a700c500461d985cd02fa28e400885c702be17340ee845d02fa1a3c5188a11045218fa0eec17d0ba628da0bec17d00231db4008417d82fa07744b4801102fa174c33689ad101a2164a2481cd14b107760be85d30d1e45b44d6955482fb10bc0af817d216e171c2e6845d076619dc16c866d108e1fbc12e830f085a0f640ee838b052a0d0c0149389003e00c43be81e10d5e1dd42ed837909ae10e42848a8314de0a8453d443994e6281c54a8a47185e2a1a187c15f0b9a117421c417d8b8e057c2e6845d076629140be830e88bb17fc54f90b71b850ece0e38010861f1a040af85c7138e0c3c9ca879115b10c3e4e3951e851b1ad435b826c82e713a4501401182e629140b9897702be05cc347916d216e2894008866d0b8e28641c588d112fe27e41bc828d143905ce0af81730ba6004433685c7076628dc4d68a9b130e15b4a87830f108e213409284c509a229d497887bb09ea2a241bc843129e6496a1d9d025074e0534214417382e6299c2e68989153e28e415a934482e70ecc2b8815f216e097433685c71b8605cc355882b0f2e1dcc3e494cf03ea1dd48b4837903a2117499e897d0dbe) (q (ReplayFast.packedGroup 6 0x1c3623784631f6a1c348a2474b8266450c09d8c9b06d21ed23a1c05f0d0e01fa28ec133228604ec08c92d720ce42cc6cc92bd22921e0c1abc6f707e6338475d914708de3ed20d2c11b1b9a373c1ab413380be04ec6e68dcf1ad604cc9fe811b034a0d5e2b88c10834b1d748a741338276017c1b383b71ad63adc099813b00be0d9c01b81a506ae0c3a0d2d1490d0e025c8a693671e1610245318a650a12212453641858232063c28e413b824a13843a1914722921d2c833875710ca3c2c07a81a502762d3c4f1850f0fa21f549c886f71b323aec0b3915b030906960d29143110e0d9c2768743228e219478580f522921d2c83387571b9a373c2a6914b09362ed496088a72166366495e86f71d76059c7da90f5011613e444748a780be02340c78119119a2522443c8651e161d0c8a390672282436c65786f105ef4e4417b48658e961f1634387528eaf1a1c1fb840522823c2c02f807e834b06943a1914720ce1d5c3c1c14d1e151d5e67092bd05ef36642da90b2834b45243a1914707d6120c1e0868720ae419c28185470a8a03a413b814d1e1603d417b8cab034a42cc89f818f12920c9c897474b899e397c3a187c50eae450c70883e12292451c27086870b423ed43c19141072e106c7858ce10e1a4af43ea91450a1e15348a5874b105b42cc3f6cd9920cd1e0e129804708ae20b23abce1107c2451c2708687082a1034785914121b655ec0208caf250e168437991450f061e743ab47c587c245243a184e10d0e04ec70885a11f6a1f143f687d50dee3aec785840f1a0d1fb655385128f8b2124267914d083e0e9c7d990908e871d0c68347978d0e1f123a1c7430d0e1e5c3e2c48d097d1e5e3cb84191e161d0c3438dc9228645243dad1450e1a16cc7da47b3a53a144a3cbc4b90e871a1c3a19143091e41d468347638492202a3abc35d07191d566cc90b28e874524683846f08c63ed48a2814d1e161c361f986e386c2121c9c28eba85230a4489946dd889a0ed22a7c54f0f351ac6242914f0eaa452a352c457114d1a56a30829c8d0f1a948a7465d8b6a146429388652289195624091448a9f1e94129437b8c5245321abc0bb229d0b7e3149136848b3c246618241048a43d46d2913284b3170c859422f8cde44620fdcd6f1ada1afa0f5c56501524a0425081ea83b71a1c18d935c83470d2445080ea83432c4c62585e32b4d052e2de85c1093a53ba058c319165d019632e8cd702de1854032854f22d2164c1d180b1288611bc78b8ac9181218a43b140b18d6202c403f937301a6052c13840b18d4e2f4ca9184990f650196354861500ca02c40ff858f04b2431c0fd847c81631aa4032816f1eb6364c35886a70cc2197432a865f0c2a1fb41d1839d110e401c0588275065e40843d940b18d52455c48c806b011e1a9c22680c5014611bc12b809517223024564848101ee09ec3d987b10ad62b3467383610162068c60e40658cba335c35886a702de18540328273233a128c062837b065d019635886150b1e08bc03286e3012a50249ad4065814605bca2186150b1e31fc358824108ea1a540328f1702a642dc92e83570db9019635392d1276210ac803893b15923024678939712321ecc24181db093203243da82df0342019236ec6a91e2e42dc2f1874907862afc73446958e1a001c3d9422f84e211f4a1881fb99d21eca0b7c1c501520c4430a81b703f61a549d48479132e0e74117819b062e07fc59f816d02de1e5ca2f80e70b9b513c8a8422f8c2a07ec9d4839d132e04cc3e241fb838e3adc0e281fb0dba07ec0e38eb7189617340fd80a906221854099819b02da05bc32b815b074627540e38eb7038a02a41888615029e066c18b8b3f045e05bc0b6815b07464fbc2a880e7188e454236ec317045f02a4188858f167e31040ad41fb838e071405483110cee00cc2a7839d0ae607ec66f822f091a33a43a187570dba1b423a1c6a91616053c3a146dd838a178c9f786dd062d1f160e28b3f062d1e5e56c81fb12e50cf63cb873d067a29a40c6456789a60c24998856711a50ce633992d8805700ac09294250ed21dac9e9878f06723822015c0a9062200ac0cd43a58ce252da126c6170f8a0e9431f40798d8a217437489250c0e45dc03c824c96cb17fc8c14b5b8d0a0c7ca9d4aaf8ce63f4432292f68c8f28dc18d8647155d2d463878844921f118c9398db91bb20ed47d692c320a91fb633b85990d5e19a23a5c5271d4919fe2e48b4088e319fc3a594aa859f11c455a4297859e00845a686a9006600d43f68b51078639dc14b85ab012a2b34470890e96a300845a687b2921f2b2c1f28c1a8fdb00845a6803516a10b3e0108b4d006a2d6c16788290f650b3e3548033006a24643d98297218e526c3da893b262e1fb416f8b8b059e243a5adcb5116a739dc3d94b51a7120a543d94b4d8d523c5c03f80d5020a4cac4c446a38d121a8a558c5dd22692a6e2ff8ab094eb29d454d8a912b0a2a2258ecb1d14b12d260808372968b30dc18c8c06967f08040ff8036860b2354182438f87c61c043cf93b306b607f41c7859d1acd2cf635a847c8013075c004905e9677140428184d725912cde1398275050a35d259ac6b70d6a0aaca4588bf04e52cc62ee9168932f022c0488478912f265c6a0889694df181c5374b2f8ce617fc554880d108e21649e986c90a36) (ReplayFast.packedGroup 6 0x4524009cbcd0e021c6407884e51b8a004c352413b9e1643d430d9136818b1a1c2348dff0276031426b81910a5904ee2348ed0826742547da80f106d2450c241868720ce140c1a48277195636d485940bd87c20da43438133017a36e48a340bd89420f8400080bd203a01541db413387c21a1c231936701790476041800120361a1c08781a7248e09dc2b7411986d2015420c8f0080fb371403e87148197000480d8111091610e428c92732282030649b84c31b890006833813b2282000408c90b3018205347858041105e0b7a060c11d023600cc0609143027645048a48dcd1b9e0f841fb83fd031d000609d914122921a1c00083e107fe0d5a000c0cb21664524000854b1b321c9c95e87d70dee143c27084670f05032e09d91410196452c0a68f0b0266451c2428184826704cc170813b0b6a436c0a68f0b05ba03048a18687091e15bc0a0827700ae01747da90f51d761bc49f691c50522453a065c133036609a436a91450a3204ec8a080010a9615640a6914703e23c2a060d06701961a1c09981951f6a54f430b83c1027645040008dcd1b9e140c29f8543000a03042ab90b304a2451a0cac3c1000206548a385590a05032e34381330b423ed40ca91470782000406585591641032e8a4813b22820f94000854b019607043d54195a29204ec8a083e5026600042a58483043a03c46f884ac827704ec8a381952286452498f8f0b07e604ec8a3931f1e1604cc7298fb500be3aec37886f727221f540d284e10282046441641a5a2923604000413b832a450c8a481330d0e0fac09d87c127c206948a282451f6a3aec3c1424588d2168209dc195228645241f584830002152c0a68f0b01ea04ec2568fb5089a3aec37b81c18faa2a9c28a41a5a2920fac75c41958f06065409980010382451c2058f5727fa13b4122954503490916205848f0d0e12f20e0c2531f6a00041228453228a024424a914f0d0e02ec8a68629226e0a2c07481c1291509168a484051d761bec3e186f3278e03b4000854b095a12048a7914501220914358913684a745240998e53228e094c78580f5080a097c09d425380be1a1c207807e832b04cc000854b0d0e043408c90672166067c0ca8fb50b42394c8a3825327ba1c9c3e1813b26ce3c2a09dc1331ca6451c34385a1229200042a580f5080a04ea129c3e1081e3c2c07a8358832b419c08c90b306ce06541f0840f0fba3c2a0cad067023242cc0cf811d023604348a48dcd1b9e4f7495e86f7029a3c2c75d84050812063e8a3914d091e342a0c2c1330002152c10e8caf297e213a09dc44d08d219542564133838e000205ed1471e1610148a44047891e50b2000c13307c200040ca9141030a04ec0c08253089a11947da804705ee3c2c209914320ce02f404e87010dfa4e845938d9904b2452a05ec13300020f8409d818104a611340c284651f6a06548a0804705ee3c2c20991432292419c05e932f0f56063c95e875485ef3aec076844a84a700043cb8184827706140008687027611942d0413b8f063ed409d8119216604cc1f08ebb0de24e443f6413b8002061424681330276361c1f08fb51d761bcc9e3868721ea12fc2268f09198609044c79137299622fa0c2d145000204cc1f0868720ce0614208841d2292450c78582530dc623fc7da87ab0b424af42268d9903be42cc28c81ab018106168a28195228204cc1f0914d2292061402b805100ba3ed478590f50afe43820c2c14d20ce45140ca914102660f8409d8f0b0082094c16f86f1272236640c242df80f63c2a129c1952282060422e81971f690656000813307c210642058f0b2286419c12991450dc623fc7da87ab1ca64af40ca875484a73c2c8a191490e1a1e5a000c2532282451c09990670002120c2409143228a1034048914d0d620b7a000c2532282017c09d82f7228600040cf90b3031e44e217bc2f7229606bc129914100be451c099868706ce1034207849b229a3c2c16c80f501d209dc65590b30232063c170912f0f1600da000d149228e04cc1f0800107921bc40a694d91e150f263d293910792004c9ee4359889a11a48a2848104be12b217bd147090a45242a6853304a6450409990670a3a0d6417b8f0a86b30f841ac451d834e4e443f28d990a7a42cc28c85b486b303d4a5c42f7881e140a12fcd770f81094e8a38253229612148a4854d20ce097c0d390b30b6a146429e814d0fd23c2c9f08cae84bf451c8338d99257a1bdc657878284a7053483391471e1632bc37893910f3219743aa425184a2094a10ec687089a115c2d08fb482670bdc09981a58bda0a048a6413382760bdc8a4909b024a04ec17b91490a3a04cc305821c826709042fe813305ee1f142bd914122923c2c1ff94650c123c247da81a50116097c59f913706b22c520d2c13305ee06941338c8a8a3b15b457c42f785ee04cc8a086871e0e1b3494a91470f8a3c2c65786f12722419c0d78d9903a6063c85942f78d1e1a1c783868b0d6a1adc36682f706af1d4c78542f7a296452409986871b9a373c17b854d228e279c19d8057032e1c1217bd149026645041ff85150fa2419c4db82f6830b44e485941338a3a04cc8a1813b22921d0c78583f30e960d5c95e870d228e120c0c294770df6119e75d941d1f69061628e81332286017c09d88ff079245141ac846711c226542ba81851059))) (q (ReplayFast.packedGroup 6 0x25f450a847314a5012e1eb9135256e21240a9881b09ee31ec33b868b07b21ab402584f907a60f5c35b86b50d9a44d404e84290746162c1cc8669023e1114298409d98f619dc93d825b0cca027426f81231b39027602c8d9d12ee1c942e1847a809713dc1ec83d310361adc35a868b0f1a1b3489a859b0096209c1d5809d016e31ec772803706e205d432b8ae916d632d458d8d5725d225f450a8a5301c228aa05bc5331b0502761e983d712024ada025c5751f09010e069828b12bd000604e80c50232452405b9147018a010c8a2800120364504025835d07ee113c272838d0f421f540638415229a004428940c78002406c8a08043228a02dc8a3844f229213941fb80c7162231aa063c00109e902de98f90672292450406284130d0e1b6c87a80b70002406c0878069008645141ae804b0112032c36b871f018d032e021914506ba1154000901b09ca012c0788393021e07dc09880cb0e2903c6000901b0f36032e9c880c7927e031a062d143008645141b0848720ce03141e8914f0b3a0f0a062c0012036043c34387ab257a06646cc9233229642cc89f808d0ad6453a060c559097502f63d1871a816f3c5c7da404f8a32548a021c00100863ed4065804f018202dc8a08469081e04ca05bc0c5030202dc859811d2296000480d81112292371405e8714818b010c7da80cb009e04748a591490002406c34380ad08ca11a48a3914107ee1534272850f0002406c05e87d08183010c7da80cb009e4524000901b0d0e450c06080ad089a1194234914701e24502060c11d229645248a18001203602dc859811100863ed40c080c1018a4502065c11d229602dc85980431f6a45243438f0b01ea451c24684652746450c1f9812f0302499c065412f8002406c7298aa7228213943d98936823b00040aa811d00863ed4234914108ca451c22691490002406c09780f1228504be08e80431f6a04bc054846908d60dbc09d81af028a10543d8914e828b000480d90f52292450427284f50d0e45342cd83c50afe004465f413b823a010c7da812f015211948a38687288634a41bd9136825f000480d914900863ed408e8469228213940258465228e0fdc27a844d016e42cc0888687027602ac0c08dc50e361e8c1ca857b040a00040218fb5023a11a427a91410d0e406c05b90b3022211342329147027602ac0c091491b8a012c1fb84e50e361e8c1c6835f072a1c540bf85330856372c87a858124d604ba09dc00120364524272804b07ee013c02c8f0b21ea32bc379879d0e2e0e542f78eda823b04740108808823b04748a084970002406c05b90b30222010c7da91490d0e02b40c08dc50e2a05fc2238519025f05940cf9066823b010c0628fb481e3153c47b40b7816e452c0788181030903c607891472292010c7da80b72296125c29392e52282000480d9067021e371438a87a5126a52548a140b780863ed40c880b700863ed4078914701ea4524000901b12ce11a48a084f509ca260205bc0431f6a03c48a380f5229215342428001203606044b3844d08d2450402584e507ee02dc25687c10f3e1f4c1ca87f90a2d02de07891472292010c7da8181085603d44b3846922820fdc000901b009611349fd854d090a055c05b80b501ee44dc12b944320ce44cc87a81d914f6132c3ec40f59e1603d409740f18d0e010c7da8465091a23e402181911f69010e021809d80020552021c043013a104c09d92d0813b010c24a80012036451c04e81832166419c0789495229503c60788485023904861b784952582048413489b702f104861b7849525820484a4a84fe82331a1ca4f4043a29200048a18043228204648a383eb0289010e8a191490086419c000901b07ca063c0a280c799ea452a021d14900020f840a284a1023210748a0914d20ce450c1ad800120361394036804301061a1c6e5810f031e452c0d78195265e0f3406389a1040e24cc46e84330e3e1c9c15c91330f3a1f5c0ec86c71042144a0cac4e500861e9c3d5879d0faa0e34287845925f9063e49f92bf126d05168a191490002406c8a3809d01e206040c190b320ce063c2e1914b0a9a05120c7c0012036152c0a2914b030b149c1348033255505160878483034e2c9c37f87bd0fa212b426685148277000480d91490d0e04ec231914109ca0dbc24a92c1136e1464000901b0a4e419c859819f0e6104ee24a84bc825f000480d8f0b007a1d8437880bda72224fc833409d8002406c04e810f20cd02760c280012036010c0c78369017a027478582f71d76212c22686f304821c5c09784e1028a04ec030820b076e163c21341458002406c0218185031e02f404e8f0b05ee1134a50413b8482024c343813b055a263a04ec1850d0e527c04e413386d23bbc943409da28e06148a4818f017a000480d8043013a1134099812f0e361f5c768914b0a9a143a099d147031e06141b4809d089a015427083b708364534314914f226e051455c8210813b451c8a18483030a45240c780bd01e2000480d80430d0e0274380870727661c643e1812f095a13842a6914b079e0d24099841b229a18a44d0828b226d063e8a48185228e000480d80430d0e4514229818f1e1606541f09366832b0614000901b0086451c8a4914508a6063c78586871b5a527c8a1418f880a0bda0c2d147228206141fb9148830b451c8a080012036) (q (ReplayFast.packedGroup 6 0x103e05483a707af0f5c051895687af02140448eab0fbe1ee481743d1a50e19d434594010a0a110c0728618879f08a422443c9874e0f1e04280890106021c74387b727a6028c48b904312590e9e0428089010e247c4a185f924a2206449c878502e2410c4844303a832517c98a42c385e62c720d3c083010e09343059260828f3d6c6c940cba5ea022a051c0890106021c7438f610bf1022e46d86730112021c72b897080330064683839f2726407404a84cf0e92236404580a30a06053427f832f1d121a344a8849d06062a8455f81a71e824804202920481471d7c045c019000a4e4c683809511b2550c1d4855b20e5006606588ed0c2e341c04a80190772118c21d92d10a05006604a876d019623b480e83a7078e150c36a80051d3a134c04582550ace150405180e90752051c30b8749157e00642bb868d203a025433c8a8b05864b3c02143c78196341c26988ed203a025426784ff065e3a243468951060627921d3c3a90196185c002867908f2155c1d343a98d522cb21d3c0cb0c2e1d7c23c434d86ce5442197c503137613fa065d01d1a0e330404a951106ce140c29984cf195a1d246bc80ca8587001426786790d1a3c7416181e51395098e05489e7275109664ce826c82bf00140a3809520e612c208bd47904e9027684889f4812b341c04a81d11c221db4267809d074e2a9c04a92f51af2057c1bc8aa725ea33047d98aa1212227d4131409d813a0e5c26783a9000a565c0ee82331381025604e8397099e0ea4002832f0e3a38443b6815f2a862a9c04e83c7099e3ecc3b6815f1c220cbc12c83a706f20ea404a80050cf23b6407e86b5022e42441a643c78d160f1a197c259072e03344474259813a0e5c1d384cf0752001412c912b03b9096604a83a7099e0ea433c8df30d1619ec708876d02be550c04e81f5074e330412c8d79065e0f1e55f82db130646b2197c68d0d162a841d3837903a2299c131cbe719b6333c5ad8c2484b3004456041e7806e23548b7409d8eda384404e8b5903ce098c4bf825884c702745ac81e7203a1db47088aa704c6023c19792f51161098e09a8397099e0ea404a892111aa08cc4bd8262865f49343248f7c84c74f2c6ca81f283cf133c7d9901d065e02745ac83a7099e0ea43b681e704c625fc19681d10a91098e41f820883cf04d40f38397074e0254267867920ae098c4a5432f83ce02741d3953f0bcd079e80e814d074e02748018e11084e140c4508559148102760d6832f074e384426783a929420e5c04a80050cf23f541e3803103ca079c27c81e30d16375473e92cb198209540e8809d0ff229d21e3c4cf13510cbe2068e11154e0cbc44c881b11610cbe708876d07ae06b412c84cf07522b941ec83a71c22133c1d48005081a1db45538379048208cc07e86b510362a84441909111562a740f58a3c84b34cac9b48dff115a09aa04ace11000a133c35486af0d4e13c46839543012a25fc996876d04b2168413a832f255109663539543012a1aa412c9369065f0cbc2078b5887474bdc15b8a4c872b1adc3924393804e00a21c6cc0d192605bcaa5437b9e063b7c136437181a651f202dc3b50776016c3f940ad89ae33ca055c0ab015a001425142998b5616c42d482990b89094e3dd825286c3181c2b6435f8cde2c1214bc297178d069e5a281a686b3174c55043579a06291a1a6cd7b19822a9c55089f5108e1fbc4ee43498b623b3218fcd9f01ee03bc75f42f78d020b9641c82e180221a4a0afc4d10ef6057a16fc53512b10b4618f9420857307d40929319154d0ab635a83c6830b224c0c240c182120302148c5711661097e93785f084b70dbc24a952510a500661e1801884b31a9c4d2425798fe29ca05fc4d9017d094e308886884a3180c22d424d8c16397210ec0611325084610e8211149d08765168a17043a091633994bc84731a9c14b8c5484234bd4108421d8bfe29aa108ca6d002229b4a1788390cda18bc53540658d5a0192105c67310560e94974837911760b2a103c56905a107de4459019089e266a0f8c609203107ae2c187fd103e1fec92986071a6a0cd49b1940d1caa18b2025c5e3009507662528a248383056416541b382560e920d3cc8d18e227b45df41a5a85e20dc3b582cb2b3639020cfc5730b31066633b9492832b28444fd81f9146d061640a82e482ff1afc32982fc82cb08c4126415d8c2e07aa0a2c6710ce62c6209dc677152504ce1838231064e0c02097c6130d4e19dc0b7802915561d22091c5ff0699046697a8118823b17fc4114119997600443e68cb881eb0a7c50a40f181ea03c44b08e4081eb03c42e98a590ba6191a078c2ab0afa081483c82db220d032e3778aa0818f001454f40b7a2c6167c914409d954628f45b28a4c809721240a9804b0d1644d428184250746109c2488b3b097d012e345804b136e02dc04e881b0d9a2daa05bc81b0d6a012c05b80c6818b2cfc01440b780960eac40d86b70d6a1b34345913509fe3a2495284db0b2a0314421946d0052527204ec04b10361ad404e80b7018f4a942c940b7816e07d4345878d196a206c36686b5009644d435b83790746162c27f84c509b6031411c8ae9024a20ac97487c9059613acae240c5922a290a05bc04b10361ad405b409d90361b3435a804b226a1a2c3c6809d03ea02de9528f84813b05742ff8cb51aae) (ReplayFast.packedGroup 6 0x4004918111ce0a2c21f401380fe0144816936723821b6c88e8021003a006c78b806900fa004c04291cd176a422c8f0859d00de043c47380011b8a09dc0eb93bf0e2902169b391c123c2020e1f2821080d340b48e08fe10302060c0d790d323c205dc0bc82690a3241148ea845500d247341f281de80d306bc1e2849b176a03a4192895b00de0c9c8ba8af88027000c03f8051205a4d9c8e086db223a00e4010801b003e004c8e68bb50db2422c8f0877500de01a408784e51b8a27a400089e10e2a075c1be86d2802701fc028902d26ce470400d801f0026476c06091e10736425a03ec49b0922473400991da801f01fc028902d26ce47040c0800f21a604448f0807d2115003e0c080e700fe4d9c8e086db223a00e400d8f171fc2020c8e6801323b6003c24691e523aa115404287010142330c1209181038a0aa2042d3b3126e4782009d367238201fc028902d1e2e3f841f1801323c1020e24e91e68103045c2b04027947a289c4c682bb1509003e2488a86801b000c0f5400b96c226bc04c8ab48007000c005808105c1002e41b800f00061fe44b6800b106e003c5128837001a1cdc04280830c12009c43c8e59031604944a7825f1285009e0b78942801720dc005800fa686399a005c0030ff220dc3b5875b0106021c47d896d117a182c5128fcb049e04940fa8aa700164c644a7400b811202143ed8e2312ae1dfc39b8003010628940058e59025e21e2006caa50005002e51288b9122d000e00180cb1121000e001887f053e002caa8808501061cdc0c4400b801a21b400680cb10de19cc00181a710d5000e005802701160214044800f0006254c0518a7d014e1cd497880b4814f002c0018027001e028c53e808b010a254c04480a7016b14847a885330d1613fa053c00b0006003c0428083004e062c0928a1f0ce6028c53e87df25e2203c053895d1c92258a053c25f022624f2051c953010a02240418e230fc61cf472c8a1e8007022c3658027010a022404380a3102e1f840538003016a17fc72840b5804e0224043915912a9000e013800f01161b2c05188170fc2029c3dd88190f0a1cf4407800d028e032c0428087016a249c8218003122224e41848b2a816b009c04586cb0146205c3f080a70fde021404485230c7217fc42340a381161b2c0138089010e028c2fc80a7810a02244ab8e230a42268c4a740a38112021c97880a30bf208bc4b640a38fc61e1404586cb0cea032c04280870c2a399c49690431cc2245a007c00b001a02240438877001e1f7c40785f910f1003e04586cb004e003443a8147010a0224711815f10e5002e006800f10f20034013800b10e9003e0138085011238f439a873d25e23aac46586730d5617fc4ab400b81124942001c5ff001e002c00180850112020c043845f21aa3a0c1df91590316129c1c880bd0261009e01380818d0a18f431a8089010e4e7447d4027804e14cc0068089010e020440885f8810321e471e915d0e69009e045868b136d003645780cb038e0034014800d010a021c01388b51166410c3c0880f0112021c2fc88bc804f009c0448083010e0204481824d0eb2494c3f78e01122d02060138085010e0b9c3c0880f0ea21e140408083010e093449640818112021c30285fb0c6e1aaa013c02706365222013c8e30632237a006c0890272020c0518ff70102009c0518139096e029c044808313fa3f8c281808901063e640438fc30e2202d40618089010616742db800d1f7102060408027014604e425b80890106021c7e180e701ca1b8209cc0270102052424c813902b5052605380270102028c0a48eb30452173404380831d6634ec1e8422981c62b620adc0a3051d05260138081204204e618180a3010a020c7d440a7835e02040518b170a92020c044849f1fed009e04080a302720cfc0db8b1701460c44013819b010a020c0a78fa0804f04e401382f90c924542013c02702da028c0408139062219d46c4814902b618fc05382ac82b70cfc231822902b50cfe0a480890106021c23c8fc30462501c7fb41398146020c04483c7096e05ac04081390a66152419f8491074e12a47f94139878e022404180a302723fdc24e8502878f020429b83ce851f020c0438fc68273020c04480871f8653bc7fb4081814602040428083010e0a3c0b88861096e3e7c1198231078e165c473813908824ad21e3c43d11cd0a3e3b6828f02de2c04147816f078e0214043896d122e21ec51243c78112021c72b428f8eda028c0428083010e109c14783c91f3e315c7d183c708750f263b6842707920a3e0428087127a291c53e8609208619c46f240a3814602a40428089010e106404483d7127249444a140a3881e106c21980a50152021404480870146109c21c844321c642fc86b828f1d1e292407287be888702140448087095224248218781101e17e44a14439815210e4254843b8632242221cc0850112021c87190bf125e43b2219ce2f1e1d109e0428087123e240c3048aff1185028e26e8533084e247c051892c884f02240438427128623a4342831b2455109e81780a30f6e4b6c47d441b8112021c49589630bf2203c47a885d2891103e0428089010e103c0b8841b1256258c52385f92022410a20dc17101520f2219fc085127a258c19f8952881f02140448087081e10664b189530bf2205c3f08e2315c1))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec077c90502c5029e2e3864f0c960a542dd919480db01b4022806708160a2416c85c7014e03fc07c80db837612fa053c06d00ce102c68881f719ee05fc68083e1008a19dc33a8ceb00f606043a787012766095c7f2407b99ee05fc6808ceb04921ae435d82750cee19e421a867527fa2a9c1678cee80db019c2058d11051207dc67b817f1a02015c1f0844d08de33ac661870127663f94695859d052a1872033c24f0089017e8ca804480af01142e386770c9e192c33a81de808b192c3288045091e0a0a022c1f903ee19dc33a80451d4e36ec20880ef0bcd011613b81f907c201140fb805700be019c20b81eb014e036c03686f100f501b60bf87a526ee03cc078806c81e7368c9cd8da680db385c6e38e1506b601b2078d26d048e0f346e940a783ee07e4022827700ae017c033841703d6029c0f4938a81b7042446040a78526105c1f0817f0d761ae413680a70de208a433b86750d7206b445281a720f1029e0bf86bb0d7209b420b83e10f4a036c0538df5079a37e206dc3e11b620f346d740a78f4a0f840bf80a71c2e0f3470a40a787c219dc33a80f304f2090c03b86f90ece0a8c19b80f080cf0f840bf8e291b7e109474580f3007e01dc37887a51fca3f1474c405f80ae09dc0fc83e103ee05fc208840b1c5236fc0f580f300ee1bc49bb926d1bce1ea4758405783f20f840fb805f081607ac13b84111b7e05fc71480f300ee1be43b386f3278e48e42ce8067008a193c32986bb0d661ae406d83d3065207ec14780ff00ae05646ca8e991bce0d7413d81d7014e04349cc8037066e20540f982a304820832147cdbf02fe38a433b86bb0cea1ae413a8d5320f22a9c2268cc282b305fc71480f31b2a379c13d9399066e0a8c0ac8241213a354a02fc27703f20f840fb817f0d761acc35c828f1c5236fc2128e8b01e600fc19482cd03f63a6402f824c851f167497542898c961944141c49109f509de33a86771a4e179c40181f983ee19dc33a85ed1a4e36fc75381f90505091e0bf8e1724da375a114c17f11ca36a2022c045100608a203dc3e100f503be1f0859d02fe3a9c68f8e251d0a105c01f80f31ce601dc1ad86f10f4a4ddc75485ad1bc601b60eb9320808b091c0fb86770cea084413b80450bda3a9a022c21102fe19dc33c82831a023424688827d00da0f9468683b508c611bc2268d1719d6121c02280ef049214ec0d48cf51a450a0e108817f0cee19e41ff83f31cd6385c1da846f089a1d8c6a1427799ee36c41f98dba848f08a412386770cea4aba123cd271d4e0f640fcc6bb0d661ae410881f9048e017c134c32903f509960bf80f301da16cc1948d60845f2b6c66140ed82fe03cc0768d3c845319dc33a83c30bce3ac20f5c1eb1a1a013467b41f7845e08a433b8675212208a40fb83d90b8e109212bc59d212108a60fb82290d761acc35c8257082209940a781fa84cb07dc12b841127d1095e0fb82570849097e288820484af19d433b85e7100607de9518211049e349c0fc81f6849f19dc33a8280849b19dc33c836908c60ef2114c229045e38d2123c6770cf2102c6b5422f80c205fc33b86bb0cf21ae41028ad71ad20ef42378116845307d40bf86770cea383c6828041045239342f685e708220f842ce8e3911ca1bc43d283cc842f09ec10b88e4845305fc70786250cea19dc8b686750022533451e41f988120ffc73c41f79ce6100475341eb808200fc6d741df8b8242420d3c257154d05fe0c7817f0cee19d42f68281069e3932094c6770c9e19d42e381290501063e401818a82ff05fc0d381610d721aec48a948b0cea062c33b864f0ca20a24a7687210b4609848c2818f1b42534a0bfc161031619d416d8e310cee193c35d864d0d661ae43a48abf02fe3c0ca779184834f522c33a82db0cee08146d5937d032a192418d8e30831f19d433b80f1048219e410885ed05023a846a98d2707f639e436e880a831719dc33a85e70cea19dc84883c31d61036e06c80db05b2187475841898d0620ac42a82c9203234cc403881f0352169c31682830179060e2b281f680f31a0c03c4179ab4a287a0bbcee9057203720adc81310b645f4477415981de0924151407180e228920a4cc1302b1051e3fc87228187142c061413b9356084209cc9af1e3e273200ecbdf003a16e47e440b7816e48fa098c01112c21c8a089c741022504be249878680b753ec02d4121801e261a047c011137a180446288330eed00bea678d031719006e047801b005e03644f586650cb612cc0ee80d70665044e1ab8a1e82230c244b289d30ade2532087cc2b101902160fc808480e72e0c49085750b2601cc2ca40cb87e60842032c0650275030e2868a7c81832d544c440038006251205ec0031c7d02d600182ee814f000c36b40178006005a051c003267502863148e4281171e5452340899d9a0dea043c4d509de13c2042c60f0b0901f666489ef298a32c2037cabd13220374095812515da099455340698a722812028c5e9109100765ef838b048e441a007c101001d004e1f58210801f01fc9b38051238240b400991e5001e47348f0818f2115003e00991e500fe014400e93671e2e003c8e0902d23c213947f0908b127e1c7ca7087172076434c0d58179024214648ea845506ba122421b400f802601fc36d802100363c5c00783df00de44747f08e4b0b3a) (q (ReplayFast.packedGroup 6 0x842022c011204a3844092809f03ea0692020c03b25ea384c0208abd2726182c2ec8bb9101a129c9bc40418bb200ec97a8e1302ee4e4c5ab84a7007f0abc512403b8ff22a2201cc15d0991000e0c786770cea4a8c140803b0006054401c86bb0d661ae413440399d52000c0a980391b16393433b86751006424201cc03f0006010472680451c86015471c80391c8d0156721821100aa0f8c71a4055800619dc33c86b900aa0ed41dd83691e2e11e2022c105024d010610880411c720fc472340418422010471a83fd1c8d010600186770cf2469a01fc0030cee19e401f8e430082084402283f907da38d48d38e38808b2324020c0030082393420a864b0ca21402020c17f1c1e028401fc0030cee193c3258675007610742098e4d03be000c01d841d1c9a0b6414a81bf113500ee33b86750bda19d433b821a8073000c05d84151c6a00961fb82108007010401d817f0cee19d40c5859d004a000c6808ded1b8e31249cd93770de252641f08d1d0bda38a2001c675004a062c2ce8041007605fc33b86bb0d72000c102851103aa00fc62480391bbe417c9bb86f129320f8468e85ed1d4100e60bf8c49008a084431486b902fe1aec33b82050a22075400f827115ae3b5c2ce94990de24ddc82f8038808b19dc33a83e10bda0a8201fc0250d7205fc35d86770006081428881d504e219d40c5859d008200ec68d8cfb0c52417c6938d2b0e9a17b42d5947707c2015a01cc3e11bce167401c8dd3195e1bc43d281fd07b2375a01cc6770cf2025c92294151bae376c0548dbd028251dc6ae86fb16e9009635c802528de00ec0f18d6900c211f401c8677040a09040c5804102fe19d46bd803f063e011468d8ceb1a1a18a414e84571a4e34ac1c785ab1a21011635c847d0b3a19dc33c866b008a377c737827b0e660f8403b82170df21d9ca5e82a2808b167431480451cf2374c73d83510b5639aa022c59d195e1bc437987a5278e07f414e8d531aaa16ac6a1403f82fe38846808d3d1c2a1a546574025831601040bf8003004a04a4714402582fe000c6d480411b8e075c680803f0076312471086750316167433b85ed07c2059c3789377042649fc2d5812d1c2d000e33a80410316167401d817f0cee1aec35c8025008a346c67d862924da349c695874d0bda000c2d5947707c209d402bcd111fca07f4a1a4045831619d402080250b3a00ec0bf86770d761ae462480451bbe18a46f38de90bda000c2d583e104ea375c0b386f10f4a36f40fe8ddb248a374a022c18b0cea009401f859d007619dc936874526ee4f1c37888e507c2347403685ed1d420a3c657938d1cf100962ce8041007633dc6d18db706a218a46d88dbf0b563702001c18b0b3a19dc33a85ed07c200942e38041007605fc4b080031a0236a46e38c4901be41e434083628007171c2ce800319ee368c6e083510b5636c2001c0f70cee19d483c8fcd27d609f424281a9016a33ec01f8002804b010401d817f1a36377c7108db718920094936404182fe19dc35d86750d72083c02085e72122088c02280571b7e09b483c8a0b08e2282202bc17f0cee1aec35c81e104bd011633b8241040a05fc7148dbf0486381a020c04500ae011402f80410076019a036c03b0cee19d41f085ed1139019e33b82050b3a019c2d68ea11d162c3c6df40678cee08142ce8ea31b8200fc0968e8c80bf01142d885b71d610106022804100af349c2d68d2a808301140208e8b0b5a3a32020c057008a167401d817f0d761ae402085ad1d422274108842300be09d46df9245007e23940338e988083015c2ce803b0cee193c32586750b7617b41f0806d1d4639ec02081fd28ee1bec472406d82fe1aec35c805f04ea49140368db71d2200fc25a88e480db370474d803f11ca019e3d78dbc80af05fc0228e290b5a38b2022c17f008a340401d8e21080e08442e3859d1c5a16dc70b8423080e05fc02f8da91de2120c98740458b8e167401d80450c523a8c2db8e8107ea0844211805700bf0184475405782fe312433b86bb0cea1ae46db803f1b363a449228d4d04ea092455d9078808b00ec3148d1a8077019c01d80450b8e10941ec805e807b17241ac403b80763f1474a80670076347c0bf8e2503ee36ec01f840b1d0a0114663859d00bd00ee033840b00da01ec02b803b04ca029a01dc1f7007601142e38067081603e403d806d007a00fc06d819727bd00f62058db101b600f40cb8d5a8077015c03d806d03ee0114033840b01da029c0778db11a6e00ec06d40ef8d7205fc35d82750cee19e421a83e10cea00fc47286f3278e036c6a182490e9e06049fe8aa7059e359206dc6770cea095c66340a783ee01140bf86770cea385c6d4803f04ae366a02bc07b00da07dc02280670816015c05383e102fe1134257846f01da036c70b82ed1b51036e07680db1b6234dc01d82cc81b700fc47286f3278e330c6a18cc70b3a188c6aa407b80da019c1f081f702fe01ec226846308de36cc70e822f1a8d01ee02280670816015c05382d90b8e01ec07f80f9248a3a6c24980da80f701b40fb804500ce102c02b80a707c201ec0fb8aa70d7205fc35d82750cee19d407790791a6d03be5538675141d01ee076817f030201ec6d98e1d1a8e059ca30874e80f71aec077824c80db07dc02280670816015c05386bb00da345c9228463049a) (ReplayFast.packedGroup 6 0x28e41abc5c9146d0d460378a38869f0aec0ae421187c608421a3c3e904210d161f78210867f0fec1084329880e0842193c3ff04210c96201821086430fc4108431f87f20842188c40104210c0e255821085f30ff410842f7880a0842177c40904210bb6283821085cf14642a442e58a324c5201dc52d00750b86298803a85b710f401d42d18a5200ea167c54500750b362a3803a857b14fc01d417582ea00ea0b8c17100750aee26b803a82cb02340b242b989b63eca001c02d0005010e071804284cb1a341e5414986160522127cf0f0a91036612782648087036402142b786122532154c66f14dd03fe33080fe840f15a434182070862131c4098793275a542a151c80d05790a86339800b1a950a768be85f6852b1754108428f9aae4df2144c41f07ce0842141ca1f148e1d047c94281856e0ad40ef414985822b72007c00f029109f60078a9c8273003c09c400b801e002a013c00f004d09e6007838084ef003c1d14269801e2a82132c00f15f9097e00789a684b7003c42b4259801e2afa12bc00f2871093e0078880849b003c5754247801e251a121c00f17f908f60078c94845f003c5e1422b801e2d82114c00f1941088e007898c8437003c4f94217801e2662109c00f168d083e0078b22841b003c5d641fd801e2f3a0fdc00f152d07e60078af483ef003c56941ed801e2f820f5c00f181d07a60078ace83bf003c5cd41d9801e246a0ebc00f158d075600789de8383003c4e641bb801e29320d4c00f14f1069e0078ab4834b003c4d74197801e289a0c7c00f14bd062e0078a3c82ff003c4df417b801e2a120bbc00f192505b6007838c82d7003c55141238c260e740cf40c1924600ea040cf1719da0202050d4cf1a060702033d4cf1a062ada022c0d50d520302008c8970421003e0228067002250bc41e86e91abe003c3e68a831c2229da007c0450022019c108850d0956048c0078a8280cf01142848e97107219b40338dc31055019e02285091d2e20dc03394c503b1019e5a880a102de01142848e97106e19b403340a19606211203dc5ff1315019e37a898a808b1d240e88045146a291c17b885b05a101160b58241008a0604033404582d61d243fc80a1143e2a4451a8985008a01ec53e40a18d520284553416b8e9207443368a07146a1a041728d1880cf1d2419b816b039a227c51a801100ce2a520b5c749066e219c4bc801100ce262a0b3c52f007505960b5816d01520c4430b9151022e0592066d00301990576295803a80f704ac03d4159870608420a4cbeb2b0a2f0a050c6170141051e002806c82830ddc01d4131a6fa28ac52c8a1509ce296a096ceed0a363d1200dc34508420842001c003003504a60018258824f000c53041218006096a08cc003114d02fe00180be821b000c4e34105800616ba07fc00302f503e6001823c81e7000c6c440f18006176a077c00317e903b6001836c81bf000c6f740dd8006222206dc0031281030e0018ca2817b000c46640b580063982053c003196d0286001928e813f000c83d408f800607b203ec0030e0501de0018ed880e3000c685406d80061afa034c0030cd10126594856d0329003e034804900da33b4029800f0e92080c186906f010d01a6024806d00a6003c3478211006200d42ba81e503fe17645a6807f01aa041403884d113864b04034901d02a20482038d52325c6405a036c00f272608ac00780491a0e163c03680110972084479a91db080a4782036c1d10e9101a60019027040617ac0f285da809301240e287488093003c55380491a7e231c5924049802225a4512804915061a444c540498422142c541400f8e9201c4007806d00d2407409290410c020122038c071001e1fe455380690422143482a8125002223b4562400f8422003c0e880c2801f01b400782110bb2023c0e8814680e308440348077001e074433e80c300e24b7c01d407783a201da03dc01101b901de3fc803b00da01a410884cf288a2f6c522950e801f1db4036868f0bda003c4e280030ff204c455585fd108901c63fc8bdb13e248bc08c406d842201dc286806900da0714038866d1d2e20dc03d817d101901ee108850d1d2e20dc3b58ad480ef01b43fc8a9080e3030c3fc8e97106e19b440685ff00e101b60e6800300221b3c18680690ff201b455386170082497c53f803b0f5a50bc06e88370ed61dfc835812509e20522036c0110ff226e455386cf008222a44e440698ff22882007c01102a6003a01dc06d25ea00ec52a405f9c1a42b201dca1d007628cc3038244807728cc02f831b0ce601b401d824506ca17f4494860903ea3c4c034816f14e101a619b8afb00d2076a02fca3300be0912037c5cf042101b654787f915122a3c008942f107201b43369581105501b6547803b02de2a9a033d42f106a494c41e86e90cfa1b1454d85ff0c5631cc032c323064202f202bc4a7042100ee519803b143a015c122405f8bfe333202bc5ff151901561c38210807700ec52a4045802205da020c0031a5d00ee97a8a8f143a19f497a8e13007629c4172903480770114020803b00ca004433e88f10bfe01f2022c04100760ebc55340418082074433e80550422176402280c3068e2af44c8883315d9015633e801100aa01bc3058913178a21f45e84055943e2ab45b18509068d011650f842d1559010601d80450082))) (q (ReplayFast.packedGroup 6 0x312c413934907560e6407e8175044a0bfc910827e80f318540b585ff0ce618b414d826d044a03a201ec2690ad21a0c05985ff05ba056c01e87ff100e01e464493bb0f8e18b42d2806b04f64a1407b84830eca028c9f3832319fd02ce40f881d2686494c14e4091832e000c0b580b3012202f62ff816a8167294c0fe85ff04890246002800f0ce2211c3f7880d10b2065c048812b01574bdc046816a813b05c401d4077818201da04cc379074901de0cb800300ee026410b81f903ae30e40fb4099832e01dc0c5860b0ce620ac9748003048a095c7e5409182fe09140ea4077812201dc0b540918006088a03bc1970ce61bd442c85ff108e1fbc1838077011b19141598641053901de97b8196801714cc0b34003a03a0494001800b04fa065c1b0818a80bb43ac91d851b24610066769904b05de4132005d01d0032017403b8003099e4e4c09a8d0706f20e7c00581ff167e238404682d9048e05ac170805704a1002e267800300ee006402e876d2726341c2c8858f03ea0494059814301221b6c5a680d301aa0664310826900de002c80040918032341c2c78591099e000c03b876d27260e7c0a193f7016607d40928b53033209a4037800b1d863ff417b80cb1ff235047f8401980ee000c41280990236000c3b6812500ee006425c825f027a341c7448851073e126c048401981320acc001809d024a0064744824d0a664bdc10781a711ae084a04cc003013a1db403b80cd1a0e00641cf80ab2212093413480bd0ebe12446a082bd114608b40b580d70456069c04c81a4817b000c04e80cd015609a43b6812500ee02f409a8377037e000c00c824d1a0e01dc26780d70a060cbc27e83a11baa0dac0f440d78ce614cc37740bd813a02f2066c003013a01dc25c825f017b02ac0a795748157133c65683630dbd02760a780aa8123024401b88d503de02741bc9109049a0a8413b884d027208ac12981a6815702ac74488510936133c03b8d07073e196c63c81d1037a04641cf8809049d02ae03b800303a2097c25c84cf1c8a0664aba4099886202647fa8ebd01963fa204ec615000a03f204ac031057e4b540f181b1208d01de0018077024a065c33980951f96062a04ac003012a384412692ac80ef13d404a8e1100060de4812824d070a09f404e82688007000c80e407385ee3bf2038c1af05cd000e001807325ea01c403b86cb0962338c020815f0a820cb414b4077899e035c65692f500e601c406b80cd026a04f42678e5f0d160f6c27f8077030e02f46834077899e1a2c27f92f500e601c406b80cd07b624841ee8135027a001472f800303ce0cb45e380df00ee02ac12794a11a0e185c1dc82728157038c068948b0156043206bc4cf00061a2c06b84d318f104c67ae851b1ecd035e0018073096101c697a82ab00e60d7c1028135027a133c001868b25ea086403888490d3a054435a896109fe1404683893109360d9c7938747017a0cb45b5828f224a3bfc177912280e30534267868b09fe01cc00184cf0bd232b40388f070d5a01cc2678e5f000617a410c92f51a0e04f424d83670176041404888d512ca1cac5b591b680e301cc00184cf1cbe17a46838219026a04f4345893109fe1404132849b012201c405e8469266e3efc127407180e6000c26785e904ca086434584ff0a02126c04889211a0e1a6c4b085c706be081409e92f5149601c40d188d500ee2dac147813102662f5a048c08d0122035a0d1c49b099e397c001807325ea0d34231846d067601b412782f1062504ce75a82f7066104c650489fb13f21b0450640038d16133c001881b0a0210346834003812a01cc34592f5099e04f470883b1024a1adc683839702663ecc001888f1dba0d7c0ee813100920c545734133812a01cc97a84cf1c220ec47d9835f16d6355c09840738d164bd409982f30bba15c435a86ad0d6e40740398595122a409a099c4cf044e1a2c683839f18f1035e06b824e81d70c0c13740e984d22c240b540c18992003e0e3830b001e030430b80f30da20d5457780e88183003c0b88133001e05c4185802301820c0417f82310cce0b8401d849711cd0306060827d04b6003c0b880eb05ea0ada075c31502d605c418592cb0cce196c33282e1007610aca5082cd1b42542c14985c504d1003e0d480eb018209f40b5800f112a08a2007c16b018209f42b2866f061614d4ac2876d047a131c0078225161a08ba007c53506024b2c18a82b31d921a1400740eb83f6055c0d1853501d631cc0c540eb90b2217c3ed87f51d5610ac07584a1253d068e0b58535001e561463988590fb61db42c3823c826704cc0e482bb058e00ea074c1b902e204cc0e481a301d20b6c13c41a981e60714368416d85c210ac8ac40c1818207140b5816f02da0c2c0cb8615035210c4339882b109a211c97487e10fde17d493286430c8a089492d82c502ae07d418094590e110b361858301036a0cca060c1c506161aa406090730ab61b42163c2cd059e23f20b1c36923a103060b8830b04f2030401d80910cc60dd430a81e7167e058c2cc427982e2059a005c24d001507ae14082c683d354e478f81e903d653c40e0425184a23c343e341cd85d6073497a822384f2088a1bbc05704550db67b889b31ded09267ee917f0492446a1b4d1d90a36433a1b1d4a10751002e594800a86b749344a884c086b3) (q (ReplayFast.packedGroup 6 0x25ba011c0c1004506d6060924c835f03045a541ad8182276a09bc137001506a606084e8834f030489741a5a75e002a0d1d44d0015067e783800a833b03046a2419999fa002a0cbc0c11075063e34e800a83171b2c00541878d16002a0c2c689001506060608a2a82ff03044eb417b8182318a0bbc0c1175505d60608a5882db0304446416b8182294a0b4c0c114a1058e0608b3882bf03044be415d81820cb20adc0c103a505460608332829b03045a1414381822d020a0c0c118bd04fe0608a5c827b177400541398bc2002a09ac0c1174d04ce06082aa8263030452b412d8182296a092c5e30015046e06089fe81af03045c44099818228fa025c0c10556081488840219036002a00cc11b0016006401085e10786413a010c00b018241340018019002a018c025802114b20d8451540218016012c9f18357146e28e4303809911a1006600c904d2096035c81e80cb1da62d24010410d8b1e37ea06bc019209a008405d904e8147002c1b3837301aa35c42ee800315bd008600c904d209640dc041903d064e3b4c010807f01a6413c2d590b080430064826904b206e020c81e80210f62413a00cc019207a0c848254019a09e028c81b85c70eba16742db901f003203049b380d1201235140ce903081470be482540798096002a03ac00b01820b0a031c0c1002a294c31d80d6802b041400a405981820d6418d867f168500ee005807907b21f2c2f083431e06557200ac00b0182005408d810d1cb640c48fe8a1514360bb4272804b14420cd41b28a2313f201e47d983d90f96178463686591e063be41464015821a005401d80590182002c0ab83150a960cb44a88b1902e214d40518c8f10b21f6c34584ff098a147a02cc0c102ae0c5419681710dca284201dc03b021900560868015007703042a5924d0b9500560608181023604342a58051065a254416e80150a6a028c092401581820cb4011830b12a249342a581ad033622b41b581530292199c15f803b013a0b84096855300ea005402c8063014a1fc40a2959b101904b600580c112a206d4127868b057614041b78254824b42946ac90e882470c2c0b88300823f1af423e411b829e0142067d1fd233e45847b280cf214504360868a1e823344d4005410d81822854508800b0d962d7c2af410594220c6c04bc0c114290236060890d119d0206424800a80a3002c028873f2ae9014600580c100a21a2435186a10d6a1adc0468f1701022cdc00580c100a21a8c04686890d421ad435b808122363c5c4ec8cfd23ae0aac3a0824905da000c11b408181020812046c00b00a233f48eb8f310196471c19391bd01764772028c00b23ae39140868003217a0144798832705de46f48ed8747012e039424d868b069e058c08284db023e0232082c00b01823c1c35b8f57208e0b940c882ad00510146082810d0232002c78386b501aa0f7c3a3819f00a10416005810d109204146944119821a01fc01092ef23b904368e391d701963cc404191bd26ce041639791dc81fb235411986ea81ef015c5ae40e98c12181c5de40df9462030416a8a5281b3050400540d7848a28c2066cf570015027629985350139030697a800a817f0a5451040b180de288a056d58f097101f6005822100fa198c99a405d80ba02b405880b3062202f60988ef28167483c28d90dc81630ca418f812c815b02b4194831f1e9502b67b38311242901761b68871067e0172055c67301820a8a048c0ad06d5023605f810518f101e600585e1108101de2b68bda809b296451b93e31441003e79991bf068e4722005c003032e01340dd8079012219cc05e86ab0ee6002c53e821b01c207b2005c673017a1aac3b98831101e203442c881f0156002c03b816b060e023406c94b1001d02ae33980bd101a2164418880f108e14d40b5800b060e02f416f86c3027e0ac203cc00b00f20c340e68673017a203441886ab10b2203c3b980ab03d501e600581cd017a01e2026c091017a0132048c1c5001501e603b8276809b088c78f401785da015403c400b831e02f4059817b0122065c338816b0d561e1437a8859001619c4355877302560b2c418880f0e7a02c418c831d03b24d040d9912922ce2abc322804d0bea0d7412e8017270e51fc8e286411cb205a469940b18ce221543209340801705ac0e08319184e02c455486c902ae10ac0054091812201da060c2b3268102ce06080bd032e02cc066818b05020964122867303ee3b8c0b540cd84b2065c33980bd019a267c10640cd84b202cc0cb80cd067200ac11740cd817a0912059c197017a090c12281de814706d41734079852a2bda01ecc1b0bba178456680131812243c1d440278a220784146400f8122003c184803d01a6039c1528231030a128c135866702ee37fc2d084f3004d00f601e81d1012100f6048803d00f2199c06680d70166028a06bc667054e028c066c27d02d610ac44540b382d601e413e80b301f609aa059c667044a0bec0b640a3858e057203cc66500f2048c66b88d480f305ac33282bf05821f9c12f91690b8e065c33982ae807b065c0b5800f0bfe00f403c827d0aca17fc3398309077e20344078859053a1a140c540798ce618549eb85d70bbe171c80c83790606097c10d83ad036629f201ec16b01220cdc0078309048209a42b48683016600f413e80790c2a1a0c18485c700de) (ReplayFast.packedGroup 6 0xe92003c10726ce0352000c19f0d6a1adc00080131e06001c04481f7004e05847738260800f0004781819f0d6a020406680030266007c012803105da001c004800f003a281a004c5b10bd2087c0488008801f3c5c007808f00d1001e0038349043a00d2018c001010220a48f140258006280c00180cd14fa007c09980810b8e0c0c30581a900bd007e0cf86ad0002061c05680db05760334009821f1b2a029c0e880031602258441592e9022614d411080e705ce07348d9401381a2038c0008081019a000c110938903ee04e42d8801f26c20cec07740018102004c05681d1000201ac012841d00a2000c580819f0d6e1ad40298175153228dc018862703b5014e2e3860700a602140388189025901c6303824513f620c41698a3a80a7025c0828d56804b004c0e8870f002602b4012812d1446091451c40258006004c0e88b010102171c012803182ea28841228a36804b158c406901913ea201425083790b4a0f0400d4013802600940388051019a027c007c035001d00960098031033e1ad478b802505c61ce2012c19f0d6a020406682e90006009410280530012080a012c0cd033e1ad404082e91e2e2cf42e38003004a16740fb811e804b03340cf86b501020ba402883c30049004e0668081030e004c0518b3b26cd004e066801300a201fc066809f891e4fba009c0810026027c17b808f01763cda04fd1c90176478a018c081033e03340018161015e07bc028809f00e200c408681f7076a04cc0f380cd032d027e0b0809e815f074414d80810b8e02bc0ba9565146d02be303900e812349ec04840ad8272066204fc10319da3c5c0ff4091891e42f4056407f830e2cec94a8502804b478c01291c280e301c401282f71e5501c68df833f1e65004e00983451e6501a65838050808b061c280850300e20aea01ac0351e5a0c9c8dc40358106032c795403180623ccc19f8345237e1d1c8e44031804a0bdc0098f2b0e8e3cb2008c15d036a0784460878903f22bc40884009806a024404f89d1012200d404f83df01ce2ed4072815100120044016839302b500b60c5855e8023024401a809f0aea42f45e9818700d20aec1ef80e501ce2ed40a8822102c2002400f807f00620b94008802d008a08ec0f981f50b1e16340578ae90166013c0e38cb50d5620343b988590142023469a80f6816702cc05e8327019d02be85e8474808b068430b8146805b004404f8091006a0f7c073822102c242f4004801f00fe00c40168353008a2cfc0d080c702de50440aa404586a6014435a8575003e08ec0f9858f08ea02bc0694011812200d404f83df01ce4bbc07281510012007c03f8c4b0022046418781cd03ea0114900409f8012007c03f8575006200b40c2813d042e086462586b50d6e1df42ca94270ba207d40f2809f05fa073402291ff1e7a0bbc8fe409f8d6e05740d8819c8123027c0488185027a4cfa04fc009003e01fc00d95a70c261df409e8091803e05e4004810126c201fc04f81071b2a03f435b818b03c200d400f802d11aa00c448e818716b2561c21780c5012103f60809361013e05e4004801f00fe041c6ca81e1005a00c448e80210b1e2d64217409f82f20c5404f8009003e00d435b818b11a60e4c0d3409f82024d840bc80092b4e007cab38035005a03f4309809f030e561c281870b060a08d454041798012007c03f815d039a041e0bc810705ee004c79c41799e7a47cc06591fc820f3cfc1a291f48203002400f80ef80fe006a06ac0d523ea47f410891ee81ab03548f9808323d90356012801323d1034e00f802d006224740c586b50b322cf40fa817901162ba47c9408f85ee004c796405d948a0a0a004c0d50aba0022022c3030426287c0988df7146900260e7805d01de023c2fe803501aa0704084810107be04f4001936101a62c04022800903ea07940f181d901e30304027c1791f26022a004c03501aa070407d810702120f7c2d8813d00064d842e3859d0011011606a803503820f7c02e813d000603bc04785fd01f6041c08481010b624d840168031003e011423b8617009e0aec07881b511aa0a0c06f82ed0359047e580800881df00d406a81c101f6041c08483df0b6204f400193610b8e167408f8005039e2c041028008811f073c02e80d5006a07041ef80fb020e04242d8813d00064d8408b85c70b3a2c04102847d00131ccc09d8fe7231a4554004912680bb00d406a81c100064b041ef80fb0212011408080d1006200b400f80210ba21ad435b8f030efa023c07781b503ba4d8415d82e51c3601720e0c1cf030e2cea0d6c303019d03060ae80c1242647b40d682ed03bd03060ae80c123fa0c9c79e40c1835a01540e040b381664852048c0c101210136060804c843703041ad403d81821c22005c0c1007a002a022c0c100890446060811084332ac40054173818205ca10bc2f30015084e0608c50841f030415640f5818203d2106c291001506860d0800a83ff030459a41fd81822c720b0c0c102c107ee060944e83f3030415b41f78d46002a0f7c0c10aa107b6060872883d703044fb41e9818224520f3c0c1062d0786060895083bf030450041d9818227aa0ebc0c113a50756060896483a71fac00541d188a2002a0e6c0c116d507261d9800a838b030419541c1818250f20dfce2b001506f6060937c83773c4c00541b98182)))) (q (q (ReplayFast.packedGroup 6 0x287c012801f0d0a0074106916918560f0c3318eaf10aa34cc04e808c804b007c342801d004a00a4615815d011a398c42a4025960619cc00f801d048a00a408d813f20fe026200fc01f004a04cc0ca911703fa181c2c28a10804b000c00f8145003a05f4411829b0fee009200fc003028a007400f816f12d6009651a88310dd2357c517401f80520604001815d02660514018811d16f2462200ec01d143e28d4012801f02fd00960018a7d143e04ac070856d0ed217f430385ff24a601340dd8141281a337200ec003196a00740128035025600f49f1856d008b17fc09f403d8256008435b86b5007a01e418182af147500f60be81810d560cf40244035803a057c00f8978804b000c06f401f80f6091200ec003196a007414d80f5144a0abc18189f9003e01e4510401f88fe08941468020803b000c65a811d1449006e0018cb515ce025a00cc2bb29a5005e0018007160205345998b810c0e218a009c119143d002e030912a8003054c000400986a60002003c0030002001c00e80130272054c09e83b5007a00240058f4f05ee4862005c001002604e40a98007027a0ed401e921d0013004c09e81390e66001e00080130272054c003865f0cc2002c0908bd2800f0004022800900060074009813906a6061400b8e030abe149400c81cf02ba023400381eb09ee01b40dc861701f20a6200cc0010026000c0228009002e00741a9855f0a66054c00d8001027a037c09c83530b8e00d400c8075003d006e30b81eb0345006602a80a10ede20043038588802f00040228009000600740098153032e07540e2801701be04e409e801905da009400d85b1035900969b093890359006630b8a1f148e261464f812b0ee21cec0c6809308fa37ec9b0823e8013000c00e8013027204f4580804701be009400c8a1f0256012c0048076809717fc485401986060bb400c863101d500964c290ff06060bb413740178002004c0cb801d02a6005c06f8975027204f40258741037a0c0c45b8019233e04ac012404b800204e409e83530b8e007c03a80552565005e0008013003a054c09e8b0101be000409c813d06a6182c406878f1d8a06f400f8051002e01d2023c001002604e4001801d02a604f41a9855f008214cc01a80470c16007c0b9829f01ea11cc0af401f840a04cc00f804a808f037c4ba89f912c211ca022c00100260d4c02281c701e50116000804500260d4c06e81c7027204f4181805c808b0004009835301ba000400e8013000604e409e8353038e2c04079896100c6203402e82ed0695007e0399112803b000c00981390212007c023801c803f0004084801302720d4c00f848f008a0d04020815d052e051a022c045002604f44b040458002004c68781390942054c09e85c7008a014c102804f22260c9c77e4053800201140098d0f094204f42e38205009e0004009813902a62b240848cf5027a0d4c88a910b022a11b44d6910f00da0d3c28d90a90356064c823404f8c6606f2022c1730002004c09c835300ea01542e384a109c62bcc959401f802604e400eccf50a05002e09c8c1b00162b2c0418acc802706140c7818b0026007c0eb81d50c3e010c0008185031e062c009801d0006011400f81d503ae065c35b86b503d2054c356861f01fe16f4088857901f6042413a81f51dae03b421480b91af64a9429980df009e014650f84731309013e65a8050808b06140c7818b003e07540eb819700261adc35686b50c3e010c022866318ba04a2021c1850085011600081cd003e06140c7818b03ae065c0a980130d6e1ab400e85c1024e0d7c00183d900b64fbc06080530606189c6ab81308087312c2b88884803f00040098185031e1adc35a81e9029e054c0e181b7008a0a6c0b0878903f64f3c1428043051619942bb85790ae216fc375804f02ae064410781f5041201840e686eb1602007c84c9271012d007e0c2818f03161adc35a93d507b2007c131808b0181013e0cd80a50be501160008185031e1adc0e180130d6a07a40a9818b008a0294054804f003a1df404381c9034a37246368de0809f00040a78013030a063c35b86b503d201140c880a50be602a40db81c302a6062c2de85c129421274064824f12ee000c0c2818f0d5a1adc35a81e90be617040a58301024e0a340fa94a1009e069459f82b9076d013e0c2818f02ce062c6bd83d5077a013c0594045830a063c35b80130d6a07a41388f03029615c42bb8001030a063c35b80130d6a09c47818275022e06dc0f48153031608240308045051210942df8371120d01160c2818f0d6e1ad400982711e06052c3318fb3000206140c786b70d6a004c13a81170412018413881e9038607d40a9818b04c6279c6bd83dd11ce08c40784013800600040a9805f18da017c0c2818f0316004c07383d90089004e02f83d9002606140c786ad280e01f202fc185031e062c356805f27de0dc4249848f00fa16fa02fc1850002063c0c5813302a6014c02f83030425017e0998053002a018c339821305da48dc2aa87f10c4a2032029c05300be46841778f2080bf0bdc1928f2480a73c8c8cf83292349014609d92fc807b04e42d5812f003500d60ca8efb037900c614f89fa804f171c1a88185037d009614f89f8803f042c4da84c0803b1adc35a8f03004e0a1c993803c8027501c2df400f95662842004c0550c0e) (q (ReplayFast.packedGroup 5 0x7600181f50d0a24a40b580110261006e001801903ea000408c80170016004c18483c31d9a1854625820103d205bc01180330ae6290c7ca813b0972378491f80b706a224a40964017801e17fc09f89291475003e00180df0ce61aac0078b288027000c0058119000219cc00c81f5160600a43558b2901be003e3b994cf001d0046184802102e2055c29a94371e35002e0008673003207d400586ab1f261dcca678a288017000400c81f50c0e17fc005801b125205ea005c013002218240e68001003207d40b78017001600ba00dc60700260734008800101d204d40158b94802f05bc00f4013839a000400c81f50026182c033876924a61b1434289fa802719cc3558f930ee6533c033836501ad00460e68003003207d400080a10ce61dcc35585ff0ed2494c36286410d0a1b9c0bb400b8ed2494c69a86c50d0a28e2000c013000632d400180010a96002c03c8303002a28944d88371055e010c058400b820a006a000c001020a002a000c003002200042548a18800300640fa8001002e0aa45104011960200fa005c0031602025c00586250039002e0018b0124e2181cab28b1e8003000c5808001017e0c0c01f400180320814184861715ae400c2a58001001601840ee88d50021000600c820506122b5c000802102ca4ea425080308003009c01a84a1000210a201ac00316024264406901910b20d6402c942080630a6c0018b0121323eea013c0191dae1aa456b9003004e1a640c280c308261962013c185040a0c243548ad71dae400c38984290d2e030c96a809505a1008696a8023072a0082011c023006e23cc0a481b503c2230200fc003040218540d281c906ce01e41db4019803e009c3378607003200764cf8a108033007c013801d0cde0a5430380310af60b24122885906b21b2409b8533146a0b7c00c4031933e0602013c0270062000c00f801d196a00d434295650c4a215201ac003196a007c51d931b147100c6013803100062c0451b870f2979009e00181ed003e060409f8685004b17fc42a401f803a009c01c8025006a007a01cc0270062009201ac07900dd009e013801d0b92001c0964027862a007418d80270af60d6414a803b039900c69eb86b50041009e18d801d020a07340128031147617fc03c8351004e15c41068029001e082a00ec119003900c6001816b063628c2012c175063628da00fca39063604b200ec025003a45a403c8266803b007c00e802504821c3c122813f0d0a0ad4339882b0ef20b5c122880d10b20abc08e8d3300ca1b1200ecc2b000600740188b01133e007a00ec00300622c0400f801d011a0c6c0a19099144a00e40c181628063) (ReplayFast.packedGroup 4 0x4fc00887910712048c1128ad0801b060400485c7024a04f430a812d001a02d40e6400d80061a140b586c510b21dac070815f02de05a43048057139d002e001800105aa32d42e3800b14721a0c0e5869f039a52a44fd800d146e049451d82af0bfe34cc25083030a6600b451a400d80060c2451880090b8e181c3e78a2f01ba25e40558a3a8017000c000800705aa28c465a81f50b8e04e409e8a37032a181c02a81b312f2079c51d8183145d001e00580071252000c0058007063600042e38a1b001a2884376800e801b000c65a800b000e0c6c000813d144634d40878858800f025c001816b00160ad400380452681001e001816b0ce2002c34280070d5206bc012813e800f000c00580070482057c0b6816b000200242e380130022005c0ba83890c1a003440f812d0272015c3154017800200245714013812e182400880068017000c00580010b8e004c0b98cb5023a2a0a009c00b000219c42e3818106fe27ea008c15f01ba05a2005c00b1421003e9598a2302720152005c0010b8e002c5618a368017002c008800f0bfe28ea008c001027a04940b781d307864d6c11c400b800600040928cb50b8e005c0b7813b03e228ba003c67302360854a674001800e000c0058119000200640fa8013002e006c56b801d146a28e451886830021))) (q (ReplayFast.packedGroup 3 0x181c65a8854800b000c0008009000e002c4fc8097196a04f45118a11020a003c73485e5000a2cac50c400f800204f41e1400d800600040038a1b143e00345108125027a0c0c176801506e2086c0828cf92409003600180010012001c00589f9012e32d42e38607001a218c509824b00822862006c0030c0e286c04b8cb505da04e4511809b1421002e0018007012e32d430580f52a1a2842003c003196a001c00080090b8e002c0b58181056a1a1400681bd02360494305934102be21540e6956702d2056402b846121a9003600181810d0a0ad40b58001001a05d4303934110aa000c0af816b0012171c18a81cd0d52) (q (ReplayFast.packedGroup 1 0x145108001001627e40068009027201542e38a11020a1a143968a248013000c3038009143632d4511800f011a01045128a19040e0362007c0030d06) (ReplayFast.packedGroup 0 0x180071436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38138 : (runProg 6 (evenMask 217) (s38138,get4 s38138 0) p38138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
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
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h55 h56 h63 h64 h75 h76 h80 h84 h90 h91 h107 h108 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R Z7036 u55 55),(R u1 Z3 1)⟩,⟨Z909,(R (R Z5061 u20 20) u84 84),(R Z7790 u55 55),Z909⟩,⟨Z1834,Z5522,Z1834,Z1834⟩,⟨(R u62 Z2777 62),Z6476,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z194,(R (R Z4124 u20 20) u84 84),(R (R Z7244 u75 75) u108 108),Z194⟩,⟨(R u7 Z1143 7),(R (R Z5152 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z5689 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z6634,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4370,Z7506,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1497,Z5292,Z1497,Z1497⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z5986,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3375,Z6799,Z3375,Z3375⟩⟩,⟨⟨Z652,(R (R Z4911 u20 20) u84 84),(R Z7695 u28 28),Z652⟩,⟨Z1718,(R Z5403 u90 90),Z1718,Z1718⟩,⟨Z2579,(R Z6209 u75 75),Z2579,Z2579⟩,⟨Z3594,Z6892,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3828,Z7112,(R u65 Z23 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z7819 u108 108),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1866 u108 108),Z5570,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6514,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z272,(R (R Z4162 u20 20) u84 84),(R (R Z7282 u55 55) u75 75),Z272⟩,⟨(R u56 Z1198 56),(R (R Z5185 u20 20) u84 84),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2030,Z5736,Z2030,Z2030⟩,⟨(R Z3120 u108 108),Z6682,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z431 65),Z4430,Z7533,(R u65 Z431 65)⟩,⟨(R u63 Z1571 63),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6016 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,Z6834,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),(R Z4940 u90 90),Z7725,(R u7 Z719 7)⟩,⟨Z1749,(R Z5433 u91 91),Z1749,Z1749⟩,⟨Z2629,(R Z6292 u55 55),Z2629,Z2629⟩,⟨Z3637,(R Z6922 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,Z7155,(R u1 Z39 1)⟩,⟨Z1076,(R (R Z5103 u20 20) u84 84),(R (R Z7850 u55 55) u108 108),Z1076⟩,⟨Z1908,Z5603,Z1908,Z1908⟩,⟨(R u57 Z2941 57),(R Z6548 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4260 u90 90),(R Z7339 u108 108),(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),(R Z5216 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),(R Z5779 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 Z3230 63),(R Z6727 u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z491 u90 90),Z4534,(R Z7589 u28 28),(R Z491 u90 90)⟩,⟨(R u80 Z1638 80),(R Z5346 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u107 Z2432 107),Z6068,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3491,(R Z6855 u55 55),Z3491,Z3491⟩⟩,⟨⟨(R u80 Z794 80),Z4966,(R Z7746 u28 28),(R u80 Z794 80)⟩,⟨Z1765,(R (R Z5460 u91 91) u117 117),Z1765,Z1765⟩,⟨Z2663,(R Z6398 u55 55),Z2663,Z2663⟩,⟨Z3691,Z6973,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R Z7208 u75 75),(R u65 Z71 65)⟩,⟨Z1115,(R (R Z5127 u20 20) u84 84),Z1115,Z1115⟩,⟨(R Z1950 u46 46),Z5636,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2960 121),Z6592,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4316 u91 91),Z7377,(R u71 Z329 71)⟩,⟨Z1464,Z5258,Z1464,Z1464⟩,⟨Z2136,(R Z5848 u117 117),Z2136,Z2136⟩,⟨Z3326,(R (R Z6760 u75 75) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z618,(R Z4658 u117 117),(R Z7623 u108 108),Z618⟩,⟨(R u1 Z1672 1),(R Z5371 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6126,Z2507,Z2507⟩,⟨Z3545,Z6871,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),Z4992,(R (R Z7764 u28 28) u108 108),(R u65 Z840 65)⟩,⟨Z1818,(R Z5492 u91 91),Z1818,Z1818⟩,⟨Z2700,Z6432,Z2700,Z2700⟩,⟨Z3739,(R Z6999 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R Z7048 u75 75),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5067 u20 20) u84 84),Z7798,(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,Z5534,Z1838,Z1838⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6488,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5166 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z5696,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6644,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4379,Z7513,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u126 Z1535 126),(R Z5299 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2254,Z5994,Z2254,Z2254⟩,⟨Z3382,Z6807,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4916 u20 20) u84 84),Z7703,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1729,(R Z5418 u91 91),Z1729,Z1729⟩,⟨Z2586,(R Z6224 u75 75),Z2586,Z2586⟩,⟨Z3610,Z6896,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R Z7128 u28 28),(R u65 Z27 65)⟩,⟨Z1044,(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z7826 u55 55),Z1044⟩,⟨(R Z1870 u108 108),Z5587,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2897 56),Z6526,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z293,(R (R (R Z4176 u20 20) u84 84) u117 117),Z7309,Z293⟩,⟨(R Z1229 u84 84),(R Z5197 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2044 56),(R Z5748 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6698 u55 55) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z450,Z4442,Z7547,Z450⟩,⟨Z1582,(R Z5329 u90 90),Z1582,Z1582⟩,⟨Z2339,Z6024,Z2339,Z2339⟩,⟨Z3441,(R Z6839 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),(R Z4945 u90 90),(R Z7733 u28 28),(R u7 Z725 7)⟩,⟨Z1753,(R Z5438 u91 91),Z1753,Z1753⟩,⟨Z2642,Z6358,Z2642,Z2642⟩,⟨Z3645,(R Z6931 u55 55),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7162 u55 55),(R u1 Z43 1)⟩,⟨Z1088,(R (R Z5109 u20 20) u84 84),Z1088,Z1088⟩,⟨(R Z1922 u117 117),Z5611,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6560 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4274 u90 90),(R Z7349 u108 108),(R u7 Z316 7)⟩,⟨(R Z1312 u28 28),Z5224,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2091 57),(R Z5819 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6732,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4558,(R (R Z7593 u28 28) u108 108),(R (R Z518 u12 12) u43 43)⟩,⟨Z1643,(R Z5352 u90 90),Z1643,Z1643⟩,⟨(R Z2451 u127 127),Z6080,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3503,(R Z6859 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z798 80),Z4973,(R (R Z7750 u28 28) u108 108),(R u80 Z798 80)⟩,⟨(R Z1787 u43 43),(R Z5467 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2667 56),Z6408,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3710,(R Z6982 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4052 u20 20) u84 84),(R Z7221 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R Z5133 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1957,(R Z5648 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2964 121),(R Z6600 u55 55),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4327 u91 91),Z7389,(R u71 Z333 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5264 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2159 u46 46),(R Z5950 u55 55),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3335,Z6767,Z3335,Z3335⟩⟩,⟨⟨Z625,Z4667,Z7634,Z625⟩,⟨(R u65 Z1692 65),(R Z5377 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6152,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z6876,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),Z5015,Z7769,(R u65 Z849 65)⟩,⟨Z1822,(R (R Z5499 u91 91) u117 117),Z1822,Z1822⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6446 u55 55),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3753,Z7016,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,Z7057,(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z7806,(R Z938 u20 20)⟩,⟨Z1850,Z5544,Z1850,Z1850⟩,⟨(R u62 Z2792 62),(R Z6496 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4139 u20 20) u84 84),(R Z7262 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5172 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z5711,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3092 u64 64),Z6654,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4391,Z7517,(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R (R Z5313 u90 90) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2265 u12 12) u43 43),Z6002,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3388,Z6813,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z680 80),Z4929,Z7713,(R u80 Z680 80)⟩,⟨Z1736,(R Z5423 u91 91),Z1736,Z1736⟩,⟨Z2605,Z6244,Z2605,Z2605⟩,⟨Z3616,(R Z6900 u55 55),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,Z7140,(R u65 Z31 65)⟩,⟨Z1051,(R (R (R Z5092 u20 20) u84 84) u91 91),Z7835,Z1051⟩,⟨Z1879,Z5592,Z1879,Z1879⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),(R Z6534 u28 28),(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩⟩,⟨⟨Z297,(R (R Z4184 u20 20) u84 84),Z7321,Z297⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5202 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2061,(R Z5764 u117 117),Z2061,Z2061⟩,⟨(R u126 Z3199 126),(R Z6710 u55 55),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4472,(R Z7561 u108 108),(R Z464 u12 12)⟩,⟨(R Z1603 u127 127),(R Z5334 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2346 u110 110),Z6032,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3447,(R Z6843 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),(R Z4952 u91 91),(R (R Z7737 u28 28) u108 108),(R u71 Z745 71)⟩,⟨Z1757,(R Z5446 u91 91),Z1757,Z1757⟩,⟨Z2649,Z6374,Z2649,Z2649⟩,⟨Z3661,(R Z6955 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R Z7167 u108 108),(R u65 Z63 65)⟩,⟨(R Z1102 u30 30),(R (R Z5116 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1927,Z5625,Z1927,Z1927⟩,⟨(R u121 Z2952 121),Z6572,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4288 u90 90),(R (R Z7358 u28 28) u108 108),(R u71 Z320 71)⟩,⟨Z1361,Z5239,Z1361,Z1361⟩,⟨(R u121 Z2115 121),(R Z5828 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6742,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z586 76),Z4582,Z7599,(R u76 Z586 76)⟩,⟨Z1650,(R (R Z5359 u90 90) u117 117),Z1650,Z1650⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6092,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3519,Z6863,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4980,(R Z7754 u28 28),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1791 u43 43),(R Z5481 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2674,Z6416,Z2674,Z2674⟩,⟨Z3725,Z6987,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4082,(R Z7230 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R (R Z5140 u20 20) u84 84),Z1126,Z1126⟩,⟨Z1966,Z5661,Z1966,Z1966⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6612,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4340 u91 91),(R (R Z7394 u55 55) u108 108),(R u7 Z338 7)⟩,⟨Z1479,Z5271,Z1479,Z1479⟩,⟨(R (R Z2185 u108 108) u110 110),Z5960,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3351,Z6773,Z3351,Z3351⟩⟩,⟨⟨Z635,(R Z4715 u117 117),(R Z7639 u108 108),Z635⟩,⟨(R u65 Z1700 65),(R Z5391 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z6168 u55 55),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,Z6881,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z856 65),Z5036,Z7776,(R u65 Z856 65)⟩,⟨Z1826,Z5511,Z1826,Z1826⟩,⟨Z2729,(R Z6456 u28 28),Z2729,Z2729⟩,⟨Z3759,Z7020,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,(R Z7094 u55 55),(R u65 Z19 65)⟩,⟨Z943,(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z7811 u55 55),Z943⟩,⟨Z1857,Z5559,Z1857,Z1857⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6508,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z267,(R (R Z4148 u20 20) u84 84),(R (R Z7274 u75 75) u108 108),Z267⟩,⟨Z1177,(R (R Z5178 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u71 Z2019 71),Z5727,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3102,Z6666,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z418 65),(R Z4408 u117 117),(R Z7525 u28 28),(R u65 Z418 65)⟩,⟨(R u63 Z1557 63),(R (R Z5317 u90 90) u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2295,Z6008,Z2295,Z2295⟩,⟨Z3415,Z6823,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z692 80),Z4935,(R Z7719 u108 108),(R u80 Z692 80)⟩,⟨Z1741,(R (R Z5427 u91 91) u117 117),Z1741,Z1741⟩,⟨Z2611,Z6260,Z2611,Z2611⟩,⟨Z3620,(R Z6911 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7148 u108 108),Z35⟩,⟨(R Z1072 u117 117),(R (R (R Z5097 u20 20) u84 84) u91 91),(R (R Z7845 u55 55) u108 108),(R Z1072 u117 117)⟩,⟨Z1894,Z5598,Z1894,Z1894⟩,⟨(R u57 Z2936 57),(R Z6542 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4215,Z7332,(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),(R Z5210 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2077 u120 120),(R Z5770 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3204 126),Z6720,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4523,Z7581,(R u76 Z477 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5341 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2411 63),Z6052,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3454,Z6849,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z787 80),(R Z4960 u91 91),(R Z7741 u28 28),(R u80 Z787 80)⟩,⟨Z1761,(R Z5456 u91 91),Z1761,Z1761⟩,⟨Z2659,Z6384,Z2659,Z2659⟩,⟨Z3675,Z6965,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R (R Z7184 u75 75) u108 108),(R u65 Z67 65)⟩,⟨Z1108,(R (R Z5121 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1943,Z5630,Z1943,Z1943⟩,⟨(R u121 Z2956 121),Z6580,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4306 u90 90),(R Z7366 u108 108),(R u71 Z325 71)⟩,⟨(R u76 Z1439 76),Z5250,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5839 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3321,(R Z6747 u55 55),Z3321,Z3321⟩⟩,⟨⟨Z603,Z4641,(R Z7614 u108 108),Z603⟩,⟨Z1659,(R Z5366 u90 90),Z1659,Z1659⟩,⟨(R u80 Z2489 80),(R Z6104 u75 75),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3527,Z6867,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),Z4985,(R Z7760 u28 28),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),(R Z5486 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2683 56),Z6424,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3733,(R Z6993 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4107 u117 117),(R (R Z7237 u55 55) u75 75),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5146 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u110 110),Z5680,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6622,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4350 u91 91),Z7495,(R u71 Z361 71)⟩,⟨Z1487,Z5286,Z1487,Z1487⟩,⟨(R u107 Z2232 107),Z5976,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3357,(R Z6778 u55 55),Z3357,Z3357⟩⟩,⟨⟨Z647,(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z7674 u108 108),Z647⟩,⟨Z1712,(R Z5397 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z6192 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z6888,Z3575,Z3575⟩⟩,⟨⟨Z882,(R (R (R Z5057 u20 20) u84 84) u90 90),Z7782,Z882⟩,⟨Z1830,Z5516,Z1830,Z1830⟩,⟨(R (R Z2743 u55 55) u61 61),Z6466,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3764,Z7029,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R Z7040 u75 75),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5063 u20 20) u84 84),(R Z7791 u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,Z5524,Z1835,Z1835⟩,⟨(R u62 Z2780 62),(R Z6480 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7247 u55 55) u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z5691,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6636,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4371,Z7507,(R u71 Z366 71)⟩,⟨Z1498,Z5293,Z1498,Z1498⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z5988,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3376,Z6800,Z3376,Z3376⟩⟩,⟨⟨Z657,(R (R Z4913 u20 20) u84 84),(R (R Z7696 u28 28) u55 55),Z657⟩,⟨Z1723,(R (R Z5404 u90 90) u117 117),Z1723,Z1723⟩,⟨Z2581,(R Z6212 u75 75),Z2581,Z2581⟩,⟨Z3595,Z6893,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3829,(R Z7117 u55 55),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5083 u20 20) u84 84) u90 90),Z7821,(R Z969 u91 91)⟩,⟨Z1867,(R Z5573 u117 117),Z1867,Z1867⟩,⟨(R (R Z2877 u117 117) u127 127),Z6516,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4168 u20 20) u84 84),(R (R Z7283 u75 75) u108 108),Z289⟩,⟨(R Z1203 u20 20),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u56 Z2036 56),(R Z5739 u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3121 u108 108),(R Z6686 u55 55),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z436 u75 75),Z4432,(R Z7535 u108 108),(R Z436 u75 75)⟩,⟨(R u63 Z1572 63),(R (R Z5325 u90 90) u91 91),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6018,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R Z6835 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),(R Z4941 u90 90),(R Z7727 u108 108),(R u7 Z720 7)⟩,⟨Z1750,(R Z5435 u91 91),Z1750,Z1750⟩,⟨Z2633,Z6350,Z2633,Z2633⟩,⟨Z3641,Z6923,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7158,(R u1 Z40 1)⟩,⟨Z1077,(R (R Z5105 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1919,Z5606,Z1919,Z1919⟩,⟨(R u57 Z2945 57),(R Z6550 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4263 u90 90),Z7345,(R u7 Z310 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5217 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2082 u120 120),(R Z5784 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6729,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4539 u117 117),(R Z7590 u28 28),(R Z514 u12 12)⟩,⟨Z1639,(R Z5347 u90 90),Z1639,Z1639⟩,⟨(R u107 Z2434 107),Z6074,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,Z6856,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4967,(R (R Z7747 u28 28) u55 55),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1766,(R Z5462 u91 91),Z1766,Z1766⟩,⟨Z2664,(R Z6400 u55 55),Z2664,Z2664⟩,⟨Z3696,Z6976,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3903 u20 20) u84 84),(R Z7209 u75 75),Z87⟩,⟨Z1116,(R (R Z5128 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1951,(R Z5639 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2961 121),Z6593,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4319 u91 91),Z7383,(R u71 Z330 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5260,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2140,Z5855,Z2140,Z2140⟩,⟨Z3328,(R (R Z6763 u55 55) u75 75),Z3328,Z3328⟩⟩,⟨⟨Z620,(R Z4659 u117 117),(R Z7626 u55 55),Z620⟩,⟨(R u1 Z1677 1),(R Z5374 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2509 57),Z6136,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z6872,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z843 65),Z4995,(R (R (R Z7765 u28 28) u55 55) u108 108),(R u65 Z843 65)⟩,⟨Z1819,(R Z5494 u91 91),Z1819,Z1819⟩,⟨Z2706,(R Z6434 u108 108),Z2706,Z2706⟩,⟨Z3741,Z7003,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R (R Z7049 u75 75) u108 108),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),(R (R Z5068 u20 20) u84 84),(R Z7799 u108 108),(R Z915 u90 90)⟩,⟨Z1845,Z5536,Z1845,Z1845⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6492 u55 55),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4136 u20 20) u84 84),(R (R Z7255 u28 28) u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5167 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z5700,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6646,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4380,Z7514,(R u71 Z370 71)⟩,⟨(R u126 Z1536 126),Z5301,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2256,Z5996,Z2256,Z2256⟩,⟨Z3384,(R Z6808 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4917 u20 20) u84 84) u117 117),Z7706,(R (R Z677 u30 30) u46 46)⟩,⟨Z1730,(R Z5419 u91 91),Z1730,Z1730⟩,⟨Z2596,(R Z6226 u75 75),Z2596,Z2596⟩,⟨Z3613,(R Z6897 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7131 u28 28),(R u65 Z28 65)⟩,⟨Z1046,(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z7827 u108 108),Z1046⟩,⟨Z1871,Z5588,Z1871,Z1871⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),(R Z6529 u55 55),(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4181 u20 20) u84 84),Z7313,Z294⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5198 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2047 56),Z5761,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z6700 u55 55) u108 108),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z459,Z4443,(R Z7548 u108 108),Z459⟩,⟨(R Z1600 u91 91),(R Z5330 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2342 u110 110),(R Z6026 u55 55),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3443,(R Z6840 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4946 u90 90),(R Z7734 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1754,(R (R Z5439 u91 91) u117 117),Z1754,Z1754⟩,⟨Z2645,(R Z6362 u28 28),Z2645,Z2645⟩,⟨Z3647,(R Z6949 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7163 u108 108),(R u1 Z44 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1923 u117 117),Z5612,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),(R Z6561 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4283 u90 90),(R Z7353 u28 28),(R u7 Z317 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5227,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),Z5821,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3302 126),Z6739,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4560,(R Z7594 u28 28),(R Z519 u43 43)⟩,⟨(R u80 Z1644 80),(R Z5353 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2454,Z6081,Z2454,Z2454⟩,⟨Z3505,Z6860,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z799 80),(R Z4975 u117 117),(R Z7751 u28 28),(R u80 Z799 80)⟩,⟨Z1788,(R Z5468 u91 91),Z1788,Z1788⟩,⟨Z2668,(R Z6409 u28 28),Z2668,Z2668⟩,⟨Z3712,Z6983,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R Z7222 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1123,Z1123⟩,⟨Z1960,Z5653,Z1960,Z1960⟩,⟨Z2965,Z6602,Z2965,Z2965⟩⟩,⟨⟨Z334,(R Z4328 u91 91),Z7390,Z334⟩,⟨Z1474,Z5266,Z1474,Z1474⟩,⟨(R Z2161 u46 46),Z5954,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3337,Z6768,Z3337,Z3337⟩⟩,⟨⟨Z628,Z4674,Z7636,Z628⟩,⟨(R u65 Z1694 65),(R (R Z5378 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),Z6160,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,(R Z6877 u55 55),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z851 65),Z5016,Z7770,(R u65 Z851 65)⟩,⟨Z1823,(R (R Z5504 u91 91) u117 117),Z1823,Z1823⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6448 u55 55),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3754,Z7017,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,Z7062,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z7808 u108 108),(R Z940 u20 20)⟩,⟨Z1851,Z5545,Z1851,Z1851⟩,⟨(R u126 Z2815 126),Z6500,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z247,(R (R Z4140 u20 20) u84 84),(R (R Z7271 u55 55) u75 75),Z247⟩,⟨(R u71 Z1172 71),(R (R Z5173 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R Z5713 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6656,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4392,(R Z7518 u108 108),(R u1 Z398 1)⟩,⟨(R Z1547 u90 90),(R (R Z5314 u90 90) u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6004,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3390,(R Z6814 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z681 80),Z4931,(R Z7714 u108 108),(R u80 Z681 80)⟩,⟨Z1737,(R Z5424 u91 91),Z1737,Z1737⟩,⟨Z2607,Z6248,Z2607,Z2607⟩,⟨Z3617,(R Z6905 u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7141 u108 108),(R u65 Z32 65)⟩,⟨Z1054,(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z7836 u55 55),Z1054⟩,⟨Z1885,Z5593,Z1885,Z1885⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6536 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z298,Z4199,(R Z7322 u28 28),Z298⟩,⟨Z1235,(R (R Z5204 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2067,Z5766,Z2067,Z2067⟩,⟨(R u126 Z3200 126),Z6713,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4490,(R Z7568 u28 28),(R u76 Z467 76)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5335 u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2401,(R Z6036 u75 75),Z2401,Z2401⟩,⟨Z3449,(R (R Z6844 u28 28) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z746 71),(R Z4953 u91 91),(R Z7738 u28 28),(R u71 Z746 71)⟩,⟨Z1758,(R Z5447 u91 91),Z1758,Z1758⟩,⟨Z2652,Z6378,Z2652,Z2652⟩,⟨Z3663,Z6959,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R (R Z7169 u55 55) u108 108),(R u65 Z64 65)⟩,⟨Z1103,(R (R Z5117 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1928,Z5626,Z1928,Z1928⟩,⟨(R u121 Z2953 121),Z6576,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4290 u90 90),(R Z7360 u28 28),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),Z5245,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),Z5830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z6743,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4623,Z7606,(R u80 (R u76 Z589 76) 80)⟩,⟨(R u80 Z1651 80),(R Z5361 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6094,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3521,Z6864,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z808 80),Z4981,(R (R Z7755 u28 28) u108 108),(R u80 Z808 80)⟩,⟨(R u107 Z1793 107),(R Z5482 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2677 56),Z6418,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3727,(R Z6988 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4083,(R Z7232 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R (R Z5141 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1969,Z5664,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6614 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4342 u91 91),Z7489,(R u7 Z340 7)⟩,⟨Z1481,(R Z5273 u117 117),Z1481,Z1481⟩,⟨(R Z2187 u110 110),(R Z5964 u75 75),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3352,Z6774,Z3352,Z3352⟩⟩,⟨⟨Z637,(R Z4716 u117 117),(R Z7646 u28 28),Z637⟩,⟨(R u65 Z1701 65),(R Z5392 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R Z6172 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R Z6884 u75 75),Z3570,Z3570⟩⟩,⟨⟨Z859,Z5040,Z7777,Z859⟩,⟨Z1827,Z5513,Z1827,Z1827⟩,⟨Z2738,Z6460,Z2738,Z2738⟩,⟨Z3760,Z7022,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7097 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z7813 u108 108),(R (R Z964 u84 84) u91 91)⟩,⟨Z1860,Z5561,Z1860,Z1860⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6509,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R (R Z4150 u20 20) u84 84),(R Z7276 u75 75),Z268⟩,⟨Z1182,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z5730,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3115,(R Z6670 u55 55),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z421 65),Z4413,(R Z7526 u28 28),(R u65 Z421 65)⟩,⟨(R u63 Z1560 63),(R (R Z5319 u90 90) u91 91),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2310,Z6010,Z2310,Z2310⟩,⟨Z3420,(R Z6828 u55 55),Z3420,Z3420⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4937 u90 90) u91 91),Z7720,(R Z703 u110 110)⟩,⟨Z1743,(R Z5429 u91 91),Z1743,Z1743⟩,⟨Z2612,Z6270,Z2612,Z2612⟩,⟨Z3632,(R (R Z6913 u75 75) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7152,(R u1 Z36 1)⟩,⟨(R Z1073 u117 117),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z7846,(R Z1073 u117 117)⟩,⟨Z1898,Z5600,Z1898,Z1898⟩,⟨(R u57 Z2937 57),(R Z6544 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4223,Z7335,(R u7 Z305 7)⟩,⟨(R u57 Z1245 57),(R Z5212 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2078,Z5772,Z2078,Z2078⟩,⟨(R u126 Z3206 126),Z6724,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4524,Z7582,(R u76 Z479 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5342 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2415 63),Z6056,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3456,Z6850,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z788 80),(R Z4961 u91 91),(R Z7742 u28 28),(R u80 Z788 80)⟩,⟨Z1762,(R Z5457 u91 91),Z1762,Z1762⟩,⟨Z2660,(R Z6386 u108 108),Z2660,Z2660⟩,⟨Z3677,Z6966,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R Z7185 u75 75),(R u65 Z68 65)⟩,⟨Z1110,(R (R Z5122 u20 20) u84 84),Z1110,Z1110⟩,⟨(R Z1945 u46 46),Z5632,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2957 121),Z6581,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4307 u90 90),Z7367,(R u71 Z326 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5251,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5841,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3322,(R Z6757 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z606,Z4643,Z7616,Z606⟩,⟨(R u1 Z1663 1),(R Z5367 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2490 80),Z6114,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3528,(R Z6868 u55 55),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),Z4986,(R Z7761 u28 28),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),(R Z5488 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2690 u20 20),Z6426,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3735,(R Z6995 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4108 u117 117),(R Z7241 u75 75),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z5149 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u110 110),(R Z5683 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3018,(R Z6626 u55 55),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4355 u91 91) u117 117),(R Z7502 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1490,Z5287,Z1490,Z1490⟩,⟨(R (R u107 Z2236 107) u108 108),Z5978,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3359,Z6794,Z3359,Z3359⟩⟩,⟨⟨Z649,(R (R Z4907 u20 20) u84 84),(R Z7682 u108 108),Z649⟩,⟨Z1713,(R Z5398 u90 90),Z1713,Z1713⟩,⟨Z2560,(R (R Z6196 u28 28) u75 75),Z2560,Z2560⟩,⟨Z3579,Z6889,Z3579,Z3579⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z7783 u108 108),(R Z885 u20 20)⟩,⟨Z1831,(R Z5517 u117 117),Z1831,Z1831⟩,⟨(R Z2744 u61 61),Z6468,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3775,(R Z7031 u108 108),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R Z7041 u75 75),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5065 u20 20) u84 84),(R (R Z7793 u55 55) u108 108),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,Z5525,Z1836,Z1836⟩,⟨(R u62 Z2781 62),Z6484,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R Z7248 u28 28) u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5155 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z5693,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6638 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4372,(R Z7508 u108 108),(R u71 Z367 71)⟩,⟨Z1499,(R Z5294 u117 117),Z1499,Z1499⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z5990 u28 28),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3378,Z6801,Z3378,Z3378⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4914 u20 20) u84 84),Z7698,(R (R Z673 u16 16) u30 30)⟩,⟨Z1724,(R Z5406 u90 90),Z1724,Z1724⟩,⟨Z2582,(R Z6216 u75 75),Z2582,Z2582⟩,⟨Z3596,Z6894,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,Z7122,(R u65 Z25 65)⟩,⟨Z1023,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z7823 u108 108),Z1023⟩,⟨(R Z1868 u108 108),Z5575,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2891 56),(R Z6518 u108 108),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z290,(R (R Z4170 u20 20) u84 84),(R Z7284 u75 75),Z290⟩,⟨Z1210,(R (R Z5193 u90 90) u91 91),Z1210,Z1210⟩,⟨Z2041,Z5741,Z2041,Z2041⟩,⟨(R Z3123 u108 108),(R Z6688 u55 55),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z440,Z4437,Z7537,Z440⟩,⟨Z1574,(R Z5327 u90 90),Z1574,Z1574⟩,⟨Z2334,Z6020,Z2334,Z2334⟩,⟨Z3428,Z6837,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),(R Z4942 u90 90),(R Z7728 u108 108),(R u7 Z722 7)⟩,⟨Z1751,(R Z5436 u91 91),Z1751,Z1751⟩,⟨(R Z2634 u55 55),Z6352,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3642,Z6926,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7159 u108 108),(R u1 Z41 1)⟩,⟨Z1079,(R (R Z5107 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z1920 u117 117),Z5609,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6552 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4266 u90 90),Z7346,(R u7 Z312 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5218 u91 91) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6730 u55 55),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4546,(R Z7591 u28 28),(R (R Z515 u12 12) u43 43)⟩,⟨(R u80 Z1640 80),(R (R Z5348 u90 90) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u107 Z2438 107),Z6076,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3500,Z6857,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4968,(R Z7748 u28 28),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1768,(R Z5465 u91 91),Z1768,Z1768⟩,⟨Z2665,Z6404,Z2665,Z2665⟩,⟨Z3707,(R Z6978 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R Z3915 u91 91),(R (R Z7211 u75 75) u108 108),Z88⟩,⟨Z1118,(R (R Z5131 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1954,Z5641,Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z6594,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4322 u91 91),(R Z7384 u108 108),(R u71 Z331 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5261,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2151,(R Z5858 u117 117),Z2151,Z2151⟩,⟨Z3331,Z6765,Z3331,Z3331⟩⟩,⟨⟨Z621,Z4665,(R Z7627 u108 108),Z621⟩,⟨(R u1 Z1678 1),(R Z5375 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2512 57),Z6142,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R Z6874 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),(R Z4998 u117 117),(R Z7766 u28 28),(R u65 Z845 65)⟩,⟨Z1820,(R (R Z5495 u91 91) u117 117),Z1820,Z1820⟩,⟨(R Z2713 u120 120),Z6440,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3750,Z7010,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,(R (R Z7052 u55 55) u75 75),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5069 u20 20) u84 84) u117 117),Z7801,(R (R Z916 u84 84) u90 90)⟩,⟨Z1847,(R Z5538 u117 117),Z1847,Z1847⟩,⟨(R u62 Z2789 62),(R Z6493 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4137 u20 20) u84 84),(R Z7259 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),(R Z5703 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6650 u55 55),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z387,Z4382,Z7515,Z387⟩,⟨(R u126 Z1541 126),(R Z5303 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2259,Z5998,Z2259,Z2259⟩,⟨Z3385,Z6811,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4919 u20 20) u84 84),Z7707,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1734,(R Z5420 u91 91),Z1734,Z1734⟩,⟨Z2599,(R (R Z6229 u55 55) u75 75),Z2599,Z2599⟩,⟨Z3614,Z6898,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7135 u28 28),(R u65 Z29 65)⟩,⟨Z1047,(R (R (R Z5090 u20 20) u84 84) u91 91),(R Z7828 u108 108),Z1047⟩,⟨Z1873,Z5590,Z1873,Z1873⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),(R Z6530 u55 55),(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4182 u20 20) u84 84),Z7314,Z295⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5200 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2052,Z5762,Z2052,Z2052⟩,⟨(R u126 Z3195 126),(R Z6708 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4455 u117 117),(R Z7553 u108 108),(R Z461 u12 12)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5332 u90 90),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2344 u110 110),(R Z6028 u55 55),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3445,(R Z6841 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4947 u90 90),(R Z7735 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1755,(R Z5441 u91 91),Z1755,Z1755⟩,⟨Z2646,Z6368,Z2646,Z2646⟩,⟨Z3649,Z6950,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,Z7165,(R u1 Z45 1)⟩,⟨(R Z1100 u30 30),(R (R Z5113 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1924,(R Z5613 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R Z6562 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4284 u90 90),(R Z7356 u28 28),(R u71 Z318 71)⟩,⟨Z1355,(R Z5231 u117 117),Z1355,Z1355⟩,⟨(R u57 Z2102 57),(R Z5824 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3303 126),Z6740,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4562,(R Z7595 u28 28),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u80 Z1646 80),(R Z5355 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2459,Z6082,Z2459,Z2459⟩,⟨Z3506,Z6861,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z800 80),Z4977,(R Z7752 u28 28),(R u80 Z800 80)⟩,⟨(R Z1789 u43 43),(R (R Z5469 u91 91) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2671 56),(R Z6410 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3713,Z6985,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4059 u90 90),(R (R Z7223 u75 75) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R (R Z5136 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1962,Z5656,Z1962,Z1962⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6604,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4329 u91 91),(R Z7391 u55 55),(R u7 Z335 7)⟩,⟨Z1475,Z5269,Z1475,Z1475⟩,⟨Z2171,Z5956,Z2171,Z2171⟩,⟨Z3339,Z6771,Z3339,Z3339⟩⟩,⟨⟨Z631,(R Z4679 u117 117),Z7637,Z631⟩,⟨(R u65 Z1695 65),(R Z5380 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2524 57),Z6162,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3566,(R Z6878 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z853 65),Z5019,Z7771,(R u65 Z853 65)⟩,⟨Z1824,Z5509,Z1824,Z1824⟩,⟨(R (R Z2718 u84 84) u120 120),Z6450,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3756,(R Z7018 u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R Z7064 u108 108),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5075 u20 20) u84 84) u90 90),Z7809,(R Z941 u20 20)⟩,⟨Z1854,(R Z5547 u117 117),Z1854,Z1854⟩,⟨(R u126 Z2816 126),Z6502,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z259,(R (R Z4144 u20 20) u84 84),(R Z7272 u75 75),Z259⟩,⟨(R u71 Z1174 71),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z5715,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6658 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4400,Z7519,(R u1 Z404 1)⟩,⟨Z1553,(R (R Z5315 u90 90) u91 91),Z1553,Z1553⟩,⟨(R (R Z2267 u12 12) u43 43),Z6005,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3412,Z6818,Z3412,Z3412⟩⟩,⟨⟨Z683,Z4932,Z7716,Z683⟩,⟨Z1738,(R Z5425 u91 91),Z1738,Z1738⟩,⟨Z2608,Z6252,Z2608,Z2608⟩,⟨Z3618,(R Z6906 u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7146,(R u65 Z33 65)⟩,⟨Z1060,(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R Z7839 u55 55) u108 108),Z1060⟩,⟨Z1888,(R Z5594 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2933 57),(R Z6538 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4203,Z7326,(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),(R Z5206 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2069,Z5768,Z2069,Z2069⟩,⟨(R u126 Z3201 126),Z6717,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4494,Z7572,(R u76 Z470 76)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5338 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u63 Z2404 63),Z6040,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3451,(R Z6846 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z751 71),(R Z4954 u91 91),(R Z7739 u28 28),(R u71 Z751 71)⟩,⟨Z1759,(R Z5452 u91 91),Z1759,Z1759⟩,⟨Z2657,Z6380,Z2657,Z2657⟩,⟨Z3670,(R Z6961 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R Z7179 u75 75),(R u65 Z65 65)⟩,⟨Z1104,(R (R Z5119 u20 20) u84 84),Z1104,Z1104⟩,⟨Z1931,Z5627,Z1931,Z1931⟩,⟨(R u121 Z2954 121),Z6577,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4294 u90 90),Z7364,(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),Z5247,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),(R Z5833 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z6744 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),Z4627,Z7607,(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨(R u80 Z1652 80),(R Z5363 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6098 u55 55),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3522,(R Z6865 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z811,Z4983,(R Z7757 u28 28),Z811⟩,⟨Z1794,(R Z5483 u91 91),Z1794,Z1794⟩,⟨(R u56 Z2678 56),Z6420,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3729,(R Z6991 u55 55),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4091,(R Z7233 u75 75),(R (R Z162 u12 12) u20 20)⟩,⟨Z1128,(R (R Z5142 u20 20) u84 84),Z1128,Z1128⟩,⟨(R Z1971 u110 110),Z5665,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6616 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4343 u91 91),(R Z7491 u28 28),(R u7 Z341 7)⟩,⟨Z1484,Z5275,Z1484,Z1484⟩,⟨(R (R Z2188 u108 108) u110 110),Z5968,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3353,(R Z6775 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z644,(R (R Z4904 u20 20) u84 84),Z7654,Z644⟩,⟨(R u65 Z1703 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z6184 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z6885,Z3572,Z3572⟩⟩,⟨⟨Z864,(R Z5043 u117 117),(R Z7778 u108 108),Z864⟩,⟨Z1828,Z5514,Z1828,Z1828⟩,⟨(R (R Z2740 u55 55) u61 61),Z6462,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3762,(R Z7023 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,Z7101,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z7814 u55 55) u108 108),(R Z966 u84 84)⟩,⟨Z1863,(R Z5562 u117 117),Z1863,Z1863⟩,⟨(R (R Z2874 u117 117) u120 120),Z6510,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z269,(R (R Z4152 u20 20) u84 84),(R Z7278 u75 75),Z269⟩,⟨Z1196,(R (R Z5181 u20 20) u84 84),Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z5732,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3118 u108 108),(R Z6672 u55 55),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z422 65),Z4422,(R Z7529 u28 28),(R u65 Z422 65)⟩,⟨(R u63 Z1562 63),(R (R Z5320 u90 90) u91 91),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6012,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,Z6832,Z3422,Z3422⟩⟩,⟨⟨Z705,(R Z4938 u90 90),(R Z7722 u55 55),Z705⟩,⟨Z1744,(R Z5431 u91 91),Z1744,Z1744⟩,⟨Z2613,Z6272,Z2613,Z2613⟩,⟨Z3633,(R (R Z6916 u55 55) u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,Z7153,(R u1 Z37 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z5100 u20 20) u84 84) u91 91),(R Z7847 u55 55),(R Z1074 u117 117)⟩,⟨Z1899,Z5601,Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R Z6545 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u117 117),Z7337,(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R Z5214 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),(R Z5775 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3208 126),Z6725,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4527,(R Z7587 u55 55),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5344 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6058,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3458,Z6851,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z4962 u91 91) u117 117),(R Z7743 u28 28),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1763,(R Z5458 u91 91),Z1763,Z1763⟩,⟨Z2661,Z6392,Z2661,Z2661⟩,⟨Z3689,(R Z6967 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R (R Z7187 u55 55) u75 75),(R u65 Z69 65)⟩,⟨Z1113,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1113,Z1113⟩,⟨(R Z1948 u46 46),Z5633,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2958 121),Z6584,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4313 u91 91),Z7372,(R u71 Z327 71)⟩,⟨Z1447,(R Z5254 u117 117),Z1447,Z1447⟩,⟨(R u121 Z2126 121),(R Z5843 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,(R Z6758 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z609,Z4651,Z7618,Z609⟩,⟨(R u1 Z1666 1),(R Z5368 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2500 80),Z6118,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3531,Z6869,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z825 1),(R Z4987 u117 117),(R (R Z7762 u28 28) u55 55),(R u1 Z825 1)⟩,⟨(R u107 Z1808 107),(R Z5489 u91 91),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2694,Z6428,Z2694,Z2694⟩,⟨Z3737,(R Z6996 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4114,(R Z7242 u75 75),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5150 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u110 110),Z5685,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6628 u55 55),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4356 u91 91) u117 117),Z7503,(R u71 Z363 71)⟩,⟨Z1495,(R Z5288 u117 117),Z1495,Z1495⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z5980,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3372,Z6795,Z3372,Z3372⟩⟩,⟨⟨Z650,(R (R Z4908 u20 20) u84 84),(R Z7691 u28 28),Z650⟩,⟨Z1715,(R (R Z5399 u90 90) u117 117),Z1715,Z1715⟩,⟨Z2573,(R Z6200 u75 75),Z2573,Z2573⟩,⟨Z3589,Z6890,Z3589,Z3589⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5059 u20 20) u84 84),(R Z7787 u108 108),(R Z887 u20 20)⟩,⟨Z1832,Z5519,Z1832,Z1832⟩,⟨Z2772,Z6470,Z2772,Z2772⟩,⟨Z3776,(R Z7032 u108 108),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R Z7047 u75 75),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R Z5066 u20 20) u84 84),(R Z7796 u55 55),(R Z913 u84 84)⟩,⟨Z1837,Z5530,Z1837,Z1837⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6486,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R Z7251 u28 28) u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5165 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),(R Z5694 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R Z6640 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4376,(R Z7512 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u126 Z1530 126),Z5296,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2253,(R Z5992 u28 28),Z2253,Z2253⟩,⟨Z3380,(R Z6805 u55 55),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4915 u20 20) u84 84),Z7699,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1726,(R (R Z5413 u90 90) u117 117),Z1726,Z1726⟩,⟨Z2585,(R (R Z6220 u75 75) u108 108),Z2585,Z2585⟩,⟨Z3609,Z6895,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3831,Z7123,(R u65 Z26 65)⟩,⟨Z1032,(R (R (R Z5086 u20 20) u84 84) u90 90),Z7825,Z1032⟩,⟨(R Z1869 u108 108),Z5579,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2894 56),Z6524,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z291,(R (R Z4172 u20 20) u84 84),(R (R Z7287 u75 75) u108 108),Z291⟩,⟨Z1222,(R Z5196 u90 90),Z1222,Z1222⟩,⟨(R u56 Z2042 56),(R Z5743 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6694 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z446,Z4439,Z7541,Z446⟩,⟨Z1581,(R Z5328 u90 90),Z1581,Z1581⟩,⟨Z2336,Z6022,Z2336,Z2336⟩,⟨Z3430,(R Z6838 u55 55),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),(R Z4944 u90 90),(R (R Z7729 u55 55) u108 108),(R u7 Z723 7)⟩,⟨Z1752,(R Z5437 u91 91),Z1752,Z1752⟩,⟨(R Z2635 u55 55),Z6354,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3644,(R Z6928 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,Z7160,(R u1 Z42 1)⟩,⟨Z1082,(R (R Z5108 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z1921 u117 117),Z5610,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2947 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4270 u90 90),Z7347,(R u7 Z315 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5220 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6731 u75 75),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4548,(R Z7592 u28 28),(R (R Z517 u12 12) u43 43)⟩,⟨(R u80 Z1642 80),(R Z5350 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u107 Z2440 107),Z6078,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3501,Z6858,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4972,(R Z7749 u28 28),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1771,(R Z5466 u91 91),Z1771,Z1771⟩,⟨Z2666,Z6406,Z2666,Z2666⟩,⟨Z3708,(R Z6981 u55 55),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4049 u20 20) u84 84),(R (R Z7217 u28 28) u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R (R Z5132 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1956,Z5645,Z1956,Z1956⟩,⟨(R u121 Z2963 121),Z6596,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4326 u91 91),(R Z7387 u55 55),(R u71 Z332 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5262,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2157 u46 46),Z5926,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3333,Z6766,Z3333,Z3333⟩⟩,⟨⟨Z623,Z4666,(R Z7633 u28 28),Z623⟩,⟨(R u65 Z1689 65),(R Z5376 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2515 57),Z6148,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,Z6875,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),Z5007,(R (R Z7768 u28 28) u55 55),(R u65 Z847 65)⟩,⟨Z1821,(R Z5497 u91 91),Z1821,Z1821⟩,⟨(R (R Z2714 u84 84) u120 120),Z6442,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3752,Z7011,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z7056,(R u1 Z14 1)⟩,⟨Z917,(R (R Z5071 u20 20) u84 84),Z7803,Z917⟩,⟨Z1848,Z5540,Z1848,Z1848⟩,⟨(R u62 Z2790 62),(R Z6494 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4138 u20 20) u84 84),(R (R Z7261 u75 75) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5170 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z5710,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z6652 u55 55),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),Z4390,Z7516,(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),(R Z5308 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6000,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3386,Z6812,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z679 80),Z4925,Z7712,(R u80 Z679 80)⟩,⟨Z1735,(R Z5421 u91 91),Z1735,Z1735⟩,⟨Z2602,(R (R Z6232 u55 55) u75 75),Z2602,Z2602⟩,⟨Z3615,Z6899,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z7139,(R u65 Z30 65)⟩,⟨Z1049,(R (R (R Z5091 u20 20) u84 84) u91 91),Z7830,Z1049⟩,⟨Z1874,Z5591,Z1874,Z1874⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z6532 u55 55),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4183 u20 20) u84 84),(R Z7319 u55 55),Z296⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5201 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2057,Z5763,Z2057,Z2057⟩,⟨(R u126 Z3197 126),(R Z6709 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4470,(R Z7557 u108 108),(R Z462 u12 12)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5333 u90 90),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2345 u110 110),Z6030,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3446,(R Z6842 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4950 u90 90),(R Z7736 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1756,(R Z5444 u91 91),Z1756,Z1756⟩,⟨Z2647,Z6370,Z2647,Z2647⟩,⟨Z3651,Z6954,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R Z7166 u55 55),(R u65 Z62 65)⟩,⟨(R Z1101 u30 30),(R (R Z5115 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1925,Z5615,Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R (R Z6568 u28 28) u55 55),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4286 u90 90),(R Z7357 u28 28),(R u71 Z319 71)⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5826,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3306 126),Z6741,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4575 u117 117),(R (R Z7596 u28 28) u55 55),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u80 Z1649 80),(R Z5356 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6084,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3517,(R Z6862 u55 55),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4979,(R (R Z7753 u28 28) u55 55),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1790 u43 43),(R Z5471 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2672 56),(R Z6412 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3715,Z6986,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,(R (R Z7226 u55 55) u75 75),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,(R (R Z5138 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1963,(R Z5659 u117 117),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6610,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4338 u91 91),(R Z7392 u108 108),(R u7 Z337 7)⟩,⟨Z1476,Z5270,Z1476,Z1476⟩,⟨(R (R Z2183 u108 108) u110 110),Z5958,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3341,Z6772,Z3341,Z3341⟩⟩,⟨⟨Z632,Z4686,Z7638,Z632⟩,⟨(R u65 Z1698 65),(R Z5390 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2525 57),Z6164,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3568,(R Z6879 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z854 65),(R Z5032 u117 117),(R Z7772 u108 108),(R u65 Z854 65)⟩,⟨Z1825,Z5510,Z1825,Z1825⟩,⟨Z2725,Z6452,Z2725,Z2725⟩,⟨Z3757,Z7019,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,Z7089,(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5076 u20 20) u84 84) u90 90),Z7810,(R Z942 u20 20)⟩,⟨Z1856,Z5549,Z1856,Z1856⟩,⟨(R u126 Z2818 126),Z6506,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z263,(R (R Z4147 u20 20) u84 84),(R Z7273 u75 75),Z263⟩,⟨(R u71 Z1175 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z5726,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6664,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4407 u117 117),Z7520,(R u1 Z405 1)⟩,⟨Z1554,(R (R Z5316 u90 90) u91 91),Z1554,Z1554⟩,⟨(R Z2268 u12 12),Z6006,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3413,Z6822,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z689 80),(R Z4933 u117 117),Z7718,(R u80 Z689 80)⟩,⟨Z1740,(R Z5426 u91 91),Z1740,Z1740⟩,⟨Z2610,(R Z6256 u28 28),Z2610,Z2610⟩,⟨Z3619,(R Z6910 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7147,(R u65 Z34 65)⟩,⟨Z1070,(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z7844 u108 108),Z1070⟩,⟨Z1893,Z5596,Z1893,Z1893⟩,⟨(R u57 Z2935 57),(R Z6540 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4214,(R Z7331 u55 55),(R u7 Z303 7)⟩,⟨(R u57 Z1242 57),(R Z5208 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2074,Z5769,Z2074,Z2074⟩,⟨(R u126 Z3203 126),Z6719,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z473,Z4506,(R Z7578 u28 28),Z473⟩,⟨Z1606,(R Z5340 u90 90),Z1606,Z1606⟩,⟨(R u63 Z2409 63),Z6046,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3452,(R (R Z6847 u28 28) u55 55),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4955 u91 91),(R (R Z7740 u28 28) u55 55),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1760,(R Z5454 u91 91),Z1760,Z1760⟩,⟨Z2658,Z6382,Z2658,Z2658⟩,⟨Z3671,Z6964,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z7182 u75 75),(R u65 Z66 65)⟩,⟨Z1105,(R (R Z5120 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1937,(R Z5628 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6578,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4298 u90 90) u117 117),Z7365,(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),Z5248,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5838,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,Z6745,Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4635 u117 117),Z7613,Z599⟩,⟨Z1654,(R Z5365 u90 90),Z1654,Z1654⟩,⟨Z2488,(R Z6100 u55 55),Z2488,Z2488⟩,⟨Z3524,Z6866,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),Z4984,(R (R Z7759 u28 28) u108 108),(R u1 Z814 1)⟩,⟨(R u107 Z1796 107),(R (R Z5484 u91 91) u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2680,Z6422,Z2680,Z2680⟩,⟨Z3732,(R Z6992 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4095,(R (R Z7234 u75 75) u108 108),(R Z163 u12 12)⟩,⟨Z1129,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1129,Z1129⟩,⟨(R Z1972 u110 110),(R Z5668 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6620,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4346 u91 91),Z7494,(R u7 Z344 7)⟩,⟨Z1485,Z5285,Z1485,Z1485⟩,⟨(R u107 Z2226 107),Z5974,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3355,Z6777,Z3355,Z3355⟩⟩,⟨⟨Z646,(R (R (R Z4905 u20 20) u84 84) u90 90),Z7673,Z646⟩,⟨(R u65 Z1704 65),(R Z5395 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6188 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z6887,Z3574,Z3574⟩⟩,⟨⟨Z873,(R Z5047 u117 117),Z7780,Z873⟩,⟨Z1829,Z5515,Z1829,Z1829⟩,⟨(R (R Z2741 u55 55) u61 61),Z6464,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3763,(R Z7026 u55 55),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7102,(R u65 Z22 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5081 u20 20) u84 84) u90 90),Z7815,(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1865 u108 108),Z5564,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6512,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4161 u20 20) u84 84),(R (R Z7279 u75 75) u108 108),Z270⟩,⟨(R u56 Z1197 56),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2023 71),(R Z5734 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3119,Z6680,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z430 65),Z4427,Z7532,(R u65 Z430 65)⟩,⟨(R u63 Z1566 63),(R (R Z5321 u90 90) u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6014 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,Z6833,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),(R Z4939 u90 90),(R Z7723 u108 108),(R u7 Z716 7)⟩,⟨Z1746,(R Z5432 u91 91),Z1746,Z1746⟩,⟨Z2623,Z6276,Z2623,Z2623⟩,⟨Z3635,Z6920,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z7154 u108 108),(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),(R (R Z5102 u20 20) u84 84),(R Z7848 u55 55),(R Z1075 u117 117)⟩,⟨Z1902,Z5602,Z1902,Z1902⟩,⟨(R u57 Z2940 57),(R Z6546 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4258 u90 90),Z7338,(R u7 Z308 7)⟩,⟨(R u121 Z1279 121),(R Z5215 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),Z5777,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6726,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z484,Z4530,(R Z7588 u28 28),Z484⟩,⟨Z1637,(R Z5345 u90 90),Z1637,Z1637⟩,⟨(R u107 Z2428 107),Z6060,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3489,(R Z6852 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4964 u91 91),(R (R Z7744 u28 28) u108 108),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1764,(R Z5459 u91 91),Z1764,Z1764⟩,⟨Z2662,Z6394,Z2662,Z2662⟩,⟨Z3690,(R Z6972 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R Z7203 u75 75),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5125 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z1949 u46 46),(R Z5634 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2959 121),(R Z6588 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4315 u91 91),Z7375,(R u71 Z328 71)⟩,⟨Z1461,Z5256,Z1461,Z1461⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z6759 u75 75),Z3325,Z3325⟩⟩,⟨⟨Z615,Z4654,(R Z7619 u108 108),Z615⟩,⟨(R u1 Z1668 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6120,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3534,(R Z6870 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z827 1),Z4989,(R (R Z7763 u28 28) u108 108),(R u1 Z827 1)⟩,⟨Z1814,(R (R Z5490 u91 91) u117 117),Z1814,Z1814⟩,⟨Z2695,Z6430,Z2695,Z2695⟩,⟨Z3738,(R (R Z6997 u28 28) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4123 u20 20) u84 84),(R Z7243 u75 75),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5151 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z5687,Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z6632,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4362 u91 91),Z7505,(R u71 Z364 71)⟩,⟨Z1496,Z5290,Z1496,Z1496⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z5984,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3373,Z6797,Z3373,Z3373⟩⟩,⟨⟨Z651,(R (R Z4909 u20 20) u84 84),(R Z7692 u28 28),Z651⟩,⟨Z1717,(R Z5401 u90 90),Z1717,Z1717⟩,⟨Z2576,(R Z6208 u75 75),Z2576,Z2576⟩,⟨Z3591,(R Z6891 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z897,(R (R Z5060 u20 20) u84 84),Z7789,Z897⟩,⟨Z1833,Z5521,Z1833,Z1833⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6472,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3778,(R (R Z7033 u55 55) u108 108),Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38138 ok38138)
