import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35175 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981868290710913048) (lf 91262686642208) (lf 90117)) (node (lf 783720904639398026) (lf 9150485875051465343020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 9371972920119112007752) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 134702925807678) (lf 958565) (lf 958565))) (node (node (lf 81000834017446539126980612) (lf 13691347020) (lf 7674737338654227218470) (lf 81000834017446539126980612)) (node (lf 135802505339063) (lf 1008916274136809524) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 1117015860944126048) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249067201) (lf 84664543035400) (lf 17249067201) (lf 17249067201))) (node (node (lf 10268876947) (lf 1144039658134208523) (lf 10268876947) (lf 10268876947)) (node (lf 14161633475) (lf 9371864823832450269238) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 137998641790996) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 666609712141336588) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 9150503878454858579992) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 125359358771296) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876169) (lf 1130512369127571492) (lf 1876169) (lf 1876169)) (node (lf 3375457) (lf 747678907909849108) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1204359) (lf 954857688331354156) (lf 999906875724562464) (lf 1204359)) (node (lf 103365704237220) (lf 8412697176895033917484) (lf 103365704237220) (lf 103365704237220)) (node (lf 15101206729) (lf 8486484170782192386124) (lf 15101206729) (lf 15101206729)) (node (lf 17114783975) (lf 1130517868967493702) (lf 17114783975) (lf 17114783975))) (node (node (lf 647199) (lf 16644104312) (lf 12348751920) (lf 647199)) (node (lf 1116998273120780440) (lf 1035944469373550644) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245066955) (lf 134700106678280) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 882795691481792520) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 9371720692151699734552) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747322053) (lf 8486529194683838267446) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859683) (lf 138001460477974) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 765688905285681164) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 9372062965723380514840) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 1103490771497566246) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 91262015504406) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 112159514787892) (lf 936838887815643172) (lf 2483134469)) (node (lf 12819226795) (lf 9372062976718496792620) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 8486484175180238897236) (lf 14698569923) (lf 14698569923)) (node (lf 1007723) (lf 76967290437640) (lf 1007723) (lf 1007723))) (node (node (lf 7600842271574581133446) (lf 954875280517398604) (lf 1071961177267748926) (lf 7600842271574581133446)) (node (lf 140200686117039) (lf 1144039658134208564) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305051) (lf 138001460477960) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 101166478606344) (lf 3211535) (lf 3211535))) (node (node (lf 1270031589404983306) (lf 8264961083723387158552) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 56630151028807) (lf 136352327729216) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134568224772871192612) (lf 138001058578458) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342663) (lf 7453250294686092181516) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565667) (lf 7822239236948668891180) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 9150566950839874437184) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958097) (lf 1130512369530224682) (lf 1958097) (lf 1958097)) (node (lf 3424633) (lf 104465953177622) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 12214951990) (lf 828755801064947750) (lf 1368199)) (node (lf 100067571941522) (lf 15301640244) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098999269653364932) (lf 8486511200076538052698) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058959936684220) (lf 891794094777597960) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1812111379) (lf 1144030862645379156) (lf 936856480538820676) (lf 1812111379)) (node (lf 1153027620231151800) (lf 7822284278442500816950) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321423) (lf 137998104707084) (lf 15101321423) (lf 15101321423)) (node (lf 3244315) (lf 891820483057057800) (lf 3244315) (lf 3244315))) (node (node (lf 120958896783500) (lf 7822284261949826400280) (lf 120958896783500) (lf 120958896783500)) (node (lf 48933703852103) (lf 13691076684) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007367) (lf 138001863180320) (lf 15504007367) (lf 15504007367)) (node (lf 3375445) (lf 81369766215700) (lf 3375445) (lf 3375445))) (node (node (lf 1035927981061849222) (lf 136350985551916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 9150503904843137646664) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 16442392624) (lf 2056437) (lf 2056437)) (node (lf 3408255) (lf 828755800259641370) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 155659) (lf 83571944275992) (lf 91265370996768) (lf 155659)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 1117002666804592712) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 1103490773510832196) (lf 2007269) (lf 2007269))) (node (node (lf 112711552868493) (lf 14630469643) (lf 999890383050309670) (lf 112711552868493)) (node (lf 1107989974287311026) (lf 1144024264971190324) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 53332287234073) (lf 9371981942711529554020) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105569) (lf 90162369658888) (lf 2105569) (lf 2105569))) (node (node (lf 14295441557) (lf 774702702281457688) (lf 14295441557) (lf 14295441557)) (node (lf 55531042021443) (lf 8486457137089800208438) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332287299617) (lf 1130517865612050452) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 6124985642184786214924) (lf 3457325) (lf 3457325))) (node (node (lf 10625612834976808763408) (lf 954846691000483864) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 99740291179273090748661770) (lf 139653010145376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084363) (lf 1130517866685792292) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 891794094777827348) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 1008900883859898412) (lf 747687701318516772) (lf 1335435)) (node (lf 1433647) (lf 8412724198492798189612) (lf 1433647) (lf 1433647)) (node (lf 8265082710607389065360) (lf 8412724216084984234060) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 1130517869235929162) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302673) (lf 17046683659) (lf 891820483057057840) (lf 1302673)) (node (lf 1548461) (lf 1026940568519524404) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029675210) (lf 137999044263944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 1071946878649925640) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 918817891967991832) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111478853765) (lf 1035927976967716918) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 138002265882646) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 7010456379322219577356) (lf 3375425) (lf 3375425))) (node (node (lf 15235080355) (lf 900814488306352172) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 7822338327135587500096) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 1103496269055787046) (lf 61030076833871) (lf 61030076833871)) (node (lf 3244399) (lf 5905842198) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630814725) (lf 123154362794036) (lf 882806693040783396) (lf 4630814725)) (node (lf 16040583343) (lf 954863182198259764) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 8412724220483030745172) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007725) (lf 76969035268104) (lf 1007725) (lf 1007725))) (node (node (lf 3288473613) (lf 1008918476045942860) (lf 1071964475802632260) (lf 3288473613)) (node (lf 864796144030826654) (lf 105565330604086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 138001997414408) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 114354578391048) (lf 3326223) (lf 3326223))) (node (node (lf 14698143899) (lf 105563317338136) (lf 14698143899) (lf 14698143899)) (node (lf 12027736546106338197510) (lf 119860189937736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789637) (lf 1130514567479771162) (lf 15369789637) (lf 15369789637)) (node (lf 3260747) (lf 855785093665898508) (lf 3260747) (lf 3260747))) (node (node (lf 1026915284114751620) (lf 819749697295401004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990906280989769924) (lf 9150593972437638709312) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1007735) (lf 138000118513706) (lf 1007735) (lf 1007735)) (node (lf 3539321) (lf 130854232637462) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138699) (lf 1008906381149601846) (lf 855785095410728998) (lf 1138699)) (node (lf 11363716796102272647188) (lf 17046683700) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098999269653250196) (lf 9371972930014716657754) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884496544902529118) (lf 999880487445102600) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422773267) (lf 1035947770123173978) (lf 7674755370644922777670) (lf 3422773267)) (node (lf 4765294659) (lf 7822320307239519846454) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862815) (lf 1130512367516958732) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244321) (lf 1071964470836232200) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 864774698452910104) (lf 2214846491) (lf 2214846491)) (node (lf 44535120437257) (lf 123159530176596) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 16845045792) (lf 16577781959) (lf 16577781959)) (node (lf 3490133) (lf 936830091722489876) (lf 3490133) (lf 3490133))) (node (node (lf 2617548809) (lf 7822284272944942678060) (lf 2617548809) (lf 2617548809)) (node (lf 14027448519) (lf 9150539933640156676168) (lf 14027448519) (lf 14027448519)) (node (lf 2056439) (lf 134702926594110) (lf 2056439) (lf 2056439)) (node (lf 3539327) (lf 7674611231267590848538) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548883) (lf 94561490010123) (lf 111063023042592) (lf 548883)) (node (lf 24741897609229) (lf 9371864818334892130348) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 8265096220299510841420) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 1130517868833275972) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 15301640203) (lf 93464394334250) (lf 7527046280383705464964)) (node (lf 106115288719513) (lf 1026932871938015284) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 1144040757645885542) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 107756703186952) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 7379472332187444281368) (lf 30238650343447) (lf 30238650343447)) (node (lf 55531042086981) (lf 8412697182392592056374) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 16844587030) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375413) (lf 7010429357724455305228) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972919787536) (lf 8412724187497681911832) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410416455883) (lf 139653278580836) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261609034) (lf 1130496976098770982) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457381) (lf 101165002588180) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 1116987274648551468) (lf 7453232293481722200100) (lf 1597603)) (node (lf 7449485359) (lf 1026915280154820652) (lf 7449485359) (lf 7449485359)) (node (lf 12470404363979179180050) (lf 1026932872340865100) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 206716307161204) (lf 1130534361910591562) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433739) (lf 954873081225707592) (lf 108857557303344) (lf 1433739)) (node (lf 69823350956063) (lf 1144034160575987764) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956382669815962) (lf 137999715434504) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 882796790993436680) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421438472) (lf 1026904284635496472) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125908377182341) (lf 109964048269376) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 138003608223766) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 8781343810401557757964) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 1008900880973856812) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 9150503900445091135552) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 91267720216614) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3482023) (lf 90165859352598) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 126452897726516) (lf 855774095059959844) (lf 11074183301)) (node (lf 11215908654132681342992) (lf 1116992771199516724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 8486529211176512684116) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 81365337014280) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 981901276059746388) (lf 114361558040656) (lf 5435957257)) (node (lf 9371810785588483047582) (lf 119858981978166) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810645) (lf 138002668584968) (lf 1810645) (lf 1810645)) (node (lf 3277077) (lf 108863999754248) (lf 3277077) (lf 3277077))) (node (node (lf 12684845205) (lf 119856968712216) (lf 12684845205) (lf 12684845205)) (node (lf 13893165251) (lf 13422641224) (lf 13893165251) (lf 13893165251)) (node (lf 1892455) (lf 1130534358689366042) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 8781559983183671934988) (lf 3457357) (lf 3457357))) (node (node (lf 1368103) (lf 109962706092076) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1035933474525855808) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 138001460478000) (lf 1007715) (lf 1007715)) (node (lf 3391869) (lf 108857557303318) (lf 3391869) (lf 3391869)))) (node (node (node (lf 614411) (lf 1116992772206690358) (lf 936849888703545382) (lf 614411)) (node (lf 11437260579116744491030) (lf 981890277923356724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14899888326) (lf 1144034160576118874) (lf 14899888326) (lf 14899888326)) (node (lf 140203773386943) (lf 91262015422472) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161191059) (lf 1035951068658057312) (lf 999907975236354118) (lf 14161191059)) (node (lf 5570617411) (lf 9150485880549023481910) (lf 5570617411) (lf 5570617411)) (node (lf 140202699612367) (lf 137998641578004) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227943) (lf 999907975236206600) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 8412616101106624823320) (lf 2080595991) (lf 2080595991)) (node (lf 12101460473106039078920) (lf 136353669906516) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9076870067985174806694) (lf 1130494776941264932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 738671708655091732) (lf 3359067) (lf 3359067))) (node (node (lf 162730271342600) (lf 8486367059599694495788) (lf 162730271342600) (lf 162730271342600)) (node (lf 14966972619) (lf 9150566955237920948296) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 12349038680) (lf 2056419) (lf 2056419)) (node (lf 83571943833624) (lf 101165405241370) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 1138821) (lf 11543085067) (lf 999903577189629984) (lf 1138821)) (node (lf 11068532857727317475340) (lf 954857686116761644) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027432137) (lf 9150539935839179931724) (lf 14027432137) (lf 14027432137)) (node (lf 7986798647) (lf 1103512763743715396) (lf 7986798647) (lf 7986798647))) (node (node (lf 253963) (lf 15436177510) (lf 855777393594843178) (lf 253963)) (node (lf 105565532897432) (lf 1144026463994478644) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584825608357357961290) (lf 16845283376) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 122052099178504) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 8264916047727113371672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111478853827) (lf 8486511180285328752694) (lf 117111478853827) (lf 117111478853827)) (node (lf 140752589668572) (lf 138000118136854) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506485) (lf 7674512144379207122956) (lf 3506485) (lf 3506485))) (node (node (lf 3422871587) (lf 9150611964845915668504) (lf 3422871587) (lf 3422871587)) (node (lf 927853687049044106) (lf 16643981418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742821) (lf 138001058676774) (lf 7315742821) (lf 7315742821)) (node (lf 3408231) (lf 8191291198819703324692) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409359877) (lf 425995) (lf 101166076002340) (lf 1409359877)) (node (lf 4228243495) (lf 9150620983040286703660) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1117004865827848268) (lf 14295916691) (lf 14295916691)) (node (lf 17249018041) (lf 134706147213400) (lf 17249018041) (lf 17249018041))) (node (node (lf 1695879) (lf 1035937874518523976) (lf 891817192172601406) (lf 1695879)) (node (lf 11732696719070564040734) (lf 1117015860944044084) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6241869901) (lf 16442064904) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 91265370996744) (lf 3244301) (lf 3244301))) (node (node (lf 12349284500) (lf 7379517368183718068248) (lf 12349284500) (lf 12349284500)) (node (lf 8412670170696942895236) (lf 123158187999296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162520133) (lf 1130493676758532122) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162439) (lf 7305658327697637818380) (lf 3162439) (lf 3162439))) (node (node (lf 6778363941) (lf 1116987273641361452) (lf 6778363941) (lf 6778363941)) (node (lf 100344827939109294114897932) (lf 954868681233039424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718415) (lf 138000118186026) (lf 17114718415) (lf 17114718415)) (node (lf 3539315) (lf 91265370996758) (lf 3539315) (lf 3539315)))) (node (node (node (lf 73735) (lf 139647037456436) (lf 891802892078989348) (lf 73735)) (node (lf 3557187603) (lf 13690830900) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726246480931749908) (lf 1035944469642133588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105533) (lf 747678904554258440) (lf 2105533) (lf 2105533))) (node (node (lf 14026940557) (lf 1026937272333533268) (lf 8191291221909447508030) (lf 14026940557)) (node (lf 175926223028272) (lf 12214681654) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451407) (lf 134706147213320) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 130854232637448) (lf 3277079) (lf 3277079))) (node (node (lf 14832279693) (lf 10201415704) (lf 14832279693) (lf 14832279693)) (node (lf 1646665) (lf 119860458373196) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219142) (lf 16844718112) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 747678904554274836) (lf 3244369) (lf 3244369))) (node (node (lf 88859811120685952352403462) (lf 123156845821996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 1144019866924957760) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 134703730999344) (lf 811059) (lf 811059)) (node (lf 3506557) (lf 909811792090497050) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1663115) (lf 13422878792) (lf 7305766428382346068006) (lf 1663115)) (node (lf 11437512784544503480342) (lf 1116998268757737524) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135254830104774) (lf 9150612004428334268512) (lf 135254830104774) (lf 135254830104774)) (node (lf 9445881521099197104318) (lf 108856348950536) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1220629) (lf 1035953267681312868) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 8265060179407863906358) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161129118) (lf 1103473178103300116) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457321) (lf 999913472794427400) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 7822338305145354944536) (lf 6375596055) (lf 6375596055)) (node (lf 14027399365) (lf 126458467762266) (lf 14027399365) (lf 14027399365)) (node (lf 2040039) (lf 101166076616740) (lf 2040039) (lf 2040039)) (node (lf 3162463) (lf 7231871355800711905300) (lf 3162463) (lf 3162463))) (node (node (lf 90068884478223274941366282) (lf 7527172396562072010796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 9150593976835685220424) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1130512370872401982) (lf 1859763) (lf 1859763)) (node (lf 864774700399067160) (lf 7674737332057157451802) (lf 864774700399067160) (lf 864774700399067160)))))) (node (node (node (node (node (lf 155653) (lf 1008889888475185176) (lf 101166210138144) (lf 155653)) (node (lf 95669055742090) (lf 9371846803936382615596) (lf 95669055742090) (lf 95669055742090)) (node (lf 53331750363153) (lf 1035937872572366920) (lf 53331750363153) (lf 53331750363153)) (node (lf 958549) (lf 138001460691006) (lf 958549) (lf 958549))) (node (node (lf 9731940485) (lf 14228185172) (lf 891803991590617126) (lf 9731940485)) (node (lf 105015642841255) (lf 1026930672914726964) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972287513) (lf 1144037459111002208) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105593) (lf 765696601867108360) (lf 2105593) (lf 2105593))) (node (node (lf 117108257235091) (lf 1117019160485757030) (lf 117108257235091) (lf 117108257235091)) (node (lf 15235375299) (lf 8043735279319965663286) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 1130507970007253012) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 5682263784414951669772) (lf 3309867) (lf 3309867))) (node (node (lf 122058542669978) (lf 8043735262827291246616) (lf 122058542669978) (lf 122058542669978)) (node (lf 58829979639883) (lf 126458870415456) (lf 58829979639883) (lf 58829979639883)) (node (lf 16711983305) (lf 1103492970386636836) (lf 16711983305) (lf 16711983305)) (node (lf 3408225) (lf 8781397857995132813332) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335431) (lf 981879282806915079) (lf 936857579513495584) (lf 1335431)) (node (lf 103365704237196) (lf 8486484153190006341676) (lf 103365704237196) (lf 103365704237196)) (node (lf 123709085524113) (lf 981896876067078220) (lf 123709085524113) (lf 123709085524113)) (node (lf 2089207) (lf 134703462678598) (lf 2089207) (lf 2089207))) (node (node (lf 81605370723245044590002182) (lf 16643981323) (lf 122058139484208) (lf 81605370723245044590002182)) (node (lf 136352328261784) (lf 1117009263874179124) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245066907) (lf 137998641561608) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 891802890870751240) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 819738698689445912) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907840344261) (lf 1026920777712959542) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 134703328296982) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 909804095509020684) (lf 3522871) (lf 3522871))) (node (node (lf 15235063971) (lf 819749693805723692) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 8412616123096857378880) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 1130512369261789222) (lf 7315497005) (lf 7315497005)) (node (lf 3441003) (lf 3221487638) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 116557292929076) (lf 90165859450916) (lf 4630618117)) (node (lf 16040452267) (lf 12214255668) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 981901274113589332) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 76967961526280) (lf 1007707) (lf 1007707))) (node (node (lf 1187857) (lf 981896874993221639) (lf 891820490707484740) (lf 1187857)) (node (lf 140200686117023) (lf 1144040757645852724) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853205) (lf 134703328296968) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 12348424200) (lf 3244303) (lf 3244303))) (node (node (lf 10404368998033136959498) (lf 8412535036313332006936) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027628456416746422278) (lf 139650862661696) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604253569890156580) (lf 1130507970409906202) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457353) (lf 765688908372852748) (lf 3457353) (lf 3457353))) (node (node (lf 125905692565637) (lf 8043600165833586163756) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301381) (lf 8412724209487914467392) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105553) (lf 1130514568553513002) (lf 2105553) (lf 2105553)) (node (lf 3449251) (lf 111063023042582) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 101166210220070) (lf 1630343)) (node (lf 29140480991253) (lf 15435874356) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 9150593986731289870426) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089087) (lf 909808493555515400) (lf 2089087) (lf 2089087))) (node (node (lf 5570207763) (lf 1144030862041055243) (lf 8191291225207982391364) (lf 5570207763)) (node (lf 140750441922748) (lf 8043645207327418089526) (lf 140750441922748) (lf 140750441922748)) (node (lf 17114603743) (lf 137998104789004) (lf 17114603743) (lf 17114603743)) (node (lf 3277083) (lf 936856480001851400) (lf 3277083) (lf 3277083))) (node (node (lf 990895282450497676) (lf 8043645190834743672856) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 44535120453641) (lf 136353133035596) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007335) (lf 138001997414432) (lf 15504007335) (lf 15504007335)) (node (lf 3391829) (lf 999880487445118996) (lf 3391829) (lf 3391829))) (node (node (lf 1035927981531652230) (lf 139649520484396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 9371864833728054919240) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 16845045808) (lf 2007267) (lf 2007267)) (node (lf 3441023) (lf 7231889373497756303386) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286731) (lf 1116976279532273688) (lf 108856349163552) (lf 286731)) (node (lf 26941055131685) (lf 8412634126500250615852) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1144024264971468872) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007253) (lf 1130512371275055172) (lf 2007253) (lf 2007253))) (node (node (lf 11610988677) (lf 14630871130) (lf 1071947978161979430) (lf 11610988677)) (node (lf 1107986675685277862) (lf 954875276826345524) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526963769369) (lf 1117018059967381604) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105537) (lf 91262015504392) (lf 2105537) (lf 2105537))) (node (node (lf 117108257235077) (lf 6715389545532692463640) (lf 117108257235077) (lf 117108257235077)) (node (lf 46734412161093) (lf 954863183674900534) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 134700107235348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 6272559594774731063308) (lf 3522861) (lf 3522861))) (node (node (lf 10625756950164884619280) (lf 9150539907251877609496) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99740291233317385855918090) (lf 126459138850916) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 134701180977188) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375461) (lf 909808493555744788) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597579) (lf 1026915282100977708) (lf 828753601907441700) (lf 1597579)) (node (lf 3288719403) (lf 1008900881645305900) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1008918473831350348) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 134703731114058) (lf 2023607) (lf 2023607))) (node (node (lf 1433745) (lf 900825487650652224) (lf 936856480001851440) (lf 1433745)) (node (lf 1564735) (lf 1035947767908483124) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 16441933832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 91262686642184) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 954846689523826712) (lf 48930482233365) (lf 48930482233365)) (node (lf 125908377247941) (lf 9371981917422762115126) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 138002668584982) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 7453178237092054122508) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 918828887084269612) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 8043699256020504772672) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 1130517866820010022) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 122052099178518) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 123154631229492) (lf 891813892295540772) (lf 10000375941)) (node (lf 1071961176664260774) (lf 1008906378532012084) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1008922871877861460) (lf 46734814781461) (lf 46734814781461)) (node (lf 893021) (lf 882782497342062600) (lf 893021) (lf 893021))) (node (node (lf 5435957261) (lf 112157300195339) (lf 108863999901766) (lf 5435957261)) (node (lf 1144019871287656622) (lf 109963377180726) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305037) (lf 134703730999304) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 5905973256) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 109961363914776) (lf 14698111123) (lf 14698111123)) (node (lf 13490512067) (lf 123158724870216) (lf 13490512067) (lf 13490512067)) (node (lf 15369789605) (lf 1130517866014703642) (lf 15369789605) (lf 15369789605)) (node (lf 3293515) (lf 7453340366678639755276) (lf 3293515) (lf 3293515))) (node (node (lf 125355399856260) (lf 9150404810258172526636) (lf 125355399856260) (lf 125355399856260)) (node (lf 990906280989769868) (lf 1026926275271098432) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947)) (node (lf 3187075) (lf 891820483057057814) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106507) (lf 1026920779659116598) (lf 882806693175001126) (lf 106507)) (node (lf 1387172460461588500) (lf 900825483422728244) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 1035947768177016922) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529086) (lf 84664140349448) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5570256915) (lf 1035947770391609434) (lf 8191264204709729747014) (lf 5570256915)) (node (lf 5033730115) (lf 8265042165009354391606) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 1130514566540247052) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 909835981346619400) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 9371810764144247308312) (lf 2214846487) (lf 2214846487)) (node (lf 48933166948361) (lf 125358553464916) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 138003608223776) (lf 16577781927) (lf 16577781927)) (node (lf 3539285) (lf 81369766297620) (lf 3539285) (lf 3539285))) (node (node (lf 3288653833) (lf 8043645201829859950636) (lf 3288653833) (lf 3288653833)) (node (lf 14966989007) (lf 9371900862525073948744) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 138001461477438) (lf 2023651) (lf 2023651)) (node (lf 83571943604235) (lf 8191120065332397817882) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 548899) (lf 94567328546860) (lf 12348751904) (lf 548899)) (node (lf 26941055082509) (lf 8043735273822407524396) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448521) (lf 8412670172889455689804) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 134703328460868) (lf 8121147447) (lf 8121147447))) (node (node (lf 139275) (lf 15301959780) (lf 855785095679164458) (lf 139275)) (node (lf 136902151184567) (lf 1035940071326974004) (lf 136902151184567) (lf 136902151184567)) (node (lf 52233044189259) (lf 1144050653250650218) (lf 52233044189259) (lf 52233044189259)) (node (lf 3219847) (lf 108856349032456) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 7527046284777389129752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042021381) (lf 8486484158687564480566) (lf 55531042021381) (lf 55531042021381)) (node (lf 141302345490641) (lf 134701180551190) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 7231790286609372577804) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 8486511163792654336024) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 15435907174) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609002) (lf 134701314867238) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506533) (lf 7674728321559367811092) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7158066364012550996100) (lf 1116987274916986924) (lf 747687704002871332) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 9150611993433217990732) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 134704133767248) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695883) (lf 981894678989979720) (lf 122052099637296) (lf 1695883)) (node (lf 69823216672815) (lf 1026943867054456884) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 134701314785288) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 891803990382395400) (lf 3326217) (lf 3326217))) (node (node (lf 12349284500) (lf 1035911484024455192) (lf 12349284500) (lf 12349284500)) (node (lf 8412670172896167502018) (lf 112163071557696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 138004682096662) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 765688905285763084) (lf 3195205) (lf 3195205))) (node (node (lf 3557072931) (lf 1026915279751774252) (lf 3557072931) (lf 3557072931)) (node (lf 51132458639373) (lf 8043735284817523802176) (lf 51132458639373) (lf 51132458639373)) (node (lf 13503584176538181550126) (lf 137999850078246) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3359091) (lf 91262686642198) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 9329000500) (lf 7305793448880598712356) (lf 13221666949)) (node (lf 1466419) (lf 1144014369366392884) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1026937270387376212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056381) (lf 693635708220506120) (lf 2056381) (lf 2056381))) (node (node (lf 3288604689) (lf 981901273039798283) (lf 1071971072872398928) (lf 3288604689)) (node (lf 1144019320927797406) (lf 123157516910646) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1810637) (lf 16442392584) (lf 1810637) (lf 1810637)) (node (lf 3162391) (lf 111063023042568) (lf 3162391) (lf 3162391))) (node (node (lf 12684845197) (lf 123155503644696) (lf 12684845197) (lf 12684845197)) (node (lf 15503777987) (lf 136352864600136) (lf 15503777987) (lf 15503777987)) (node (lf 61029808365639) (lf 137999715434528) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490125) (lf 693635708220522516) (lf 3490125) (lf 3490125))) (node (node (lf 3691307043) (lf 112161729380396) (lf 3691307043) (lf 3691307043)) (node (lf 5436465227) (lf 9150620994035402981440) (lf 5436465227) (lf 5436465227)) (node (lf 1007699) (lf 134703328297008) (lf 1007699) (lf 1007699)) (node (lf 3416479) (lf 999907975236206614) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155211) (lf 1116992772475125814) (lf 101166210547750) (lf 1155211)) (node (lf 11437512784544503578662) (lf 1008911876090232884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16510599378) (lf 9372063002007264231514) (lf 16510599378) (lf 16510599378)) (node (lf 9445881521099734106334) (lf 3221405704) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013756563) (lf 1117015861950873696) (lf 8191291228506517274698) (lf 12013756563)) (node (lf 13356277955) (lf 9371846809433940754486) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612319) (lf 1130488178797658132) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260711) (lf 111056580591624) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 900803495471939608) (lf 4228112411) (lf 4228112411)) (node (lf 114912455614661) (lf 139652204838996) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892581) (lf 134701180649508) (lf 1892581) (lf 1892581)) (node (lf 3391835) (lf 6272640663966070390804) (lf 3391835) (lf 3391835))) (node (node (lf 162730942431240) (lf 864785693569187884) (lf 162730942431240) (lf 162730942431240)) (node (lf 16040714443) (lf 9371927884122838220872) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 16845832280) (lf 2056403) (lf 2056403)) (node (lf 819738704125280280) (lf 999900282681540634) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 1204357) (lf 11543863340) (lf 891820483057057824) (lf 1204357)) (node (lf 11068532859376786243596) (lf 9150539918246993887276) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101206733) (lf 9371900864724097204300) (lf 15101206733) (lf 15101206733)) (node (lf 17114800375) (lf 1130534361507938372) (lf 17114800375) (lf 17114800375))) (node (node (lf 385035) (lf 1106026) (lf 104465953177648) (lf 385035)) (node (lf 136352328261814) (lf 981901273039798324) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 138001863581764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3285391) (lf 747687700647411720) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 8412490000317058220056) (lf 1253401) (lf 1253401)) (node (lf 117111747289283) (lf 1008906379203444790) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942032) (lf 16442064918) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522869) (lf 666609716570521612) (lf 3522869) (lf 3522869))) (node (node (lf 6644097059) (lf 9371972893730832941080) (lf 6644097059) (lf 6644097059)) (node (lf 981897982156300426) (lf 17046683754) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742797) (lf 1130507971215212582) (lf 7315742797) (lf 7315742797)) (node (lf 3424615) (lf 999880487445659668) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483101701) (lf 105557411659787) (lf 882795691481890852) (lf 2483101701)) (node (lf 7449468967) (lf 9371981911925203976236) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 1144026463994724428) (lf 1794259) (lf 1794259)) (node (lf 1153058410315284664) (lf 138004682096728) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1433759) (lf 109960223342664) (lf 909831590682116158) (lf 1433759)) (node (lf 106115691372719) (lf 1144037459110920244) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321749) (lf 16844718088) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 999890383049900040) (lf 3260685) (lf 3260685))) (node (node (lf 1507481) (lf 7527091320773662916632) (lf 1507481) (lf 1507481)) (node (lf 8412670172895966150788) (lf 125357211287616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162274341) (lf 1130494776270176282) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211591) (lf 7453232280287582666764) (lf 3211591) (lf 3211591))) (node (node (lf 6778429477) (lf 1144008871808237612) (lf 6778429477) (lf 6778429477)) (node (lf 114912724082885) (lf 9150539929242110165056) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 138001058709546) (lf 17114718383) (lf 17114718383)) (node (lf 3252619) (lf 93464394285078) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 139646432870411) (lf 936838888352776228) (lf 188423)) (node (lf 3691405331) (lf 14227767348) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400518164) (lf 9371981933915436531796) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007261) (lf 81367081844744) (lf 2007261) (lf 2007261))) (node (node (lf 13959831692) (lf 1035944471588290644) (lf 7674737355146901635140) (lf 13959831692)) (node (lf 175926223028256) (lf 136351656640566) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825364451359) (lf 138004682096648) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326231) (lf 891817184522125320) (lf 3326231) (lf 3326231))) (node (node (lf 103364428988556) (lf 136349643374616) (lf 103364428988556) (lf 103364428988556)) (node (lf 44535120453701) (lf 123158993305676) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219110) (lf 16845832224) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260753) (lf 81367081861140) (lf 3260753) (lf 3260753))) (node (node (lf 127005875298467) (lf 125355869110316) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 9372062987713613070400) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 138002265882672) (lf 679987) (lf 679987)) (node (lf 3539325) (lf 6272640667264605274138) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1155085) (lf 13422362635) (lf 7305793449980110340134) (lf 1155085)) (node (lf 105015777091763) (lf 918844280247222324) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 9371972933313251541088) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067257) (lf 114354578178056) (lf 17249067257) (lf 17249067257))) (node (node (lf 46732801155093) (lf 125351439925259) (lf 46732801155093) (lf 46732801155093)) (node (lf 13624729795) (lf 8412634131997808754742) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 122052099637256) (lf 3522857) (lf 3522857))) (node (node (lf 6375858207) (lf 8265060162915189489688) (lf 6375858207) (lf 6375858207)) (node (lf 114362699792580) (lf 14630600794) (lf 114362699792580) (lf 114362699792580)) (node (lf 1892553) (lf 138001058660388) (lf 1892553) (lf 1892553)) (node (lf 3244383) (lf 7305658332095684329492) (lf 3244383) (lf 3244383))) (node (node (lf 10994736874783114616842) (lf 7822320301741961707564) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8781650092566125297862) (lf 9371954905720602493000) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 909831586185822270) (lf 1728691) (lf 1728691)) (node (lf 900803497418096664) (lf 747687700647411744) (lf 900803497418096664) (lf 900803497418096664)))))) (node (node (node (node (node (lf 548869) (lf 1026904286984699928) (lf 891803990382395424) (lf 548869)) (node (lf 94569476931722) (lf 7822338316140471222316) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553310987325458780586000) (lf 9150620998433449492552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958517) (lf 1130525565012131902) (lf 958517) (lf 958517))) (node (node (lf 11611021453) (lf 14227767307) (lf 909818390100131878) (lf 11611021453)) (node (lf 855785096552530086) (lf 1035937872303685684) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426865689) (lf 9372063005305799114848) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018081) (lf 84668301131784) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408787) (lf 139646433312779) (lf 14295408787) (lf 14295408787)) (node (lf 8338874188302428700867) (lf 8265096208204882935862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1103489670777962516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 666609712812425228) (lf 3391789) (lf 3391789))) (node (node (lf 35736342700049) (lf 8265096191712208519192) (lf 35736342700049) (lf 35736342700049)) (node (lf 58829979607107) (lf 15033253984) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040009) (lf 1130514568150859812) (lf 2040009) (lf 2040009)) (node (lf 3440993) (lf 765693303735009300) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597575) (lf 981879285827190828) (lf 108857557303328) (lf 1597575)) (node (lf 846771849111306380) (lf 981879283881033772) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027399313) (lf 9150566957436944203852) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 1130525565549002822) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187979) (lf 16644137080) (lf 130854232637488) (lf 1187979)) (node (lf 12953559213) (lf 1144030862041055284) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 16441851912) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 936838887815544840) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233367) (lf 10200973336) (lf 48930482233367) (lf 48930482233367)) (node (lf 112713432342661) (lf 9150611981338590085174) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181475939) (lf 134703462531094) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 693631310576697356) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 11543150636) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140427) (lf 8486403099391829803072) (lf 51132727140427) (lf 51132727140427)) (node (lf 1957999) (lf 1103492970520854566) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 12348293142) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 119855827861556) (lf 1071946878650023972) (lf 2483200005)) (node (lf 12819226791) (lf 864791188308672564) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 738667307118723080) (lf 2089211) (lf 2089211))) (node (node (lf 1140957193) (lf 981896874993221643) (lf 107764488273988) (lf 1140957193)) (node (lf 140200551833775) (lf 139646433312820) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853197) (lf 138001863180296) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 107756703318024) (lf 3260687) (lf 3260687))) (node (node (lf 1270064574955216906) (lf 819738702179123224) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 98531217785703672605851654) (lf 112163608428616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 1130511268944838682) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490121) (lf 891789696731316236) (lf 3490121) (lf 3490121))) (node (node (lf 94569074278532) (lf 8264961094718503436332) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724033677) (lf 8486511185782886891584) (lf 114912724033677) (lf 114912724033677)) (node (lf 17181819088) (lf 1130517867088445482) (lf 17181819088) (lf 17181819088)) (node (lf 3473785) (lf 12348751894) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4899151881) (lf 954863185621057590) (lf 891803990382477350) (lf 4899151881)) (node (lf 1387172460461703204) (lf 868404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098995421161226388) (lf 9371954915616207143002) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975096895) (lf 936830091722391560) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1812127763) (lf 1008926172627337306) (lf 999906875724726340) (lf 1812127763)) (node (lf 140750441906360) (lf 8265006136212335362102) (lf 140750441906360) (lf 140750441906360)) (node (lf 15101321375) (lf 1130494775330652172) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 107758045659144) (lf 3178785) (lf 3178785))) (node (node (lf 120958896734348) (lf 8265006119719660945432) (lf 120958896734348) (lf 120958896734348)) (node (lf 48933166964745) (lf 139651667968076) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 138002265882656) (lf 16040911047) (lf 16040911047)) (node (lf 3424597) (lf 81367081943060) (lf 3424597) (lf 3424597))) (node (node (lf 8486322024707295297670) (lf 7379562415175108132908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 8412670170690432434248) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 138003608223792) (lf 2007251) (lf 2007251)) (node (lf 3473791) (lf 7305676349792728727578) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548875) (lf 1143997877296545816) (lf 5905973280) (lf 548875)) (node (lf 26941055131661) (lf 918828889097732140) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 9372062992111659581512) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 1103492972534120516) (lf 2023543) (lf 2023543))) (node (node (lf 13758472325) (lf 15033491552) (lf 101166478655530) (lf 13758472325)) (node (lf 1107989974287311014) (lf 981896874993221684) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 66526426767385) (lf 1144039658134257764) (lf 66526426767385) (lf 66526426767385)) (node (lf 17248821441) (lf 3221487624) (lf 17248821441) (lf 17248821441))) (node (node (lf 14295408773) (lf 94568200896536) (lf 14295408773) (lf 14295408773)) (node (lf 55530505183301) (lf 9150539923744552026166) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517664) (lf 1130534358286712852) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211569) (lf 666609713886167052) (lf 3211569) (lf 3211569))) (node (node (lf 10625756967207516225560) (lf 8265123213309972791320) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 99740291233317385788735498) (lf 15301689444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 1130525563267301412) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 1071938082557001748) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 94567060553772) (lf 7231871364596804927524) (lf 1335443)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 9150593979034708475980) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 138002265997386) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 954868683179196480) (lf 107758045659184) (lf 1695889)) (node (lf 69823350956087) (lf 119853881704500) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029609626) (lf 16844587016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 101166210138120) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 981868287690702872) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747289221) (lf 1144014369366818870) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 16442392598) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 693631314334793740) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 954857684640104492) (lf 15235113123) (lf 15235113123)) (node (lf 51132458688525) (lf 8412634137495366893632) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826438291535) (lf 91267317563430) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309935) (lf 747687700647411734) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074117765) (lf 125351036878859) (lf 101166076330020) (lf 11074117765)) (node (lf 4362477615) (lf 1026920777309929524) (lf 4362477615) (lf 4362477615)) (node (lf 51133264076869) (lf 9150593983432754987092) (lf 51133264076869) (lf 51133264076869)) (node (lf 1711434936395595868) (lf 891789696731021320) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214731785) (lf 112159515033676) (lf 1071965575314260038) (lf 2214731785)) (node (lf 1144019871287656606) (lf 112162400469046) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843421) (lf 138002265882632) (lf 1843421) (lf 1843421)) (node (lf 3195157) (lf 130849266073608) (lf 3195157) (lf 3195157))) (node (node (lf 981871590588432522) (lf 112160387203096) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13893181639) (lf 125357748158536) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 137999044771866) (lf 15369543845) (lf 15369543845)) (node (lf 3342667) (lf 7453376395475658784780) (lf 3342667) (lf 3342667))) (node (node (lf 1026915284114751620) (lf 9371765739143089799212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 9150611986836148224064) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 1130534359763107882) (lf 974931) (lf 974931)) (node (lf 3219847) (lf 936856480001851414) (lf 3219847) (lf 3219847)))) (node (node (node (lf 221195) (lf 1026920777309929483) (lf 891813892429758502) (lf 221195)) (node (lf 1499191) (lf 918839882200645684) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 9371981937213971415130) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544902398014) (lf 2147663880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 1144034160575987723) (lf 936857580050448454) (lf 10403094675)) (node (lf 5570601027) (lf 8412616117599299239990) (lf 5570601027) (lf 5570601027)) (node (lf 17114587355) (lf 1130525561656688652) (lf 17114587355) (lf 17114587355)) (node (lf 3326241) (lf 936857579513495560) (lf 3326241) (lf 3326241))) (node (node (lf 4228128799) (lf 7527172385566955733016) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852041) (lf 126458065109076) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 138004682096672) (lf 15503777959) (lf 15503777959)) (node (lf 3178841) (lf 999880487445200916) (lf 3178841) (lf 3178841))) (node (node (lf 3288637449) (lf 8265006130714777223212) (lf 3288637449) (lf 3288637449)) (node (lf 16040730831) (lf 8412697192288196706376) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 138001998348358) (lf 2023635) (lf 2023635)) (node (lf 136348502523915) (lf 855785094605422618) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749699509993516) (lf 909831583300042784) (lf 77978150488493595035746308)) (node (lf 11068262641749675245580) (lf 8265096202707324796972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206735) (lf 8486457149184428113996) (lf 15101206735) (lf 15101206735)) (node (lf 8523800679) (lf 138001863344196) (lf 8523800679) (lf 8523800679))) (node (node (lf 253969) (lf 15436144742) (lf 101166478983210) (lf 253969)) (node (lf 136901614297241) (lf 112157300195380) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133398278219) (lf 16442679304) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227907) (lf 114354578259976) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 7822194189957278826520) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97926090784102505085681668) (lf 9371927874227233570870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 137999715434518) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 7305577262904345001996) (lf 3424565) (lf 3424565))) (node (node (lf 2885984291) (lf 1008889886529028120) (lf 2885984291) (lf 2885984291)) (node (lf 120410416439491) (lf 136354877866086) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288167125515646877738) (lf 137999849750566) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539301) (lf 882786896731209748) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1089541) (lf 1144008871808172043) (lf 8781397866791225835556) (lf 1089541)) (node (lf 4228243499) (lf 9371972904725949218860) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 9371972922318135263308) (lf 14698586323) (lf 14698586323)) (node (lf 206716307144792) (lf 1130525566220091472) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302663) (lf 1008916276754251848) (lf 130849266401328) (lf 1302663)) (node (lf 69823216672799) (lf 1035951066443415604) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321755) (lf 137999849668616) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 909818389160312840) (lf 3178765) (lf 3178765))) (node (node (lf 1253524) (lf 1143997876691959832) (lf 1253524) (lf 1253524)) (node (lf 7822338331541218279556) (lf 116561118134336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1035953273856082082) (lf 137999044313114) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227973) (lf 738667310608580620) (lf 3227973) (lf 3227973))) (node (node (lf 55528894275619) (lf 1035922479140732972) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939109294114947140) (lf 8265096213702441074752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 1130525563401519142) (lf 17114718439) (lf 17114718439)) (node (lf 3391859) (lf 101166210138134) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 136348502523956) (lf 882795692824231972) (lf 13221798021)) (node (lf 3691421747) (lf 12885426228) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 9150611997831264501844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105589) (lf 81366008102920) (lf 2105589) (lf 2105589))) (node (node (lf 5436088337) (lf 981901276328181844) (lf 122058139484248) (lf 5436088337)) (node (lf 1581121) (lf 125356540198966) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 16845045768) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 12348751880) (lf 3211543) (lf 3211543))) (node (node (lf 14832328845) (lf 125354526933016) (lf 14832328845) (lf 14832328845)) (node (lf 15503843527) (lf 139651399532616) (lf 15503843527) (lf 15503843527)) (node (lf 65428391780423) (lf 137999849668640) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178833) (lf 81366008119316) (lf 3178833) (lf 3178833))) (node (node (lf 3691372583) (lf 116559775957036) (lf 3691372583) (lf 3691372583)) (node (lf 5436465223) (lf 9371981922920320254016) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 134703462531120) (lf 1007667) (lf 1007667)) (node (lf 3441021) (lf 747682203089240090) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1269899) (lf 12886007872) (lf 999900283486847014) (lf 1269899)) (node (lf 11437512784544503578646) (lf 1026926274868150324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16510501062) (lf 8486529217773582450784) (lf 16510501062) (lf 16510501062)) (node (lf 9445881521099734106302) (lf 12348211208) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14161240211) (lf 1117015862219309152) (lf 14161240211) (lf 14161240211)) (node (lf 13624713411) (lf 7822338321638029361206) (lf 13624713411) (lf 13624713411)) (node (lf 17114587343) (lf 137998641659924) (lf 17114587343) (lf 17114587343)) (node (lf 3408169) (lf 999910174259494920) (lf 3408169) (lf 3408169))) (node (node (lf 6375596059) (lf 9150485864056349065240) (lf 6375596059) (lf 6375596059)) (node (lf 13490512069) (lf 123159932829786) (lf 13490512069) (lf 13490512069)) (node (lf 16711999717) (lf 137999715532836) (lf 16711999717) (lf 16711999717)) (node (lf 3440987) (lf 747678905225494548) (lf 3440987) (lf 3440987))) (node (node (lf 1400875) (lf 9150449846254446313516) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 8412724213885960978504) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 138003608961118) (lf 2056371) (lf 2056371)) (node (lf 10200743947) (lf 1071957876719599642) (lf 10200743947) (lf 10200743947))))) (node (node (node (node (lf 1335429) (lf 900814492534374444) (lf 936856480001851424) (lf 1335429)) (node (lf 95119232770189) (lf 9371900847131911159852) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 8265123241897275113548) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040055) (lf 1130514570432561222) (lf 2040055) (lf 2040055))) (node (node (lf 647179) (lf 868363) (lf 108863999754288) (lf 647179)) (node (lf 1116998273120780440) (lf 1008922871206674484) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 104576584825608357357895706) (lf 138001997799494) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293443) (lf 90163174998024) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768341) (lf 8486276976612030644248) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311491) (lf 9150593966940080570422) (lf 125907840311491) (lf 125907840311491)) (node (lf 140752589668560) (lf 16844718102) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359031) (lf 8191020978444014092300) (lf 3359031) (lf 3359031))) (node (node (lf 11208532131) (lf 9371981900930087698456) (lf 11208532131) (lf 11208532131)) (node (lf 981896882577490058) (lf 139654620758136) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742765) (lf 1103489671985922086) (lf 7315742765) (lf 7315742765)) (node (lf 3457383) (lf 747682203089190934) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 109960223064116) (lf 891802890870849572) (lf 4630585349)) (node (lf 7449600047) (lf 1116987273641803820) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 9372062994310682837068) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 1130534363252768862) (lf 2056315) (lf 2056315))) (node (node (lf 1695903) (lf 1117002667811340360) (lf 936853188446388286) (lf 1695903)) (node (lf 106115691372703) (lf 1035953265466703924) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 16443179016) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 1071947978161569800) (lf 3326221) (lf 3326221))) (node (node (lf 12349284500) (lf 7822239225953552613400) (lf 12349284500) (lf 12349284500)) (node (lf 8412670172896167501956) (lf 126456722931776) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134604257418382426180) (lf 1130496975293464602) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227975) (lf 828755799320117260) (lf 3227975) (lf 3227975))) (node (node (lf 55528894341157) (lf 100067101294636) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301387) (lf 8265123235300205346880) (lf 121510062301387) (lf 121510062301387)) (node (lf 1144045712428351662) (lf 1130507971483648042) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3375481) (lf 108856349163542) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 12214919222) (lf 999889283538681892) (lf 319495)) (node (lf 12282388643) (lf 14630469684) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1144030862041235540) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 101165002031112) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 116555346771979) (lf 891820484265033796) (lf 1204243)) (node (lf 175926222913568) (lf 139650191573046) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913153249393756454942) (lf 1103463281961631756) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408153) (lf 104459510726664) (lf 3408153) (lf 3408153))) (node (node (lf 120956615032972) (lf 139648178307096) (lf 120956615032972) (lf 120956615032972)) (node (lf 48933166964805) (lf 125358016593996) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238163494748198) (lf 138001460477984) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 101165002047508) (lf 3342673) (lf 3342673))) (node (node (lf 819750800901554310) (lf 126455380754476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 8412634141893413404744) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 134704133701680) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3359103) (lf 828753601236353050) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9887652990688889487364) (lf 13691314252) (lf 7674728331454972461094) (lf 9887652990688889487364)) (node (lf 101717107957927) (lf 954873077803057204) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 9150621011627589025888) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105599) (lf 5905760264) (lf 2105599) (lf 2105599))) (node (node (lf 46732801122309) (lf 1117018060974129252) (lf 46732801122309) (lf 46732801122309)) (node (lf 14161600707) (lf 8486421108292781178934) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051161) (lf 1130496974890811412) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162411) (lf 130849266401288) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 8412634115505134338072) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 136354072559706) (lf 1663051) (lf 1663051)) (node (lf 16711999689) (lf 1103489671851704356) (lf 16711999689) (lf 16711999689)) (node (lf 3318163) (lf 7453232284685629177876) (lf 3318163) (lf 3318163))) (node (node (lf 10994736874783047434250) (lf 8265042159511796252716) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 1026930673317609544) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 1130514569895690302) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 918817895927611416) (lf 90163174998048) (lf 918817895927611416) (lf 918817895927611416)))))) (node (node (node (node (node (lf 548871) (lf 1035911486239457304) (lf 936839987327189024) (lf 548871)) (node (lf 95668988559498) (lf 8043699245025388494892) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396576851988690042896) (lf 9371981927318366765128) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040053) (lf 1130534361105285182) (lf 2040053) (lf 2040053))) (node (node (lf 13758505101) (lf 14228217940) (lf 936839987864404006) (lf 13758505101)) (node (lf 9076653869361651925158) (lf 1117002666804314164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 9150621013826612281444) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018049) (lf 999883785980035080) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268876933) (lf 1144050653854679160) (lf 10268876933) (lf 10268876933)) (node (lf 1613893) (lf 8412670160794827784246) (lf 1613893) (lf 1613893)) (node (lf 53332555800609) (lf 1130514567077117972) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440941) (lf 6051198665889813790732) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293657) (lf 8412670144302153367576) (lf 53330676293657) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 136354475212896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136354878750920) (lf 1103496268921569316) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490145) (lf 882786895388868628) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 981879286095626284) (lf 114355115524128) (lf 1204363)) (node (lf 103365704188044) (lf 9371927868729675431980) (lf 103365704188044) (lf 103365704188044)) (node (lf 15101206673) (lf 9371927886321861476428) (lf 15101206673) (lf 15101206673)) (node (lf 2023655) (lf 1130534361642156102) (lf 2023655) (lf 2023655))) (node (node (lf 1187975) (lf 17046757502) (lf 104459510726704) (lf 1187975)) (node (lf 1581245) (lf 1008926169741606964) (lf 1581245) (lf 1581245)) (node (lf 120410684874907) (lf 16844505096) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 90165859352584) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 900803493190074392) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377215173) (lf 9371972910223507357750) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806339) (lf 138001997414422) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 864785690750517292) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162635) (lf 9150485886046581620800) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438324327) (lf 1130514568285077542) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506539) (lf 114354578259990) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630683653) (lf 119856096297012) (lf 855785095276511268) (lf 4630683653)) (node (lf 16040452263) (lf 918834384642424884) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 9371927890719907987540) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056411) (lf 747674506507681800) (lf 2056411) (lf 2056411))) (node (node (lf 2214731789) (lf 981896878281670732) (lf 999906881764573252) (lf 2214731789)) (node (lf 140200551833759) (lf 1144050653250650164) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810651) (lf 134703462531080) (lf 1810651) (lf 1810651)) (node (lf 3293455) (lf 108856349163528) (lf 3293455) (lf 3293455))) (node (node (lf 10404368998033136959498) (lf 9371765728147973521432) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736546106405347334) (lf 116561655005256) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604257418382180388) (lf 1130512368456482842) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195211) (lf 76971719917580) (lf 3195211) (lf 3195211))) (node (node (lf 125355869642914) (lf 8412535047308448284716) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510062301325) (lf 1008911876761583680) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 134701583630378) (lf 958547) (lf 958547)) (node (lf 3506553) (lf 122058139484182) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760533807327459983364) (lf 981884783385329718) (lf 91265371078694) (lf 79791760533807327459983364)) (node (lf 1387172460461703188) (lf 16643981364) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9003002017000365523092) (lf 1026940568922259546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 81369766199304) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570224147) (lf 1026940568519524363) (lf 1071964470836396100) (lf 5570224147)) (node (lf 1597507) (lf 8412580088802280210486) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 1130496974353940492) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211553) (lf 999906875724562440) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 8412580072309605793816) (lf 1302559) (lf 1302559)) (node (lf 48933703852101) (lf 119860995244116) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 16442392608) (lf 16040911015) (lf 16040911015)) (node (lf 3473749) (lf 101165002129428) (lf 3473749) (lf 3473749))) (node (node (lf 3288653861) (lf 7527136367765052981292) (lf 3288653861) (lf 3288653861)) (node (lf 14027448523) (lf 954873079279550536) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 138004682096688) (lf 2007219) (lf 2007219)) (node (lf 3506559) (lf 7453250302382673575962) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286739) (lf 94567060111404) (lf 104465953177632) (lf 286739)) (node (lf 59926672416811) (lf 9150503889449974857772) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448525) (lf 8043735291414593568844) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 1103496271069052996) (lf 8523817079) (lf 8523817079))) (node (node (lf 13758734477) (lf 15033524320) (lf 909820588183650346) (lf 13758734477)) (node (lf 1107989974220161190) (lf 1008918473160097844) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691792317210304249880) (lf 9372063007504822370404) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3187075) (lf 12348293128) (lf 3187075) (lf 3187075))) (node (node (lf 954846693886673028) (lf 7084324427007554584600) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 55531042054213) (lf 9371900852629469298742) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944727638820388896) (lf 137999044263958) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309873) (lf 828743704692031500) (lf 3309873) (lf 3309873))) (node (node (lf 10625756967207516225552) (lf 8412697165899917639704) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 113813212455107) (lf 136354743648356) (lf 113813212455107) (lf 113813212455107)) (node (lf 58830516477995) (lf 1130534359360454692) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424613) (lf 891813891221798932) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 94567328989228) (lf 7305658340891777351716) (lf 1597587)) (node (lf 4228259887) (lf 9371954890327439704108) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 9371954907919625748556) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583256) (lf 1130525565817438282) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 918844284206678088) (lf 936857579513495600) (lf 1302667)) (node (lf 69823350956079) (lf 1117012562409111604) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224362949183415074970) (lf 134701180551176) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 855775192826560520) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 1008889885857579032) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840311429) (lf 9372062982216054931510) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 16845045782) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 8191048000041778364428) (lf 3522881) (lf 3522881))) (node (node (lf 8338730055520019054755) (lf 981879282806980652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928820162629) (lf 918839884214009920) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291503) (lf 134701315194918) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342703) (lf 90163174998038) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221601413) (lf 126450682724359) (lf 1071957877390688292) (lf 13221601413)) (node (lf 4362477613) (lf 1035927976698888244) (lf 4362477613) (lf 4362477613)) (node (lf 51133264076821) (lf 9371954912317672259668) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105595) (lf 76971719622664) (lf 2105595) (lf 2105595))) (node (node (lf 3288473609) (lf 1144026463994478603) (lf 111063023157322) (lf 3288473609)) (node (lf 1144019871287591070) (lf 116560447045686) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832804045) (lf 134704133701640) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 104465953177608) (lf 3227925) (lf 3227925))) (node (node (lf 10403094669) (lf 116558433779736) (lf 10403094669) (lf 10403094669)) (node (lf 15503794375) (lf 126457259802696) (lf 15503794375) (lf 15503794375)) (node (lf 1099004218327990436) (lf 1130525562596212762) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391821) (lf 8191264172823892541452) (lf 3391821) (lf 3391821))) (node (node (lf 125355869642884) (lf 105564659515436) (lf 125355869642884) (lf 125355869642884)) (node (lf 990906280989720716) (lf 9371972915721065496640) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974899) (lf 16845832240) (lf 974899) (lf 974899)) (node (lf 3375485) (lf 936857579513495574) (lf 3375485) (lf 3375485)))) (node (node (node (lf 352267) (lf 1035927978913873974) (lf 909828290939273254) (lf 352267)) (node (lf 34638307581975) (lf 954868679756480564) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830104774) (lf 1117012562409242714) (lf 135254830104774) (lf 135254830104774)) (node (lf 140204310388927) (lf 90162369576968) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013707411) (lf 1026943869403299936) (lf 8191291226307494019142) (lf 12013707411)) (node (lf 5033746499) (lf 900819988146356278) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 134700106694676) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 108857557303304) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 8265042148516679974936) (lf 6375612447) (lf 6375612447)) (node (lf 12101460473106039095364) (lf 14227947604) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407143297191) (lf 1103473179177041956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 7674584206371291693076) (lf 3277145) (lf 3277145))) (node (node (lf 162730942447652) (lf 8412580083304722071596) (lf 162730942447652) (lf 162730942447652)) (node (lf 13893198023) (lf 981894677043822664) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 16443179096) (lf 2023603) (lf 2023603)) (node (lf 774702707851493400) (lf 909828290133966874) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 1106053) (lf 11543085063) (lf 936853181466918944) (lf 1106053)) (node (lf 11068532859376786292772) (lf 8412670155297269645356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085556937) (lf 954875278302806092) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800631) (lf 1130525565414785092) (lf 8523800631) (lf 8523800631))) (node (node (lf 385041) (lf 15435874315) (lf 1071957877793341482) (lf 385041)) (node (lf 136902151184537) (lf 1117004865827602484) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909840411) (lf 137999716098084) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 5905842184) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856673923078) (lf 8043555118842196099096) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 97926681079912863791333380) (lf 8412724203990356328502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095056) (lf 137999849668630) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473717) (lf 7453151215494289850380) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 9150593950447406153752) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 139653412798566) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176132714901618730) (lf 134702523793446) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359079) (lf 7674755343157132083220) (lf 3359079) (lf 3359079)))) (node (node (node (lf 872488965) (lf 100064618266676) (lf 765702102512386084) (lf 872488965)) (node (lf 7449468971) (lf 1035922479409578028) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 9371981929517390020684) (lf 14295916739) (lf 14295916739)) (node (lf 16712130745) (lf 1130534362313244752) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433735) (lf 1026930675263766600) (lf 882809992917844030) (lf 1433735)) (node (lf 11732696719620923834398) (lf 123152416636980) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6241869909) (lf 138000118136840) (lf 6241869909) (lf 6241869909)) (node (lf 3195149) (lf 936839987327189000) (lf 3195149) (lf 3195149))) (node (node (lf 12349284500) (lf 100065759117336) (lf 12349284500) (lf 12349284500)) (node (lf 8412634141899923931268) (lf 119859653066816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1103472078994309146) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 828753600296828940) (lf 3342661) (lf 3342661))) (node (node (lf 3557138469) (lf 94565113954348) (lf 3557138469) (lf 3557138469)) (node (lf 100344827939107644646129676) (lf 8412670166292385923136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 1130534359494672422) (lf 16040911055) (lf 16040911055)) (node (lf 3506547) (lf 891803990382395414) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1105927) (lf 136348770959412) (lf 7674737337554715590692) (lf 1105927)) (node (lf 3557187619) (lf 13422362676) (lf 3557187619) (lf 3557187619)) (node (lf 102762974708232082422267924) (lf 9371972926716181774420) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105565) (lf 738671705165299720) (lf 2105565) (lf 2105565))) (node (node (lf 5436219409) (lf 1008922873824018516) (lf 130854232637528) (lf 5436219409)) (node (lf 35738356162593) (lf 126456051843126) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701915) (lf 138003608223752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 122058139484168) (lf 3227927) (lf 3227927))) (node (node (lf 12684796045) (lf 126454038577176) (lf 12684796045) (lf 12684796045)) (node (lf 8486430125394151096454) (lf 116561923440716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 138000118136864) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 738671705165316116) (lf 3211601) (lf 3211601))) (node (node (lf 6912663591) (lf 119858310889516) (lf 6912663591) (lf 6912663591)) (node (lf 6376005711) (lf 1116998268758081600) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 138001997414448) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 765696601867157530) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1400971) (lf 12885426187) (lf 1071957877524906022) (lf 1400971)) (node (lf 11437512780695877238806) (lf 1035933474257109044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16510599366) (lf 1026943867457142880) (lf 16510599366) (lf 16510599366)) (node (lf 9445881521099733975230) (lf 107756703105032) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 945853788618653843) (lf 1144037459715145824) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 14161584323) (lf 8043699250522946633782) (lf 14161584323) (lf 14161584323)) (node (lf 17114587295) (lf 1103472078591655956) (lf 17114587295) (lf 17114587295)) (node (lf 3424553) (lf 114355115524104) (lf 3424553) (lf 3424553))) (node (node (lf 4228112407) (lf 9371846792941266337816) (lf 4228112407) (lf 4228112407)) (node (lf 14027399367) (lf 125358956118106) (lf 14027399367) (lf 14027399367)) (node (lf 15504023753) (lf 134702523777060) (lf 15504023753) (lf 15504023753)) (node (lf 3490139) (lf 828753600833699860) (lf 3490139) (lf 3490139))) (node (node (lf 10994466657705893576714) (lf 9371810775139363586092) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714439) (lf 1008916274808094792) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 138004682702958) (lf 1859795) (lf 1859795)) (node (lf 10201686040) (lf 7453340374375221149722) (lf 10201686040) (lf 10201686040))))) (node (node (node (node (lf 1597573) (lf 918828891312324652) (lf 107758045659168) (lf 1597573)) (node (lf 103915460010125) (lf 8265123224305089069100) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 8412697194487219961932) (lf 14027432081) (lf 14027432081)) (node (lf 16712130743) (lf 1103496271203270726) (lf 16712130743) (lf 16712130743))) (node (node (lf 385055) (lf 1138794) (lf 111063023042608) (lf 385055)) (node (lf 136351858475160) (lf 1026937269984591924) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584816600607743361050) (lf 137998104625160) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 101166075904008) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 9150359763266782461976) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182403) (lf 9371954895824997842998) (lf 125908377182403) (lf 125908377182403)) (node (lf 140752589652176) (lf 16845832214) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408183) (lf 8781316788803793485836) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 1143997876692402200) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 7822320312737077985344) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693645) (lf 1130511269750145062) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 891797393312530454) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 112159246352436) (lf 909817289648767012) (lf 1409392645)) (node (lf 11745452199) (lf 1144008871808679980) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 8265123246295321624660) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 666609712007053320) (lf 1040507) (lf 1040507))) (node (node (lf 1695919) (lf 1144024265575612488) (lf 104465953390654) (lf 1695919)) (node (lf 140200686117047) (lf 1117018059967332404) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 16845832200) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 93461709930504) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 8043600154838469885976) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 12885770304) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426148) (lf 137999044444186) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260743) (lf 7010528436916257636364) (lf 3260743) (lf 3260743))) (node (node (lf 55528894275589) (lf 7527091331768779194412) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082829) (lf 8486484164185122619456) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105583) (lf 1130511270018580522) (lf 2105583) (lf 2105583)) (node (lf 3408249) (lf 5905973270) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 12214255627) (lf 1071946878650351652) (lf 581639)) (node (lf 12282388627) (lf 15033172020) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 9372062998708729348180) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 882786895388639240) (lf 1810621) (lf 1810621))) (node (node (lf 1543675923) (lf 1117009264881107028) (lf 8191246189211708604484) (lf 1543675923)) (node (lf 106115691421881) (lf 7379562420672666271798) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321435) (lf 1130484879725854732) (lf 15101321435) (lf 15101321435)) (node (lf 3195163) (lf 999903577189629960) (lf 3195163) (lf 3195163))) (node (node (lf 120958896783508) (lf 7379562404179991855128) (lf 120958896783508) (lf 120958896783508)) (node (lf 40136939708425) (lf 126457528238156) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012120989734) (lf 134703328296992) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3277139) (lf 936830091722407956) (lf 3277139) (lf 3277139))) (node (node (lf 1035923583015338118) (lf 11543593004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 918844282260521032) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 138002668585008) (lf 2023669) (lf 2023669)) (node (lf 3383707) (lf 765696602269892634) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9887797105876965343236) (lf 13690830859) (lf 882796792335859750) (lf 9887797105876965343236)) (node (lf 105015777091751) (lf 981894675969933364) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 9371981940512506298464) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067233) (lf 122052099096584) (lf 17249067233) (lf 17249067233))) (node (node (lf 10182981044251920580612) (lf 1117018061242564708) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15235342531) (lf 918834386655871030) (lf 15235342531) (lf 15235342531)) (node (lf 53332690051105) (lf 134700106907668) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 1071978764487606280) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 8486421091800106762264) (lf 14966579355) (lf 14966579355)) (node (lf 50033081294923) (lf 139652607492186) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040037) (lf 1103490771363348516) (lf 2040037) (lf 2040037)) (node (lf 3342687) (lf 7674593213570546450452) (lf 3342687) (lf 3342687))) (node (node (lf 96218878664867) (lf 900814490588217388) (lf 96218878664867) (lf 96218878664867)) (node (lf 53331750412361) (lf 9150611991234194735176) (lf 53331750412361) (lf 53331750412361)) (node (lf 991349) (lf 1130517868430622782) (lf 991349) (lf 991349)) (node (lf 954846692946640920) (lf 90165859352608) (lf 954846692946640920) (lf 954846692946640920)))))))
set_option maxRecDepth 524288 in
private def p35175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x347e32383df07c60e2e6ed91491bad001e00391df236a0e2c6dd8df7000e0e2c12286530c9e19140378dcf05ca0b2c167826d02ce06040be8d1ea3cf47cc1ec8cd09b9f001c1c58dce9ab701e41f380c08717091432986510c8a09fc8f382d2800f09140308007033a0e2c1228df70ca6193c32291f902ce06040be82e5059609b46ad51fb9bea028a8f6c7bb0dad356e03991ed1ab6373a6fac6d70f761b0a6add1e51a3f347c65f805b0462033c6ad8d411bea048c07286c50ad2044a8fcc2450ca6193c322919ca3ef028c36186970dae04628f9c23123ae1c3e05186c704a21a7c3874d4fa3e2353c0bc8d0ea3e305c40ba8d30a3cb01b40378d3ca3af035c0678cd0a3a7067402681c4800f0914329864f0c8a001c8f941938f961b4a003c007048a01cc8f680611bee059c0c0817d032601bc11b91d303ba09fc8f851d39aea345469c8d531b1a034c1f291d3024632c28e9c05b23a546c605191b10d5537d668f8df500b60f940515187848a01841c5c27f03b9064e122806103ba09fc6dd40078ca6091403991ed044237dc323801d005a00c48e391f5015202f40b3818101220e7c1d09187005a471c0c98653048a47b4110806f046e479402d800723ee34fc6f28ddb01ca0f9424b858d0716475c0a146e38f561b8a8fbc1ed0416333411b806f0c8e0f7c2c68a2503f21bfc34986c10146034c69a84971ad5001e6ba8d391aa636346c280e501a6001a8fac653048a193c32291f3859e0b4c13f82e4a3e3373c0f68cbea3cb194c12291ed044219148f282d304fe347a8f2c02d238e00c432380bd03020e7c68e8d151a1e34a4698820b0b1a125c51251879a32355c6dc8d3d1b96370c069823100da0394003c3e5092e001a6fbc6531bee479403991871b1e47be122822123db069410351c386e60cda6c7d1871b1e36dc0f48cdaa30f379c8c391c2a3d70b5413682caa30f0184122819d230e07728f4cdb703d6379a8f3c17d02c147968ef8df6a3c71f3436f51e1823606228efc65323bb088c11380770482476e0cf8206a2530e84323864522920f041df8e271c3638dc02f83d505d20d6c8d98e3d07e213e427d9128a3b31f2c39c51b387aa017c0ba80a30d861a5c39e83428e931b7c34dc7cd0d81001e0a186df0dc61a4c34d86c10e92028c00383869bef46cc6fb51d78dc61eac3a4468f8d1e4756372818aa397194c3278645238b0b9416551b39bce46d46e691c51ada336c02c80d3236608ac03791cb030205f471e8d331aa246bc09191d381ca474605191cf8d86473634b86d70229472e32282d304fe47260f58db6a38f05f48c851c59bce09148e1cdb703d6336a8e0c6530ca2057a8dfc6e70f9a1b328dec7df0f6546d603b91b4a3770efc1cd513780f244da8dcd14908f146de3f087a18fa61e828dac2410405071e0e3801d039d46ce0b58d32a3631f2c35f51af8c8e0f841ee91ad9c4e452471851ab816a02dc16951a98be644828d3c645015202ac16951a580c2468e12291a1833a07728cfc061048a06740ef519d85ca0b3a8cdc60f22ee19aa8ccc06305e6462a8cbc01f232b00c40e251938c2a19ac354c7dd0d521f3e3e7864ca323191c8c7c0750299463619f8474a1fb183c87e518b8be617a41ab83f508e546261fa8514a30f09fc6fb42cd8be617a423a42cb859a02ec16551858c8a09242de80bd059d460e33e85b50ce94606315829104ba0a22391c60b0642133c23046a78d4e1c8a888c60b0c7506a60d381a90bf91a9615384d3222118ce22a87690c661a943e351778fba1aa48bb517f810e0f3a8bec60f22c945ee3df91798fa61c4a351c7c10d461cb416c51778f7a18ba8bac3fd0b8945ce12e8032a2e3187c3038687052618ea8b7c1a3006545b630b866ca2d7061c16d47298e521c763ef871ca2d3142c3b187d30f05459e305843309a2042423151658c7e19b238ac71505b6458e351872ca2c31f743ef8710a2bf1344330513b8c9a44ec38a515d86a60c128adc25503ae09ca8acc41f0b891d963e18764a2af191430d86748ee31f7c3b851558f861c52888c08702c1178e2f885e32221454e1538660a2a308fc100514f8a161f043e18784a29b185c1568272a297006c0178334a2470bec891514980f20fbc17d839ea28f19143409145854a19828a1c0630c4e0d5a2b4c7ab0db1158603183ef06ae15842b485fca28302cc05c8032a27f18042a3913d8c9a1e3c89dc7c30fa9068e0d081a30bf911c6313847100c60fbc1ab513980f2335c89bc3f1073d44d61fc80c0a267132c1e551318bd617dc239440987a610223bcc7cb0ef144be26583cea25b181c30d863aa25719145cd512986861014893c739224b1f2c3aa512380f20fbc1cb51218bd211ca23bc4770bda11c288fc5130a22198288ecccd092e335a88cc07905ea446288dc3e900c60dcc1798356a2330eec1f38396a22f193416c87d10fa61caa88ac4d305521982889c5f30bca4446153910f89a61982886c4b90c860e042cd84990c9a1dc4885c7df0f9d44261218202a20f17fc318853f220b1efc3c6c7d30f19440e2f985e52203132c3304423896a126a208c4110846030287fc5ff0c1e18fc2b885a521fb18c433587bd21f71f7c3ee50f98bfe121c31a50f78bfe184c3194439886e10e401941e5834a08fc0f250f583ae07ba317c5ff0c5d) (ReplayFast.packedGroup 6 0x355c6ae806f02ee044c92e81fa8fbb47fc3de87df0fba17fc31e82d71a4236f487e917d02d6044c03783e523f547fe2ff91fea4d333cc93280750222194c2fa85e91a6a491c934828f246e0882934c65302fa48fc1208220a4cb06cc679811124ca34d4923829113be35d41278b3ea4cf46440768164a4cb33cc08887c1038a49262fa85e9005a06748e3828ea2c7093c16e47c18ca61944389c051009a059237bd1630ded06ce26c81b314c913660888d3519e6491c14a8b98836706ec0db81b303da06c40888d3519e6491c14886052256016403a86530bea17a430791ff0e261ef43e082630fbe1f0c59f89df171a1f7439682dd05b20334155816d055e0a3c91b84d9044a053c67e47138c0a34d489591ff0f7e1f4c3898267172703e409a44d9913a191c5bd863d03f21bfc3e686c10ae6028c5c984d90b5a19a2923c5f50bd204cc9218288a38349242de4d4d80b203340b581890226352e8f686e899e34644076924719e235160948d109a6b18cc4ac4d0f8ae6072a319c89b0c6533ce6798d351952343c091895899e704448e08cf3023634fc1368d0f22ea016c08b86d30f961aac65481ed03d634e469d8051033a35340e58d4b0a9a00f46a252638eba1c9c35e4d4b819e019c1b6836506d6352c6a38d450ada446a930d25b0e591a86350875ca38303e48e0525f84fe0b8a91bc1a5047e081a8f7c35f1a89472e31891a38c9a1efc3e987d0a24306248e686e89ad31c5c6a0c7b10df134be2b684789137226c688812f194d226e0938125195918ce6978d6902463352088c11124a62cfc15586530c9e0b8a0e7c5ff085a121425b8632822304446908d43039e340c44d925f12b1226e09a81cf8be603b48c8817f224104468e5864515b22994165889f1136073c8e086051a8204444ac4d41a25617cc14b92371731073e32992431a8234fc8d18d39036e079c0e791ef1a75468e9218d3f234634ec0f58ca8a46f47fc3de87df0fba45f426a9120a3ff183c3184dbba46e356234dd1ff1b7636e468f8cbb03f2033434d5255a3fa36523b9c7d30ee50446322817d05a6092492a8111248e1a4c65d52559a2249540948ca6a4bf04746ae525da3da1c0292dc7c30f81496636380a2a4af108428f52559a1e490c67847638fa61d8a929d12b055a2b62928c41b0b89493e6fe83df1c0d492e03a924aa49b05f4169524b840a080c01680bb2321491e091811f19e948a63ef87dd22f91b3636687cd0d59471669e858d1a9146768ce8007039e36640f58cbea33b073c32986450c9e09248e2919ca23b447465451c58492073c2f486450be602f40c085bd2492471290cc22b045a364234bc3f909f1073e34b9219248e4704914827f196a07b46b88051038a00b40e752298d2e47f4923824922ea46d48f286470c8a0b2c16982d5017a06042de85671a2e36449148db500b608ac387922187c20f7491052498ade11e2923d1fd049219140be91c705a600b400d827f196a0714922c1ed1ae1490e07691c6a4331a5c90c91fca483159c2de523f8c8a48fa34bc6530ca21a5c00d91c7245a48f60268160a4330924322923c8d2f1a5c1248645243248f691e923f85a60a44167523d849217a432285f3017a06042de92398aca11e290cd219238e073c91645e18b7a0f4438741cf8ca619442f085f302be043c0e7854d08c1486601681c524591a5e34b917502ce464401780750c8e277c6fb91b50c9e1bf42c691e7073e47ae1f385c4a3cf35940b58d28a2eb486468781691a211bf66ab816b1a311a5e0f58df7236a486c65b8697247d1a6e051869b0dfd1bc63e586fc8d3f193c8ba46939bee47f40f586930d2f0f7c1f1921e8d2737dc8fe923903d6034c02e8231247a32dc03780a30d821b0c36386930d2e1a7c37f87470de21eb48f3923f041a327c03991eaa47f01746fb823100de028c36186970de21b0434986ff032e19140fc858d243e155c0ec826d0e1e0b5416551eba45a01bc118864f009a47ac666858d0b6215442ab8cc900c6171406c83e906ee02441ab83a105ce0e228f5c64f237617128f3c19700de017411886450412477c0fc858d199a487c8dd855723ce47ac0ec523d80ee090410191df043a48b291dc6471b8645246e05239a3fa48de0f58caca46b065c2ab81d8a4671eec37852319a3233f465b922f823e044a916c1e703d632c2915c6e90d5f1eec357521f8c8e33348a48cc8a3fb001c8fe92291a2e487c0b58d54a3fb01a4036806f1a7636440be91fca453034c6aa521f800e345c02d8df7244608c405186c30d2e1b5c6aa921f024632d290fd21f244f016c08a522582460622911c64707be0f8c910cda72292368a8fbc05b23ed487e06e80e5243d475e06780c923ae46ec64f521fa38e34ea90ec0bd05a533a6323807922920e6c67483bf1c41486e06980cf195948660b581711a69485e6d385571c391ade3e686b6a2171774326910b0f6519b6354866ca37b14fc2ee91bd0f15485637792138f9a1bfa908c169014601fc907c6bf0f961ad2906c04f012146ee1f391baa4170f7c1f18e1ca4131d04350c0a30d421b22903c6c3014548163dd873ca40713e423751bb80e6191c8dd51c58ca6193c32285f50bd20a2c8e2520185de0d228ffc06d00de34fc6dc91fda32209048fcc02d040d47ce12082069b9f35646ddc16b1a39)) (q (ReplayFast.packedGroup 6 0x4e11a80110026051c1c281fc82cf16a415c8d3f02ce01646ac8d1d0246353215cc7c124fa0ae43e0917d000e488467085a923ca059c02c86530c8a193c6b6918701461b0c6ab82e30f762d0c59f873d0b1a354a15ccce11ada01642d487c119c2001c8be92211aba47940b3920b1aae16348c380a30d861eec39e8d530571358617382f523de0d0a6a9d187017a02bc02c86470b4e35948a4839f1ac60b9c17a834506be358215ccce10b521f048be91e502ce016405186c50f561c9415c826d22fa194c32291a11aa6088410589e2a41747946ab816724161bfc3e686c1230e028a905c24f03f534e60fe800f028133862d487c122fa47940b380bb016a0164329864f2472001c2e282e3244233841048221044606748dd81df03ba15b41368d1501461c3c36182d70f76350c69086d70d37048c34d4d15a416389c1ed8e3099c31f048be8d150246348468c92691a72082c6704d39841a49a268ac1ed0b52059c02c923f1a2a353469c523f8f8202ec05a923ea3a71afc0514ce18f82048c67091d31a2949a616b89cea47f06740ef8573038d48e693e87c0a44349e41178dbca40315946eb51fda3fa08ec11e8d9aa3fb36dc11c8e06a35f16345bd41438022050a3e0c7c124ea345a8c3c64707be0f8c93f47c1a30e1f048d751cd8fa647063da85dca37307ac6f251af83d635628c3c7c11aa936ee323864525020ab45bf4cf58c8e2cda3e0ccf503021f046dd80bd017619146ca91fd0b7a17a42f992389b77060406685a902ce02f405780590c8e36ec8c386e90dd61eec3d586950dae1b148d781eb03aa074c69f8de500da0394051801507ba0b9c93451af8246059c02c80030229461e09180cd02ce06226ddc5a903d636ea67accf5230e07ac3e085a91b7736ec69f4cf599ea461e3e091870b52048c066816700b209bc6a180e522411f0616a87c1230e191413682cb24e5461e09185a902ce016469d8d4d80da03946a2c141239a1b82693c5510b791f0667a8d2700da016409181670f82349a697c22d1a7d349e2d481eb1a7d33d62d4812302ce016469d806d0f83039493645a982ce02f405d80af0c8e05f40bf85a91a4e34bc3e08d9b1b6a35549008d912496081c1048031073e369c0388cf505ae365267ac123251a48fc0c48d4d0dd6461c3d58cfb0d76053c03e8ce48f8305fc8be922119c646bc3e04ce38c8e17a42f9806f00e246e46e147c1a2fa05fc0be816700b21f046de8d57019a33d467180a299eb45f405e80bb0bd219142f9823d23823732671cd2722fa355c0918cf48f83349c0be816700b235d49458d45024635746718235006e028c35f87cb0d6a01f410482110f82354a945cd7502fa49e40b3805919ea028a93cc2350456374267acd2f1a4e059c02c92790d85338e671814f19e91f060ce87c1038949e63dd86d7022d48868be8d2702fe05f40b380591c0a35ac6e580cd00de08d491080a30d7e1f2c372927905ae3792910d17d02fe372c0378d271ad6048c05e80af0c8e48847179149073e389417a83d51c2e38d401e835f237633b43ee820d1bc9488605e80bb0c8a0f6c1ef8e251c7a35c62b785bc9a5f34bc0bf826d0b5236d48be8dcb027e06cc05e80bb016a02bc32381dd006249f41cf8e3d0b1a38ba697c5a9017602bc69792011b22081c0cf8d7103da3652900c5a9244205f46cd923f027e06cc0b380bd01760164322806f046a028c36187bb0e7a4a2c6d3858d1b6e16f42a892010aca368a946c037007233940a78cfaa51716a491080bd015e01643239149073e368c17382f506860d7c6cf52218c8e48828d7c3e524fa46ba943c23d1b9934be136817f017602d42f485f31a5e078a8d0c0bb016a4682693c17f1a62349c0be8d210b52345c8be8d19046a3444066816700b201bc05186c70efa1eb409f81b3017a02ec05a80af0c8e49f4699858d1a520e7c01892870aa2077a944c50508154a1e33385b2a50b023c112527d817a02ec32292408b5316a493ac1eb1a3916a62d48d75819a486c6ac45a9a4ea04fc0d9817f02ce02f405d805903d607a46ac8d750b521eac93e528387ca46ba940c64715a149fe6b291491ac549f636c816724f701640918116a4f3059c912527783d6374293ac17d24e707ac9384d278c8e0f741f08d292292349a938cdd104de34722d4c233032e01bc32286c50de6028c0ec85510b5216f48d78e3ca4df03940b8806f04de49b60a0869b24d747b437047038efa1c0a6bacd751b72476e03b91daa49349240f58d5902463472934c39f1bb51cd63dd8734a4cb071c0e5925d833e088a3a0c7270e8149266aa81231a2d483e90780a2a48f013410e819f03891d26051874902814496051840b224a1afa91fc0cd1aa9461e06f8d16a2fb01dc91b4d45823e3512895c19d230d36ee0728d35824635323eec059018a01f403386f98d5e1ae234dc0e50225136603781f6836733cc93487c1022249240e585f50bd206cc05a80bb02fa0a3c2b981de836733cc93481112256499469a924709b217fc104807500b2194c32885f50bd218f48c880ed02ca08740d9828f055648fc87e8229049249540f58dbb1b72065c34d41b3a4ca49a40888cf3036644ac3298651232203b40b2821d01ba34d4923829109b247fc59f87c50f621be408d820904da01640e8827f03de033c12687dd1a22) (q (ReplayFast.packedGroup 6 0x49d43a4823500da05cc02c80a30d861eec39e86c10f9a1bfc36f81f505560adc0098d891b7e092c71ac5c1238937263a4823500da05cc02c80a30d861eec39e86c10f9a1bfc36f82b7002636246dfc0590c8a36fc1a1834906ca15442de8e3a9b7f0fac1fc8e369b1301648dc474982e60adc03686470e9201e48a48d891b7e48dc9368ced07c647a26dfc37d027e194c328923b07aa37146cfd1bb02c1362632383f100f20e7c17a82e722920aac02c8d89246e49b48fe80a30d861eec39e91e919da01641a1834906be155c6cf4d898c8e19140b383f109f213ec03c839f05ea0b9c1cd83a106fa016491d8dbf23e20d7c39c873d0f961eec3aa86c3080a028c6e282291b1233823a4c2b70e9238d46e483e307be47bc03b923724e6488a6e4ce35047a05cc036805901461b0c3dd86d7224a45f468c80e5022a049c6e451f180b20d0c1b28dc8a3730d8c1a151259c6a05cc11e806d00b2028c36187bb0dae4494893c0591a2e039408a81271b65449611e805901461b0c3dd86d7055607ac71ec05924e2378c68e8127022d38d615b8749055617d42f48dcd1c6201dc91b8db71c6a0e0c1478d3324a603941378d351ad938d66e68077246e36dc15591fd02e601b424b8d328e9319141fc87491c5f091c920474987f236d43a48e171aca38a66c881eb1b71385e70b8e1d07a617047104e1787b60f54703c5c11c5136d611782391b291d260b9806d00b2028c36187bb0e7a1d2467683f902e601b46b28d91092e34626b2c645048615942de4ced9b4607ac6eb47498c8a0fe402c926905de0d241a1855106ca16f41218dc8892f039413791f6856f1d2415b8d651c0e125c70291b91b69125e676806d02e6125a676c0c501a248fa24bce3d046e191c8a48e2507c601e402c80a30d7e1f2c35a8de50d3e38d48dd83e7092e33b2703c2b71aca372c03c923723e1359615b8d65019e37926b2c749056e38bc6b28e051c0e36d60038db49c0f0adc8dc4d658e920adc71e83df00da01640b9823d01461b043e686df0dfe35948be8dcb1a73163469c4d65856e47c224bc20d224a125a392d27f073d0ade32382b722921f0234dcdf71c0d125e01b8080856f125c34d82b71bfa091493a42b7892e1a6c11487491c624a0c0ba806d00b2376c33380cf01461b143d587251aca0ada363c0a30d8e1df43d685b28d371d2424b8e31224e370c11b928302ea01b402c869b1c2e028a34dc749092e449c6e1817502ce016432286c30f761b5c34d86c50f561c94718823702ea199c15b8ddb1acb0b5c6b25127892e4a0270bc0cf1bb5363632785c48d3737f4169826d24161a6c6b2474982ce191c3a48d8d00f245241f9839b073e38941d082e705ea385c1af91271c6a48346c4c07907e6191c6c45127a41a0f5406886450b7a15442039127250d36362e087491b1a483612391f19bca07ac6da4d8d8e9238d46c691f11b9648340b48d6aa41b19142de85510e9238bc0b392931c0a0b4c906929124730f4c02c82ef24714a4e32285bd0aa20f4c068806d00b208d405186c10d861f343dd86df0dfe1cf4009928725231594712528780b248e61b18344a3e3059c32980770406081c011819f018246ce04282269b1b1d2471a80b3015a0fdc7128d8d1b9647c41b187491c5e03440368059236608ac6f251b387a646ca906c26d00b21cfc3d586d91ad61a6c90551b381461afc36087cb0f9a1d5437f840707420e041d183a903f6385c67682092419363691b82071b6a067c0f48d8c8e9317043a48247045202fc05884970c8e49d48a4839b073e0e8417382f5236647166d581eb1bbd46ce0ba806d00b203441eb91b30146382c35f83691c231f2c3aa84068e9317043a481670ca2191c322864f24724a1c2de929100f245241cd839f0062009400f82f501820f3c044851b0ae615ec0e491c525260d8c1af8e10a52719145aa84d716954a4632292870b7a125c947cddb0ace4a2e0f58da6a50f17a42f983f708f148e624b86470c8a48e42de928700f249b41cf8dc524760b9c8d98db90ace4862943cdc300ee48dc93acda724e707ac6ed523981660fcc6c2cd851b851d262e087489b130e7c01292749b0301dc103802324e51d260b386510c8e191491c82350e9201e48a483f307360e7c2de8031004a007c17382f501820f3c04485670ae607246c48d8103da375a3a4d239046a125c0ba806d00b2482c71480e501a20f5c3a452758c8e01e493a839aa4e7194c03b8203040e03040cf92729b1346cc6c481e91b5548e624b928724da48e491d52879b864a0603b8d85a46e361293fc025018147168e28d811bae49f6105919ca4eb107c060527381b2089a936c0770486081c018864707e60e7a91cc5c1092e1944323926900f20fcc1cd839f00620b9c17a83cf00f649b48d992390486081a8d9c06d01a20d8c8d9526d845208bc1038db8a4d3370c03b9237048636161038da7033e07a46c2523f99da46ec71a52399b96339c6e284972376370a0b3cd7502cd0e36009838c8d931b24051520b9a62125c69451efa4760f7c6e651a199c246828d6c647235947163238df91c0a452424b8dfca34336f411b8e06a24b0e841cd4d71823e04526a9c059024604526a6c1b3238a35421c6c58d0719338611a92868f8317a42f984788b5309b40ee43858a0a449215cc6451ae1) (ReplayFast.packedGroup 6 0x1d1c36b814301d607dc8be838d1b7107de6e881731c7a36520a1cdd102e601b402c81451bce08f405186c30f761cf400982b703ee45f46dc814306ca378a0fbcde71bbe2fb41f58db2828b004c2e08dde80270adc32385f50bd2004c1e883d507b20f4c8d68e151c5e03ac0fb91491bfa05146d341f787aa368a0a2c28f1a5209bc56840eb8c8e0e2a009c3fd0c9e004c2e240e983d64952009c37f02ce1914009824905a603a48dc827f1bd903a60748d8f1c5d03a66eb83f7057238ba009c37f056e01b402c86470c7a191464c814522fa46e491083f907e60fdc7108c9d1c3a38946fc8dc101461b045bd8b7f0f9a162c2c786650dbe1bfc3a38013028e0e1c07580e90749051671b837f19320adc036805903ee366c116814483ef0dfc64c85a5056e01b402c86470c7a191411780a30d7e1b043e587cd0d561b7c37f8ced16f62dfc44d814706d2003c07580e903ee083c1058dc916f214a430a85590f2e1e643ef87d30f161ed42a085dd16ee325c2a68c9a99db0dfc64c8d8f224e35946764d8f87ee368a64cc5a5056e01b402c86470c7a19146e88dd7193205cc8a483f71aca376c15c8db91b2a36d45bd8b7f1c62028c2c78b790d8218543e685590dbe1e640a387d301d603a48e0437f87fa193c1bf85c497db0cfc2f485f10ae2191c3228dd11b2a379c6f286670aae31b21bfcd8f06c60adc323863d0c8a16941bf82ab049216f42bd85730af22fcc5f68bf10c0243f21bfcd8f2372059c323864506fe05cc71084f909f61ce21bfc36302860dfa44dc2b700da01640a380032492019a0a1c06d00b249e40a1437f91360dfc6da822d1b350dfe44d8d8f00da016432280a3224e49b41218d2706fd449e0f58d909137226c6e84d8f87fa193c89385c48e9347f43a48d8ea38b48641198d9491370d8c03680591b6a226c051512989aa11e26f6c3f71bd9449e2f985e9067e44961fc84789c6f05cc0b88d20828b028c36087cd0dbe0512710c17302ea38123e0c3f707f21f021bfc6c30f761cf436087cd0dbe48e4943837f1bf9367e09f86530ca234546cf8e209c6b04bc0c54e038ae2155c5bc4d5d81461b043e686df056e05126acc73b19d31f343a3439b80f20e6a0a1c0a30d861eec39e86c10f9a1b7c15b8142874b0e94885414382860d0a44dc0590d821b0c3e687bb0dbe1cf41a1837f82e60adc0368142856f35d43228ce906fe0adc1229241000d0dfe09f889b0b4a0dfc3a4917524aa35640f58d1e9ab301b402c80a30d861eec36b81eb1ab234740728d528d3f0304039816086ff226c2d2869f06fe191c6fc8e352292493a44dc69f19d20dfc34d8e2f056d1a3e2e0869a856f0adc1bf8ce90c8e19140b384f909f6380c6ae889b02d234840728d530d1e1b4a71ad1fd06fe01b402c8d211c0603940b8812723a138be32282491c5b16f46e4c5652402368e0f58da28d3f33a41bf806d00b21a7c8dc869b000e0f8c6e88e031aba08c41b28169025e355605186bf0d861f2c3dd86ab0e7a019c00283428d3f33a41bf806d00b21a7c34d83e31b661d2439e87bb0d86028c0b48d5903d6355234fc69f1c6936260f58daa8d3f191c15b864502ce33a427c84fb06fe1a7c39cc36307aa01646c482490e720d0c17382ef1c1637f26c4c3d50c8a16f42a88d889b670f8c19f80591b660b9c1778e0b242e37241a34e0b8c8e36fe03c839e9b670f8c02c834306920d942ab8db29b130d1c39cc7390f96358e3aa840a99d30adc32783eb07f217123a4c23104763652204c5a716bd0dfe6ba82b702ce194c32386450e9207d41bf837d00f245241f8839b09f210246c48e0b1bae38546748dbf1ac601ec10691ad0b56088c4f14e158c8a0f6471791ac9c17191c8a48cec9b13102415b864506fe0fc43a4823507c60f546c48e2f00f2191c1f8864502ce13e41cd841b2389362603c8647056e0fc40b3839b00da04fc329865122520582204c647056e19140b3837f07e213e427d8079073e0bd4173839b074245243a4823502e601b402c80a30d7e1b0c3e587bb0d6a1d5439e84091c1600f46eb8d4519d208340404d4586d21012204c05906860d941af8e1486ff05cc036805906fe34a471680e5024e351215cc24705710dfe15b84091b12191c322816707a213e41ef83d306fe0e0c5b091251b7e106c71b4dbf848e36fa892c2ab0ca617d42f4864f051e494c1718b3e9ac70aac329864f1bae358c1718e0785ae2cfa6dfc6450b7a106c2b28e209b130cfc1ed83d51c0e345269cd22b032110263a4823502e601b402c80a30d821b0c3e687bb0dbe1bfc36b84091a7234a40728115024e38b2204cd890e9208d4036817300b2028c36187bb0dae0adc6df91252372449c20484971a5146e63228e2ea24b016469980e5022a049c71d44098c8e0adc32281671b7e13e427d8749046a01b40b9805901461b0c3dd86d70d821f3437f86bf0f961d54893819703fa0e0424b8d33081217046954e3183d6480224bc17300da125a6dfc3f507f2389a6c4c749046a01b40b9805901461b0c3dd873d0d821f3437f86df1b1234e46e48dbf068537261b28e2c9b7f1b7c0368dbe9a7308d40b9806d1a7136fe00881409b130adc3228d891b7e38c41fc8e2e9b7f1d2411a806d02e6016405186c30f761cf436087cd0dfe1b7c0098dc9048e0d0c1b28e3a9b13)))) (q (q (ReplayFast.packedGroup 6 0x32ec0b382b9073d18f61a784748b5701dc884437f86fe04522d4c2430b7915061f585c4873f004c66d8cb7195a1634703438d802632ea1bfc6530bea17a432782e3051e004c65a8cbb195a329c16b826f159107de0098ccc83671b1405141678026191c65d8cad223a0e320a6c0e1028105160098ca882870174937411580263302040d20f010102ce0098cb6812b004c65680d519a1004e05981450166059c3238645002601e464b814d005e0e7c05f83f1059e0b4c16a826d0229004e05981670c8e325c03a814d005a47cc64b80b3012a004c6fb40eb8f561b42009c0eb002606cc37e858d23cd0256059816701d6025415586470c8a169412482cf05a60b541368dcf022a0fe434784f91c5e13ec39c8d88822b191c03a8167029a037407581151a6a05e46b541159a2205bc69840eb816604546ba80eb0286001a075c11500f2059c3238c97029a00bc1cf80bf07a20fcc3a480ea822b02cc08a814582ce47d208acd750166059c3238645022a08a416782d305aa09b40a28075029a00b406e8207238a1d1a0a2c0131a5e34ea08ac0b302ce191c64b8075029a00b48f981150166004c0d981451bee0dfc0fb4145822a0f440598645049216f471783db251d045600981b30166325c0758241049207dc6fb8e290b1a4a2a075c64700ea059c0a680dd005a02cc02c8645059e0b4c10382d504da33c43a3806f01461afc36187cb0f761b9436b818902263442059c01302ce016432380b31a86348403a814d1aea00b401780dd01da03ac6fe9149073e0e746fc80bf07a20fcc1f383f10742150410391a11c0a01bc0bc85ab014503ae00980b31a42350c323807502ce05340768d03023e0374010802d1aea06cc03880eb1b3645f46de86d30b1a1a6c1238145022a05e470282b987f246e208ac059022a028a0a2c3d107b60ae46fc411580b21b0c3dd86d70b52044a075d277016702cc08a917d0da6050c5f68647229201e400981670bd217cc0a280eb1a8d0516323914900f2059c2f485f301d605122d5c0590d7e1b0c3e587bb0eaa1b5c2d5863d1a5516ae1b18406828b004c02c8d3f23ca354406783e301461b0c3dd873d028a358470541458c9e47aa0a1c3f3237104560598647229201e40b385e90be6325c075c14d005e0e7c1f884788167004c0d98115016645f436f8115016645f43da864700ea059c0a680ed01ba35d400981b303ee338437f80590ca6191432780eb235a34a46838dc3023e01bc0a180a30b560b8c8c382d7026a25aa0a1c059239d03ae08a80b322fa1ed4323807502ce053407680dd1aea004c0d981f719c20164329864f00e21b0407580a307be0e0c686811f05c635b409a82d712c503ae00981b322fa1b0402c86c30f761b5c075858d0db103ae36187bb0dae01643e040b397da1bfc059928b01d502ce08a91fd0dfe325c03a8d750c8e059c0a6802d01ba03b405986cb03ea19940a183df02891996925820900e2191c03a8167029a03b406e8d7500b2028c35f86c30f961eec35a86d70cca07ac946807d19ca0874922466580b2347468086651b291b2e323807502ce053407680dd005e008444d86ca8f8335c468646d99ae233f2360c6c11a6507de6ed8db90b1a379a059c0bf040e02ca08ac7c123722fb43e086ff192e01d40b38d750c8e05340768c99048603746da80591936364468b8cfb1b4e01bc08f81150db21eac36281f70145326e3e086470c8a059c8d484f90dfe325c03a8d75029a008406e802f1b6a326c0f58ddb1bae49c468e807106ae47dc21083d31bbd326e37f8e3083ef17d42f4828f002606cc329864f070607da64cc6451c59325e0098d3f03d634ea5f6c17702da344237fc33f05991b4e93c92211b711b2e02c8d331a1a37346db8e2702ee09bc01c811f032e1bfc71d86d30db21f2c3d586cb0de603fc0ec84510aa2386c1ba83569137191c03a8167029a03b406e80130366016403883df0b1a364467e8d19023e09bc08986d90f561b1405180cd1aad1ed60098d4c8e8f346469a8d5681670f4400981b300b202cc03780a30d861eec36b86ff0b1a369c69486651a0d1bfe02c8d331a1a19946db40b387a202fc05980591b0a364468c807104de028c6fa92308dbf05dc6998d290d83163468c466584de48ba31ecd711a11163e8ec86aa8a83004c0b386471a8636f41d2c07523f205321c5c17702f634c215bc0a31c221afa074c05900e2482491c40139aea03a415b80131bee001c0a1837f83d6488a009c5c1002603a41e88ddf2372362215bc0e9056e194c32386450c9e0dfc0a1838b16f62dfc2d582e31ada0e3616b8b36871703a41bf80130c8e493c34d914907c6367a1bfc5c101d20f4400982b70c8e17d42f48dff237236ac695826f051e2b42107cdbb19e905166e68077246e47220a1cd1f1bcd03a60a18145041e001c074420f828a050c00981670c8a0924169820f04561704136806d1a5603940b891f6841f050c00985c11b8a01dc91b8d8883ef36ec1718cf4828b38dc0368059028605148be92211ab9051671b806d00b205148fe8d5c828b17040a180131b11050e00982b702ce191c6ef8143028a379c0fb8dd701d60fa410791af1b71083e1208d8083ef001c6ca8de70c8e17c42f4833f1c05050e15b806d00b237440b981451bce08f405186c10d861f343dd86df0dfe) (ReplayFast.packedGroup 6 0x37962dd85b90182109c28d4de38b7603026efd26105b5376e08484629baf19342e4862e9ba313b433b4dcf833e08026e6c07100de37126e4d1a30c5d371629285949b8310b424f4dbd848249326ddc01b03891a7e26986a5054e1a7a6dcc4c5095d36de1cd8dbf05ea44ba6dac05103951cee35b873a8d6b00fc02d80c700fa1b040c986b49b6718240e54dab899a05921a2c03d06be0d142c7c58f00cd369e6d190b106d642a26d1c35f06ca42b26cfcf510aae3d326cdc4eb1b2b10ec254451d8c4619d228bc51d0cae145a68ec07d1a3a062a089c17704de044a6c8c43b0982137c2544d8f9b1e0f5c1f090e89b1f43cc1ea90ea9b1318943394d858d0a19826c0c4e30a2935d617f82fd0bf935c626583c887070e0c85d4d6d99360cd26b5c3e906ad35960878d6189a205826aec43308c1355e2dc86729aa710b424c4d4d86ea0d5a6a5c3d70e613516311867f09c619da37cc6f900fd350e1b680670d661d742054d3f896a1eca699c237240d34c605f84289a5f1a0433a4d2b899e198268bc1811a2d34a621987229a430aa41124d1f831601fc68ec6b70dcd346664d83389a2f092489a4d158d9e1ae2688c3b100fd343613291790e560b62684c5090315341e91385690d31340e1f484289a0305640ab8ce0843f087c3304cfd84da0a6a67dc031066d33d6281818b1a96489a678c45101fd33b639891d499cb489c9358146999b333416440eb81d61a62671c023038933862e1866099b709b41644cd78346073266ac2f306ad334634e8710999b09243394cc98c4619ca662c17101ca489a660c2f306ea0ce265fc755080932ee89e8544996f153419c4cb58ee21262658c2d5053532b68f687b88bbb09cc35385dc995303641e28090994f0bcc19c4ca3a3da489a64fc64d193b1cbc16d4c9b85f20bdc2fe4c998cf644b264bc67f0c46138c3394bed8e3a1c423efc7d10f0e142a3eec7530fa11bce216830b08a50466379856902310a36315828e850b0a142f7828c8fb700dc03e408180d60202336c63f0cd91f66063921081d30f6c074447188e211ca2b0c2fb0ac11f5e0688d448fab0f5c94447d389aa338a24bc239092d1f3602f92348f9701ac3ee47c380c6462a3ddc63f21f91b060b586c08f7305ac6a947b180a207123d7c63f23351eb631f916c8f57191c89c406780b2019a2cbc6410b2d165632085948b2719042c945918c82164224ec6430939126632184988a8718042a145458c0215120a0c06d028107e603781f8828f01b40a3434580be0d1203ec06b00f90e2603883888687017c1a1434980be0d221a3c05f068d076602e81d88233016c08c411780b6045a089c05b02250e1e038838680ff01ac03f42698c0a09a2133c60504cd09ae302826a88af180c22b445b8c06116a22cc60308b11156301845484cb181413241fd80de07f2318c5ff0c6119a631f8668893f190c24f449b8c86126a211c643084518d62ff863488a7180c229466b8c7e19aa0fdc06f03f5151e30085468a7b180429e453f8c0214fa3cdc7c30f351c863e187208f1f1f0c3c747898fa61ee23a7c7d30e9d1c163e987048d2b1eec34a46cf8f761b3a398c7cb23a51cbe398872e8e371cc438d470b8e621c2a37dc7310df51e1e3c487868eef1e243bb47698f121da23a9c7890ea51d163c487448f4b1ec43d2479d8f621e723a8c7b10ea11d0e3d887428f231ec43c8469d8fbe1a723cfc7df0f3d1e5e3ef87968e4f1c9c3d7477f8e4e1dfa3aec7270eb91cde39387368efb1df43d644318f5610c23b7c7ab0edd1bae3d586ea8d231f3434847338f9a1cca326c7db0c991f463ec864c8f731f4432647b78fae19323d9c7d50c9917763dc85dc8ebf1edc2ee469d8f661772218c75f0861005634e80148d331a6400a46958d2a0052348c691002925ae1208206829b05a40a649639c2e345244dc61d22211f0632291828f6b01dc8a8439780f20e5a048c0730121077603081dc873301e41cc439d80f20e720f0c06103c1077e03081de83c701840f1420780ee081a100c0770401080e03b8202840b01dc10246798c8a19e233ac6450ce919ce32286728cef191433b44638c16118a255c647095512b632384ac895f191c25744a98c8e12a21abc06306ad153e304854e88d3182c23444658c161192230c60b08c1119e30584668c77181c31d44b18c8e12c23a6c013243d079603081e48e93004c66d47478026335a39ec01319a91ce60098cd08e13004c66446ff8026331237ec01319691b7e0098cb08db3004c65646d78026329a369c01319451b460098c9e8d9719fc330414d80da0532362c7b10e111b0e152822082bb16fc330415b82ba197c0ad46bf89f210ec2574383a0de09bc7e1420f8e4e1d32051c0a30d35059e03580c90426010403e40a380263304051917d0c9e194c1718167002632ec90d8ca7195a05dc16b820f1946037c08e8013194e016c890420f802632dc65d8653029e327c111820d139d028e0098cc1002633340b385f50bd20a3c327865305c6028a088c6e50311028e107813f02220e0c0388db5073e004c65d921b194e32b40bb82d701461afc3e586e523c20a62360c0df023a044a34dc013197d1a3e0dd91068ccb161414d439f80b6017468b437f833a091c15cc0610ace077a0b3c0131982004c666864f0ca60b8c1bf917d0026)) (q (ReplayFast.packedGroup 6 0x3a6408e8e689dbf39fc1378ede8f0347243c0531f855a1eb498ec2d926371cbc3f451cf8552473a98cd17904cd22ae45a87fb030e22aa7afc12302523d7a98bc1d7100d4c562638660a62707ac0f49038a623218c0eb88b8a13b018c76881eb21394c3e00b802303954c3603082bf05090016358873f06c60d0c0028066a61717dc2fd81aea613131c0b2530785d20d741a14e179c2e043a982d14106ad4c0e1fb8356a60315b49174d578cfa355a97fc0ad015619c42de52fd87824bee17a8396a5f3189433a44a38946463a3a5c3890b621df43a5525980b605e492c52f7887a0c0c2fe52f5894a448a979c23303b14bc626283911b3533960b880e5023a3392977d2e70bf94bb628a91fb08214bae15481611b564ba6076918ea5cf0fcc1818398a4d719fc93552e58f6e1e942c852e3804a005c344851f1c7a106c19b52e180c2077c01480c0a5bf1efc3c6853ca5bb16d43108672a5b7168c1da52cf8866454631585fca28b167c967476b8d1a451222bc30f0ed6115c2eb85db0a8a4aac133476b8ece1dac3c8871b22a14b662ec8268a5af0c3c96ac5250a794a2e2e685cf25154b4e266851aa503189415f9280a5a310ec254918708f14b3e186853ca59b173c31852cb8b2246dc33452c98bae112c2a252c78ea61e4a962c7b70ea20ee2961c4b509ae1262960c2a9011e088a95fc5a10372093c10d52bd8f2a1bec0f752b5a0c241bc2c69076a53f4aa440a48618f6645541324815902a22942ff886110364a7c92a888f25424ad43df87892577190444f52b5897612d444392871115205640d8861102a006401492b50af222642bf8893039206e40eb902aa2171864294910aa5730aac3e0c6210f814ade0dc8546895b01e403a84c709594ad6058802903b94a662659298a5671d7c952c76908a54a8e34086609053134415388289acb134c1e548cd8b4623326b0c07300ea358240acd65114a4a8c95488149053182c701482784ce208638d87c90c5d205640a8613054e49549528829104212ec23e862f0f7e1d8c039807502c2056c26380f92526209a958c59b105d4abe2d28674844b01cc00c80770052072c11252ad8a7e4aae3c88716a5530a9493952a784aa099a951cd65114a21841539255111e4a8495287bf2546221a952c07300ea13440b18109053d49561539254a5471d8c153929f0bfe12ec23e878900e601d432185d31116115426380f902c54a8630986308c7b189c31e529f8b3a227a94ec4c91c614a6e1ef86c6a53301e4039841b07954a5e292853ea52b02c405780790c8a0b4c05148cd8b3a23326b2c297054e3592949c42d08a94a1e03c807509864a1a948c4bd0f654a3e07c815aa51b0e042ca528b88aa099c944c71b0ed535960398027003201d46b2815aa50f10d4257528380e601dc11252818d0219da93fc683249d49e614b924ea4ef1edc3c8853ca4eb006401481caa4e349c4318527380e601dc111485380f201d4258c43b09da12c2409c8130b3a214a91fc71b247d49c635387c8a4df12d421684550ed21f1c87b526b89c61462934c4d70935498603c807524af10ec257525580e601d42668160a4a701cc03a815aa49f187431d524d854a0b92924d11d08a549163c687890ba214fa920c61d0d0e18ea91fc7c90c6148ee11f81a503bd48e60278090a46f10cc230847308ea0fd46a651938c7e16742d39192a46b195432781ad835606b42fe523180de08ac92c522f833a077a914c2a9226935361798d4ca4470f7c1778557069148861cc8dbf21cb13146f64e4380e20f7439840c98192034c721502187460ec47a5501fa03e14042849020a03f4394282901ea43f18543355217a4521ef2908d1050c610bfe21e846d05fe17f2907c5250a8948362ff920ba34643da2c7c58f0685480678d81271e0147f614c863aa3f7018c23b427987ee19ca138c2710b9e09e28fcc037075201fa8fac051021d47ce35b807ea3e3419c84580cf07be4742678c04719e147be03b8241018147ae12281dca3d31b3c07f46cd86d611443668066a3cf03cc8c784ed05951b3636680fea3cb03cc8c751d180b647428f0c0550a9a072a0a0c17119461b840a0518787de461a08bc16b23f6045a8eac17d04820b223c2c4bb0f0a142a8e9d1550e59473e269808f02c9472687d8668a38b075c83451c18a4614fa8dec7970f1546e629191bca35f133428c51ad8d0e19828d4c4c90cc146862648460a33710d4391518b886a118289cc6072271461e17d8356a3071e3c3d1516d811e089a8a8c269067b17642a243338666007c19e51398d06198289ac0d9012144b602783c105ea0cd2893c2550e360992890c41b0a3d44763b487d0a223135c25a850ca213130c21a84629b9b16646e650fd8ec61e3429e85d708a543ce21a8466a1d70cac23350e98c5611e27e1c43308c93d3619384689c7b1a2492b4e3b84aa0ab413a4e378f6e1e942ca4e318866118a717c32b0a9d38b634486609c531dd4713d25b0c61389631582889c431e0c2854e1d8c5611ca70dc4331c2f1344230449d89ae127270ac7690f8e18ba708c60f0c5d381e12082ce9c0b1efc3174e038d1619823c2c7830f0a1d8c92d84550b9a18ba6ffc10d08cd37f6297852d006537e61fe850a9bef11f422a80f902c937d621a84a89bdb10ec2554de78836146a6e0c4b71b81) (q (ReplayFast.packedGroup 6 0x1556819855383d6410a073c3e30b4a17743f6836506be0d6405c80a700c2155c2a98555210e41fc21483bb20ce4214118885501ce4d0440540e780c2419c0678fb91b5a36c402b811b201205ac08b91f104aa039c66882669f173dd42ee8f8500c6018484181eb21613e26243847b11be3e1e31393369f0b121c23d848911be042440548db9206201c3c2810911b53df68bc826a9eeb3dd47be4f83899e38c27bdcf8900c207ac7bd4f7d80c2018c7bd81eb1f113dd61c3835926660d7c77f882d1edf3e4c7ba8f7d261e3dba7bec06103d23dfa7bac0611efe15347ba4f79996e3dd60f48f6e9dff009400b860b0c120ce4682482d8172029c21485c1105a01847bc81eb1f0d20b61d083bb078a0f0c670882d05523bfa7b9c16b1e0120b60308f751e120aa44164f6182d63f52416c0611f063df405b802304023dcc106858d10593bfe77f81eb1f193bfe77f81eb1f153bfe2ab823b07c602dc01182ef0e96163410081eb1f093bd60f590a0996f009400b8cb69dbf018c030909d20d93b762a6930e9d7718243304eb582463d82743c4c526a139fe21984cf21d521be3078668870f21bc1b4836d070e0d642ee8063004a005c86e8e87067239fc19b4e8780c60184841854d1d0b07a482c4e7fa66e0cac313858690df0e1c031886f0a123a4a437c38700c63bba424c08f079d0ffe9048348870f100c20083ff06c20d8c424868b0b7e19f473f8e8510de124403080571d7639c475e8eab094a08c475a807105de0e1c10786c902d63a2a437c43b092221bc2528efd1d0e3bca437c0b7016a018c77f84790aae18ac31382d11dbe21ba743c2ef244635641c34e8588060ffc1b083631092195c345867d0b7e39fc6f680b5016e018473e8eb9264a3a14315849705a23b7273fc0b9016a018402b802509f23aec73f8eff04764d44743806d02e21b243a08dbf24463bd2424c84906b60d8c1b08ee4a6a70bbc1c35351816a00848c74849804a005c1ac8849067215341b183612693018475c9345a6923a9a99cc06126923ae2424c36306c2212476a93392677188c99b53398c164ccc2ee80b9016a4c9427c862b2212130c33082a702120a72999c0b9016a191432384f90e8d20c64188855037a23f2998c7bf265b45e41325329837a16842a353278d16454a68ac07f1a2a03fa95bc5a1256d49e60878e5ca1870d8c1b490c29df71aac8ec83428e771cec03f486b81f6116a2eec5dd267121260318efb06c643c22eec8490bba47ec993829500c6018400b802324f221ac1b190830afe07a40e5905890d7018400b80231d7215fc0e58ea70af221aa93cc57f00c2005c01181cb26a240cc2c2883d037622da686c4bb08a52126424868724f218748b8933b26864cc2424c8490c3e34342c2933c9a1b187c05b80b500c20a5431d82850cf60b3a424c585109122ce12a8d0c909321242ee8063002e008c2bf81cb11660d841b688f19d4622d60f38ec69167218c0eb88b18af222e2424c5dd00c6018442488b111e222cc2c288b50a124012817c57f067122ce2c283d501a2180c222884900c6218c999861d08ea10ec215857f107a018401280170046072c45b8339116606ec816834585d20d12478c5dd1092018400b80230b0a15fc41e81cb116e06ec74d48b18b0a22c2477c06300c23acc46cd02f03da4192458c5dd10924d0c458484980c601841b0836d1d6517760318061265247ec30e9339052a4d14996857f109223bc2ee8eb721020d942c293371161177630e93250cf615e421585c122ae0aac99b84ed10ca236c42188d911a21864291860504aa190c2ee48ef8c3a21a603184749093187403184750c3a4c94996857f0af223bc434884911e123be30e93250b0a15e4996857f08f6218c45c884989da10ac00b802303961614301844500c2009400b8339116611ec42488ef03760c3c81648b38c3220f445b88b304aa06ec291864319a20992996d35126a615e4996847b266e236a9a9c55103ae4cb423d933710c94d462bc8585262121ae9a881bb10d6075c47c5351906e075c428534fa55609929a2c061002e008c2bf81cb268a4d3675c9033268f07b48335345802e008c2bf81cb268a07a49a35345a68a3a9a99fc0631dfa155c777533da67a4cdc9995339a67e4ce299ec8030ff64cdc23d87fea6734cf49a19338a64b02e405a8063264a13e299ed33d268f018475c8017004615fc76581cb03ce3a9a99ed33d03d24d160f58017004615fc0e59042a67b15fc99e533f8afe187400b802303964cfc9a29347269707a49a4c1e71d954d1e7d88ea702463ffa9a2d3430b0a4cca9a1c61d266d4cfe00b802126824cfc7ac534180c23ae47dc812320114cfe99b810ea67b1fc403080170046072c40281bb20654cee0108017266e043c7ac933990061ffc23d85850ff53d6603093391ce204b47ac533980c2049c0908e58a66f018c99ac43308e94cc6998857d2666200c3ff847b0ff54cce999848308fe22d2999c8d7091222c2998d317265a11fc997c8db03ae2192996c86903ae23c2995c11d1d2d4c5e98b87f2a65347ec993c0b9016a018c927867b09f21874992c43b08e94c8e7478f679daa049473a4e5d9eba3d9c72e811d1ce93d9e7478f5d9ece048c0948f5c9ecf3d9c08f8fa4823304640ec53219cf6047473251c98042005c0874e999cfe) (ReplayFast.packedGroup 6 0x15c10f8ebf0d6a3edc79c906511be062435c82d505ae47b483c8cdb0d811ad60318edf03d607a44778f451f7a23c49878209054a15fc67e86b4995b237c65686b891e3018c671903c843f044c32f865d0cb2018c384821f11df23c403188ee9aff044c0648ebd0dd23afc094806300c235fc7db80df194535fe031870903d235fc20d84cd0d123dfa6bfc063002e008c6d98d7e9d7f044c06480cd00721b9c35b80631d7e01f41048ce311e223be48188ee99c7005c6714ebf80c6018479c81eb1e893af627d8113019204a4066818a8227018c0648ed102263bba1c3c505070d3aae03781970d21393601f88df818e01fa089c35911be1114012801700c61144770833508f639e409080df09a63aac0318e4d01f23a4c0b280c702253aae1ac8025002e0cd403080631d6639e489683c51dd63bb403883d31d8e08b406b91d102d63a4a46fc0631cf2048407c81350ffe235e2688e3085bf235c24388de81cf009400b84c901cd044e0318e7902d6037c0308eb3016e02d402b818b0dd247b4360811304da0b7c76d421f802e008c10f81c49a2b00fc0638d149d5317dc2334e9b899e11a2748ce911d2a0d6c7494e65845a3992742c35b1cf539961198ebe9ca7189c23c4e4b8f8a18d23bfc4dd0efe1b6a724c0630bee17ac23c4e478bf639162f7847881930324174c4d523f5066e318917b04cd032606482e906ca0d7c030819b1b4741fc0f58da285bf0b7c1644dad9f7e07ac7dc419b83360324174836500c2008c72290671b5a07a48214e4583360324174836500c2008c7228dad03da40ca722c1eb019132c62d081bd04d621c6955854685d3066c72980c90d120d64031887119620dac1b682e921b532c6031835921da0da417490dc90e30324031887100c2420c65881eb1b4d32c60318871033603240309083004636b474248719dbe03241b58e53033621c42888359004a005c20d8cb11c8a391c97183350ae615fc14d862b246d391e03180611c8d391603180611c8a391e0f5907a9c8b004c73493269963018c03080231b4e41946d6890383d240f2478c1eb11dd21c6344835900c643c41b5836d21be43bc73285188193394c0cd835900c603244788eef1dda0d9c4388ee091e30d644788ef706b621c477248f186b20d841ae8ee310e31a241744513a42e47fa174c51f004a005c22f80e789960cd2064ce5323f6018c030851301923b447568ed502764c8c271924f101a202c30791ff09021ef43ff90fb1f0e19a42ab88068193394c0cd91fb01ce3dbc17483590a2614447ba8063019221c47bd8f7f1c9a0d74725487180c2008c7348f7f1c8e36b472481e71c890326174835900c6018402b8025002e008c03580c91d6639c4745835d0b8204940b580c71d623aac75e83371b5a08c41f1857f1d36045c109826d19621c3a064c2e900c6008c06488711b5a23c2438c359002e009419b8335004636b42e085730afe21c4481848d0212201a438c5571d9a079c75440c980c6170406488711dc2155c774487180c60d747c28ec68193018c2e080c91d8a0d7476340c980f601ac0318057045a03247c28ee11cee3a44774812502d60f8c8e8887100220d227c2c07b0192018c011835d008639e4749812502d6347410482130f623a8a174c5130a223dd4031806100ae3bbc6698e7d1d723a5c0b58f7f1c9e01ac0638f851dca0ba42e08ecb267e3bf411683e307fd3e160308eb9004636b49a24f7f802e48a43304f7b80c6334c663835d19853de621991a09eeb018c1664f6f8836394a77fd23f254d39a601280170c16182419c4e65804a005c1e1845f0669398e93e80b29cc3008400b860b021d397e25b92929cb3406c1b1901c9ca7039c44648db83d2416a418c4cf1ab920b62e782668fb31efc8bc92a68337066c0318f7b1cc1066e0cd835f06b21f644188eff0da620b2418c35f06c63dba3ecc35903360d7c1b283631f364a7403084df0fb23dfc7bc8f928fb3009400b8f95066a0f149a8815a833739a441885dd1cce0d841ae819b1cca1f6472f483181ce39a409a8e6706c20d747328e5f03361f64401848d11e51f661ac8057004a005c26f929d223232dc19a8e551cc6395c1d083c526a201c41ed8e3f0fb2394a0cdc0611cb208b472d41998336066434e47858c5e1a743de40e789f6039c41887851ccd21c639f92050ad2481c00492268f0b13ec3c2483189f6177405c80b500c6121c23d88df08ee4cec27c91090f0b039c2ee88310f0a121c23d8f8911be240c99b88550c5621c413581d70e2e35040f847859eea236c1c380e706b23bdc99985dd0172029c21491c90c16133c3c24f7581ce3b5246dc11b1062039c75383871dee018475c85dd002e008c2e081cb267e15cc46d4db18a4a166429f47d980821f62668c5f70bd611d2418c0b9014e0d640738cd108520e1c99985dd1eea472430584cf19c23574183832b055236c44184f7581ce17740849339090e11ec46f4db1890e18d41b887450f8d33461c385dd1f0a3bda3c2cce1054e0a8a073cf75070e008c7c5836501ce1e1431a87bf0f8e45e43c3850b096612d466881b11b5a09ac422918b1085334603085548fdb148c29e40e79f160d941af8f75070e177403080230fda240c0738cd10aaa36b62a68db499a343842e090e68fdb018401185731b6a15562aa81e9268d))))) (q (q (q (ReplayFast.packedGroup 6 0x389c3d152dd8f7e18d2416c7890f661efc8aa882d0c614b5e1f992cfa5ee36fa961d15504d54ac63888264a5273df43df527d885a4b0a714c42d2586183c714526d887e17f291bc61b1aad488e21f90e8a42f10fc07b520f89ae144a904c055039547c667083cea3cf007c0e5451b8d12146a8f1c5df0cc147261a78e7aa35b11f422d51a3804602dc103517b8c0e46b28bbc051044d455e90b862ea1e314a42cbc5a70b2d43ae0cf854ea1cf38542294325864a0f3a858c71b04cd1f663ec90f6a13b377c87b5087a4b647fa842d15504cd41e62ff86031545419619783cea05f1e243df91fe822f016c08b4e378c8238da41ec0571079407e23d847d17fd407623d847d1811406e2a68226a017116c944826a9fa318047e850098c3619da802cb830b4e2e227e8c6410b323f427eac4551fa7176c1334fd18a4a38da7dec63f1f73183c6e44fb7a34618d27cacf950a02142480f84511ed93e567ca90e30a0640727cfc60f0c26294a6f7c29b1bdd3e6e23d847d150d3e6631f864115893e562288f990a063da27c9cf75264d1d2e1ef874a9f1b13349754d1d818e347267ac16f19e9368e0688da29f17031c3b0400581a200127c4c43b1c3938d60668e349f0b06048f340e981a203a2755c05d1d553d162cc92d69aa3182c9674d11819634420a0c0e50281127625a849c8fab03543ea47cd846e1f323e5c0370f951eee2ff87ba996f05fc65b484989a621226a4c68b2499351e2cc920e9a7b0ab43d647ab80261eaa69dc06d0c8e01c46a491491a8e01bc69e917d1a7649b46a885f10bd23d1276fc6811dbd128e0bf84a29f071a149274f7f8b464ac27bdc67d25b93dbe14b92409ebb19ec8ab4f458aae15c444b4f398c7e190c4764ef381f209aa775c19d03b93ba621a91a09dbf0afc97c4edd837216848e04edb8f1a1bd26aac02d0036072a006cd55000200342c74d2f8c4634ba768c19d03c13b3600683429d7f17ec1454ebd87f2060433884f89d0f065c9794e7b8c4639d621d84ed08dd39a62768dec9c9f19fc33b4e419eba3b526eac4c908c536ce7ae8e751eba04947474dad8c560a2a251c0f50945368e1b68509081507262a6819f0391368603289a09b13130421a84aa8103032c1ec80809aff17f464d8d258a6600ca3f5c60f0fd533f634585c499c7159498147b5834a1ed2481c0f5094e463a46cc8d903d6240a66dc2cf1b120b2265bc3f1094a13e2479c4cd055238b2401d20506851fbe2cf853c85bf184429192df0c61044e2cf910681cf148c31887bf0f1a4734324853c8193200c23e85dd1015015e03080570226032407383651b59039e36b80f906b239f41b0835d1cf639dc0738e411ce60b7c8fd8e7d194a1b5c07c911f026a39b476e812b1cde084c15487ee91e3134c0b248df86b63be246dc4b7085a114a0ccc7bf096e10b40cc47eba2ee19a23b0c03f1a3d1d0607c929c8d2317942ef847885030a0413d85fc8aab05ac66d4341838a153a10fc4d30799039e73480e683331d8c22940578682032410f811f02260d7c01c836501be03e40308057026a1fac1748555253a138c26f87ff101a2004301842d0c7e12dc22987610ee2126424d83db05de05c491386d50db6478c3488741069218540cc814d20111556089836500c242240f590b28683087c089835f06ca01846d18113043e0d941ac80b9014e0d0421480c901f20f0c7188061196e15521a0c0c9043e044c1b1835f06ca03e41ac90e10682018c23b80b9016a23c21a0c061210e32dc46d421f8226032407c821f06c20d741a08ee311be0b7e1ac80b9016a018c012801708ee0b7c19a88f1a2124cec27c48df8226087c1ae836106823b8c064812101f20d6446f88f1004a005c94e902e91e303e409a880a91bf087c064812101f2120494e81350ffd0d06064821f0682044a16fcf830bba0b7c23d848111e50d0609080f906b2018c09a84771eea237c26f83411cd2039c9a8928e91bf200c2ee848710150d061ae80f900c23f0c75887ff0902202c2bc88070aae1704774421f8192037c08980f906b223c474b813502d6338c1ea834107b63bdc40392271de63e1c36a821f0ffe1adc772830b008e1ff446f83bf1c9d338e47880c901f204d43f58e9702d6018475c80df1d9608b466dc0d323a132b633e866091e34cac06440e78172029c00b83c5085248a434480e70cc123be0b586c181be489a35ac16f03150e1e0bc9226843f009400b83bb2232442419a411380c6087c805821f0226018403181eb2009087e0898063043e0e1c0b58fcf06da3f421c3c11300c601841c3908103d642ba1c3c113019204a4066803906b2018c0308369070e062c37486cf11de1b040f58fb70d6a41ea360c06321523ef435accb701be111407f438789f60e1a10fc1130192018c030821f02d605a47db8f9f0d82054c35a46c1843e05ac031816f1fa605a47cf8d250e12447c0318d250e120d6405c80a708523a1c670421f822603241ac80b9014e35fc214821f0d8232b466d84d311e1336e07c865b02c932b605c80a706b210a403183c711e207ac6ea48f180c61c2467046c18172029c1ac84290226018c38480c900c236843608f39078e3382360c06300c23edc06f80b9014e10a41d080391959087e1ac80b9014e35fc21483a10226032409480cd007202dc05a806300c2) (ReplayFast.packedGroup 6 0x2722893caff0b3a26fa70ace1511b5406618588da9433453c3174a05940a168c2cd8a18940b305c2ce8a04936f449c80c89b6a87300740188334987f30fc25e84b5181d30fe60884b9187d49a632094389baf375c38d82650baa173c6e44c2ba886166c2ce8a06945710b49344a099456166c2ce8a08945730ac2d18a2aa8c7135c4f554618baa0992966d2cd04c95176a2e8974a1cf176c2e790e6a8bf184c3088b08a0cb134c0469064a8bb11fc2418bf8a8b72c7423d8af0a8b30954309827298c712ec25b8c62977b2ef45da4ac38c222b0aa2bc24f05b14ece631842d18993e6e7cd8a87157211ec5514f9ba7663e6c2438a7ca7672a042408a9c977b121c5cf4997960a1204575498b896e2ef24bac99712ea11ec4c54ab7956e2aec55c93b30fd551562ce93868ff7015c3fd51ad897646b277ad0731dea3b52a29c60f0c26184459543418062007c2968340958b2b1426b8aaca8a30e6ca27c3f107e642129b8c6430c822ab286cc0b509f2392280cc5a31529405e80b90d90a12406280bc5030a02405a637c6430c8231ba6ebc7c91bad46fe9b883cc81ff03fc8df818aa89b1824656544b86564b6e17a83988fbb1f7496d5449a892166c2ce8a10a89328fc2d18c3aa88f100496d49778916121c8b38976a88b122c243916712e530e661c859b0b3a283a61cca3d0b4630e2a21ca250b46308a9abc42b0bb64d5a98ed31d0cd551060db8264a87f47fc81787bd21f650f624993e0a8774d14156931ca6af4d5c23352c38346071224fc13f093d1c1e9618706a87318fc3218c70a86f06dc9d154358c264e1a9efc64327bd50ce16f8a369aff18846bf53b185ea0e72842c67b2761209e84285c90baa209aa18c611282d50be8ff90efa20e1efc2ec932ca1c7173c9a747d18b3e1f4277cd0e321de0d7c77c542da52618d2a15c2ab0d4550a607c8e30a84f4aac8e05425897a12d460f5423a84612e425a8c2ca847318c25e8c24a843455496c541f8c5214cc2fe541d8bfe3edaa0dc68b25a542162ff908496232c5c25a8b10a833100428554178bfe3722a0ad1050c5d504e0298336a79706dc5175085a70e1ecc2e79084986f183c3088c36a77f0c1c07c8d47a77e351a98dc5992795141e956826a89fb0ab4a09850709fa0b6c98d87aca8270ab487b909d0f7a13fc87d87aca82331ec25e8c34a81f01540288466a81b0ab42894a318c0a28c288bc2ad222d502e1279116982b310425c8c14a813311c25c8c1aa1d7166c2cc8c12840343ac100540787360f9c1f98cfca80b284c25a8a14a7cf16649f353cd8c0a4f32a01c6050f111a8e3518630a36f16748db5401855a22ca9ffc3072423166490892d4a36f4e7c8db93e0a7fb16843c452a5a54a1e4a9fdc41f22ff134c8bf53f9a27a4b529fbc4b7097e2a329fac1bd227d4fce07d8454a1d714bc87553f186fa38a29f7c47b061e114a9f6c7e127c14fae25b84bf184d4fa63c7872ca7cf14940dd853ea7cb015419c4e279c4e4e7a9f1c611270d4f862d386150cd14f7e21692488f0b09543c253dd862243f29edc1b9220d4f660d89106a77b166c9de53d78832212260ec4b7097e12ec60e53d5896e12ec63253d381f63f529e8c08f1bed4f3e23e8b16a79b06f49c053cb8b3a27ba6f3c4cb1bcd4f269a791c090c3181443053c78a46184488353c584aa186434e49b38b3216744d953c38c22293a9e0c47d15694efe955826aa77b18fc3079386a7771cbc8b153b9887643a2924c60324914ede06f8554a6fb4df487b53b5836e09aa9d9cabb0b4e2ad29d8c61b0ce54eb69cc93aca75f184431853ada71e0e629d5c3fd275316942e251cb8bfe472a9d3c47d270d4e960de93a384aa09929d0c1bd04d54e762cc939ca73300c400f9398a73f14a42d38590a24f16742cd89aa98631ecc3c787ee9463449c3264a0d946216842cf8a0c946328c42d18c30a73b16742cd8a0aa73703e47ea539986060bd41a053978a9e160419a539580ae218a9c9c47d1fa94a2e2cd859917593f569458fd4a723166c2cc8c28a71f0f9c1f985c4a71b06ec8e0538b87ce0e629c4c59f05bd3f4e7e98458a70f18146e4511da23a116a9c2c2fb07de0e62998d33123fd4e0e58182ad188d2c5658a90f718e54b7e21692dea7031904292859926ff44f429f537d84aa4cc2972c6410a4a1664972537b899e0eec1f38461086e10d46df536f8c8a4dba9bcd2930c5d4dde03c843908c2118c17a810500654dd69b98bf5091a26429b9c487091625c29b8cdbf081e0f3a9b7c6230bf94db60178dbe9bff133c1968dfea6d70a948bd53698f461e3c96a53678bfe180455f53658cf640229b1c057117d4d8602b88bca13b0ab484e48bb80ae22ea9afc5ff0c0a21529aec02d005e081c05f8dbea61f02ec05e930ea6b709040be82cea6b300bc00f810ea67f023c154901b267d4d5e07c8266a6ab09541344323864621229a8c0fb04cd36163038d84a68f03ec0e74dc58b3237126fbc47d1bee18d29a2c617055a19aa99fc609011e0aa426991f09bef134c3df87631bed4cee3408672a673189c2b852df8c8214a430891cd25bd4cce2408bf2a6571da43c9532387e6090c987c207006236fa843d0870fc54bce23e848117ed3f5631787bf22f21d8c7ea52eb860e153a971d3310c6940be31f902ea5bf1efc3184e278c1e)) (q (ReplayFast.packedGroup 6 0x4174874829b2a7a2ef282ecbbb20b905d608d9089216654d414d81751fda199c7fa4175a1a60f5c0ba953d20ee433476c90a500ba0d84067800ca1a7434c33390bca16743a4a86829b2a794226a9a829b2a2d417682e90b303ce422258ac08f162a428ea8584d521454b162cd860308024b12851d52521462e22a91c4bb097a306aa6dc6351739428e5ce86350f8e1e1c5b284bd0a1610045aa4b1589f243a460e95252a461efca6d8b151926303462f8c3d190a1d462cd87509daf41d485181eb1dad413e83b904f03ce4292a9ec667208e4dde84d81e720d1241e0f681e71d5923de268937682bb0aa41108609048616a410380bd07e600c470380a302ba0cd2470c8e1120e11f447b553b8c5610fc12f85fcaa5f54bc334415d89a20572a9cc4d1087200cc0828462aa6f11ec5a954ed890211f45a554eba9d653b24c6c98d171154d670e8477087a0d5aa99d073209a53e60f48ed4957304d41514aaf95722abc26b94f8aa63135ca82552fa68a2b4ca96c4d715a154ae5b88b6306162d4aa94ca5b14b20c2c52b54ed981a0c2c62f54eb96ca4b8ca76830b1511066631a94eb033253b2a93d4a90c6a30346398c5f187a1dd464254a98f7e1f1c3b18787184e236c5f58c1b2832313a613cc65184e52a428554fdaa3242faa2dc08f1ac92ef6a8694fc961b516c5864bbb977a2e9c5dd847b17912ef65de848108fa2e82a92d525181a317c23d8c84aa4b2dcc240847d17f55436a6b95250fc22dc43b1950caa4b4d1456d54d7a9ae3842a91c7632a432dfc46d8b72a9fb53f4a89951f966a38443df876311b62cda989d0bf21420b5c8094ec3a0c64c4c761551d80be0032a8dc053021d54661568adaaa2f3b5c9899074aa2b2dc45be8b63170e1dd45a955139782135c5e454fd983a53f2a88cb3709722ccaa7ed08729fa2f22a87c7210fc5535ea6b87bf0ec62b3c46d8ad0aa1b236c5be40ef81de03c42fe487980ae21e2a85c4c70951542621e8304aa0f0a54143550584aa2b4a4c6cb5516ca26345b95503a7462b728b0d161268954060eb914ca9ff18ac23a54fd97622f045dd8775174d53ee9718c84a9f353e4a7d9087150e2a8c54b8775155d53ee5448ab115321dd455254f995721fac55d498d88022632a7bc1d718f953d631887bf22f24e8c5698ad115ba38a456754f396722cdc59a8e29168538b62668e2ca9e302d41678284a9df110c2554f958c6247fc5614db3a0c6298c0eb8a42931b0c2c23d90e0930704f477a8db3131a3e544c15087a10e21ba999d333188d53b69718aa4a9d74b8c55854e98de21b92a6bc2ad0f5d5026154808504454fae9f59408a6e3005c012806306760dea8cdc60f0c024844226902e8a0f06f4283438fa26636dc1c791369f9b3f34240848512213f364fd848d122925ce7e68481090a25ca7e6cbe7091a26227e5c30f27f11c8e8cd87229cef3f3473b83631f952ab62929144952b4dc455694d715291c8e2668321082e1c8c21b83c9226e145aa73ca9909722ac240ec0571039538e0fa94e2a9cb0d8c00654e386fa1652a70c0ab01520b42a6fc2a3051553762928590a0733a7c81581eb2071536ea29862e95ef12dc25f8af6a9b312dc25f8c22a9af12e46e454d5982e12e462142df860e0b7aa64c3112991534e2718f7aa9a31a1427191ae9b0319fc6c054cf899a44e2a66c2ff0609527ea4f821aa997532c25b84b91831532e62284bf184953261878be09bcb0c3495b441d8cfe13346f28672881b107420680c0a98f134423154c58d160b8a8aec31b22b9530e34582e4a97752ec50e50e3a1c614fa692c6270bfa14c62988d24a98303e4a5e54bf8b4252faa5ac60129694f6e292859927b5455e30791569c97392c29f542f8c1e16840de942ea97f18040de87b3294f1e3c8aa826b04ca03e42ec94a708cd52f61838468a20b166488254bb944e10b42ff89bb0f0a2732a5cc7050e5552de2d08599147952d60de8dd6a96719f433a4e4b8f22392a9b4c67d25f14a5e9b485928f0b184c3c251058c5e441494b4cb5996a1e2a9ead3d5189d52c604688f08e4b01e4392535184aa4d42a57c4bb096a311a3a2c0650e8a4adaa56c1bb137552ae2688d5d060e4ca2a54c40117e54efe6ae93bf1c61529e18385448f031e0428654a589765012a51cd3d22c345849d145938a4a164a383c1bd0e0e0862a50c2950c754fe632093f8a93f1c2c3ca549d88f60c3c46d534fa69e4a5aa4dc4b5277552668b591d304cd525e0eb855aa92b0c1c6ae43b587020ed2a49c30f14f51d163c9874506e128369ce8a0ca70318049c0549188e611d41fa84f8a2d300740169168a91f057c0b0804b021d523629492b2a91712245f45489817a10a2a43c5a509aa4212a42c187122d520e21e936ea90317fc7de53bb830e4eec326547f87e20e6aa1fd43f1c4d51f61be8307079145a6087815e8eeb0c2c200847b22d2236a3b2c7750eca236aa3dc4c7227151e61859248a32b01548ca8334a8ef093c98f547589a644e2a39c4bd09762a2aa38c63f0c82324aa37c3f1073151b63208788a8d712f48174701827e057a0cac1950d2a1c0426c546998563ef2a33c48527a528ae3b98a2aa8cb135433b5443941240ba61fc18705b9307660e8c3e8ea310b41c0847b0616100422983b50ea21d9a70ac6131c29449e89385a30b36) (q (ReplayFast.packedGroup 6 0x52bc9ea526d8ec6114c3c4859d18b94616018831d03be02ac91c4ff39fe601cc02780ef0a921534104937701220c740b991850c1249b2a72c18108ed49b61048879236a49b28c2c64f230a1712962c1b725894dde05580a9059d3fce027937709a60c74039862b1fe60a8c51c8a3f050d3fce146953d0bf6495c7f9545d8b3a49229bbc609009e0cd405193770c56326a9bbc04f066a0bdc17992dea12b4284826820b21294b7e2f7847499b743ec5de8cdaa59706dc53352c5a08240f41b18e9c9f330824a2485ff0c6a1efc0db8ab79f322adca918788a4db28fc0d7803322e718ac936505f8bfe4b7a0aec9fd08fa27ea077c15d0a921534077912d05ea0f0491c80ad1c1648e40558fc7209f0a6c81cc1e3120d3f1e91c80a7009e01cc761ca3f1aa1391652087ea9953514c6e44a3f84ba4b1251cc061016e53c22afc5bf209e1982077c15d02e639142e286590d1203ba1fdd22322e635420b9c04f195103be722815d28ba15342a4860902e6134c1e28e2f063a17143278ec301de013c03994fb07f60b2c14d855f1776549498590392165157e7e38a3e87f7207470e95350bf610fc1fd89e300660cfc0d78a3903a24c2c52091ff0f8a1e74307855f13b903bea9e80ee9d870a8c7618ed5214207b48264fc79482435a51cca4120be42d40f68efc81df013c1838fc70546057c761810f147203bc31582ca9f8f495c26a92cb1fe610ac4f18fc726162904843530b940228b423d8a1aa5970a6c09d4ff38c56524423a80bd06ad3f1e9858a4193ba169c4ef4383a1363b3c85c80d700b253920d3cff302823f1a0b9ce4502ba2074a2e854d0a92013c0399239226a02ac05480ad0b8a3534327865702e60c7c1c1953909f200b48c7815f08ba29040f181a71aa128e698989ce82e748e405580a9059e02b40279135066a452c01882f703be28e4a85918f02e654949bb829b2a2e40e6869850113b105ce0b98a3da1d20a6a51cc4d50d7e1f9ca9e8ec28fcf278c3f38c83147a169c51c47e78c7e1fac51e8a0f1472336c5168c390a5218543f392ca9c8b0574a2e854d0a92013c30485bf0b8254fc04884d31c5e0c7428f8e44920f241c81c4e45a60639141fc8476a9770a6c09e530b93c2183c3f5862f0f7e1d8c4ec94a509ae114c5094e45a606013ca9f809109a616f405d82470492028c330815302ae1afc40e804f00e654cc019930b148339140d74a3fa4d2290451f8a3b0a5252eaa99d223053604cc7619532aa7f02ac05685bca8bb15342a4815d009e080c055824301220f1471785c50d12080c05f8d4d0c12080c0558241017e02ec10287b5009e0244269945d08ed53ee21d950aa8bb028c27c86bf0876053c0d6862b026a0a6c77a8ec39f9a25d2483c9071d8505762a6815ca88b166c9ef5377866a0bcc87452c584be00ca91ac3eb0851417612381dea09f46140514ff587d611da7e4cff5212e41dc86081431f9136861fc86bf017616f25fdcbeb17f6302c6068be31512180c25d859b1bad336e334861517291f9e3f3878721f612f42858401074e2fa430187ce978f53ec55d4ba58b9a114a5a1cc93181a51c49628c5e82eb18bc97187c715121e1ca0c415d811e057489682f509a2512c1ce83f1086a12ac0a7846282bb0aa4304817502ba38b458fc2a30d350e0e2688435095e053c88441ff830e12f482e415d855208848d18bc7063e05d4027808f02ba01cc3048549070607fca9c438385521344042808f0706170c6708429014602f41f58cda87070aa411085c50706193c10381ab247613446a8843305960a8491a8e31029e2c7c76b903926ee199c8274b1f89aa11b40b989a1167242cc58a8b1d238a31f24d0c9a1162a2d048439445090e169c5d24b15a16654624d0d0bd0a12403a1c1c2070c9e06ac91d84d1011e354421982cb054248d4231814f095e268458a8ed7070625dc2818c0d1b423a3a58ad3131685268621984d1095e11b40b9838312ee303424489a087072c7c58a8382a0bb10042874bc782ea013c047815d0552182419a803104422f1c1038e2d0482028a5e3d45d009e023c19a8031010a0aa41108bc7040e193c2e180bb017e0904027808f066a0bdc179914b060e4172851c2a31de9417604782a920ba428c0a795278d7e11da851c15f231e0a8ca8584d521463e6c4ba8605210e549c20484bd2009428e98986a8a0bb023c15490a3029e12bc60e905ca147057c851918ea9171354a85545d809e023c19a8031010a0aa432b84cd178d25d6a2e897529163132a93d08712e640bc2d3859b16bd05ce86890cf20e642fc8658ed521ae3fc411d855702e603a282ed5252a4e135487482a121a2433c809850516292f1e11085c51a62081a0bac2a902ea08825e2cbc70b4e2f120bac04f011e05d405f82070062459c19a4175a2ce05d2641d1ff0fd61f1c3c38409200a12f482e850a962b320c617838118c905d691d804f011e057404282a9060e182419a914b00620bcc17b8207017608a412080a31c5a10a42e28657162a05d4257953d829e04d2354c63f2a1a2f5c53c8bc917a62ec430293e1097a166c354550d8fd6433659f85a7167942ce8ff85130f7a0ab487d8ad927c22b5a802d0051709422625d84bd16ad417631f860f282e1024200859b16a110262048b60977b2e642d38b9482eb463c27c81751776) (ReplayFast.packedGroup 6 0x21404782a90ae601cc3048183049606641ab8d6b26064c1405f80bd07ea1714167864f22e60a6c4c690bf21aa199c86b424b8c8e131c33085bf04951106221814b05fe0d46a3784ae8497131c323843b0bfa0bfc31584eb10f232020ccc08b010a023c1548c1d073a06c40398199178e092c21f8033117620f402b9361277a22ba125c0730496157c1a8936100663fb49119173246a36321a8cc8309aa0d442f4847886a317f431582cb05363b446e486671d9e426c0f59068849719442fe862b05960a6c9894199983a01cc03d936317f606645b28ac50066176c31a843f04960d4426a84790bd20e56670898c86a31f1c3c387bf0ee63074a548c27061612641c08c5c849710fc0ac815501ed060e053854f038206c4006808b011e15cc03d825303060cfc9c2835707ea53ec55741838496060a17fc4c72a1612ac1cc814b2281092e26382530bea01cc72384eb09de0e6435f814b006620f49719360830701ec1298c1d03322f1c039818326c228fc165829b2a3254ac85b41838bde17ec8948c82801b0aa405386090a5a153c10e800d1c5a02cc1c6869b045601bc34484cd005e0a8c08d86d90a3e17048dd874903ee028c1ef858d238e1b5c67980e50aa900365a1852d014e153c10e8085011e0aa42b980730c12003421e839505f6060c32382ff2a15060e03982a9011e021410e8f9b072a0d4468182fb0c0a10f4a9281b1004a3074220855f0b8a193c2fe82ff0c1a18ac165829b1da2092c060818312ea25cc81794f50b12162c84b4183aa7a060a220c43d0062195c32881590b8a17f417f905d0c560a6c09a8ed7130654c45f04395887a00941828f910882191c1ca86610bfa16fc64e444187360fc423b42fda7462fb471d400d968614b4053854f0362021404782a90ae618248c2800d05f60bf4681855f0b8a193c2fe844108da542a220cc1d08822b145e3862b1fdb0b2c14d94fc8883307431a87bd21f626345e38c830c1a18ac165829b2a5e199c85f400d8c12029c2b9852d0a9e06c410e8b43230a009404282a900e6003432384410cc217f418285bf072a32763158c8185963b4412580c109de0e0e0a484aa801b461404782a9001a10f460e802f00620c141be839b017e02f41e883f307ce4e3c0ef82cf231e523c327811b0bfa0e0c5628bc70c560a6ca8c8bbd21812b1660e8bfb18e62d9462f8c850ea2324a1c1c5cf183a18d43de90fb19022f1c1c18c82954f155c1a243838c560a6ca7a952f21a636cc56282310cce0e0c26d8aa69903173c31594f514d1003621e807b0552023c8c28aaf00be30740cc8bc7005e0c141cd80bf017a0f441f983e7271e0b3c8c7948f219e193c08d829b0bfa1834640951921823fb4767909b217a32741188169218603440064c81983a01ec0cc8bc70c6a1ef487d8c812a5d46160188085011e195c3288f912a1235d468185c520ba18ac14d8ef4968714b4053854f036215cc30485fb0bde2d0c8c38474a19f461c1cd83f121d13e4632b84c718fb4e3c1cd4b43855217d471682530bf60094042808f00e601ec182833f18fa340c2e28657230a12bca85814f02920fd409a80c1054608a409a8b4321ae3e4486790a120263f14720807107be4eda8c2caaf2a4a3e6c132871b0f9247fc7dd4aaf983a06646408aae993b2ef48ff8c830f92199c64e4c81977a4b8c6419005158b2b1426b85a7155531f615485f51c5a17bc2fd855f07ee131c2de80bb29212f8677a8b43aa4a3e6c9988974955f2abca958b4317c12f1e59a8b3116722cdc59f875116652abe9348bc717c232045578c7d189a4ecc302861529192f869718a5e978f2d0c557826517c21c5c3a1836f08022d8a5a1c7eb25c6135c52e4199978e2d94a758199168530265748aeb08fa2bc2053c573014d2f865f48c0917c251145f850f98c5228fc2fe509595124df45795093a1f21efc8bc950314d13726307862f0fd61ef426a90fb29f654ba2e3d52527aa49b42e385cd1b92317c2168c729b9349a431a8dc90f7e16743b18c5d11b631c2827c0df02d64742077c5ff041251245cd8add17121904a91920a814f03bc1048173014e40e63448fc7899a147a053c54d0a9203bc10480a7225a0bd41e09239015602b4705904f04123f1a761c24f16a64b1453340a78a9a03bc10480a705363b0c1959239015640e2761c0a705360b2c2a680ef060e3b0c84a909302830504853d519168105063da909909aa199ca7d8140a13342cca865093a126411c105909aa12b0a6c2a6952521293b0e053829b0a9a48ec4834141a9ae547a053c14100e6013c0778209065648e40538549063e4ddc0518ec29fe710d4a85414181de08247f991850282091416780bd03020d5c23b4141809e03bc1048ff3230a01cc0308a3f0a9a15241838140a0a306dc0f741418146182431585fd085610ec0a0901d8f6a3eea602c47b203a464c6024fbb96e2318ea9b8b868f6b53b45b48423890e2d1a0a0d26904121ed484a926d0546046c7dd842318c618d4a2e87bf0ec61dcc0a04423a14e41441059098828305042114fbb9f623eec1058fbe98c72dc46319517a49253c62ce8b989a1b310c2d38c408847199c80284231a19517631a87bf0ec61faca2e94af96d2236c5ba545d89ae34366868b66a4db49a49ea926d1926517462f526d8bfe18d493687bea7ab)))) (q (q (ReplayFast.packedGroup 6 0xa9c16a8609009a491c0a184cd1c5a153436c869b016615cc128806f029e05140b48175053e47d401681c50dae082402d838d05c608ac90d8693057617820bac6d909f6013434582d502360a440c68ed10a3e1b9c37e85c1034246ec9098233032e1d2410481f70b1a07e20a1c54d248e003434582a70c1215cc0ba8159029e19842f985e90d3602cc0a191f5005e0a063e184748287191c2f485f3028a046c1488ed10dae1bf40a1949108e6060408a41758ae6003434582a70c1205d4128865109a61c546a482e30a9604d4140829e8da71d8c5b98b7f16aa1bcc5b24251a48e013434582a705aa182433086470dfe1a6c05986d3008e2ae40e28209011e501c1c680a303ee08ac89582eb0dfa057c90d91c704a20374755870c95730a9c0af8997806200b4323918f238e02f445dce0b014505d62b9800d0d160a9c30485f3222619842638715010a3524345857305c605d414f82bb117625d62de8ebd12e90c061808396917733f491a88ba92eb0fdc23b48bb9a0611da38ac04d012244d42dfd53f19f905d6026868b00e60a440ba809103820b8c21e843f235600ca0bac0ab01520b4c17140a7897a4b8c5618174801b029c70d800c8b1713448c5455f8b7e157c330938f1c1513ae4cb84871811110e38a826481df4fac93493330f121efc31885cd186e18448868c90801b029c00680ef0d1213342b9851f0342007c0268d6b19a2153a220ccdb0f9d0d0626a8518859b181483c42018bfe10242d18fbd097e12e45b341a1883644d209ed32523f503be0d080ef0876131c1a080a70ae604f42a785eb0a5e080416684af2a7a27da166d18728de11ba100c5f9011a1ed4275413d8ae6003443c81a101de10eca928bbb098e191c1a08609009a071492381a30c560b2c14d813d0cc216fc1008ce1012202b41cc88bb095e54f44ba42018c5610ec2638073010e4bc4640413d8876131c0a98157095604f426a844281df06841a0800d014e15cc30480ef0402021c16683bf0722461c02681c5248e21e4220843b0b1529e612485bc93eb47fc3f3c7c90e5e515a2c5c4c70c8e01cc25581530cc216fc24bd0e9190111068c38647094212940d1819d0c560b2c14d8fc521a242fc8658ff11daa428483983d5019e125a166c43b0599080602681c5012202b41cc843b033a131c257953d214503be0538573001a06841a086090a9e17dc29780ef04020b362638647095e0f240a98ce081df03bc2f585f7098e4b44263864709aa0e54a3784af0fce054c3548ce105990e561fa8356859b320c76140ef8bf217dc039936301de0234019814b1b7208068c38cd081df278c1008399017e02f416781df173a0a340774201898e191c25781530729068610084d3059a01341a0800d014e15cc30481c50b1606845dd81a706fa0f2422082ab154e27d45e08a7917922f5c5e984b50c0a464a553d0cd0f7511060ce80a319c2055c55c8ef4834f53cc22041a18b1601340e2819d034200b492384d3034e0efc2078aa705962f84a9a4aa7814633840ab8ab9027a4c4c4fbc7b512e9069e26983c9230e36fc89b80bf017a0fcc167918f0b8a19640d3948e9307185c71d458b809a07140ce81a109a606c4934952527aa162c4fb82ab13060efc0518ce102ae2ae49894983a4d24f54a92858b13ee0aac26983c906fa0a344c194531739260e14d898329ea2e724c1c9831b650806166804d068200340538573226a024405580a9015a4ddca9f820106ae13e42e286570cb248bc0e2802d0342463c8b48aaf034f046c146829b034e3f2455390d2955f54945574ac5836e518c4f642cd814e153c1a0857317b22d0c30480a70a9e17c4046852f068215cc0398ac519c2054c0ab85f90bee03dc1664ac58bd617dc5624b43814e15cc00683410a9e2f642f585f716862f6c2e18bd497b7171432c8bda97c3060427c80bf059d2f6e5ed835719a12f6e05680bd0122006c025918f02bd2f662f585f70cae134c5ea4aa787ae199c80790b720d242e476780d5154d2f565a185c501b248d46b5846e96874c0c89285bd0176480a562c3c9230e44dc23c4aafa7aa49a4a24941d173927dea9294db0f921cbc16c824f13c5260e12789ba868300340538340917742cc26a950b06fa1afc3dd9017200922be84c84d52a160df486691ff0f7e1e844e78b3d167e1f36294859d0b211afe156912715b2389c56b458b97b227dc5ed8bd50b3a50c2221d0b312e911064fa951317ae46dc5e941839d9242ac1af90ae801b029c2b9860904120aa4047800d030613343448e2d0be2191c2a7839d043a157c0fb80a3016617141c687490596001c1158d6b0b1a09b437e8709032e1f3490a81f88307060c29785eb0bee0034045808f00e611040cc82ff264a00ca220c52f0bd617dc2b9824b040e152c1548220859b450486c8032849702ec05f84f906ae11e20ccc4c70881060e053854f038206c4006808b011e0aa42b9860903062eeca92819909d6092c323843b0bfa0bfc31584d52165092e0cc84eb1f362eec039839d0886157c125864f059a35ac2e244eb80e64d844ba80332a7a040490b444380e619440ac824b026a25d2125d1ff0f7e45e49d18265049645cc43c803284975414a9690b283333e6c039825304ca1c6c3e491ff26c225d40198a3f020252ea0c1c0a70a9e08740e0800d0116) (ReplayFast.packedGroup 6 0x69c5fd84971711157e3238bda834f18d43df9179008215cc3b188270282461c0d342118fce42447a382112085069e21d90e917f505060fc800d02820f3418385c7144d05060fc800d2732309c8df4041904e18d43e387870f7e45e42b9887903f200340d3804109aa1fac72290b3200a050424b83cb07fa142c25d8b6d0b4e2dba24bc4d500f24e6465b849707fa142c25d815b01f22aba24bc6470c120f3c832854917b505063f585ff02823ef4285859d07fa2dbc5bd93f10795050625a84bb1a1901060a094fb0282069c41380950ae621e40fc800d06fa461c1c88041079e170420f87cd0abe1c34256843b092d157e2a7855f0bee43a23f3c7e70416084c7a147e79e6a083481b47cd8c6a1efc8bc87b1036210ec8748c048f63153c2f592d08083209c0a083910ae6461c9cc837d03f22f642568647034e025443c800d0c120cbc1dd85490a9a00cc0208bdb0abf18d43df87a10596426414d87b1055a199c56c87cd15ad010602086590b8a16942d485bd0f5e091c0408a3f035d010632383a10abe2f6c72286350f7e45e4165829b180a434c0208081855a26f2020ce450c6a1f2439782db0f5e0b647a490b902de08c4020805f010105060d38827012a15cc0fc800d154e0f341e58307081e2adc0a087e70c692ade31a87bf0ec639144eb88db09ae28520a0d5350281108e21189d8954f209c0fc800d273236fc05e938f0cb205844e7d18f01da23c20d3c827012a15cc0fc800d034e273ca7d84d52a19273e04a85732a1a13542b99187001a02540fc8827034e10ec8748c09139e06dc52a41a78c6a1efc3b191790ae6069c1be83cd060e2adc562950d154e099433385db28b92b1656281b71c892ade53788db14e106361c680a3031a1b7a413c5730342209c5e4944913c62f8431a87bf0bfe2ada5e4c827034215cc5f64827812a06842b981f9001a4e645e9938f0cb22f24a248a6902ca03e4a1688272a464f2a5e4c16128de2f249c2837d094e30ac87486be98571ebc4fa8a40944f287446d8a26984f0c1ca904c0994aa4df45644c05934a4e8c4de4bfb94d2278c0db9502956f2adc7cc8b651bae12fc5b94bed99062f8626a94fa97b728fc5eb4bd9829653ba5ebc43b22a12f56330926702c12f4e9cc839897932f2421d950b270a43a25e4c43b115d068660e81a0955f4ed452d49758bfe54944ba9442834315cc0d04251815252220d0c1a1155d07e626882cd099a134c26384b30ae62abc0d08fbb205e07e450441a1859a09445e08c830cce06825e0cc3916e254ac9ef8b7c8f63426c7a48213208d178612781f2812b003430482a70d1602542668e2d02c2059492182e2812b1a2c153800d0c12025426886610f621a2c26885e096874e646df4963a36a467410680b28c67010c68845e18c120a9c33085f1157217842a740958d160a9c00686090c66025433085e10f63477c171470d833e08122f0c2a702c205944cb87b08343258ca2140958c661a2c153800d012a07043868222812b0254a92868b098e0b3426984b3054e0b8c1558573034116fe21485c4866b05f48c7409589a6131c25986330d160a9c00682cd15862d0c8fa8573012a0b841558334812b0b3426984c709660a442df85e101292d0e3198ac3098e1a2c153800d02b6463c0be82e2958700b46dd46338d160a9c00686090c6619842f8854f15733dd40b0816500ea265c076924300a6028c515c2f50065258e3f584d7185640ba38acb7b0b4e2de2119c2f50a9d06860d08975261608cc6028c44866b258c128c2cd04a20b3438a83348c6700343199525054e089c26384d3059a12cc0d082cd066a25d623e8a05205d18ce0068633054e089c26384d3059a12cc4b1d26928923edc04acc5f012a321238ac51309ae51a2379c01d00624e5a319c00d054e089c2dfc4d3059a12cc12884b3098e134c19a82cd0b7e3ef409f8a05136e4e6c0ad425184a22e1a2dfc2cd066a47fc7de87bf140a28ac615433584662df215bc1751ed63ad4733419792a6063e23e894e82eb05d473e81291f5105d608e811f1d2d050e1ee8d8e812b324c6068c3d0ea231ca006c00d0d161824153814309a2198432385f1012a38bca03800d0d16182415384d10cc207dc03880a30be2153c18f86df0ae60b541c6921b031a082411087152476265c37e9175073e1f0c11689630e1d025600682a7028605d404a94c3001a1a2c30482a709a2198436c84fb248e02cc03782d522560e3437e9219243601740cb929d029e042414f917504da0aec349818f0dd21b94919873103b20f446934175801a1a2c30482a7028613443308647012a0e3436c921b02ea05140b4873d0d261b5c3198ebd01ca33d43a341758be613440a7854d08cd02563458609054e13443309247016601bc3238115014608d41be91bb280e1d3439c83a1011e0cac02f83d527321bfc3d5835b02f6025415b4143801a0a9c0a1857302ea131c26684d30de6013c19a80310e2a05cc2df92388de715cc379854e8e2b1a2c110870d92d60b8a379d4c50bee1a2c37985c501b210a491a8d03017e02f487482d28de709244ba45e1a89249a465444239482275c26b908684a328247de423389ae54520fcc47d08450686504902f170d05d62b9868b054e182433085f102ea153a0c6d1b51cc505d62f485f3233211d20a1c00d0d16)) (q (ReplayFast.packedGroup 6 0x80c0fc800d0c120bfc1b88201086a44248c58151063e0d446c4420183f2080c34482010bfe146426a90870812110481784b90e290dc67168ab90be6468217fc2030d1207e404082030d1207e410083410bfe110481782ff29b2535217fc5ff205e421c2d38409097e2db2158c4df1bd9092e25b84b91751080e10181f9001a092c19583cd26f60f3a125c20303f201047dd87b506563572101c041040654945ce89771711080e02081f90406092c8c5901c8497080c31f80950082092c61c8b4113c22e1c7dd83fb2211092e1018095008207e43da9287086a442418f83310212092c7f984af09aa0bfc0a882b085ff17ac297933d2a710ac6884810905461824943864719c221e484385130abe0aac4d08b151789092e18f843528de12ac65b8470840701040fc82031aba0ac2101c04105fe080c15886530cb207e41b8854908660cc418f81f90a9a21e41d68357076617142d485bd0162092c12395390bde06ba1d9c2512a4d0eb61d685c519c6368423b43ada2363fd21b8c1511c610bfe02081f9001a0ac40b08331063e01d443c9539005a463c05e817f1a9a11da158cc1d12ea0dc44f041418c1247c2020c57300821a240fc800d0282106c899938f1b6e137c28d41418082050435f94490d124eb45ce8d910bfe0ac4a738fb685632d945cb8b7f09724f8a108c21113c1095e21a84af02a2119a0a0c0410d124eb40a089e11b2208465be8b6309720bfa0a0c09500821a249d68141088a13ec12b8d91042238443e4872f0f8a35043df91790e0a183c2ff8441049e515c8b18fbd05620eb452c84b914b90eb60db937904ca086c0f98259018e00fc09480fe842317fc10895111f79095e72284d51fe608062ff89df13ae274c4ee859b287d0506020868902824eb46c841fd871a258c36841418282025402084fb03fa0b3412b83ad0c1e18bc3e4872f0f8a35043df8705040254a422087eb0f5e06dc12791631f7a05ec9bc81f3043604a41d98f8a875b08443a78fbc828305040fed4cb1781050602080950d124eb46c884fb0c1e17fc0a089b71f7a2a549fb8c15287e2a6a0a0c60f0c5e1f2439787c51a821efc3d087050bfe1f740a087b10c96080412781b722c6515c10d81f303fa4de4971816d018e04a42ec8761075a16423eec60f0c5e1efc3b189d511b6275a157c41b225d095e4ea89d3061627420fec64b23fe1f2439787c51a821efc8bc87050c1e4de41328257049e458ca2b821b03e6085c0b682af03f91f36344808083fb031c0fe812929d2062a3d8cfbd0b4629642d18e110f7e45e45ab87cd21ce09920a0c1410e9f2cd425f8b32828338443df91791f7a168c5d48a6d21ce5102040c4df0a3101062b9809501024d8c02081f9001a1ec43a783cd079e01e49cc83e7083e46fc21a84671bfe04140a0474f8e9e2e723d8c08100822e74195874fa8921afc2ff8b651f6e12f45c446bf8c822e6a354c64316fd02062b980808b8f108c5ba84b916b511062d1859d16c1108e25a84bd16b1020602081f9012a0034040832b079a0f3c03c939907ce107c8df843508ce37fc0828109054605040118061038a241a0a0c609006614bc2a7855f0b821c3464040818c7e010404a81f9028202044f08c3916822e1c1b8843508ce0fee0848a6716c6256c30284bd27750dc6a1182ff8c7e2e645338b6316fa18141c085c684074e641ce4081828201040fc82ff250e10d42338105021a020410183fb1fe613543f585ff0c7e0dc21fdc8790c120df49cc80330a5e157c35f89f4840707e40a08041012a0bfc21a8467021a0414943864710f2080c9cc938528de00cc457852f07f5080e7f984d50d5102060fc81410082025417f843508ce0434082928710f2182472284d51fe64e64019852f0abe22bc0408c2a828318fc02083070406278461c842316a62e1c5338b6308021f7430284bd06fa1e240a08ff2884718fc5cc8b8716c62df41c087dc8407010410182ff1fe613546414371881240142d184bd1f710bfe2118c830bfe0bfc5048b8516ea50fc5c142ff8f62135c5ac42118b4616745d74203812a384443c804106620c7c183800d06fa01e4a25839d28de02fc323843505fe080c297854d06e208442208a410f5d0dc63e287430f7e1d3c1b847dd96a6299c5b184010c0a168c25e87dc8f9b06dc52c47b18bfe168ca35474f8e9e2ccc59c8b31097a511a220c081147e3544040437193ce27944f6840106e201948b3890e82831354710404180822e740a0804128e207e4006857308820f341be89e1059a2dc45c384bb0b8f2e642ce87cf0f3e4e7c5ca4441808251c418389e125960b345b88b870976545c2ed844104ca299a220c71b29e219320a0c04102822e720d0c65902c905060208573028206842e38c39059a51c4a7d84d50881171e2e38c4d097a30622e3c4bb097e30b20a0c041012a07e4006939917a64e141ce946f017e02f41f983e7059e171432c8161094e05048ca952b147a125a0a0d399073a07e4a3785730f6200340fc8bd307e60f9c2e286590a9205040b24497a16e431c33390c88283153c02981408467548c62784bf185d069e03c8a2a828308cc9cb404183f20034304863510f21efc8bc8763104e01040a081a7079a0c74197854924c2157c5fd41a78c6a1efc8bc8763104e01040a087c70f0e21e40fc800d13c6) (q (ReplayFast.packedGroup 6 0x181c4ad40e7924a039c305894e81cf12044a582630e02111c22880e70af636aa380c65b1c79098e07c865b0c1219743058987088e113c240847d12e22644131899b23fe1efc3b98e0309aa137c4c787010935380e32d85df0caa179423783770a2935c62d08d7084c7196c93540e78a46184431880e70f7e098c3c685429bdb0dac1b68e0e9bc7148c93b4ddf81a21d3a6edc59927f1372632d8655030214622afc6130abd36ee27a8d569b73315480f8c789b6712046d94db797ea407c5f24db3890e3122270c4e125d936ae23e8485132521a62ef85e510d13686314828e9b1f1864a4b4d699ad241426c6c60b0552457a6c4c1b91b6135c60de8bc69a4f43f470242838bfa15c40d482829a233a941b2905699f7007467d4283848a0a0c0ee4d0d83762f1a684c4cf0656118267ac62309ee19da66dc05919b533ce32982210319336e02d805f1cf132d60b881691cd932a621994fe9947182c32384c30cc121be26b886e81ff037c0b580fe993b197c1114c9393b606ec4d24c8788663872642c47d1c29320e25b842d0a4a0c443f78381196932067a28481282931d620d8d7098e705b406a86c898c7090c1034c5f8d02125c33b4c51836e06e455f48ff91fe20cc0de8856989f3d9c09781231f893136626812f02463efa626cc4f1ce527d6626812f13e9313e0928eca989b3a9c0928e6e988b00ac19b4c37854e0582617c3f1094a4bea615c5630bf9309e358876f091d305601b806698130f9c96d44a986fa12a2553c68d0992147a0a0caa70282396a0e6c05500660c7c0e64c0580de01b479346bd8e6e1af25fdc2a9299d2fb606a8d0897c331d4628847d190d2f6e1f283d90a1509de02d805d04ed2f6612381e29793130c7344bc7978e172c8714bc7a1de18c23c2c6050f092f161e98406839b01540e644af8992108428d44ab8c22169c33443038bee12ac257830328dd2f06323947a945b0fc41cb49199782246423e8914923f286c516847f123d2f06245848514292ebe3ce87e492ef10fc23a47a58a4a1e443d289770a7d2eae15294c4973713b4a7d42fd8c2e0bf258ac56d1a992c360bc86c0958b0f849834ab787b60bbc1a14aaf8a0605bc71a46cd80721b32553c12902463d6a54ac2bf053d27d60918fb091c30aaca3248ad8a9e2012453c6b100cd219674c88651eda048c7b14865823e04a47d547f989764e4a174c61d111a0ba4450848b08fa27d43fc862310c91fe645691670ff1219644682e91142122c23e862b23f61354453940d10ca459c3f948a791c2459c40642e985d2187445042e985d2229a520c4bd0f11229e4fa88750c56188c306862f0f7a43ec42e8d3d114d28f69c48804945713448a94a27899e11824fac0b90c4602d48fd84f9054e177c7ba84c71c05279e31180631ce926869a2950f229917ae03085f90bd60a2a4c6c5990f1a1e848e089778b2606c40fa822092eb3aa42a749638ade4172002c3d5000923be08e88ee828713540a1421f811e087a487c59929b922be2688dda8b2716642c948278c8a51323f5c59925a91f9e34291ae8b2319ec2c842b189820ac235fc63f0d7d1f7630293668f63187c34294a08f5f190488547658242328a073c60101cd1d86038929a8e9f0da401e80668b1f048c00283630ad21ee400880030b1d1c5630093fc8de7180c88e46d38c0249122e1c4cd24d516fe25c87b28b2f132493545918c3619cc12490088abf377c31844eb8b72378a1c8c3910951139e2738d56892f0b0c16080c088134bcc5f3848718950fee26b87ac8767013c029815a875b01cc03c83cc86e311d41ca8472868317ec71240f78bda17bc07b424b84962eac25f8bb2842312dc25f88c6840712dc9ef414182520474739409583020b3a020c4eb1619003643c8041001a0aa41018227038202546b081c3014f134421c8460812b15cc02082a9012a003405382a30422089c34d82a909a60502108c0a700820aa40068371044e05940b080ed23e9029e0068041014e0bfc0e084d3055218241d941418a9a0502053c609001a010415483710422089c111819f2476029c1038243173a2dc46318bbd0759029e05384d300820aa40068609068207041d9c223040e02ec10183cf0b862f52108c6891c5a36ac0b08bd50c8e040419a80bd0736028a053c041001a0aa41b882270382070c0d880950c12152c2a68223040e02ec053868917a9029e1548223040e090c12080bf017602ac8d1923b00ee07d410884290c9e029c142840908760ecc92b950b02960984a66803287671ed41d984d507f50ece3da8ded07662e24849909487670df431a87bf0f420ecc97182550bb22b642cb8ad68813514c3da86350f7a43ec3df839b183a13e43698497178e320ca9790d30cce408420440a78f6a0a6c0b0828d04a6097c8c78f8909aa320c5b280a717110fee641898c876732dca948496875b42d477e81eb21150dc6266865700820aa40068341038208421a8c52f0de50d06020800d05ff0aa411342118446081c05580bf048616fa101c0410552003480d4201a8560a320fcc1090a32056c251846281df1d9493e40418ae6080c34481f9224201045ce82030d1207e404082110083080c34481f92242010410080ef22ce2d54246895c81df08041018689008207e49d68d9128920d042ff80ee8403080c34481f92242) (ReplayFast.packedGroup 6 0x184463086110c262c4c2718d45058e23a4475860d0839101e1f383bf07350ffe4bc897b08fa26021a3cef706d23bba1a2cc4f1d1d0ae62198d0884fb44eca1b423f855a515a09ec2e9027908d649b895d055a25220d0c2a705c5046632b81a081ef0efc89a801f2715009e06a8d4a801300240138f0d01b608c480e40e9826a0a62004cf0d1c7e07ac7848f0d001238fc7dc819d004e02ac0ef93010ace3fcc78a40098012101c7848fbd1c7e46947f840099e1a002471f81ed03d603a4783819d1e1103a601380ab1c7e07ac0ee8f0880133c4478680e9001209b47808e3f1e0a0b5c69a40e99e0205dc01380c31c7e016439886e51e0205dc71f8f051e1a0b5c7a440279e1a03dc71f80e9047e3c2c1228f11004e3c12074c0611e1a404c71f8059068a03a478c8d5b1e2e01c408c8f1507b60bbc0f685c11e0e3c3c78f922f225608c42a88f111e0205dc1ff411981d23c64030834507d20304015856d06ee35aa074cf0d1c7e0d1466f8cdd02323c541ea82350aa2159c2b585631e3e08c40f68f071e1e0d1c8958eeb0b663c4413e8f010cce17f40bb8f1d01d23c5c1f884a10e4908d67868e3f245e3ee208cc1190ada0d141fb92e0834b018c060802b06ad04660d29004804f3c3411a806f1f923dcc066806100b2009c0f68f071fda067478083d102321d3c03382b91e260154350474f87a201840138035007a3c4c350c1a7162a3c5c1ed8f1482330b5c08c42b986d63c6a08cc6b10dd63d2207bcfbb1e1103d61798fb681e705bc7214027805e046478a80f71e06009c1e883e107b63c7478b84a51b7d009e3a7802701ee3c0c07a80f30571009e0138f0d20263c041228f1102ee08fc785806f0d41009e07b8f0301ea00bc00d8021004e00b466f8cdd03ba077c2b190f881ef04fc07b811912ed1d3e78484079f763c3208cce3f023215b480d4119805e247c1ab8fc5005e247c1ab83591e020ff480f88a71e3a38fc9008119014205c478183751e261d3c359875d080e0e8497a8f34823300bc71f9201203e3c0406e9227023215a41ec86b11e3e1d3c7db8f12914f407c780817907ae38fc08cc02f123e0d5c1ac8f0102320374900922723a215a400088a6923f3c0408c80dd07a20fd41f783e91e3a3c5c78c817900e2407c8e88ff51c7d1a8608c80dd005a47dc13681e089b7097c90b42b999ba337c3138c2a82330464114802d03ba046415c8f1f047a402215cc119045200b415c434d8a02247a0d2ccdf19ba3d9c78e8f1b1e3e0694785823700de0f6480f834d162a3c4c71f80591e0248040bc91b10e9d0d3678f8f0b046e01bc80f83ef069a3c5c2c68e3f0a020f6402c836d17ee325c6c88c0b17de102c26d86a0870b05bc1c25021880a0e8489184dd8922137211cc0cd025e019a005c2390015407e06a8f04868b0d1471f411982323c2280ec5c11e3d0d161a2901b9e1207ac7865017835a081a809c0d31e0940267de8f10a00b15b40ef4ff582463c121a2c345240238fa7f9c3e31e3d0d167828e3f068a3fc678381ed1e190d1671f80cd01760674980922f1e2a15442b38f1f07c60d148f08f1283b30f4c1758388823308b4786400f9aea0d5a005c17700b609bc005920723ee48cc00781d88017002400581189fdb0b5c39886e51e923c027e4c1231e010e161eb83849f8b0ddc78c4fbf82da08bc39843479f763c2406b87a9240a1df41f1805f068e154491d922f1e1609149188f1102ee3c021a3c36307c60d1a7dec27f1e1d3eee0f58e3e98130eec6044fb983da3c1a7dbc37519c53ec6154808502c93eaea2b91d32881150633e80c109d615046ab4ef79dee3b941b190e09def0d6c1af8ef69e8719047a14f638842145a793cf270ade091c1fb8f63058e16f27d4c91b1f4b168c4be4f998b42167c5084f978b3e244a7c8c485091631227b6cb3b055a2b527b5cb3d055a2b5a7b3c46b08da06a27b1c56f17b13a3e8098e8f024e3e927add0a717393d5687b8b269e9b049c096812f1ea913be27783829e930334912491f87ae350a48cc919123d0e0e26383829e8f19f467a4f438c862dea1e4c4d307913cd679a8f9707563c6279ac3b107463c5a793c56f048e0fdc793867d0b793c9e123856f07ee33d42de4efd87aa14241b0840a9daf362c0738cf69b07360c5e2c3a3178937be3038dee9a8703446a14cbd8c0e0a6c65e46b58dd61ad276ad263080d3b2e17a83389d9300441a14ec3949627140de8b16878f03641e392349d6b0ab45654eab8b3216844174d21899a38f2420c847108212d494c884a91cb133c19583ac8d97133436548d589923d32464c6431115231e46a88c9096a231a46ac4b9097a2392420c84709722102460c07300ee3482108c21111aa12e44604ea9864e3572752c60125c93a662668d809cfb36d40ad40b1816202bc40a82c89ce706ec94991fe9cdf461c6b583ca84c300c401782609cd3134415388269ccf1fac90887950b9e42c2731d4150fd5396e3258d0c8d9719143654e458c8e2dea664c4ed199138ee18887ea9c4f2a8c1888a969c4b1e34710d32d0bb2150a70ac59f178d380e06880cf1bb936ae309923f2745039e5c980e6984f2acc0dc89b0931f06ec0db8a288773167c1dc92c70a8d1db62ec82648e03309c0334447a3b21db2131c5df0bca11d2073c0e7025a04ac65540e781ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebc24c87fc8a7312ec30180630bda11e472487f3085610ec309825526fa43dc40081b10f7e190c6428789239a0c1c29c88ac9f8b03e47e24f8f80c2455c69e82ab1f1d3f160308139101647ec27184d5101a144c15582ad1f1f0a143f94a3985a20d1451c813b101528e68fd84d500c6334422287f9111a138c09d806300c2008400b810f101a3e3c7bb8fc5100e155c84345ed80c601842f690e891730d1409d87fa85a30b4464c8a3885a321d405b80b50b0a326416890dd0af222e415693629173015c03091c5117143762c293949f8b018c0308fc52671436e2648e3c87730c341dc4279848209e2805c64b201543661638f469aff35fc24b8c60a1af1fac613d183121d263e4c78c269f43163484f4007800e22ea795c2c926760b4a250c06b00e23caa180c4a107e20c02079c50501e53e7626484689ec316040e54f5387b2102a740c12302523d4a735ce6b02d205c47d04e6b9ec23e7265accb51d0205ac7354cbf87e60e62079c3d301aa03cc65f50d58a4606ec2a14d2b8c1634aa853d0a72261434e240847d13f943460dc94aca19f10ec23950cd82b605942638334a11701bc11592069ab3422c6ac8ab69627168412781b91625432e0bf83f1232200bc70550c9a19230cc2d18a32a19316842cf8a0e991752dc519859d19151dd626b8774a18f185426b91648e531ca416d50c3a512397a860c6011bb515ae32f856aa16f10cc85b50b98c460bcc0858356a16f118465490b7190d20b62ff882ca16f0bcc1ca50b58b9e4c6275aceb516a942ce23e8e5ea16317fc6ed4c4580323112470c52125d514363c1872b030e45ac470850c9c3b139470e4e519e9a04ac0928e50859f092416750af8cbe19641f49188a157166468650a7872a334284dd09b0dd1428e316829aa143448c1808474998301542a68cc0a13747b46625099855a290a84bd0fb243d40de0dd90369fbf2d5c23e8b5a9fb73f7c7ed81eb1d050c0e32f83030a9d2f262768bc90c4619dc0be8ccca02f0ba499b4f6d9eda2e4213cc5ef0bce17d42fd9016821713d413c41038206042c0194ee382d23b8a7dbc59f1f6d42560b5927a9dfb035477e509389764fba0ccc02d0331424615391b2a03f133480f508b87b64d4a0ecc3a303b141e634691ae98cb1a2c632456789f6159a1e3c511078d07f68ef81fc982b031460a4b0d82422c326ddc6231b7530160358c04a0cb16648cd50578c064aca3b2c0df0ec940de2cc934ea05f1a0c8fe4dd78c0a375a0ccc01b03312ae63298ab883f313340fc501f8cb20202383c5a10e0d1dd625d877484af131c12b4bd78c8e2f5a80ec2a5044d406e27d94a4a033166494b4751896e1d42809c25d283d1dfe3bf86c09def0dcc6814eed80a245ba771c0c703151f6e10687da9dc3013c17a83c1066d3afe0be91ee8d8f090c6e745ed8bda3afa0bdc17b0cce1b1a1a3c3471dee0d941b0835d1dc50d1e1a38ee106d60d9c7764ee1a1b60db47704347868e4372804c10d020a14c273dc24503c5349e17991c28a1712f4188847d1a4d1266285849907fa0df41e44df589da130c73d93851be9401630e84ed25a1400639082729ffb16d476f4ffb85562eaa7face6900193fce0cf8c629aaf13c46ab4ff1a4ca089a7f6c08501b53f2e153868b19453f2615491389f8b16948434fbd9dba4fa48b14fbb855245b20d7c1db035d3ee634682a705c93ede25f93dc9f2712fca3c4f738bfe40ba7b3c48120313d262918d8e9e6b1804291859f227a451278fc5232289247e305891e9bcf1a246f34347868e43b278ec62708e93c6e2cc85a113e53c66300860317c93c5e29982069e2b16040064f1384c235d2788c64726293c3e30f82950d0618ea144c61f05263b7c15f857905120a1412e905c9e1b400c7da81231d593c2e29188a69e1310cc718846100a60cdc17984748e531ca41394f078c26472a0f8c6f503e13c160dd8eee9e071e6c6c746bd80860c5435e807e9ddf18143db864d0f221c6c7774f018b4206f43c691791ddf1db429f4eeb89764e9a744c295249d1a5e34581a0812b025434b85c101b5398625e9418812b09240c086711d120254153816505a63e4c03085e71cc23a3e1488dac812b092433880948b1f0f542c74e8b82d6062a744c4c7099a3af234bc6710302092468b8075059e30dc92a84c70d2d38fe2cc8fca9aff125c7a384ea9a97014c9ac83389a8b29ec223c31114f90d0e1f085030686111c2474ccd999a19da69ac3771a05337e557922b04711b3607086cc99bb0584025815e98e31ecc2e8853c91371a0c44d4c6d8b3e166c6464c65854a328a630c62329651e0626b8780989f06ec350826a985711f4a0b4bf397e630ac74681e9200130ae0f681e71d152fce7fe8e8903d63fea589d49f0a7d2ac60c087c093031e348bc92d90a7d25ee3449100923f1a248d448eb8b3e166461148e9955226bc76e8aaa914f0c443f7474f8ba2441a2d9c645086638c465484610216040c1a98a3f1afd159e2d98567192d1c96154815e8b67184430785cf0b963194636872518d22ac40dd82650e2e1e442a185b30af62fca350d2ab0a8516ce18786a10b651c9630786110ae631b2350c433188d159e2b3860f0c2231b463885730c1e2ac463485990b9e06ec9a745b3860e0c3c8d08c468acf16d42b3456b879e0f2c17a8dbe8acf) (ReplayFast.packedGroup 6 0x1a0417148439cb63c12412cdbb104920fe0dc8edd049e1e5437d90f4802f005c7764103802e040a41ec017201120de00b8ebe8b67005c2d94531802e14c2415c0171a49209600b8d7e903b005c6ad4541802e1502407c01721f1203600b8dfc9017005c62f41cd802e0732053c017014d125e00b849689d7005c27541a7802e069a404c0172a71103600b840c900f005c51f4805802e23da400c01723dd1a7e00b869e8fff005c68b40c1802e0302208c017082100ce00b80328873005c21c47fd80463c1a3fdc61b0ff5043e08784c70c461fee2768f7b25a11fce2cf859917bd107600b86251c9e0b1c20e47ef969e16d466445cd897e0c4428585cb0b9a4a943f747f19f6e3812168c48505a1199615394748caf06c480e41758376148c12a93c52561043e5a381750c0e043c33e8f190c8a44540118b4d169227442bc84b70b422d3c3d9878f1db918e65a68b5313a216846868a5682eb05d45f28be90c7227ec6b88a7c8a7714ec9714639821e17b633e8645222a177c2f5cfbb2582067e0cf849f840e318c120867482c70aa4047821f02c60df424f45dd8b4216644ff4175821e2d345a48b53096e05d44e885a10bd61ed42ee45eb821e106c2658d808bbb52d452b4175969212dc216817516960aa49e841758cfa106c04792d309d23e32087cb45168e05d478c8b4d021e0ba45f7410f8622167c25f8539021e15e4601417582ea2d122c1d1db044515f61c090d682eb2d345a98b49168e0c4425f859f16a20e0410181751d4914e618883811906521c86b43a788fa5072174c311097e376a0bac5a502e90b467db92dc82eb325c3da410f8046378a05acbe929922ffa030c4ed26c9015e2768472804b130493540238c822d42010c31b144d005e05a805702ea22c40ba806105a2005c01280b51ede00849a1810f05d23e0c14980230afa160c997885111f203ec0dd8e571eae049c7b8417580c202d41748f830aa216141d3406185a2005c01280b51ede00849a1810f00c23d640ba42d1816a00947b782d0874f015c01280b505264c42174c5dd01690b861af907c804702d42ee80b51eea005c0118bfb03890ade12a80f9033509be2cf85be827b17ec96f40c98d16363205cc4d520f102d643c82b7027a279c15b80b505c2009414882e9111a4cdc05c8855108620dc422847d21ee1efc3b18b93216502e645080b5004a0adc1708291111a005c01180b910ce2344309847d0c5e1efc8bc9437104a3d8413740b9816a009415b82e10522223409a80f91106217423e926e816b02d417082b705d24d7c29c84b3111a0a7c40593370bd61ffc40080c909a61ff405c880d09ae183c7149481074e286205cc42d004a4a0426a910d101102d617082b705d214e40128021002e046c14f9337021e17ac2f680b5057e197c32b82e3004902d6422888d017202d431c88588bdb0adc17493370a7212cc44685ed110518e627c84d710c917b607d9393114117ae263853885c30adc1748021002e0b8408d933724f10b8615b82e90a72197c32b888d004a4cdc09d87f10ffe202c23e84d3098e1ff440082e1055617ac3f990f70f7e1ef43b1871d11b6516418893170aee20122f5c025017202d498684f90bd914fe0f38cb28a73009415382b71eea21a4951813c856f38f421084cb099217aa147c35f204509be012802302731b0c4b58baa80c301847ac8f80816f130c8794025816e00949a4813903d614fa09cc025268209ba05bc023056e005c14781ca804b0adc13780250272008c31c85391ca202da31cc26f00c218de5f98c4d025e04944fa81e71ce114e66da858305450ade137802500ae18dc45586391d2e0adc9a0853903d23ffa31cc88d04de009499e848b0c3a4d8231bc637004a04e47ba8bfb054518de1378875103a093c6268e8d1f46049c806453f84de018429f8127208607a4833453f80c23ebc0f48fb28a73009409c802123ea4d0c151426f84de0094168c5850ff50a3e2c1826f804a0a8c09c40b79e9a39b40908e5480c7057c914815a804b009409c829500c614e447e88550a7e09ba031c26f0046005c0128539039621d405b8061275e1f2439780630c560b442fd828f0556515c41582a9040e0882031c26f275e1efc3c68edd0a461d8c012806308ee32a4168843b0c6e223429f880f1086211425188a721664a3c047883e84df09bc44a453f804a21e409c829500c6148c0dd863921aa14fc183859f06f6106443e46398f221f149d788a08c6f348443c45398b0221e224cc59b239509be2bd8878804b015c43a8017004614e4431883d004a20740e281b7049e09ba012c0570a72218c24c88bd004a20f2137c0611f5e22cc1379028804b04e431c863710ea015c0318025002e4d0c1548cd123f611d426a85dd09c6440c45f94a3036206ec9cb88b68b7f190c2df450b8b3e142a2f5c58126e114e633281388933428c09c43458b3e148c61842d180c653fa09cc8b905a20d1409c813b10161ffc24c84c91a523de47c38ea90ffa0c1c51e880689330d1409c813b202e1ffa1d7c6131dfd04e609c834502761fc209cc34505a221d451c80f91f8a04e4174888d00c6018440580c90a7213541d7860f0c26184440687f3100e0a142f5867126710ebe25d8a190c5e1efc3de87c70ec61dcc87d87871f1e20344f388010c8610b446d9417060e)) (q (ReplayFast.packedGroup 6 0x1efc3d091790f1a1fac6d88a5b274a0052218c6130c5e1f2439787bf22f2125453086410c264a9c07c929d12aa10c4a2a89da88632e04776916b08623db224ac4d10c2618bc3df878d0c8216643f588631e0e0c1c7bc8a5f096a13f45348a5d086319f45e440158092373429286410c26095495381b50f0a09dc17680e3002a1a643818431092a243c6e2823709b113de27b88829cc716647314f8794922c1c6b889c09f03043c5f54e63a20a14947318f7583620c1c10f4f71897a3c1a7b5c0d501fd3d8622089de9eb314ac5f445cd88fa17327a9c0d71ea51f6e06287da8d9b1724366458f819a163a600c68d1f8d03c622e80f08217188c0854199805e066255cc651157119fe0878c0089d319fc27444a180da12827abc653044d37de25d8df68b67182c2d94c718c0231c2615c61d1e111e0625a87808e9f12ec61546cd8c921d3a096c12d0d993d360698fbe804f05bc0134f2b8c0a4f120aec15d2615087e42a94e3043d218e31a87bf22f21e34320852510c61faa0aec15d21a6121c50a4b9f973e1214240895e973f25842468b9e9e373d0c60e941c92f30c3c18689789e33231ca0e469d861e0c345ab44498bfe149490884490d3920ae323926110553bfe58384bb162d3bb65c084b516ed3afe5138b67096a2da275acd2f09ea125a0b1c30702c52c1608484d10e49292e724894114964f4c582414981520522752ca93097e2a82724ce4908fa122c49e4e99949611f452443ed87d60fb47954e718c2618445904b979ed62e5a736cb6b097e2d7272bcbc309762eda72ac4ef1ca313b46664e4f8c264f0a422c671108939264a0848516092d1e4b88b47185138a662b8485133531fe62d847d18fd37f69e08aa09be32c6423e8b0897473e445d14627942212f4517434f8c4e0d3c99a4ddb8c124c9a6e8d473153a12fc5474d95960212fc5874d819b022be425f8b049b0312f425d8af4887b10f423a4d7f815602a4169869682f70f940bd49c99afe271c2cc89c89aff16742d08b229ab73c6c98d8bca97bf165c00649ff892e29e2413c827001927c65e8859d13e127e65ef89f90b3627fa5efc59d0b462f7a692c433294d345e3a087d8917b12f4a1a44e589ca22f266ec0d9044522ce5ee862d116533465c084bd16b932ce388871d22992c0e58184b915e920ae21d882a95db2bb42408b0699071234240898698bf19044ef4c4da036501425b8a1e9863134475444c389da130c968443f887e0dc2162c2c50b764da2609c4ed1b29300e266868d22a527d66c8938513e912a69cf84d5095103c6078951a97ff07f40514bfd830213e25fdc59b14c90dc63158370859f05f41674bf5900e35425f7c62d00192fa629690a697cb107c20780c089d3189416384e90ced2f7634480629747264423e898697270c644044a418b3e2902260c4c10cc12dd62108e9896ab48ec9178220968f12fc6244149854e131c0a48cdd012230da277c43b09dd2d1615394c295d30a9c9844a6b854a3fc251fc60b0c8e10d42fe4a3d882610940604a399fda030250ccc6d18690136026815a88d30b14060432d899e0cb423184610636040a196c4cf086e10e4081832d08d11fce50c87f317f928ae26885f7107a118a513c4b709762dd24d9c9b314c928663f9859b17b928062428481124d27f630784b509ae28624fdc18101811046208851e93eb137c9dc49e785223ee24f2c4bb28cd25c625e84bb182525b66f89386922318fc3208c8c91fb19045c648f9857a030247bd3a9268903fe08e80fe91a322545a940818992020245fc3071ef122f626485189173137c86748b78d12106c458c4cb0a3d22564588b4d16a214942cc860f11291e962cc87a491670a7c7dc48b1821e2d52456c2a9011e134c0b048ab969612f45a2489b8d1a068242ec68d05c91f765748485127102e605c851282c7134c0b141f99d6a2cc2087c10f09a207e432287dd0cca186c7844205835a08123fdc60124ed07e63ee810f03f2130c3fd41f98fba19f444d8e8903f22d3442e8b310bba18040118b4b13a22d24a4d894a9137043c3ee889b086622bc14c48a18cfa223244ac68f14ad22363058a2a8fbb1f7433e810f0c16191451547dd8fba2d4a42cc6450cfa36323eec8590fb9217633e810f0c8a36323eec7dd0cfa043c3228971124e21744888d0d0b3e25b41548d2a90bb249c6b889708ffb0aac3f7c6231ba11f760fc87dd021e2d345a9867d0c8a36344e8864b0cfa295c5a581bd096a4f1c3f78b488fbb07e433e810f0c8a3634450885d0c8a043c33e8d8d09a2046c3ee888d08661ff444a47dd8c8a043c33e8d8d0fba008c455864d0f121c6c3df90f714024e9454348ab804648345ff485d8c8a043c33e8d8d10ba22862ee8b4c90bb1914087867d1b1a134408d885d111a10cc44a848b169522560118a01297e2a1a42ec10f0fba2254322867d1b1a134401186230866228442e94bf283a2a1a450c02313ca52fc535485d804621744fe48958cfa008c5d18aed17ea189442e45938f161e7c2c9488d97fe4dcc5fa488389ea030243ec2bf0162125a43cc33519ea463a43ac335034121a61838fc290cf4a9c432c0f9239d218e18393570f0921763c4850c90b3459c087485585524a12428c1a3241107e62cb810e80c713440fc88af02123f0c28f8519009e0f142518062908b) (q (ReplayFast.packedGroup 6 0x614242848b16d2133430986310f7a1c743df9179090a04820fcc185090a04ac075861313d218c43df9179286e29ba095c2ed025603ac30981850c5a17fc26881f90c621efc92d917917be2354193872301f2162c953892d136e16fc49442ed8256061430986310f7e45e42688e3101f20bb4953893085db0114492412b81d60614316848d091604ac34c8641057228245a58ea909663c1a095c61305da18c43de90fb0f7e45e43c68185091a04ac7bc8597253a0c1c07c87eb254e2a0c560834f268a169c55e412b82560612176c185091603ac30986310f7e0bb430986310f7e45e43c68f79253a0c1c07c87eb254e29d2176d1790e062f0a14ec3110af9011630986310f7e45e49538dab0f7a1c7412a8277008904ae24586410d4612cc26793911e0d03ae3098185053a18c43de90fb0256157c1ff84cd01d624ac9358a01126a4d142d3857b126503ae0c2812b0abe0ffc30986310f7a1c743df9179055209549d192a710ce09dc02280eb0c121b2c4a7894d12ba113c2cd8f7281d719044c3897d089e166c7834045808a18c43df87a10c8217fc2928dcd242206d48e680e305da03ac67843ff87fe1a3e495847d125d0ffe30986310f7e45e4320862d254e219c1ff859b1e0e113c25e89848abf184c31887bf22f218b426881f90abe078c34789308abf182c95380f91baa17cc47941f98c2618c43df878d03f224bc2438433124e118419383070fd624c20fcc6130c621efc8bc87848257184c14e86310f7a1c743df9179030a121409581f9099a0482257d3eb1e0d07e6245848516d1048652d8485254e04844c1926b16e504ae0c2848d0c260a7431887bf22f20aa430584d1095e23dc3658c3103f2157c09592a714ad23de245848d1d522a043c2d429254d12be2688185091a18b435184af11a11a8e24586130c621efc8bc878d086638c423080f9060e4a9c3f58ab2853b18b414e81850d461e144b08b9f08fa25945ba82cb046a37a46f588f28f0b18b414e86130f0a182c42c88f3059608d46f5478589a22594243895f1d52386c9ff89668d4706142428b35030a122c246862d09a21e1435184d1055212bc4134785830a123431688d1095e1e12470c25514a912be391860b10b223cc25782cb0c8e51fc0514785830a122c59c46a39d522e820f1c8bf242106160c28ad9030a078c4ac44d9885a3214470878483c7078c309862f0f7e45e40c28a6503ff50dc4ef41e3830a299426c86130c5e1f1c3c387bf22f20614316886726a21a8c15081e30b021a3c6258be703fe305a351c6130c5e1efc8bc84d926a2061435181cf18a51a8e309862f0f7e45e43de871d10b21a8c0e782ad19191366309862f0f7e45e40c284d913e650dc53244d9830a184c31787bf22f218b426c8bcb0d1e29949a88bb889b30614309862f0f7e45e453281cf83764e8a0c2c185126e073c0c284d88a1f16744de44d99592290c31a87c90e5e1f146a089bd049e458c0db81f3025250b20e7c8f7039e18d43e38787030a18b415081e30d1e25c426c859b1496061c28783fd0646291ca338af486470aa42698323104d1366316818511ee0a840f1868f09b225c615484b31b02209c20c832291ef061452188f715a9073e0c282a90c5a25c4573868f148a2b8431a80fb0f7e42d40e78ae3098e087a4b8ca4511ef14942cc81bb1c951a8e30993a30d46079ca2c48bd8f7e1e3445f87ea910716042e1800c8d3316045ef41e38c121a6c4794185830a18b4150869903c606c45618dab124a220c8fa8e40910718243168581001a191426884330c46068ca0781c490c70434082880c83c7061431682a10ae61604006904d29f241cc0f18bd9048a318234cc1850c5a0a8434786990ae6160400685ed209a0d440f094f920e51a662b98ed11de91a3e154849589a2087e2c08826830b12545308185092a087c309862f0f7a43ec3df91790c5a4e8c34786990d12220c20d88f7117a218c62b48bda9a62dd42c348838c2619049ce8e6d270d1a664c7895513ca2daa347c64110ce39b4a1a859b21d64d444be443192e231220c2c49514c2111424a821f0c2618bc3e4872f0f7a1c743df91790c824e8c95380f9008a4a74218885910ce0614a1a859b272225f461a82ad22d50616a08898309fa427407f818513211256309862f0f7e1e346d88599043e1ef487d86410d1e005434c941d092a1fc425d8a59131e220c20d868911ee434234cc68f002a184c31787bf0f42398c52d87f114b11a3e309862f0f7e1e343f583071c350056309862f0f7e1e346d887eb0f4216643de871d22f219049c393a50d32005226cc6412839087e309862f0f7e1e348bc8ec30c5a0a8410f84d9176e22f45d6859b0d1d22f621982a9011e37fc7f8468f8c5a0a8410f86130c5e1efc3c691791d860aa44f68bc314ea190445e421f8c2618bc3df878d22f23b0c3d085990a4a36c43f581b1060e087c3478def1be623ca347c7eb060e14942cc86131c361a3c5398a6d0a1629ba761cec313de50dc53a4ec39b62269e0dd81b9134d11c66c884df08e12f2625d8ec293db37cc48f498ba82e1d3c4c548838c261fc434c864114b21d3c269926b14bd218e560935113351c0e53993a513d91a662cc90f70f7a1904309825508924e1a26cc6130c5e1efc8bc896726a229d224ac6411e0e184c31787bd0e3a) (ReplayFast.packedGroup 6 0x1faa020c519082e102400a86410c5a087c12589c50b3a50748e580410c2215dc6f8421f882e146400a86410c5a087c287941d2396010423e857728bd143e00a850e843f0aa428c84090c5a087a28cc417002a190428c84fd1d3216647824519882e102400a86410bfe18d43df87890b3227245268b0710ca3f52204c015008a157c2048641002a105c2be85190b3600548e586110ae637c22bec0150c8250742cd8acc8813005402284090abf459c6c0451995ea11f457c44fda79e2c1a204c01503fe190431685ff082e1ecc92d8631283a1844020857b1be107fe2cc859b15f5005600a840914ca184c31887bf22f207fa26cc6310f7e496c3c68c7080af10ec311805688b3175c22c4409802a184c31887bf22f210244338a64881300545b08409002a0aa431684d90bde157a26cc0450812005415484d90c121b2c8b38b6f097e1afc78344d98812011400a84cd22ce49ac30986310f7e1e345b784bf1e0e17444538910881300545b08015170a10243248519008a00543168a651b5606c427e84d916f6131c2be4409802a01148b386a3189612fc28c86990b021022351c04522ce005425e8b6f08fa1a6630980150c5a299414d896c8a3300545b0804522ce005430986310f7e1e3492d851918ee312c2cf8311097e31c228cc0150a32157e2cf8b8c8a3301148b380150a3211f45b74519897a011400a861309fa142c47e938714c913f68b38b6e89b311f426c42359cbe236c07c8162802b13f411a80150c26190431688b7043e160428c8659001a12bc2b9855f144e472c2ce89d88abf184c320874f0b3a269412a89dd20be275a28cc4fd046a005415c88b70c262da4320862d043e160432c800d095e14648e5859d13a9146625a8b6689fb08d400a824b8c5a0ffa00ac519002a1664095c59d13b500560228235116e459c30986411e0e092c3a78b810c2604ac00a81208497011411a88b722ce092c5b484fd096a2dcc33e84af16cd146611a86130c621efc8bc886714c2166431887bf0f421e34238c52524223dd46d8424b846a11c415c824b0c5a160445b821f001a2eec32c8573095e238432086130a32262c2ce89f120be27aa28cc64113d22ed45d9859d096a3c1a257c6231ca911c61258d5b046a1904309804522ce22dc31888e123961ef472b84491669092e316824b046a0ffe154821f89a6087a125c2350c263eec0d886310f7e1e348bc8db1274629d211ac3ff0d1208d402286410c2618b426691671a4249ac28c800d09aa137c506824b0c621ef487d8d3d095d092e8b3824a846b157c23883ff082e1a2430986310f7a43ec3df878d24b61334690926b0a32135426f8d3d0d3208d461a8f4517c51a662ff8c4721d616fc60d45ef8c121b2c690800c88e311c42afc2a907fe18b426688271a420ffa238c3ff082e4a2c125c641099a1a2428c84df04963c1a218d3851ca50ffe1ff804522ce10c45b482351fbd10c67ef86410b363dc21ffc04522ce0ffc320862d086211c42af8f071e3612cc2bec4ef0b02209c00686590c4639422afc59d13a511c6320859b046a3c1c25e8b68886328342388430892728f451c43ff808a0ffc15490f70f7a1904309862d0b02209c25984c7282e166c52c857322ce19045ab8b5f16b214a42168f2a87ff01148b3843107fe11c611a86410c263c1c3a78dd1002a30a211ac641046910c632090eb1e0e374400a8430889f12f48e5444d918246cc0604417a2ce0112095c6410b3204ac90843ff8b320c8e2cd8b5c832b37344878dc5046e065213cc5ef18c609e433a42ed8b36274a16fc65f12e90ade94388c6846b166c25f8f0683f33b4c76c858d1d8106164d684bb136104ae22691ca8243296c25d8a5e81d70aa40478df6808b061402280eb128a1234242848b15de2c2c58d8d2909923de41a78aff1d520c1c5949389164503ae02281850c2604844b486310f7a43ec075898912e611f44ca8b75133e34f426a8f62824306142458485091a01140758be71a42312a075c0450c2610cc2688463056e2992022c185008a03ac090812b128624f424089391c922dd44a381f91ee624f424089391c9218b42ce859b12160b7c49d41f9896e12fc49f893b09be105c28b412b81d601140c28121127a120449c8e4916ea41944a34121808a03ac320818502420ae449d859b057224ec21984d11c623aa4230892301f224e418f882d090e12e44a08471127d048602280eb128610cc2688e3108c204ac49140eb830a122c242848d008a18b407581211c921f740fc82350b3a166c4e08af505bf1084191423596ea2c3c7b982350aee2c2211ad1ff0f7a43ec3df87a10b4e4e7c9f087bb06fa124c6c8938283f301140c28e4916ea2c3c58385991ee62c1c72d8a4882430614022848d09a204847548aca824306142688045091a122c0908e3101f23de4183859715aa065e9088e670c1e294a095c0f9060e399a090cb1715d616641a78d5d05be2c62075cadf15c22b945ba834f1c36514c183832724222b9a022c121025603ac309818503f218c43de87c921f61cbc0cb804505da1334935823528ad0bb67e68b7512424d142d38577123901160c280eb025604840cb86130c621efc3c68641008a0bb42ce8f07089a1fac4aa42ed9f9a246c5ba9065124101160c2812b0242261c022892a83f32524090c12b03f2)))) (q (q (ReplayFast.packedGroup 6 0x39b47b94417827219fc4108417127e43443138d7114d1189e36686271dde26ea20bc1390cfe20843078417285e210e9ed8a64882f04e433f882123fe1efc8bc84170c7e22cc42189aa916704e433f882123fe1efc8bc84170c1e18fc227898f178e26c2410c82123fe1efc8bc88b3125a282a459d1ff0f7e45e4307863f1166168c227898f15664e8c58b48b3945212f45068f728a17142c188898f0a8d19fe33f88b30d1a18b44f690d114120a7c6bd888c94132f7433f49ed916604e4410cac1164e270451a467f916604e433f84cd104227b495b8a09062235c454c4821939a284450e86130fe2120471e8a028cff2b045938a3518ae20842408c01084219fa504cd71154927b63c887c50c6235c47cf495f86220c347c044478f1a3c042238546916722cc4af499f9d3e0d7c825495f827247fc3df878d133e257ca1792b71a42111e22394931515111e6f2844692bf47fc3df9179125a168c7b9892d097e257ca1b8a9e933f47fc3df9179133e105c4e2cd0d1ee626b425f89aa933f285c50584bf08823dca496ca91286e2bea494c4871cc1249e3168f9b285e0572406cdaf1bc2079c6c544178b42267c2cf8416892b1a2c0d08e7b0aa5105e0e789aa86e3249c494435184c24bda181c42118010b7e7d4892d1f2d06661538f10832f0aa428741398ae6160409c8bef032e191433e8d8d06a20aa4312849f0441065e09c8bef0c4a065c3168a09092a06647a183710a9e0b7c21880f9056e23344e2830286e304e41b88a08860723344f6419983324a1c20b880d060628fc18f8806941328245f4854e941328245f781390cfa182485c914b0cfa189432294ff10f217ec1d98d6c94132fbc09c86251aae2f4c5cd49c5905a472c30889c4940313b47c448d991b222d47514863854e0a44172441189a21a3492a8410886317dc431846486e310cc18f837086630cc418f843093e7282424389f893e350e429749eda50e4aec78c41af84ba06ba42ec29110b917be14f869a85db50a441641398c5a0bb41548495002a0bb41a8813885db005417682a70c5a1252176c57313da17bc60e8f4305da25824f6c4c7002a191c6ed49e996ce03ec4a845ef8c5a17bc153801491ab105446a48218c262084a1b49e5951e121c53d49c5950a121c55a49c1836e36aa260c689098126fe2a48d50937b120446d499f8b3e16844df444196ba168c4ed42ed9ec21104176477f82f21dfa458c2ab26d114d65b1838116f900a6014802b0a69103620688b0916b236445a8eb2932b191465640db8b82036c2754215a97208522c9c5931b61063e245818e92c32584a0e49918b8a262e20c8586931306e49c0496192c2472a4c3c48512a526160dc892a91ef2c8c5858b1b0b9a2bfa1a2c31106891c8e16082c3147a33f20c1c18311ee1c8a05ac92f016925f63008cba86070c0c2a78075101925d67af932092e719045cc49718b5646d433a4679866a463c0bf867889e713cc1c1414182823d94746811f1f4525b62719534927f3e6449f49698b9624aa2adc5230ab5258630886131be1257e58384bf15f5252625d8b80928f2ce425d8b34928b12fc5b449418b3e193249fcc350b4628d249ec6011bc50a3e7488e5906d20a3a49dcecb226524e65de8b9c860b17ec18244fd9e0e13f2379c7b70de649243c892c88cd7185c33590010fc524ce6db8db31b7124be497893318a923364668f7f103d24ce185830f186524be186830f183124b62d08fa48983191c260492b8c024dfa494cc49061630a2493c30d061e30420fcc1f92569248e0b586d69217452423a48f786d20d8c85445d786d2175a08cc119219a0b8a470c4d109a60cca46fd22d0df914be297854e91ab125c17147099cee1c247428e78879b133c1e648c7824e3ed245cceb306ba3ac2453cee711be3bc22a9d34d2696154c75348679d4e416c1b190588fbb014c19c47cd86660d1a3c2c2c10a8107e63c281eb03f11e168468fa121490d6e3c28eb885c30b841ad4785a0fe0d7c841435b86b63ada39ccc271b610d6e758835b1d650b86170836906c641ea170c2e121011c8e762835b1d8d064606681908e130da41af8fce8e070dac1b28da703da414a365c7390dfe0d6c38443058bf20c12351c0bf24391a663008e3e8baf0d7c7fc457d8dea07ca2afc6030f6e1e44187853d0bae492228cc62b11711076271841c8a1f191c2638eba886320345fa44178662043405b44098f1a1e843f5947d121d0e3e20d838f1bcd07fe325939f27c20df4a454041821e2a2200ac01500822b62022c4df1b2210ec2184041808201140cbc62d1105011600a8ad5008222dc00a8041008a065c0ff8af7160507fe25987cc832f165c94e8f7901f20c1c0cb4045802a010402288b703fe19042ff84cd08123dcc8e587b70b961e445ba8b0f1602229c593440983fe19042ff8f73239650743db85cb15da1e449358b0f114e2c02022c015008222dc0ff86410bfe51b43df91ff008a092e3a0882c808b165c5294041849601042048015008a2b3c25d8ad2808b0054022832b021202dc56884b515a5092e020864b002a0114125841722ce3bfc74c8f8717922f1a20bc24b0082192c00a804522ce3bfc7c385251792392a125c0410c96102400a80450496459c77f8d0d1d31092e8b386350f7e1e843c6864b1dfe1494725821f9eea) (ReplayFast.packedGroup 6 0x463a003c0b9000e023c2698c37175636f496040078172001c34585e2800f09d405c868b22260b4c34b82ab03020e0c00385a50f76074c9ea86130b95001e16980b90d161a5c15384d3017a09d42728537038e15ec0cf855323d600c400386cd0cc10dbe2f491e285a70a9c05c84d304ea1a2c2728537038e1a5c8da82d3049209142e2857b07fa067c44a85130a4e177c2b8833f06de074c8688613108a38121b7c60f23fe1efc3e287bd0f1a1d0c87d836f061e14cc20888428a4f19845ea91bb19e5144e0e3880d0331139605c862d0a6e1a2c0d0868b0d4629e44c844858d160a9c14f82e4888f041ca5843b98d1e12142458a9c846708cc7114275916e02e20eac03123cd063e0c7898716d1067e31689272a4902e631685370d1602e4031874124ea068416082c3033e188433787230b0d067e3458541033e502205cc68b0c5a14dc05c80630e82355463281a1066a3524582829e83a7172452940b98d16018c0d081b1055602e422385370c1e47fc3dd85130f7e1ef41f2878d22f21c746d88a6511ee139412a945926aa4f1c883854704ee09d40ea81d3008e037c29385b10f5247b434a8b0d11ba1fc446540b9905a1a2c0d082ab00c606c429b82a7044a13343898a6b1a4201ec042886907fa225405c88450f7e0ee2434ccfd0ffe506a1dcd2a1160236541dc48458f1a45e46d88b2d27462992223c447086d20b629b87408e8b35c44ea4741838e018a313c5a1134917362d089848b9718c43df92690e2a278a2e4cd71139914ce3168a13142a057428d44fd861e26f226cd1c1212e1e2a0cac37d0329130e2ff84d90b96172493b44958c863cd2227cbfb152110fe1fa8bfc886f2aec55285cd1531109e2d0859f1355066e41685c90baa066a13cc53712bd06ae0d58278884300bc21f44178c8a22820d7c533035d0e9e3459158804310dc010417b847a05ea1c2c0d50709092e31184c282eb18140ba423386be384a076c16501da0cd2045c6232675018e031808b02930afc34b408b8272018c340862d01164aa484881a105860b0427585410e4618842c3408b846604e4031808b049605247a185b5141a18b45a2829f22ce30742108e4f2395092e031808b027208cc50685b511fa39c420b81498b6a4a7c0a484c709d61a5c97f866f182610ec9c28478811708cc09c824b074e18b45a2829f22ce022c210ca0d1a19022e532808b183a262220bcb81284a472a1d3c1390c5a08cc1258f43141a2d1414f9167183a0bb627e941c8497018c3408cc88467018c64b82a7108a495415386812836109c46a408b936226ac2e689ac80c7018c09c808b049608cc17683a7215630ea1d3cc6d1a190bb62688c351222504463682ec8467022c03184470116092c1198139186a244463d8c5718da0e9a125c24b00c6105c09c862d03761a3436184211756218c12086df05a63724479424b8d1a022c0318139186a2444636844f049612e40408c68889f018c0458139186a31b44888c57097e189c78389e7164d111e5b284418b3e3432208c1bb1b622dba045c417027218b434586c3203a111c848808b082213446c68c650be617a42f8917d18fa028c155896b0f7600b42d285c51a6a43fc2c388af08c60de470b44118822105c031844723fe1efc3c6844123fe1efc24a860f0c7e167c22744958f1a18fc24a8b5b03eb12fc0fa4495a7ce312a208c4170822105c24a84470d8604e45d1917d0aa51b366698de103da362a24ac4170d86111c345813910c62eac1558dbd04820b4c3dd8b050b4a2e045b585c508fa09442bd849489cb16642cf81cf15fd11060dd8db116c107d62cf940280c707d420b813915822a640318abb0b9a2a94208c68b0d8636340f1d17d0d99018e0fa813915822a6434684cd14ca018c49a844105a22a940f1860d09ca3c2420882bb113511067cf844124220c4455244218d1a0a942108d4917560a7c15d82bd089a161c2db84150b89018e3468ac100c62a94188921113ce3e7a366c8df071911067cf81e283eb105c22091ff0f7e1e343e2860f054a111c53287eb03ea1e942d387410af61b345458c8114f51b365568e3b14f9146e43793ab13f907d68ff87bf0f421e343e282a50d161b0c63287a503ea16942d38dc50b8a0ff428d8a8f151a2a4c4fe857b13c9146e556838114fe15ec555450b870207da210c4cd24aa10845d5851b21221ffc67e444797560aac05c44418272298220bc1390882111c20b893f1a19105e09c8441088e24fc54c90d1082e2aec25e86cd12d2472a20bc447082e2a644dd84410a162f7449a874521b62a223a2c30d091a1d141fe8aa68a17142c6b889e28a172a944dd8a990622173495b8abb0f261da428584851f720a4449a450b897e0c445d287f0888f1104223850b027228348ff87bf0f1a06ec4c0854701f221a2285c441088e142c8ff87bf10431e346c48a648a1747fc92d863f0bfe26ac2cf850b252226c2285c9ab23fe1efc3c690db13522ab45324447882e110409c8447285e27142cf89d2888f111c285474195260c445504447a3fe1efc3c685a10372111c76e863f0e2a15ec752450ba3fe1efc3c6860f135626b42cf87f10a1612144f38908888304e42208b908c4f315c4cd8e2927a5110609c863f0c1e276c2208a612396334409c862723fe1efc8bc81b70cff1d0413546278882)) (q (ReplayFast.packedGroup 6 0x33942b994131eed029617980a50aaa241c06e8723088d0616756900320e604bc831823100b2036479b806b018641d428183e502de33b20bdc7551b4504860c2826d02f6005475f88430d0612bc0904185842e04860908f15108a061425584bb16e512ae5c481858956210c30793db101904862bc857f030a202425583a102f6251c0908847101a148c76e87f11625173e9f48edc842f085c2e7857f1085173e2e7812110120e840bd84ab0c960614406852323821e5438d826504d6251c12c87ad1625173e090880d108e12ac780872b02f612ac4a392b928ad085e0908809074205ec2558947036e192c12787cd0c624ebc2e794410e2e3504362905103e6085c10d8e87006e17ba3e6c24f036e192c3df87c90e0a45e43e6821a82f705ec4258ebf0c8e12ac2598ddb168e35c46e8417b909618b475f82a70956082443588670d163c440e381851aee0a440bd8d8a830b12ac1048185131e12ec080486b8d16212c0038ebf0c8e0a9c40688698c12443a433cebf0c8e12cc6ed4855a57a3b72425c4b3054e3afc323917b1085211e5b684bb170521165b784bb170920364a48b6a895712ac40447fb83623eea255c7fb108612ac406864b1a1a0482406c80d07fe2e02406c4bb1019210e5b884bb170d20b616280c0901f15dc006461f8c3e541a406c3ff16d52026844894516b520167dd8ff325811fee30384b30d061fec4028fc90c8e3afa402cf1118991fee15484ab93aa12ec4ec44a98966192c25484aa8fe31e5438d87cda88209ac12c87ad849e1cbc37d945722c607cc094816d1a2a12ec7c542c3858633d23a4c9230db10ffe2bf83fe8e774c3c8c844598ed21162329c4cd054e40743898a6a8be318fc88b45c9819a33b229ec53d1e8a172222bc0fb2016115a2b8c7cd021d155e2bf810e8773186430a8b2e86c700e46a141fd894a28b20f0c3eb13f507760378d32834f069c0ee8e9506c23a5a0eec36306ca409a0d3d0231d260db481240958ffe01cc04a417b87722e8c6b88918817702ec62881bb137102ee6288a32816700c43d680b30176028c4b58cf30e76075205dc6fd0ca6191c2f885e90c8a193c00f802f00620df48a481a70e9a1b2c20385c103fa1d242b881150aae0b8c5cb40b38c8e1914327917d03c247ac0ee80b30aa20454051838d271e02ec123806f06fa31f48eb87490b8a1d3420d805f09f205ec3a347ad80621cec468857903c21bf456581d7169d1cee32986510afe209a368c2a70c121914340910e8a2b060440043bd899a191c6c884df203e0ef428a462989a230aa2dbc61704e6543c3d6453184aa0ab4a4c452183ae50dc1278d6889b712ec07d847f0a1a099e8bc876304cd13662d3859909b10f2e0d8806284cf099c2ed93f28723219c688836d06c23a8a1a4ce9d05cf40f41b29042838715fc78a41c18d1606620d7c1c3038200ca0c6c9a714ea06dc4f7414b8d0e0682080ca17036e2a7a03bc2d30c5201da03cc055009e089a03bc8d709a2357422e80770a6e04342bd833705e63c7203bc60b00ee191c21a8fcb250e37fc00a8079101e0e4c8ae407980ee4a1c7e58015086a37fc298883d0296136a03bc0770a4228ac2689299075a358418382a91d563d0c1c887fa80ef134429b8551086601e420d8101031a45740d78077075a0c1c93a88550fe106be6ff860b101e0b4a0c6d37b00f1040620783a10b821d241c6810106fa30248dd8dbf23ae1d3437f86d105ce0f8c021873b0691040605181fd011e071c0c6407989a201e42198dff0a6e0b4c080860b0062404c0ed81af1b7e45242db8570835f028ca2d91b5038e06ba03cc07300f20f2a3f8ceab09860e4668683908faf00c400f88048f530b2c05147438c124402391c46d08d6068a1f0c3d307461f5a1c3c19323b20f8476483868de700f40338ddf019a401a1dec3bd0cc118de31b85528d231c0c348835d1d891bbe97b938a8d3f4bdc1cb4695815634c2348c8b520791a3e73d8bd91eb9047e7b48e95023e3e9a2f7c0c523e61bba2f5c99f2091178e77c88a706c60da486f45d38c0e191433d911489c31384060444780aa00ca218c54908610cbe5f283ce863b0c7419788068673067419c42af85522f74047841b088e24ec15745cb8c022902077c84928b60c1c1be80ee8b9306ec0dc89a88a8b0aa45e0454183764e0229ec1bb14c906160dc81bb030914ce0dd81b9135d1046300830f0821149e0dc81bb1211029e0538329821a0ca423245138c82256227bc30f151513d6241886a868b180425f834489cb168427244f1854e111a1c1c3830a7913960de892a88231bcc2e885d3254a15121c1c5d307061e4a1c8c84b096a211a1a0c601237102e60de8391298202e2142cedf057e4604142834112c653fa05cc60101710e462d093f487071da484942c7858e2f9219cd05d0b890c96187830d1751006600c802b06720eb2053cb93014d0b4e0038014811b134c046832484eb031c68f41d3a3ea0592080c021101102e63d99421125502c6278839080af4db48c74007800e02e43169167054e1a2c2f78d2a800f02e40038057054e134c340836f0bd5015e00386810172134c32282a70cc218b4172829f03a602c416182c105a609d443e808711e2040402b427589ea09d2169c6810d4a1a7c27b827582161a420e9c007033f1a040d0405780ae) (q (ReplayFast.packedGroup 6 0x4b61ac800120e60db48389119077612941589234821323bc7da40f3800a3ddc370814c80873ed475680cd0eca04b4370906b028e124488c4037807a08e2002cd991b2e001401b8f370002012c02180371e6e00140ab8d971b3225ea021c8f3012100de00284fb008641ac7569003006e41c403d836d20e501ee0628f0d182a03cc35886b520e900de03d8fdd02a2400c756804320d6014c0029073018a13ec7868001006e01fc8368365182a1ab435886b70dd6062c557816d20ea41a41f5883720c202963ed906280ff13341b98f83104e349a01bc037018a365c6cc83a100fe447c35d90750dd62aba03dd0031d5a00dc062804320d6014c03d8005099a13ec786813f1dc6058437486e70cb21abc35b8c1500fe0e847e3907306ca41b488d85731a4d010e0028fb5008613ec786900302d63474052906281a3305406286f8800b00141ac8f0d01a23cdc7569063014a1f2a068c0d11b2e366468040d1a0e241cc0b38ead20e2400c0689075021241ac839800506b23c340798f37029e3f740b48bed0dd247b409840f381aa3c3401b8c150d5a1ac435b86eb00fe47e477183a101e503467da907120e600141ac8f0d02f23ab40688193244e400c0018cde81a30d6406883d70a02358a084d0031f6a05ac83890731e1a2fb437386b70c663cdc0a7909b1fb9028612a8cb3254d0016002927f20e604ec4fb40059e1a02848389073000a085c097810912dd04be050907102ce41ca002c35920e6028483884451e1a04bc8368ead000a1dbc24781678a12400a098ccc51f6904be1ba8e1a81430004050812f20d604c483782eb02ce340c91a907520da1114786907306ba0d0c8014167825e04c4837835920d60bac2228f0d1aba056479b804307560c5439b86b3182a3ab2098c0a107ce04bc2c587d7072d04be1bc80a100023bdc836907308be014c7868d971b32094434a881d20de33849148f37025e3ab2050cd971b320284010813120da0fa4418832100a6117419591431a560aa466b8906826320c41dd906f06560c848019073074211147da813106ca3ab2098c2ef1e1a043c1a18ab71ab241d439f849107d613e42b4817f198a3f72097c36505de0f6c77d8c148143133c32c80a0814b0824106821320c21c3481540a19b2e3664670409f81963b5403f407d8dba04c2013c3b10d79000603e9071000241d4801850520c63ab41f180c3015a3ed47868e8b0dd21b9437686af070e1d74379906d1ea641ac6a6856520ed000603e9071000241ac7868ead1bbe1aac35881930dd641cc7da802720d205dc80185091c69000603e907100020f641ea816720ed00068398ead118e00047568fb500fa41c480180270db61d746d14027a00605ac01383e300fa41c406190950f72331413680031fba3e1416a809e800341a41f1807d20e2030c756906320060b5c0b69073013e00040bd409f8a1204bc69c8238804f01f48388027014a3cdc050906b013e365c6cc83d907aa0f4c83b906d20de11ac23683c125dd027e8398ead200604bc03e90710a12350c8018ead00fa41c40c890770392027c83641c98142111a0c8c003000241cc7569003025e418c11885551f6905ee02c8f4d02f502868398ead200604bc03e90710a12418c01383e30de61ac435986eb0eba3d4c83b84ab0142064416a82d720d219c46d694e0814b400c756803720e6009c1f1807d20e2142411c812f0d5a1ac435b86eb1dc63f740ec906b03920e841d480a483b33ab4839803707c608e435686b700fa18cc83841c9818601fa079cfdd014b30bc837409f8b1e3ed2013c02700fa41c483a80898a0a400a013d075004e3cdc8018ead02de01f483883d707c6030c05680890eb21dec20283a107520ec4837906b09ba4bea044c3e30d5e0292013c09f20da017c83a83e300fa41c48319003004e41bc038808920ee08c41c24089a0de0bbc80190631d5a017c03e907120ea0f8c2d280f3011241aa079c03d07c20e8c3ac875701e607b439a8ce904560c5c2c981d8811341bc177900302de418c02f807d20e20f5c1f180c301124184401908a8113013c483821d0391009e03e907107ae0f8c061840b2006017c03e907107ae0f8c3ac8755240a022476680268113418c0568231045641dc8308089073200c46314089a0c608ac8308231011241da04fd0750bde1b1483782fb013e3cdc8318231045641dc8308cbf011302243638906813f41d42f78ead0d8a41bc04f807d20e20f5c1f180c30e461aac35987790eba4082391c3e301491b1603e907107ae12ac3ac87570e6a33a4831823104563ab483b83e300fa41c407a906b007a0e8c17581d9062e07b42c945ef80fa41c483a83d709563ab4801807d20e20f8c0618f0d00b21d643aa86af004e000403344ab87c601f483880c30815111e07a906a87c701f48389073042f0db4756418586d60d94835816781ea41b203ec07d0b8241da03ec07d20e502967868c1480fb030c06c8f37200602948358ead006e0dac11c81670d5a1adc83180ab0fb601f483082091b9d059e0b386ac814b418c1188ead00b2036479b803700d6400c06180a520da0f8c839836504721aac06e873082cf1adc8318167205503760b58fb4814b0dcc179911b20c608c475680d91e6e01ac8018d971b3241cc09781851f6a02941ef906f077644640fe84911fba) (ReplayFast.packedGroup 6 0x16045c040f381ba150c089830727ae2d6a06ec12d02622e0c07f812d170e03743da81311706184431787bf0ec60074447800d21b236ec16280c101e62804a5740f381ba2da45a5888f060e0c2c5ad8be522fd037600e888f025a2e1c07981b108620372079c0f310b204b4006801c81e7297c0968b87169604240798131170600744ec813f049e3fd459c413f8c2218bc3df917913b2510412987c51a8207bc0f981d100ca254c09f8e8f167104fe308862f0f7e45e4a208253040104c62b9801c81e704b45c38109003a2b4c309862f0f7e45e40988b830a5603cc06e4131825a03fa084c109170e04b62bf801c82132d2c246916712a503fe0848a5e803b223c5c080ff025a2e1c169813112a604fc3da832d0c16133c00e802d04ba42dc6548c870b6620ac0ed843f1b4104fe5c08a5f01fe04b45c3813f01f235c48e789d8827f06eca16413181fe2e0452f812d170e35c44ec81310bda2e22098c0ff16962e0452f812d170e123431a87bf0ec604c4267878d037639cc97180f90bb252f42a1413196d2048418784f4825b15e45a58b8114be03fc5c1812d099e5254098413b8376093c780857c8263148ca148c4e825b2da40908699170903fe52f80ff15a62d2c5c0812f16b503fe098812d170e2d2c5c08a5f22e22d6c2cf830d171206ec2a386830f2218fc3008b390f6e171c32380fe826304b45c38b4b17022d6c186859f14be191433d813105122ce407fc1bb0a8e1e5437d871b04d603fc744895281ff019407d81f316d2093c26880fe82632d2c5c08b5b14be2b4c097c30d0b3e06ec43881ce825b2d6c52f8441170104260848015170d04265c38ad3021227044ec4109970e2b4c0eb861324e23feca2c40ff9f922762079c1b12746297a070d179039d0376717813881ab4cac78f40d19e9246f43f640cd8afe220a065c5351731031e296854e818b168c3d940a5a1a228d40db8ac0806f149c01b409fa47a499204bc2c521b22f92044c2c50cfa171416392f880ff075c000407b885a08d202ac1e50441013e09c81b11b55011e15f8baa8087181413e403f849e0ab498e403986d60db481d911b208100de48d81b7126100be340911309e6134c1d682a706de1a5c9fd8784804f3ad404540118c220ee2000c001200500161fc867114f10006000816f000a3ddc7868fb511de47b43748011012e009c0c4401180023ed40028f7701be004483783dd02de01c478691d1019a3ab2013c24d20c50006008906f000a3ddc839800107be41dc0138ead007208e435581930211009e0179072800341cc0009077004e00be0c28eac804f009c834816d20e600448378071000a3ddc7568039019a00bc1179062805f016401b4001800a3ddc0008f37018e009c834823d02da41cc008906f00e23ab402c92070eca3ed2000c02f20d641cc01f8ead009e00041b6836520e241b40b983c51dee0aa403f403f804e41a411e816d20e600448378071000a3ddc75680590072033401bd1b1047100be0139069047a05b4839801120de01c4756805906d603348d88036804f41cc83a801120de00147bb80010302009c1f5880120c200bc835804708a20bac756805906d6033401b86ad0d5e1ccc18a83ab1e6e01cc3ff907701ba0772017cead20ea0604000802707d620048309073002241bc03880051eee3c34066802f030a41dc11b904f1f6900be0028f77007241d40c08001004e0fac400906120e608e435686b7005e029479b402f8d561bc40c0800107d62004830801100e605cc3ff81e104124ad411481fa804f41cc0028f771e1a41c428483631d590046008906b200600147bb9073004e3f740708f0d19e21b3c0794011802204b479b4027805e41c483980111e6e009c83a83f1094a4bf483580051eee11440238fb5200614247b54027805e41c48398f0d0a02400c0b780d503161bb43ae803f20d6009c3ea403f81aa1404786816f03161bb43ae83670fa900be0088f37005e41d41be90031d5a033402a402f877e12940bf81fd005e463a008d073000a3ddc786803f2006031c03d801120ea0f9c0218fdd094a446483584511f6a037c07f8d1509f60e8465b86232141010e80180051eee004483980e102d2010a03dc37d1d5a031402ad07320de00147bb8ead00723c3402a834d20e1015683980051eee3ab401c8f0d00020f9c02a807b08520d6403386ab23b20de4000907320d62b1469a906c80f700147bb80391e1a0e841df83bb1e6e41ac1b580d080ab3ab402a84fb20e600147bb80391e1a41ac1b584510e0101564838379000a000402a854d082a106c03d8333188a33ec21c846280f70f0c21484c90665009e1b0808920d9004683880cb000a3ddc01f8f0d20e601ec835836708a218cc01386b9002247a203dd07320e200147bb803f00f641bc1d483d3042e027a03dc12f011241cc83890030a1201ec756412fa0e641c40028f77007e41b41b083d5013e0ea483782f520060f540028f77007e0d8404f83a920de0e840658f0d0a123bf43ad86eb03163b8c0b78fdd03fa41d2096c00511ae0014096804f07820bd42c0833a825b235c8964089811204b47564089a0ea0d641f79187000a000409791230922022483884290ae64a741994089800a3ddc78683d71f6a02243bf412f87420f0479b8fb5000a3ddc78681790d821b5435b8e4d2005))))) (q (q (q (ReplayFast.packedGroup 6 0x2e6c00b90d9058a36ec2a68167002e0b1c2a68139058e005c2bf82b90c8a18242a4953b06620b3461c8c6f28460c1c00f867d0b02189443c8b8716a60ecc6b685fb21d213545b8847b04061f7c2008c24802f0ae400f86251cea36ec16382c50ae600c400b81ab073606bc0c7867d0b8a152c06d80830502001423b40db8cfa0b1415c85730062005c2e290d901b506be2969508835719f416285730062005c00f854f035617dc87486710b8906ae2a785f9058a15cc146803183be48bc2974017802e17049b440178b020ae4163801f0c4a182432280170dde15cc018842117360cd2018c58105720b1c00f86250c12191400b86ef09623d0c15f857305161704210867d0b0218942bf867305463d6400f8ca9059a048426a82b9058e160400b83fd0c12520c2a7936f035e06c4215813501f200c413580f3136e3e6c3ef4031859a048438c871b0ed200c432689f3187100c6090845516d228143ef4017831e036433e86250c8a18242fd85f904be153c2e08cc90cf231f4182801702b5007e15c818f0ae636ec33e85810c4a191430490b906ae00c400f852d1aea153c0e282a905ca06ac66e42e58cfa0ae42b985811b760d5c018801f217214b42a781c50552191475d818f0b8a318c0428c9c858f0ae40c7808705720b1486c8be5031e36ec33e86450c1221a48bf8549063a2f5c2b542b9913e214c44582b9058e15cc2bf88e502424aec2c082e50f6a226444393e30c6a16743df807b10350b964728121257619147cd941d267e204a163c57f11490ae695d857f0ae605e444c88a5113e22043088498852f193438d826b036e2782140c6450c1254ec4038033033a0a320a5c5230b99046692f82e4816715e42c282b9029615e4920857f0166071c8b88e7b052e18dc01040b3a48216142bf86290c3a15e40598297058e0a049b5897708ee04640ac91f520390a062f9828085bf18643cb8f2b0aba10ac8c64119899a131c343814b02323af41e385c4858f338c6b58cfc816718748b8860701663c4c21e42b98d0e19948898281a2e202cc2f48280856f35548fa42b186b622e41b5836520f5042e27585c4801f042c007427d83ce3a82055c67b015616442dd85c50a22161491a425184aa528c156931f03ce16da126c30f08ad08f6326897d04731c6c3b64237938e001c4e542359b62299210bc56d1da1062e1278065030e07cc37b91628173148c2724021845215e44ab857f12aa24940dd802101e602e43258121096a47044a8879522121c6c77940b98a822562010c2290b0a08dc01082290d0a181c1de4021846e062c4ac894b0042253c34c82168043249411b818b12b2132c11486850322257431f802112aa166405c81fa831725444ac84cb04521a140c8895d096e253c0108955031608d2010c02109960cac6848f9d237e17cc0ab874283f707ec1144237929625344ac821703222574114830d21821fac25f84b90f16253c4a890fb0f3e10d40ff82348323064407982370b2e253a11bc19101e608a42c2894b019a25540128951096e1a644ac419192b208dc0c88956846f15e411441918472254425a82290afe08a44aa8237129a14e40c8894e8473154411484c70b0a401211bc2290ba624349e68924846b15e44ab4229845203144aa804f001908a6062858112a9085e0668954833721947e940c5818a16644ac40c592b63434492404f92b624940278955037603120c7cdbb21b220b2062cd711c2a24342f6894c809f256c492804f018a04e40d8925b22aa4b32062d25b0c6218d43088957057215dc4a784811295013e4ad80c5009e1b4400a404f818a24dc492804f12b503164ad8925018a254401280f3042e253409c84bd036208a448685a30336375c07c9109031d08a630482a90cfa3c4210bc229042e2432114c0c512a2256428984ed21ca1314012895b0bfe1fdc2ce87b302420cac73f84ef029e0b1419740c592b617fc32180cd01e612d40628217121a1ecc2ce8958842f191499f40c592b615cc4ab86110c621efc3b180cd01e612d433e86430c8a17fc4a680c5121a03346c6894f031e160446d830b1295084e29181cf03764ab2100c24f037221520fec5cf28ad07ee4a581fb099a181c29b8579123a071c293861d24d6248431f86150dbe44e40fe83910836244c6158333061a3a84381905483fb247429b9187215e36446a68357122e31d47bc8d7505be2454129842d068107ee0fd84c90a6e30ac342841b0042379c26a8d8d0f56516a0fdc6070a6e0aa447984cd03f6106c04788491a9605920fdc537129625e419986fe83df06ec1358c4f08b21c620f2c2a7227107860dd892483bb15fc5a641db8b3e12f478241d98f1a06ec71041c98912120c5b441918b0a18a20c5c5a70836379c20484d527d9062686192a6807f185c01f41858c8e1cea0b0c4b902c1051e05e814682f712dc6a940b1898a02c20bcc2b7024105de17d83ef1c1615820b9c641089105a630082e882330a9c08c4167855211320b0c59b0769051e05f83ec827f0a5c7dc4131819a2d32096c59908e1044e0478652821353dc58e407b8ec61dcc03d40ff8b364a32053c433014d03ce06e80f30b0a2e1a079c0f30af60372079ca5f01ba03cc4ec8d7101fd03ce5c1861114be0374079858103762e02079c6310f7e45e43c68a5f01ba09942ec80f301ff) (ReplayFast.packedGroup 6 0x513c03092fd1fc619ec7448e8300de01b46028093013a026404d80f7229244dc7f285d726b23a04a8e4069801200b405e8057180a513c30d86450c0e01a40c084ed28a24b3c89b808708d2098202bc67b0c3625c2004c67b0c3600b44b880bd017e513c00484a502fe015a004d44f0cf6181c035806f26ca16440be82c9035a3c8402b8f1102a20024799811d032102f6016867b0c3601b4038806f017a25c47f340bd805a02f405fc67b0c8a181c0a981550cc102f633d861b00e201ac03789711e8100b6038806b00de04342a281a9030a3d0425080bd26ca16440168334817b02f40868185094201ac038806f1e8202fc7a59377106d02fe038818500d6043405f8f510352072c7a740bf817a04340c284a1035201c403582cf1e9611dc038806b1e4601bc7a085a901260274038806b0aa215bc0058f3a817b1514086818500d601c40378f41017e128405e83a4805b00b41034185835e01ac086806f035230146738545055251d40c241af835215149919085035e381c0b881a9210a0434036806b1e5e3cc479481cb8cce22a20d7c545261d06a62a2810d0c3a06a405e817f094222b485041a98a8a04340d7947f0c3a181c038806b00de33ac7a084a1231e4794251802d0bfa06a427c867b093d06a6035807100de3d0405f83f907ea3c5c0d48896835f174c27c83f107d635920d6c06b00de0a5479e41a99b3e077c79d410d821a34ec0d484c71f9106a60d4867b021a34ec04781ab1b1a0484442888900da01c43218dc10eee18043e8887e835715fc44841a991520aa45e08f39021a34ec3418d8d0242023c07981a90356231446986030f9e167c2bf88e6835721fc44287750b0a21ea0d4c8890ee201b4038849d1151061689186070c3a391c23c869f017a240a086c1550219047e266811f021b04347e44171a61e4d748c7410d80e201ac03786471a7605c4673810d19d505c669d89970c8e023c0af896b040e028c05f839a82bf34ec038806f1b861f4c8658dca823f1a14038806b00de047c69d924b19ce370c8dd90cb25a5047e082811f1076204403580cd109a15e444b85231625047ea67811f0fce13543d894d11032051643b885f28ee22a208fc7f5028a2064066811e828b221480f84cd0d0a38c47bc815702a2147c88c84a0823f01ac03780fb0e0e2242086d35d0309041605988a281cb00cc09040db854e1a0428740c9830e4442062c0c51ae229a430786310f7a43ec3df87a10b4218fc8e5942f019203cc25a807714ba298c21a81ff14c9032609080c50b4235c47b98a68818b35c407980c90c6a1efc3e4878d0f421cbc06d84b3024212d406282d314ca08d43f5830701ca0df46e2890f0416169445882d881cb182c4ca825714b903160628a5481b71684064941d0c822992064c0f30916249423e916714b5031600380f31ae2299432080c50c6a1efc38a841702410316245892505220a12053c2bb11f101d61799412806700cc26882a902be0aa401484d122ce029c07c807510b2004c30580c9123e0a8400a80c505963d6c85f8ecf06da338485e40cb9e260d5a062c94b174e30345fc8af10a622a1a053c033002610cc94a86470bd2242c05191a708e61b5c0a287ff02e2080a03ac8590052004c219860b0c3a02cc23a80db0bea0b2c0bb80a28067235c0a782a9044e0434082807500f200cc11180a70026475406286830052134441381d4818b36340c280a2814f31943458874806325d408f4029806200a40644079a4ba089a018c2a90052247c2c280311c360c9c8b380130866531c42c80f9002a2afc5e68999164a31e42988c8e8063386c2c2916700260a84694803100f221649d882cb1eb6032c85d40798552328c33e803122ce004c15082cb1eb6403c7e090bf024a0312018c013002900a600986451a52191c3288d5d2762028c35185e9086618f46a69334802710cc01881ab0052459c0098d291c360c6403c8647073a028c31e86470c8a18ac8cf8473051611d41fa8181223613e460082a280f300a430581af1c3618ac2198850802706bc12e84d10026182c31580290866068c0d7940f0395004e65480130ca2191c322802904da10cc19f835306aa452445d80791ef2119c5fe92431a76353c36b874d0d361d1c0a2827f07ba03945ff86fd043a39941c6921b23ed01e61549273086600a4328940f035e0cdc45d86470c8a01e45fe8c8680f310cc3278e1d081a09049604029a2ce06bc018862b0866182c12f807900e600a47ab85fc80f301e470d831908660ca446b8105014e06ac315860b006606b458f81a8835b029c0d580310c56537a053c60b050218ac03c80310866097c0d78d510052029c0d686c2850301e4694862b055210cc32786450c8e194494184612762028c84882bd05761384a48425f869e01e6154807903c7078c11040798552088412f80311aa2158c219860b202606ac4b5862b00f20a1a12fc1af04bb06ac2c342038d260e320d7cc3109a20aa441381ab8866386c0d5831f064e06bc2ba87c329fd06be0d58e1b006226fa0d5c4d11c36036c0d5808f157106ae31584331e120dd4a7f40db8552134489c4083803e070a018c0311c3501e65d582a2806300c412e825f00f201cc01982f3195101e615482270a9a09741548227039600c615480788037006c0168d0e803f0b1c6dd801725b6)) (q (ReplayFast.packedGroup 6 0x188c21985730b0236ec1ab847482d310cc31186450c12068c5618169039a11920c2c5730c8a19f4695832b1b763a6c694824b1686055c1e6416980a21914961407b858216ec6974075808a1efc2ff87891ee61aa2035cd290e81013e2438b68808b013c45b818500ea01ac8ff807b009e033431a804500ee4fac0c88be3181605a47c041918902306c62e8279216101d6035804f019a18d48ff8b4d0902315c94e8f79195222dc03a41858af601ee03586310c2247fc02780cd1912348431886110c6a47fc6038f95090235c462d8013147501ae02786310c1a139ca698b7512d9013e316804f030a01ec02781850c6218448ff8191009e01ac0c241918b02301a0c2c185002618d4318861123fe064424381a90af628ec0628c8883532d340628a02832331ec0628a2e830b18d4318861123fe18b4a92857b18fd013e02780f30242007c31a86310c2247fc316847d090e3e042bd8be11bfa150462c404f8c6a18b4079848b22ce013a04ec47b013a157a0c0c74514b505b632582dd05b2086c0b6827480130024683417f801217220bec00919d905c60048c7282bf00242aa41538012496208bc009022d054600486c8828b00240d941338012481a08fc0090e1d043672e81330451042e066858681df379c3ff925080ab3b4402a40ab9a8a0c3427b40718b423bba01cc9eb290a287a007c0b30156198c04985370af2003c53889af038e14cc4748795049e1bec01c81f2801f198c04983590af202ac29980ef00e216848e087950e360994129800f0a6e071c0598b37049e0b9c09d407180e2198c055810b0a6614dc0e3809319320a5448b80651d4d042e331809319320a5448b84890b86287a038c663015614cc29b81c701de148c04985790d1e270c070861900e2075c3cc855d06ca40ca007c67b0c361914303800e81df15e455580b30156198c0498537177e288c0de81c70276093c01cd04300720d2205fcab11ef502ae2e9866301de024c1ac867b0c36191429b86070552089489c8579015602fc74480cb1fda042a065cdbb0c8a3d1c06594e4817f198c1548dbb021a436405f410d8a6e089433d810b020b059c042858281df198c0498359020a1a5407780d90552160c17f410589c6170484240f786b2170c07780d90cf63dbc74482a905fe170466e80791eba475473e40ef885248d491b40bf96fe186c05ec0b3205d027618785d10c920e0a04dc4830499024e5bf80930136043c2c28b7c813716042ab8bf081332054412409381262d2404c858116ed026652e8b591ae2275c2bd8b7910b24e241888b668127024c52e8b771ae217b44eb40938b022d2203dc359001901c60eb80e1037607c2037c0fb04cd01b66858ca1024e33ba034c80519f9018603d80ef0f0637e2023d42d136e5072004c89d00c237343d1878f0fd60c1c0048e1b00d1002600480611b9a1e8c3c787eb060e011c16a801524b647fc3d3877700de01b403885c31ef227d404c406f80c2002402382d5002a01b4038889d1b9a1e8c3d3925b0f1e1ddc8ff86310fd60c1c41880690b86238c6e085190acd01a6038806f02423f42030c06900c2070c47d406980c2002403487a324b647fc31889010c22026a034c06100d2225c448800900d718b4407406980e201bc29490f10b2a24042ce859b106a0ffc46740619122002402382d5002a015e066801e808f0024023806900ae027403540578012024c0238877000e015c8ff80611209024e034800910ee024c0238877001247fc04e81bb00c2216a04ec009008e47fc0348877120201867fe806080d3011c0348008813715cc44b409991da37044714093800e011c035c86d0c2618c400440698ae601869d78896808f21dc02387bf0f4222446e6889c808f18243df877300da01c4030868b019a03cc035804700d222a2035c8390e0a01ac0378819036e08642ce889c80c30184304877300da01c4454868b019a03cc034c49d03322222030d17900c2206441c943710bd0186340877300da01c420b8197110a370444440579b62460c6e6402d8c022502004c8a3020a047c43b806100ae0024016807101e62064034809320220b5c84f409380d601bc14a80211072061c12781b7042a458a034c06d00e2024c7f7829500d23f62049c07100de024c9ad824f211d024e03890bb052a4054034c1870041018602b8009005a01b4038806b0f520b2c43b80f31152217c1568ff71e9637ec0a9815500e201bc3418ebb28ea2244506887f113a149425e8e3680af00b402b84d500c22064004814480c300b443b881901e601843958683049e30fc74487f480c301ac38292bf0355015e02b806902aa01840af8153227101a602b806100d21874035806f01263cfc0be890308e5024e04c809310bd02661568876812703cc0d6806b00de21dc01081871e6501a600488a880c3015c0168607249605c4253861d0409015e01680570b5601b403580931e5e01a4030409380c201b403580691e4a3cb428180f280d30f9c1df80d90b0a10a2030c6830b89015e036806f1fd603cc036806f180a00b407b8fe90a0a3f5a004c02d0c0e191430d867b017a513c004805726ca25c4030835124410186036806f1fc209fc7ed405780d23d74004802d017a015c602944f0c361914303806d00de018497e8e1b1fae024c96b8261226d024e037806d180a) (q (ReplayFast.packedGroup 6 0x36a038cca51972020c00585c119b208c402d813107d6177c03884fb09be106c65590a101a604940b58ccb07be05f2038c00b01ce3284011809f1986325430486070c1604847cd8933009e24bc03880db82ba012c04780a18c1219747f8404b8cba012c8bb409f801618242ef860b0bca039c23a80a11941020e00580230caa1714667836106ce331c07a8cc28017334c09886090c16098c1fa800b1c260bcc66a93e5028d002e6f0826300460da4719813107ea196c304865d0c16036c00c841b0106002c8c383bf196e15b46d781e7013e362a005c26300460da471980db1a5a170471c8231083e0e8406786090c0e38ac175858707be04c41fa85510ada1d2c6d7858d0016371c28a8e008107170404140db80460da4098826307ea016426a85df1ace170471c8d2d0462048c0b580db09f6137c8508e2b07be05fa06dc6090c0e182c497812101b60dc20adc0230c12182c199815a8107177c04180971bdd056e119836b06ca38220a3c56d023904e62b285868263177c2f28472823b04740988caf03d635ba098c1ed0a7d047665c8d7303d2364a087cd73019e019c0938d1281cb32e41b58dd28093079c67c403b8076330c0248cae807700f401d8d7c81c736ac56040a180a6329a030c08f0c8e0e3a020c4d700c1008e0118041169d008e2bc8022808f06143264041804615fc5a6804114ae15045a840098376185402381d704aa0ab400482fd28020284072872880130ab412a86150a46180490f91610fc21f8c3f481bf036a45e48e687210f361cbc2ac92a701c6260c16d82f1023a05ac00440e581c616bc2d6811d02bd024e36f888c808304e4020810f01ca024c25b803317d5039625980230c8e03941548d84821f155c01140418262043c02b80408263010409c8a03151209b409840418272008c020855715e504e652b81390c96008c2bf8b4d13a24e343c590fb0f3e008c259864b1f92191c5a88b49287a4e7a09cc04114ae04c6011857f169a3b743ca871b03720824259826b038e2b2c0988b31052635ec0f241319dba1e5438d944104a6008c0fe813b1f7a0804155812903a2187c4a5404180460774325821314ad008e5a98139008204c42ff80230a6e0b4c02287bf0f1222dc3f9404196a604e40a38b4d05a601143df878d0f42056c11a804114ca183c3f5816714fa02ac096853c82cf22f4022415b96a6051c72d8b4c828f033409cc147169a04e45a98b4d009a00320a3cb530bfe008c169804524b6056c0c187b30bba16645fb82d314ca01143df876322f2023c154816717ce1fe40a38df6830714dc31c812116a6059e00982d282b72d4c16980450f7e14dc2ff80230fe622ac3c441478896066a0a1c597003d04e602b800c818306eca308f04810f0b4c09082ec803f01340608087003d013e240804e820b23f43c440c181820aa41128091858a0aa404840c18bfe021c09080450f7e015c04c87890182276c06fc59913bd030604380c5016316745c6409998be031447e4091831e36ec86c8104810f013402287bf010e0b14274862309ce033426682a902ce08940608713010a4992043c0250bfe107494c8211119223343c4404d805e0052023c1750c92084a017c02f00f6021a017c0870da2021c066808700ae02640438139158600bc3408879008e041c0264047805e1a040438139158621e4322888d038a06740a3815b012244d405681a10b02021c2b980870272153408d802f232e3d0c1ce835719fa19c40588047051e0b842f18183028608b438480df02bd051e043802f1e861a04322888d01f215cc2c08047824204e40d880b101e6121c02340b1824227e44b040998c5a1212043c681058602c43a0802f0162021c0a48098810f0a9c3528087139d036e8a786348163188c058819f035a018c06d81490582051c8ed9409092d06b601788ad25d2473a058cbab01b602c405684eb19f906ae56a8a6116ee2dac4aa8613268d03b615380ed186d036e153822481633fb424b408b99064a749ba40838d0219d41d38496805f13b43118083005e4a0434086772676131c05884ad011502c61f98d9a8117131c00380db092e02147d880f915aa184c12a86310f7e45e432b8268810700bc04184c5228e177c402933a81074a0400380db149a184c47e802501e6113c3a78df5153d00be01280db2502001c47e802f141a10eca858f7b1ce2022c97383f30d2e03cc1cc866f0e9e098451f8b0702423c1a017d28101b610ec05884c7054e2054340802f136627241b783af101603e40438164805f4a0400380db0876542c1c980b1098e0a9c40a88fd004a1a04322888d06de0484405808715d200bc8e580830fb9065e9d18acc810747247384017838601ec041854d019a065c00b8014832f070c33e83ff0afe16040c8819717320334079897316c62d4c5b88b7d0b3610b423d8f92821b075c5284083821a0334041410d8afe01ec14d82ff0b0215fc154882702b2043203dc07b0385068e121938f0b7901ee95486450d1601ec42c88250b024cfc0d081a3281106a6116811e834725ac8ed89f0832321640214185855a0954397871b0d4e0b649d181e7229905a63218d3e80e306f403840c7819a19f400f84ae808706146dd8bd3173639a4066801f002a06142bf8c39284631bc06388731066010c42b40c782d2064418f80c68323) (ReplayFast.packedGroup 6 0x1dcc92d85ff0c26095413b80f302d2012c51a859d1919012e25a84d707f621bc4fe911112520ad41598bdb080605c40a2820f0dc6053424e849b0b1210bc1c440498fb2011e0038ad4807b38447aa4035a2ce000c01a84d3054e006c0038023038e1a2c33086df0202120439e40358e82006e003801b005e2e4200dc01b000e18b401e8047053e4dd40198e110f7a43ec0118333218a00d41b840478046006c8b3804f0006008c00d8e110f7a43ec3df8763007a001c3458035033230a45b48f67001100f6047803d09e229aa01ec62d053e352200dc003007a13341528007005e011c07c872511360aac6de87bb171a169c5c58e2d0442006c8e34047807a47fc3df9179022600e40038ad507964d5201ec007005e000c64692550d1a0a9426088f3175600246bf86a301de0e6c2858c348073001c530403580060a9c345851b1e22002601a8009166d00d60598034801f03cc090847b08a5002652e80350092003c5bf863f007a002401c80470b42208c2bc80828073002401e80350092003c5bf8039023614cc05091612802528c17e80d309fe05bc1f2823100b605f2004c0090966019a004c049006a003c5bf803d008e012c2cf863f00ce134c4618008809701242cf8035001e2dfc01e82ad04da0b5402584d30af23082023c63f0c0a011a033c0350092003c5bf803d055a09b416a804b9f920b2c08a403d806a00e47878ad080730124010803d030e00e403386050b42012c26881bd0b42458c692872c809713ec31f8121277500f602480f3006a15e40108039037a00d401e804b019e026c03640cf9dba3102025c7950e3627a4135403d807206f4a5587950e3619fa01cc021006a012c01c80330092033c5b485850046072401e40cf807200cc01a82a900ce18fc0108585004612240ed873d007a51d460740a184aa0ab422140518912008a01cc04b05aa00e450f8051004200d45108585004614cc0e384891ffd012e028804b004200d451084cd0b0a008c29981c700ca3a9c2418a13277e2892025c04b0046008401a82a9099a00cc89c873d09062d9a033c03516fe003c02440518afe00d2025c58500690126024803596fa00d45bf801f03222ddc01a8b7d16fe007c42c819100a2165c0254051806a2df45bf801f10b235c44eb403596fa014400a8b7d0142036c5be89d7019e019c5bb80f307fe108c01a40cf81b62df430780450f7e1e843c689d7025a18fc01980ce81b7036c4eb8b7d01430284a178a5c8143198c05040db8066000c72288f3002e036c5bb812116fa01143df876322f2183c31f8a5d01e62d9c0cd8eeb08fa03ac2ed853a81b7005c5be80450f7e18fc5bb80cf94ba2d640fa8b6680a32df406780db0aa2014429b80e5131601a2072c0cf01b6148c5be802f16fe183c03188eb27b1036e0728b7d019e001c02287bf0f1a00bc5bf863f01b6018c0d88db118d6308c03b81f51885036e06d8b7d019e001c02287bf0f421e340178b7f0c1e04b45bd40e581b62df40678007008a1efc3d0878d005e2dfc3078aab00ee1a2c54d8863124a0b44546812d14c9036e5be80cf00a3001c0178b7f008a1efc3c685370a6636c40288234819f2df401780a19e2a2dda016c59f0c7e25f411c802c813f104401140838012288a038c30f004501b62c2802280cf03345bb4051944a50bc633404b935e031455440498afe2dda01ec1bb049900ee0dc85e0806b3dcc2cd8a07002e307a005c7270efa05440a9805d04e1000e131800b02621354304865d0caa181c30580030af60ddc2e285a5006a0dfc91d8caf044202ec00f804a806b000c2f3865d0caa00d4171828d197900d600583770caa17142bd80050261000e005837700061b346f0800b0af6195419c81eb1b5d000e00583750c121974001803d006a00ec932806d038d00f600180e7001615ec70186550c12197401e86ab032601240e3833900ce01b4028926480db023c9c2406799fe07ac67c40498006002c1a586550b8a16942bd813109aa182432e86070092001489b87ef0346088405d804ba10e0292024c00301ce002c1ba81310cb633dc6898127198a34dc97a814f079d00f600583590c12182c033811b024e01b468d82b703da043a001c6550b8a002c1ba857b1c0604c41fa83590c121974303860b00060dfc91d8247009200ec11087590b7a1abc00f80bb021d000e073800b1c060d64304860b007a1d64357800300ce046c03682b70239012600583750af619542e2813107ea0d64304865d0c0e182c1bf923b048e3c9c11092e12a7e007c05d8d871b0635f201ec00b1c060d64025804900160d646ee8bc51bb1000e001803d1ba6383c6ce8e0d1a460f4c116812702be357a025cdd303d63672024c1eb1b4a2f146d4400b80960124005802300e20d941b6815b0836387a025c00b004601c41b586090c160124025841b0666348c0988d5f01ca170470c8231024e033c1fa85df09be428470683df03d6045c0f68d9d04da085c6be404b8caa012a024c00b004601c42ef86550bca11d4024804b8b8a03d46f640498bbe002c30586070bca008c038847501ce18244998f9b06d601241998d351a0a0364658815d00960282024c00b004601c42ef860b0bca04c423a83eb01ce0dac0418d0519fe330458a80491dad020e005802300e20dac305860701ce18244998f9b1962)))) (q (q (ReplayFast.packedGroup 6 0x2c600388fe8137001ca114099800e23d2049c0071681023e0038c18811b001c5074087800e2a5a040c007176101e60038c2c80ef001c5334075800e2a8a035c0071435018e003883280c3001c61e405f800e2e72027c00716c5013600389e0808b001c56d4035800e2dc2017c007158d00ae00389ca804b001c4dc401f800e2e6200ec2a709a6026a00dc00700ae322a00acd290b0d001e00d81c3003a17fc003804524b60054004801f009a16fc5ae401f803e0054003800900560094030806c804b011492d801d0bfe00bc2df80248057007400a8009000e007c344804913b600bc0e38a6101c606dc0498b6a802b001c022801f0c8e01b400a82a700560e84012c7bf003a17fc0178025020900ae00e801f0c8e01b400380450f7e1a242ff8a0d020a02047364015819e007a003c01f000e0c0c00a401f81e600ac00380450f7e007c02f81b1009e007400380450f7e45e453082650bb603ac01a404f803a17fc027405f8056001c02287bf003a17fc0278fbb003d00ae00f801d005603cc02f8d29011e473c2698419203a0f3c07c8015060e01143df8763235a2daa02fc02b003a17fc0318015008a1efc027c04f171a2d742cd8104809f0074668402b8036007c01580450f7e0aa400e85ff00520484082804f011e10640469264809f0074026c323171900d60198b6a805706c4154801d002a1a2c06d800905c6017c1558078803f00742ff801f024200ac00a80450f7e00bc082402b803e048400e801b0d16036c015802f00e900ae00e801b122200bc043401f803e001c0358014803f00742ff804524b603cc00f8fcb001200bc0b4401f808a1efc00e801b003e0e84015802f82562e32015c7bf003a006c48885ff0f12009600e803513b5007e00e89110bfe283466887888037006c0a180f28037007c42c801d004a00ac0588025003e007400d402b803e00ac1d0804d008a1efc00e85ff020a006c0268045005e007401aca61003a1f3459d402b89f6013402287bf003a17fc5068cd102090096021801e803b0094019801c804b0b4c02287bf0ec600d4011802b001213f4012925b0bfe09bc5ab402b806a008c012869d003a009415480cf00ee00d4011804f0a6e01143df802b066642b40f68ee480ef007401282a9019e00d4011804f008a1efc3c68f451f6e2d8201acd210242009401a8f731a1a007c21b40358b32167c0128b6080571e3471285470b3e2a2a012c01d239e007401282d3008a1efc07c87fb1ef9009616980450f7e1e843c6801d14ca08d42cc8525043d007601580df003a00ac01286bf05a601143de81130f421e342ff87890242278c4ef8817134a275430787eb1b6207d40b9830706120c4c4e98259032a31d2015c1131e022082012c62d00ee0094694802b02160312015c07702261e3401580df117e0462015c01d00ee0b4c02287bd21f6496c08985ff01be00ac01a8008805710d435f87a10bfe1e244f189df09522772012c1130132044c3c682d300ee14dc5068025023217fc022925b01da274a012c01d022603147808110803b0b4c022925b02261e3429b85ff003e134400e92bb250e00240128a0d0f1209bc4208f01103d0096039802b253246fc06283070fd620ba00ec2d3058a007c022925b02261e3429b85ff004a34a420e80c5003a277c2cc87eb02d20c1c00484d1013610d405b84f302ae0cba08cc7eb28650096169804524b6044c08c8537141a17fc04c85bf004904664e98f0114b1026629b80c5013203cc2e589d282271efc02282d28223044403b8a5921b6008c186938914c504463138a5902222a9418884bf098504467b984bf030103b618385bf1dd20022071c445003e124425b8074812b0d6442c85d301ee15c2042c30b004501e690780f280bf038c593405d80ba0a9c0f1405d8c9e017c08d86510c8e191402482a705aa218c17186a3234a03b45fe808f043a0e6c36c8749071a1bf43a381f72436486402e8e430221017e34d8647054e0b5403d8085022a028c8a4805f004601e42038ee10d9501e6153865100f236d40b2405f86fa1d3402f864704120e3411791d7012a0e6ca3f83d10716047a04ac6510c8e34a404792c126ba074a042c6510c8e193c10482d501da44ac3a48085011e08741c6839f24321a4c90d80950e8e31f408f83dd03ed012603d80b3099a044c15386530246021492a868d04120b5414f889b0232029c1e880490db2248c1c686fd073e034c0d44123899a1a6c0244113854e04fc5ee8d2100f6044c09180b510ba001a091c07b1a422f740898333024504960d88063171e06ec71341238dfe01b208ec68b0079045e345810f8552022a080c45d0fb903d61a3837b0045032e158855311b21a44381835d04f9009601280088007000c06540ef80063c4a073c00302ed039600186ee81b7000c0cc40cf8006130204dc0031329022e0018f108107000c601406d800623ca033c0030505016e00191148097000c68c404980061daa023c003193500f600186608073000c2fe403582d203ca00dc85913b5001e00a8035003600e400381aa8073000c0e0401b806a00e4003802300361234045894301f20eba00dc01b0072345c023401b800e00bc7e5803500364dd401e8b2716222724a40403d8046001c01c801b006a3f2c0049375009200bc01e87c70f0e1ef438e90fb0f7e) (q (ReplayFast.packedGroup 6 0x400640038c96141a000c01b00020b1400a800f0b0a15fc008867d141a134c0018097083e103c05783ad034a3a2492980f129fd000e00d800f0afe00545068585002219f400190b9230e0f22001c00f003615fc00081c70b0a008c30d80030b8619f41c8898f0c760a5401b8187034d006e007857f055208940488000802b00042e180f30006003c2bf85850046005400d867d00223a240108043030e009c02389a4804f003c2c28023002a000c00d867d0b8600442bf80271d12008430d8489008600ac25a8009086a13440dd94a70e5a1ff48b5404393b629840db818a8057061c0158043008f3ef453140439e021432015cc930da61432013c12114b62dac5b689d500563b7200dc00f0b0a008c2bf80110cfa1914154805b1f9221645e084b316ae2dac5b684950011005600785850046170c001857f088a0484079809d0cfa298430d84db1d120082007c0110b8603b4000800f00ae001c2918015088a048400d8047004d006e000800f003500560218001001e015c00380110092168400a806a8093003c0008057017600440768001001e015c02385c3000e010c291892b002a0482021c001001e015c00880ed018a013c0218047800e175403b804d02164f22021c001001e015c00880ed0b86001c29180bb125612f4079400f8b8619f4322801700b62164087800701d6003c5b4807503b6023a007c67d021e03ac322805b002e001c00880ed068a013a001c0030126052400040038166011c42c86450cfa016c2c2802300060c94154808b00122cd42168fc9096600442e18001008629dc53680d5001d010e021909309ea3a244b240438ece1e4459e8f0b1665000e0238859166a19f42c2857f0c8a3f24470805b0046186c2e18a751786010c23d830b0802438407b800312cd011e2e1857f0b0a00041448047167603cc52a818d1ab647043ca871b0f261da40118b3f04ca176c8498b3509a24efa023c0111679010e040857f175900f65368a93148e20fc4d5402b8f2a1c6c060401d861a008a001c4db16750006000861b017a000400e867d000603a492740038002161430d80110006008c00e857f0c8a19f4666802b012a1a3c01e813d08ea191401181c7020e012c23580ca807b0074000861b086622bc817402b81de0e5200ec0b30001006612a80448003004433e800117b239ec28e4001800217b400c400180320044076802b021a0074000402b803e188c00c801101da00f4015807f003b007414d403d802203b42948045002203b433e8619286e1c5c388879d0e3a456c15592af1b1d006602780190b02170c06e8019002e010c2c080350046007c3a880090032031c33e80da8033001c00c8031837601da00cc0070b3e0044076942700ee001c0e780448023170c33e85b51ef61f04008857300320afc2bd8023006215e40628007038e02ec664801f0012026ca3f85251b621e2c3c987950f3e1d4c38d803d061a0e0407f903f076e01dc106812f046d00f60cb8086806300642bc80048033004433e85b50ae600642bc80310b8a3dec2e1857b246a0364003801f270206c417f40318b8619f43228d8d0241006600885c3003205e42bc80b1000e4e0400f40198af600642bc80bb038e1f042da8e9f00461884322890700ca158c2b6822900ce17ac17b8101026d006633e80190b6a171200cc0110af202ec2bd87c1053609fc13d81c70c423dec2da85510b861914331923501862fcc00c8e9d20523ebc8228059047605ac3b080e5207d006600881c70af215ec05d829b0f8209fc7bd80190b8648d4061827b0546001c31085b50aa219140188cfb008e040c09a40318046198c0188ea1061a021c046813b010100c601881eb1f5900c602c802302d607ac81a902d04621d841af903111b20c04073401980460ccc06f903b205a07ac750401180221f0405f85b50b8619f432285c5081e107c2bc85731002001c00f86410b32149400c8d2b04460484013c0bb1255006633e85b50af215cc00380bf0b8a007c29286410af6170c32f802717ca026400c9275250e23040048063096a1732013c579058a1f04160829b048a15cc15481c7120d00463e080bf0b6a19f40398579011217145f283bf05820914120829b03f2007a002c04900ba1a2c02d800500220ff4019807b016a045c0048023000e007c3f587930ea61da40b0808f293a01e2008c68b000a01ec019805d00b60ccc2e2813901e9001600f80690af603b40028cfd082610940188027002201ec00382a501c6045c4c680090f32156c08c810c804f4aa40134031a552029c5d540058af60a9403d868b05aa08242d28123175609249268b55000a08a454a85bd07a20fdc8ee8cdb0066017401e815902aa00c40a080d700c208ac08f8cb503d639aa030c0070b26049480c4005975609249548005015202b424940058af6048c5d580050a2e1a2c9268291055601ec00385a5054a03b44c687990f4a1f9495489ff0b7200442ad81050226045c00490c7053a0182091d2a9082610944ff8baa8233044c216864300f6001c2bd80ed02ea0112089c029006901a620c8068822315ec0764007800e2e3a086c0070219042e0038c508213001c14b4105800e0422076c007172902ee00380ba816b001c05a40eb800e31ba071c0071271037e003892e819f001ca3840c5800e432205bc0071eb5) (ReplayFast.packedGroup 6 0x18fc1a28033005e2b32019c0270c2a00142918067003a01c40ec87990fc21564334833f09aa11bc45b803709ae03ca018c005003a148c0388c4e805f007400280710a4606ec0394005801e0012003c02703ae0ab40034005800a2982015c01d0091001e9a2866b0fc617647814005800229a4006801d004a013c0028019124a008c003802f135a2a840158edc805f001c00e800500322494011804f00e2269495b802b9db600ea003c00d003a001c0158a5a800f003452d84b7001100160008007005e00c4002402f801a14dc005804f003a009401793450fc21f8c3c6879b1e922a8403887eb14c900be0068a49005701c48608a64800f003429b800b004a001c090802b009e00fc9a28057136900ae4d18033149d001e29b800b000e22dc006864b003a0094055802f1d4a12fc0688a48800f003400e8025116e02ac213802f0c7e0074012800700fa44fa004c02b0011015e5d78f4880ab06ec03f91608017009400580271715002e02e802700aa002c2cc806300aa0174005859900fe2992005c60100ae046c30b80270c7e0204156807f109e00143e785f10cda327c38e823101a60f940b78133001647b42d8938103ce4534138825b244d001633184b300be04540024081804e012a02ec02700aa020402e8255004e40dc0314081804e01fc4da823f10421caa03fc2ad004e09540e781bb04a21c44050940107ca1c740b7823101a6002c81b85b080fb06e44da407b804a2c8202ac027004a2b5a013c5a7004e015456c4075992606dc0dc8a60800704ec7de8129000501a600c802080ab169c006801d003200840078a65171a2dbc291807101f6313a013c0270b4e2992013c02700aa075c0344055804e019c291863f03ae0b7c3c5805521a901ce35093a280ab003400e807100c1009e331805500f6003c104825504da01cc13287110e3a01d4013407b855a015412a8faa80ab095413685510cc6075c03c82ad2a021c7c39091790e5a4e8c16c81ed001e276c02f8eaf0552015203cc00f009901a612a82ad0c2a09cc070871e803301a400c405780ae006203bccb1007b03ec010400980120012018c03114d100be017803c802b00bc00a40059f92001203ac02f1ed901ce017818c80d71f9c0024069852a0012033c61d00090196341800480c700bc5e84061805e2cd202fc02f059501760178a7680af00bc14c4051805e2f3a027c02f14a901360178b3a809700bc59e4045800a00ac2bf8a1700123f2201cc01d008d00d600e80508067001431f814b0afe2932018c02f21322952017c0b3000900962bc8004803f01c40f7401d8b0a001200dc0fb00de01f200cd27f0009005e01181f2800f167c0034005801a0012003c01d1279001601a8077003e03ec11480770036001c00b8291003200040678121059a001401987b322aa018c132401f80ee000400b8005019e006c09082cd0066042200dc0cd002e00140e380bb054e133403040078002005c00280071e2a071a003c017000a00040188121007200bc012863f008a006c003814b0222007a01cc039008b005c00280628073005c6bd8039054e134c08e40399af200c4090801b002e0014019804f006a00e40264031802e03340188d7b010500e6003810b00b9007e03a80331f36027a00bc077002e007c0908039059a000401980cf006a03cc026864d0e36011402381b70096160400340458002033c92485db2881005e00f8121007200cc00080cf002e001c018804a803f00d403b80cd000e00e40008033008a1c5c3c8805f003e4ca40264045812603340038039000200cc02f801f009a06f402282650f2a0cf200fc0cd0c7e001c036801f0056149425b81bb12f90116385872f019a18fc00384fb037a4e8402580fb01fa12fc127816c8073024c01a8077008a015c02783110071015e18383ff27ae015a022c2cd00660114007800700e234840794045809a000406784bb0f121bd40318a3110c20114129824f28160aac14681d120a1018e00780ba80a7075c3354039802e001a019c01b000e166400f4029801a0482009c085008e236a006c033001a071c01c800d002600cc8b38001005220a415080b7059602ec823402981761b7a006c02900720032014c581007200a405d8039000e10cc70d94c7060e03e4031801e8073004c30e91670179004e009857f002600342c0801389a2019c449806714c2004c0338039038e01a436f403980ca00e42c286831a5630aa01cc4331c6201946ae805302ae00e441e82f90b0a019400980671c6203e43158433185600047378b8d00d211bc13584d50e2243ec5c893e1171501a60db89da807318ac01c406780ce14940348a64807300e4a7f82f3100d01a60338e3101f2019400985230a4a35741838cb10af228da033cd5d060e38c407c8c4f00ca18ac2c286831856357418d806722ce38c42bc843301e62494028873d1a56055c737847480cf019431588b70b0a3c22032ce31002603e470d8307003e001c05d80639a8e01da030c6df02390176188804a80b312fc024808508b5015e03880068007148c00180b880870fc4021404b8c0208f2018c031000d008e03280228093120c011404788f6008a021c491073500262638008806f10ec004402b8c8e0022013c61922b5004606680108037000478a40158c8a1ea2008cd21055d003e00081c2801b))) (q (ReplayFast.packedGroup 4 0x2bec00e80128037000c00d800118f5006e006800316d600e4006800316d6005c00c8005000e18140008009164e062412a80f9001a18645b5842d0c86048464685290f5e1d7c82b8a190eee058a00bc00d000a001c0018001001e008400b812100562dac63d818708fe008c00d402b801a082430a802700562da40c380350f020112015c02b001a0484037878301e6032400440178042003c0038003001a01b439e802b16d5001e0068003000a001c01880190002003c51a899b16d6014405280fb049e09ac38b8d41003a005a018c007000600140078001146a01442908b26800f003c018800315aa0014003806901f600cc0028003000e009c30a80370e561f8433484d500ea09ac38c876913b6093c61f80f31bce007402c8b5c806f00148bc826b036e324a019c00f00060132018c0270006001412a81d7134201e2017c255055a014a003c003001a003c5b54003801a00140178061006218fc0038003001a00bc01980370b3e2d5a01bc00d005e00c400280330c7e3c145ab84b9001100ce032800d005e00c40138005037600cc02d8b6f09b21ce4155837d014500ce006802f00c200c400280070c7e000e0068061159e275400c8003004100c60178030804700740114031801a00045b9402f805e0064002803d006100be000802f15ba) (q (ReplayFast.packedGroup 3 0x40028003000e002c0388011133a078400981fb123a00a44c98009005a011c020897e802701dc0024011801601c400280fb00220024001800519622772008c00501f6002c25b801e8017000c5c54007800a000c00c800719122cac12a90371921001e00c8005000e002c009801104aa50ec8b081e71341004e00c8005000e000c0dd8055002600a425f903908362bf2009c00327022ca2006c00d16d90046001807a800f00940258003800601e40078013002e0064003806b001201b400880430029004e00b8019000a001c001801b0c2a009c017800d00ca00245838b1709ae19a43f087630ee605ec1be801500b6) (ReplayFast.packedGroup 0 0xe800f004a0004001800c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35175 : (runProg 6 (evenMask 217) (s35175,get4 s35175 0) p35175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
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
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h68 h75 h78 h80 h84 h88 h90 h93 h107 h108 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35175 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4018,(R (R Z7412 u80 80) u88 88),(R u1 Z4 1)⟩,⟨(R Z1072 u117 117),Z5256,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2041,Z5697,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6586 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z270,(R (R Z4380 u29 29) u93 93),Z7613,Z270⟩,⟨Z1374,(R Z5356 u90 90),Z1374,Z1374⟩,⟨Z2256,(R Z5848 u117 117),Z2256,Z2256⟩,⟨(R u126 Z3294 126),(R (R Z6764 u68 68) u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4691,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u65 Z1703 65),Z5463,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z6128 u88 88),Z2459,Z2459⟩,⟨Z3521,(R Z6884 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),Z4857,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,(R (R Z5566 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6376,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3758,(R Z7103 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4216,(R Z7465 u80 80),(R u65 Z25 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5286,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u120 Z2073 120),Z5727,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3055 121),Z6636,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4414 u29 29) u93 93),(R (R (R Z7693 u28 28) u88 88) u108 108),(R u7 Z315 7)⟩,⟨(R Z1445 u84 84),(R Z5377 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2332,(R Z5958 u68 68),Z2332,Z2332⟩,⟨Z3328,(R Z6798 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z550,Z4783,Z550,Z550⟩,⟨Z1749,Z5494,Z1749,Z1749⟩,⟨Z2507,(R Z6200 u75 75),Z2507,Z2507⟩,⟨Z3575,(R Z6905 u75 75),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),Z4903,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z5591,Z1924,Z1924⟩,⟨(R u62 Z2790 62),Z6422,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3803,(R (R Z7189 u75 75) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4272 u90 90),(R Z7517 u88 88),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),Z5312,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5763,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6714 u68 68) u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4516,(R Z7740 u28 28),(R u71 Z333 71)⟩,⟨Z1588,(R Z5407 u90 90),Z1588,Z1588⟩,⟨(R u126 Z2377 126),(R Z5996 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,(R (R Z6819 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4806,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1771,(R (R Z5519 u29 29) u93 93),Z1771,Z1771⟩,⟨(R Z2583 u52 52),(R Z6256 u28 28),(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3651,Z6976,Z3651,Z3651⟩⟩,⟨⟨Z897,Z5212,Z897,Z897⟩,⟨Z1957,Z5630,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6468,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3860,(R (R Z7248 u28 28) u75 75),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4316 u29 29) u93 93),(R Z7568 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5334 u29 29) u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2183 u108 108),Z5818,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6741 u68 68),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4586,(R Z7808 u108 108),(R u1 Z392 1)⟩,⟨(R Z1655 u80 80),Z5433,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2432 107),(R Z6036 u75 75),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3445,(R Z6856 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4828,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1823,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1823,Z1823⟩,⟨(R u116 Z2642 116),(R Z6320 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3707,(R (R Z7049 u75 75) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5233 u29 29) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z5661,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),(R (R Z6518 u88 88) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3882,(R Z7333 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4034 u117 117),(R (R Z7419 u80 80) u108 108),(R u1 Z12 1)⟩,⟨Z1076,Z5261,Z1076,Z1076⟩,⟨(R Z2054 u56 56),(R Z5703 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6602,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z289,(R (R Z4391 u29 29) u93 93),(R Z7627 u108 108),Z289⟩,⟨(R Z1390 u75 75),(R Z5362 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2260,Z5856,Z2260,Z2260⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6779 u68 68) u80 80),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4768 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1720,Z5468,Z1720,Z1720⟩,⟨Z2472,Z6152,Z2472,Z2472⟩,⟨Z3531,Z6888,Z3531,Z3531⟩⟩,⟨⟨(R Z779 u14 14),(R Z4864 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1894,(R (R Z5571 u29 29) u93 93),Z1894,Z1894⟩,⟨Z2722,Z6384,Z2722,Z2722⟩,⟨Z3763,(R Z7121 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4228,(R Z7490 u88 88),(R u65 Z29 65)⟩,⟨Z1129,Z5292,Z1129,Z1129⟩,⟨Z2078,Z5732,Z2078,Z2078⟩,⟨(R u121 Z3059 121),Z6656,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4419 u29 29) u93 93),(R Z7705 u88 88),(R u71 Z320 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5391 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2342,(R Z5968 u68 68),Z2342,Z2342⟩,⟨Z3341,(R Z6805 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z557,(R Z4788 u90 90),Z557,Z557⟩,⟨Z1753,(R Z5499 u117 117),Z1753,Z1753⟩,⟨(R u57 Z2518 57),(R Z6212 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z6923,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z853 65),(R Z5196 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z5598,Z1928,Z1928⟩,⟨Z2837,Z6430,Z2837,Z2837⟩,⟨Z3821,(R (R (R Z7198 u75 75) u80 80) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4286 u90 90),(R Z7523 u28 28),(R u1 Z45 1)⟩,⟨(R u71 Z1175 71),(R Z5317 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2141,Z5768,Z2141,Z2141⟩,⟨(R u62 Z3181 62),(R (R Z6720 u68 68) u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4528,(R Z7747 u28 28),(R u7 Z337 7)⟩,⟨(R Z1600 u93 93),(R (R Z5418 u29 29) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2386 126),(R Z6004 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,(R (R Z6834 u68 68) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4813 u29 29) u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1791 u43 43),(R (R Z5524 u29 29) u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2589 116),Z6272,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3666,(R Z6992 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R Z913 u84 84),(R Z5218 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1971 u118 118),Z5636,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2938 57),(R Z6480 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3864,(R (R Z7256 u28 28) u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z194,Z4342,(R Z7588 u28 28),Z194⟩,⟨(R Z1312 u28 28),(R (R (R Z5339 u29 29) u90 90) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2188 u108 108),Z5827,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3232 u64 64),(R Z6745 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4630,Z7818,(R u1 Z404 1)⟩,⟨(R u1 Z1663 1),Z5444,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2437,Z6076,Z2437,Z2437⟩,⟨Z3471,(R Z6862 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),(R Z4834 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1831,(R (R Z5544 u29 29) u93 93),Z1831,Z1831⟩,⟨(R u116 Z2647 116),(R (R Z6336 u80 80) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3713,(R Z7077 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u20 Z973 20),Z5237,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2010 71),Z5670,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2954 121),(R Z6534 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3886,Z7338,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4191 u90 90),(R (R Z7447 u28 28) u80 80),(R u1 Z16 1)⟩,⟨Z1082,Z5267,Z1082,Z1082⟩,⟨Z2061,Z5710,Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z6612,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,(R (R Z4399 u29 29) u93 93),(R (R Z7639 u88 88) u108 108),Z296⟩,⟨Z1426,(R Z5367 u90 90),Z1426,Z1426⟩,⟨Z2295,(R Z5865 u117 117),Z2295,Z2295⟩,⟨Z3319,(R (R Z6785 u68 68) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z499,Z4772,Z499,Z499⟩,⟨Z1729,Z5482,Z1729,Z1729⟩,⟨Z2482,(R (R Z6176 u75 75) u80 80),Z2482,Z2482⟩,⟨Z3563,Z6892,Z3563,Z3563⟩⟩,⟨⟨Z783,Z4883,Z783,Z783⟩,⟨Z1899,(R (R Z5576 u29 29) u93 93),Z1899,Z1899⟩,⟨Z2740,Z6404,Z2740,Z2740⟩,⟨Z3780,(R (R Z7133 u28 28) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4246,Z7495,(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z5299 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2105 u43 43),(R Z5739 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6672,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4474,(R (R Z7714 u88 88) u108 108),(R u71 Z325 71)⟩,⟨Z1563,(R Z5396 u90 90),Z1563,Z1563⟩,⟨Z2347,(R Z5976 u68 68),Z2347,Z2347⟩,⟨Z3355,(R Z6810 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R Z572 u28 28),(R Z4793 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1758,(R (R Z5509 u29 29) u93 93),Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z6224 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z6931,Z3620,Z3620⟩⟩,⟨⟨Z864,(R Z5201 u90 90),Z864,Z864⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨(R Z2848 u56 56),(R Z6435 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3830,(R (R Z7211 u75 75) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4294 u90 90),(R Z7535 u108 108),(R u65 Z69 65)⟩,⟨(R Z1206 u56 56),(R Z5325 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2151,Z5774,Z2151,Z2151⟩,⟨(R u126 Z3198 126),(R (R Z6731 u68 68) u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4558,(R (R Z7759 u28 28) u108 108),(R u7 Z341 7)⟩,⟨Z1604,(R (R Z5423 u29 29) u93 93),Z1604,Z1604⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6012 u68 68),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3417,(R (R Z6841 u28 28) u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4818 u29 29) u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u107 Z1802 107),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2613,Z6292,Z2613,Z2613⟩,⟨Z3675,Z7026,Z3675,Z3675⟩⟩,⟨⟨Z917,(R (R Z5223 u29 29) u93 93),Z917,Z917⟩,⟨Z1977,(R Z5643 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2942 57),(R Z6500 u88 88),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3874,(R (R Z7274 u75 75) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4362,(R Z7592 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1362 u28 28),(R Z5344 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z5834 u117 117),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3257,(R (R Z6751 u68 68) u75 75),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z422 65),Z4654,(R Z7827 u108 108),(R u65 Z422 65)⟩,⟨(R u1 Z1674 1),Z5452,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2441,(R Z6104 u75 75),Z2441,Z2441⟩,⟨Z3501,(R Z6866 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z4843,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1844 u52 52),(R (R Z5549 u29 29) u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2665,Z6352,Z2665,Z2665⟩,⟨Z3733,(R Z7091 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5242,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5685,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),(R (R Z6555 u28 28) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3986 u90 90),(R (R Z7358 u28 28) u108 108),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4199 u29 29) u93 93),(R Z7458 u80 80),(R u65 Z20 65)⟩,⟨(R Z1101 u30 30),(R Z5273 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2068 120),Z5715,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3033 57),Z6626,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4404 u29 29) u93 93),(R Z7656 u108 108),(R u7 Z308 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5372 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2316,(R Z5910 u88 88),Z2316,Z2316⟩,⟨Z3323,(R (R Z6790 u68 68) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z519 u43 43),Z4777,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1740,Z5489,Z1740,Z1740⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6188 u75 75),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3569,Z6896,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z825 1),Z4892,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1920 u117 117),(R (R (R Z5582 u29 29) u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2777 62),(R Z6412 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3786,Z7164,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4259 u29 29) u90 90) u93 93),(R (R Z7512 u28 28) u88 88),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z5305,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z5748 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3115 116),(R Z6698 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4494,(R Z7734 u28 28),(R u71 Z329 71)⟩,⟨(R Z1579 u29 29),(R Z5401 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u62 Z2356 62),(R (R Z5986 u68 68) u88 88),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3375,(R (R Z6814 u68 68) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),Z4801,(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨Z1762,(R (R Z5514 u29 29) u93 93),Z1762,Z1762⟩,⟨Z2566,Z6240,Z2566,Z2566⟩,⟨Z3642,Z6964,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z877 20),(R Z5206 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1950,(R Z5613 u117 117),Z1950,Z1950⟩,⟨(R u120 Z2859 120),(R Z6452 u88 88),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3841,(R (R Z7223 u75 75) u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4310 u90 90),(R Z7548 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2161,(R Z5779 u117 117),Z2161,Z2161⟩,⟨(R u126 Z3203 126),(R Z6735 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4566,Z7788,(R u71 Z364 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5427 u29 29) u93 93) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2415,(R Z6026 u68 68),Z2415,Z2415⟩,⟨Z3427,(R (R Z6847 u28 28) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1818,(R (R Z5534 u29 29) u93 93),Z1818,Z1818⟩,⟨(R Z2634 u52 52),(R (R Z6308 u80 80) u88 88),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,(R Z7040 u75 75),Z3691,Z3691⟩⟩,⟨⟨Z943,(R (R Z5228 u29 29) u93 93),Z943,Z943⟩,⟨(R u7 Z1987 7),(R Z5649 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R Z6510 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3878,(R Z7301 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4374 u29 29) u93 93),Z7598,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1366 u28 28),(R Z5350 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5841,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3261,(R (R Z6757 u68 68) u75 75),Z3261,Z3261⟩⟩,⟨⟨Z440,Z4674,Z440,Z440⟩,⟨(R u65 Z1695 65),Z5457,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2451,Z6118,Z2451,Z2451⟩,⟨Z3512,(R Z6875 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),Z4849,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1856 116),(R (R Z5561 u29 29) u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6363 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3750,Z7099,Z3750,Z3750⟩⟩,⟨⟨Z1046,Z5247,Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z5691,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6576,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3998,Z7378,Z3998,Z3998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4022,(R (R Z7413 u28 28) u80 80),(R u1 Z5 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5257,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2048,(R Z5698 u117 117),Z2048,Z2048⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6588 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4382 u29 29) u93 93),(R Z7614 u108 108),(R u78 Z284 78)⟩,⟨Z1378,(R Z5357 u90 90),Z1378,Z1378⟩,⟨Z2257,(R Z5849 u117 117),Z2257,Z2257⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6767 u68 68),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z470,Z4702,Z470,Z470⟩,⟨(R u65 Z1704 65),Z5465,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z6136,Z2461,Z2461⟩,⟨Z3524,Z6885,Z3524,Z3524⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4860,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1885,(R (R Z5567 u29 29) u93 93),Z1885,Z1885⟩,⟨(R u116 Z2706 116),Z6378,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3759,Z7106,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4221,(R Z7469 u80 80),(R u65 Z26 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5287,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2074,(R Z5728 u117 117),Z2074,Z2074⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6638 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4415 u29 29) u93 93),(R (R Z7694 u28 28) u88 88),(R u7 Z317 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5380 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2334,(R Z5960 u68 68),Z2334,Z2334⟩,⟨Z3333,(R Z6799 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z551,(R Z4784 u90 90),Z551,Z551⟩,⟨Z1750,(R Z5495 u117 117),Z1750,Z1750⟩,⟨(R u57 Z2509 57),(R Z6202 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z6911 u75 75),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z847 65),(R Z5193 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,Z5592,Z1925,Z1925⟩,⟨(R u62 Z2792 62),Z6424,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3805,(R (R (R Z7191 u75 75) u80 80) u88 88),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4274 u90 90),(R (R Z7518 u88 88) u108 108),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R Z5764 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6716 u68 68) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z334,Z4521,(R Z7741 u28 28),Z334⟩,⟨Z1589,(R Z5411 u90 90),Z1589,Z1589⟩,⟨(R u126 Z2380 126),(R Z5998 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,(R (R (R Z6829 u28 28) u68 68) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z621 u14 14),Z4807,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1787 u43 43),(R (R Z5520 u29 29) u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2584 u52 52),Z6260,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3656,(R Z6978 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z909,Z5214,Z909,Z909⟩,⟨Z1961,Z5632,Z1961,Z1961⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6472,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z3861,(R (R Z7251 u28 28) u75 75),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,(R (R Z7578 u28 28) u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1296,(R (R (R Z5335 u29 29) u90 90) u93 93),Z1296,Z1296⟩,⟨(R Z2185 u108 108),Z5821,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3211,(R Z6742 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z396 1),Z4587,Z7809,(R u1 Z396 1)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5435,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u107 Z2433 107),(R Z6044 u80 80),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3446,(R Z6858 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z703 78),Z4830,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1825,(R (R Z5540 u29 29) u93 93),Z1825,Z1825⟩,⟨(R u116 Z2643 116),(R Z6324 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3708,(R Z7050 u75 75),Z3708,Z3708⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5234 u29 29) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z5662,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),(R (R Z6520 u88 88) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3883,Z7335,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4042,(R (R Z7437 u80 80) u88 88),(R u1 Z13 1)⟩,⟨Z1077,Z5262,Z1077,Z1077⟩,⟨(R Z2055 u56 56),(R Z5704 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6604,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4392 u29 29) u93 93),(R Z7629 u108 108),(R u78 Z290 78)⟩,⟨(R Z1391 u75 75),(R Z5363 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2261,(R Z5858 u117 117),Z2261,Z2261⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z6780 u68 68) u80 80),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z481,Z4769,Z481,Z481⟩,⟨Z1723,(R Z5469 u117 117),Z1723,Z1723⟩,⟨(R Z2475 u64 64),(R Z6154 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,Z6889,Z3534,Z3534⟩⟩,⟨⟨(R Z780 u14 14),Z4866,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1895,(R (R Z5572 u29 29) u93 93),Z1895,Z1895⟩,⟨Z2729,(R Z6386 u108 108),Z2729,Z2729⟩,⟨Z3775,(R Z7122 u88 88),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4230,(R Z7491 u28 28),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),(R Z5294 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z5734 u117 117),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6658 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4422,(R Z7707 u88 88),(R u71 Z321 71)⟩,⟨Z1553,(R Z5392 u90 90),Z1553,Z1553⟩,⟨Z2344,(R (R Z5970 u68 68) u80 80),Z2344,Z2344⟩,⟨Z3351,(R (R Z6807 u68 68) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z559,(R Z4789 u90 90),Z559,Z559⟩,⟨Z1755,Z5502,Z1755,Z1755⟩,⟨(R u121 Z2535 121),(R Z6216 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z6926,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),(R Z5197 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z5600,Z1931,Z1931⟩,⟨Z2839,Z6432,Z2839,Z2839⟩,⟨Z3823,(R (R Z7199 u75 75) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4288 u90 90),(R Z7524 u28 28),(R u65 Z66 65)⟩,⟨(R Z1177 u88 88),(R Z5320 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,(R Z5770 u117 117),Z2145,Z2145⟩,⟨(R u62 Z3191 62),(R Z6723 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4539 u117 117),(R (R Z7750 u28 28) u108 108),(R u7 Z338 7)⟩,⟨(R Z1601 u93 93),(R (R Z5419 u29 29) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2388 126),(R Z6006 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,(R (R (R Z6835 u68 68) u88 88) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4814 u29 29) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u107 Z1793 107),(R (R Z5525 u29 29) u93 93),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2590 116),Z6276,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3668,Z7003,Z3668,Z3668⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5220,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1974 u118 118),(R Z5639 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3866,(R Z7265 u75 75),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4346,(R Z7589 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5340 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),(R Z5828 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3233 u64 64),(R (R Z6748 u68 68) u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4632,Z7820,(R u1 Z405 1)⟩,⟨(R u1 Z1666 1),Z5447,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2438 107),Z6080,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3472,(R Z6863 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),Z4837,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1833,(R (R Z5545 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u116 Z2648 116),(R Z6340 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3715,(R (R Z7078 u80 80) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u20 Z976 20),Z5239,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2012 71),Z5671,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z6536 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3895,Z7340,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4192 u90 90),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u1 Z17 1)⟩,⟨Z1088,Z5269,Z1088,Z1088⟩,⟨(R u120 Z2062 120),Z5711,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3022 57),(R Z6614 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4400 u29 29) u93 93),(R Z7643 u28 28),(R u7 Z302 7)⟩,⟨Z1427,(R Z5368 u90 90),Z1427,Z1427⟩,⟨Z2297,(R Z5871 u117 117),Z2297,Z2297⟩,⟨Z3320,(R (R Z6786 u68 68) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z514,Z4773,Z514,Z514⟩,⟨Z1732,Z5483,Z1732,Z1732⟩,⟨Z2488,(R Z6178 u75 75),Z2488,Z2488⟩,⟨Z3564,Z6893,Z3564,Z3564⟩⟩,⟨⟨Z811,Z4884,Z811,Z811⟩,⟨Z1902,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1902,Z1902⟩,⟨Z2741,(R Z6406 u88 88),Z2741,Z2741⟩,⟨Z3782,Z7147,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R Z7497 u108 108),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5741,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6674 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4482,(R (R Z7727 u88 88) u108 108),(R u71 Z326 71)⟩,⟨Z1571,(R Z5397 u90 90),Z1571,Z1571⟩,⟨Z2348,(R Z5978 u68 68),Z2348,Z2348⟩,⟨Z3359,(R Z6811 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),(R Z4794 u90 90),(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨Z1759,(R (R Z5510 u29 29) u93 93),Z1759,Z1759⟩,⟨(R u121 Z2548 121),(R Z6232 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z6934 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z866 20),(R Z5202 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1942,Z5609,Z1942,Z1942⟩,⟨(R Z2850 u56 56),(R Z6436 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3833,(R (R Z7216 u75 75) u88 88),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4300 u90 90) u117 117),Z7539,(R u65 Z70 65)⟩,⟨Z1235,(R Z5326 u90 90),Z1235,Z1235⟩,⟨Z2157,(R Z5775 u117 117),Z2157,Z2157⟩,⟨(R u126 Z3199 126),(R Z6732 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4559,(R Z7762 u28 28),(R u7 Z342 7)⟩,⟨(R Z1605 u93 93),(R (R Z5424 u29 29) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z6014 u68 68) u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3422,(R (R Z6842 u28 28) u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4819 u29 29) u93 93),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u107 Z1805 107),(R (R Z5530 u29 29) u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2625,(R Z6296 u80 80),Z2625,Z2625⟩,⟨Z3677,(R Z7037 u75 75),Z3677,Z3677⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5224 u29 29) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1981 7),Z5645,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2943 57),(R Z6502 u88 88),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3875,(R Z7275 u75 75),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4364,(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5345 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z5837,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3258,(R (R (R Z6753 u68 68) u75 75) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z430 65),Z4666,Z7834,(R u65 Z430 65)⟩,⟨(R u65 Z1689 65),Z5453,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2443,Z6108,Z2443,Z2443⟩,⟨Z3503,(R (R Z6870 u68 68) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z4845 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1845,(R (R Z5550 u29 29) u93 93),Z1845,Z1845⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6358 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3735,Z7095,Z3735,Z3735⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5243 u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z5686,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),(R (R Z6556 u28 28) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3990,(R Z7359 u28 28),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4200 u29 29) u93 93),(R Z7461 u80 80),(R u65 Z21 65)⟩,⟨(R Z1102 u30 30),Z5275,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2070 120),Z5716,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3045 121),Z6628,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4406 u29 29) u93 93) u117 117),(R (R Z7688 u28 28) u88 88),(R u7 Z309 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5374 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2318,Z5922,Z2318,Z2318⟩,⟨Z3324,(R Z6793 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z546,Z4778,Z546,Z546⟩,⟨Z1743,(R Z5490 u117 117),Z1743,Z1743⟩,⟨(R Z2504 u80 80),(R (R Z6190 u75 75) u88 88),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3570,(R Z6897 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z827 1),Z4893,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1921 u117 117),(R (R (R Z5583 u29 29) u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2780 62),Z6416,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3787,(R Z7167 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4263 u90 90),(R Z7514 u88 88),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),Z5306,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5749 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3120 u108 108),(R Z6700 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4498 u117 117),(R Z7735 u28 28),(R u71 Z330 71)⟩,⟨Z1584,(R Z5402 u90 90),Z1584,Z1584⟩,⟨(R u62 Z2360 62),(R (R Z5988 u68 68) u88 88),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,(R Z6815 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R (R (R (R Z597 u68 68) u75 75) u80 80) u108 108),Z4802,(R (R (R (R Z597 u68 68) u75 75) u80 80) u108 108),(R (R (R (R Z597 u68 68) u75 75) u80 80) u108 108)⟩,⟨Z1763,(R (R Z5515 u29 29) u93 93),Z1763,Z1763⟩,⟨Z2579,Z6244,Z2579,Z2579⟩,⟨Z3644,Z6965,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z879 20),(R Z5207 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1951,Z5615,Z1951,Z1951⟩,⟨(R u120 Z2860 120),(R Z6456 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3854,(R (R Z7234 u75 75) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4311 u90 90),(R Z7557 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2162,Z5782,Z2162,Z2162⟩,⟨(R u126 Z3205 126),(R (R Z6737 u68 68) u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),Z4570,Z7798,(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5429 u29 29) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2417,(R Z6028 u68 68),Z2417,Z2417⟩,⟨Z3430,(R Z6849 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z4824 u29 29) u93 93),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1819,(R (R Z5535 u29 29) u93 93),Z1819,Z1819⟩,⟨(R Z2635 u52 52),(R (R Z6312 u28 28) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3692,(R (R Z7042 u75 75) u88 88),Z3692,Z3692⟩⟩,⟨⟨Z958,(R (R Z5229 u29 29) u93 93),Z958,Z958⟩,⟨(R u7 Z1990 7),Z5652,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z6512 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3879,Z7320,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4375 u29 29) u93 93),Z7605,Z247⟩,⟨Z1368,(R Z5352 u90 90),Z1368,Z1368⟩,⟨Z2253,Z5842,Z2253,Z2253⟩,⟨(R u126 Z3291 126),(R (R Z6759 u68 68) u75 75),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z456,(R Z4679 u117 117),Z456,Z456⟩,⟨(R u65 Z1698 65),Z5458,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,⟨Z3515,(R (R Z6878 u68 68) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z725 7),Z4852,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R (R Z5562 u29 29) u93 93) u117 117),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6364 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3753,Z7100,Z3753,Z3753⟩⟩,⟨⟨(R Z1047 u29 29),Z5248,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2024,Z5692,Z2024,Z2024⟩,⟨(R u121 Z2963 121),Z6577,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4002,(R Z7398 u80 80),Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4026,(R Z7416 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5258,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2052,Z5700,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6592,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4383 u29 29) u93 93),(R Z7619 u108 108),(R u78 Z287 78)⟩,⟨(R Z1388 u75 75),(R Z5358 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2258,Z5852,Z2258,Z2258⟩,⟨(R u126 Z3302 126),(R (R Z6775 u68 68) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4719 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1706,Z5466,Z1706,Z1706⟩,⟨Z2463,Z6138,Z2463,Z2463⟩,⟨Z3528,(R Z6886 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z775,Z4861,Z775,Z775⟩,⟨Z1888,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1888,Z1888⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6380,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3760,(R Z7107 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4222,(R (R Z7470 u80 80) u108 108),(R u65 Z27 65)⟩,⟨(R Z1127 u118 118),(R Z5288 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2075 120),Z5730,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3057 121),Z6644,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4416 u29 29) u93 93),(R (R Z7696 u28 28) u88 88),(R u71 Z318 71)⟩,⟨(R u126 Z1541 126),(R Z5381 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,(R (R Z5962 u68 68) u75 75),Z2336,Z2336⟩,⟨Z3337,(R Z6801 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z553,(R (R (R Z4785 u29 29) u90 90) u93 93),Z553,Z553⟩,⟨Z1751,Z5497,Z1751,Z1751⟩,⟨(R u57 Z2512 57),(R Z6206 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,(R Z6917 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1926,Z5593,Z1926,Z1926⟩,⟨Z2825,Z6426,Z2825,Z2825⟩,⟨Z3806,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4282 u90 90),(R Z7521 u88 88),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),(R Z5314 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6717 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4523,(R (R Z7744 u28 28) u108 108),(R u7 Z335 7)⟩,⟨Z1597,(R (R Z5414 u90 90) u117 117),Z1597,Z1597⟩,⟨(R u126 Z2382 126),(R Z6000 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,(R (R Z6831 u68 68) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4809 u117 117),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1788,(R (R Z5521 u29 29) u93 93),Z1788,Z1788⟩,⟨Z2585,Z6264,Z2585,Z2585⟩,⟨Z3658,(R Z6985 u88 88),Z3658,Z3658⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5215,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1963,Z5633,Z1963,Z1963⟩,⟨(R u120 (R (R Z2928 u88 88) u118 118) 120),Z6476,(R u120 (R (R Z2928 u88 88) u118 118) 120),(R u120 (R (R Z2928 u88 88) u118 118) 120)⟩,⟨Z3862,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4330,(R Z7581 u88 88),(R u20 Z161 20)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2186 u108 108),Z5822,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3230,(R Z6743 u68 68),Z3230,Z3230⟩⟩,⟨⟨(R u1 Z398 1),Z4624,(R Z7812 u108 108),(R u1 Z398 1)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5436,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u107 Z2434 107),Z6052,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,(R (R Z6859 u68 68) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4831,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1827,(R (R Z5541 u29 29) u93 93),Z1827,Z1827⟩,⟨(R u116 Z2645 116),(R Z6328 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3710,(R (R Z7071 u80 80) u88 88),Z3710,Z3710⟩⟩,⟨⟨Z969,Z5235,Z969,Z969⟩,⟨(R u7 Z1997 7),Z5666,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),(R Z6524 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3884,Z7336,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4046,(R (R (R Z7440 u80 80) u88 88) u108 108),(R u1 Z14 1)⟩,⟨Z1079,(R Z5264 u117 117),Z1079,Z1079⟩,⟨Z2058,Z5707,Z2058,Z2058⟩,⟨Z3018,Z6606,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4394 u29 29) u93 93),(R (R Z7633 u28 28) u88 88),(R u78 Z291 78)⟩,⟨(R Z1392 u75 75),(R Z5365 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2262,(R Z5859 u117 117),Z2262,Z2262⟩,⟨(R u126 Z3306 126),(R (R (R Z6782 u68 68) u80 80) u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4770 u29 29) u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1724,Z5471,Z1724,Z1724⟩,⟨(R Z2477 u64 64),Z6168,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3546,(R Z6890 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R Z781 u14 14),Z4876,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1897,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1897,Z1897⟩,⟨Z2735,Z6392,Z2735,Z2735⟩,⟨Z3776,(R Z7127 u88 88),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4238 u117 117),Z7493,(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5736,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z6660 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),Z4430,(R (R Z7708 u88 88) u108 108),(R u71 Z322 71)⟩,⟨Z1560,(R (R Z5393 u90 90) u117 117),Z1560,Z1560⟩,⟨Z2345,(R (R Z5972 u68 68) u80 80),Z2345,Z2345⟩,⟨Z3352,(R (R Z6808 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4791 u90 90),Z561,Z561⟩,⟨Z1756,(R Z5505 u117 117),Z1756,Z1756⟩,⟨(R u121 Z2541 121),(R (R Z6218 u75 75) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R Z6928 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),(R Z5198 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1933,Z5602,Z1933,Z1933⟩,⟨Z2842,(R Z6433 u108 108),Z2842,Z2842⟩,⟨Z3824,(R Z7202 u75 75),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4291 u90 90),(R (R Z7527 u28 28) u108 108),(R u65 Z67 65)⟩,⟨(R u20 Z1187 20),(R Z5321 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2147,Z5772,Z2147,Z2147⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6724 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4540 u117 117),(R Z7753 u28 28),(R u7 Z339 7)⟩,⟨(R Z1602 u93 93),(R (R Z5420 u29 29) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6008 u68 68),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3413,(R (R Z6838 u68 68) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4815 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u107 Z1796 107),(R (R Z5526 u29 29) u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2602 116),(R Z6280 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3670,Z7016,Z3670,Z3670⟩⟩,⟨⟨(R Z915 u90 90),Z5221,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1975 u118 118),Z5641,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2940 57),Z6492,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3868,(R Z7267 u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4347,(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R Z5341 u90 90),Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z5831,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3234 u64 64),(R (R (R Z6749 u68 68) u75 75) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4647,(R Z7823 u108 108),(R u65 Z418 65)⟩,⟨(R u1 Z1668 1),Z5448,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2439 107),Z6092,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3475,(R Z6864 u68 68),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z713 7),Z4838,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1836,(R (R Z5546 u29 29) u93 93),Z1836,Z1836⟩,⟨(R u116 Z2649 116),(R Z6348 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3725,(R Z7079 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R u20 Z982 20),Z5240,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2013 71),Z5681,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R Z6544 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3967,(R Z7353 u28 28),Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4196,(R Z7455 u80 80),(R u1 Z18 1)⟩,⟨(R Z1097 u30 30),Z5270,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2064 120),Z5712,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3029 57),(R Z6616 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4402 u29 29) u93 93),(R (R Z7648 u28 28) u108 108),(R u7 Z304 7)⟩,⟨Z1430,(R (R Z5369 u90 90) u117 117),Z1430,Z1430⟩,⟨Z2300,(R Z5875 u68 68),Z2300,Z2300⟩,⟨Z3321,(R (R Z6788 u68 68) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z515 u43 43),Z4774,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1734,Z5487,Z1734,Z1734⟩,⟨(R Z2501 u108 108),(R Z6180 u75 75),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3566,Z6894,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z817 1),(R Z4885 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1908,(R (R Z5579 u29 29) u93 93),Z1908,Z1908⟩,⟨Z2744,(R Z6408 u88 88),Z2744,Z2744⟩,⟨Z3783,(R Z7148 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z35,Z4251,Z7500,Z35⟩,⟨(R u7 Z1143 7),Z5302,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z5742,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6680,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4486,(R (R Z7729 u88 88) u108 108),(R u71 Z327 71)⟩,⟨Z1572,(R Z5398 u90 90),Z1572,Z1572⟩,⟨(R u62 Z2351 62),(R Z5980 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,(R Z6812 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R (R (R (R Z594 u68 68) u75 75) u80 80) u108 108),(R Z4798 u90 90),(R (R (R (R Z594 u68 68) u75 75) u80 80) u108 108),(R (R (R (R Z594 u68 68) u75 75) u80 80) u108 108)⟩,⟨Z1760,(R (R Z5511 u29 29) u93 93),Z1760,Z1760⟩,⟨(R Z2556 u117 117),(R Z6236 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3635,(R Z6955 u108 108),Z3635,Z3635⟩⟩,⟨⟨Z873,(R Z5203 u90 90),Z873,Z873⟩,⟨Z1945,Z5610,Z1945,Z1945⟩,⟨(R u120 Z2856 120),Z6440,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3835,(R (R Z7217 u28 28) u75 75),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4306 u90 90),(R Z7542 u108 108),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2159,Z5777,Z2159,Z2159⟩,⟨(R u126 Z3200 126),(R (R Z6733 u68 68) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4560,(R (R Z7763 u28 28) u108 108),(R u7 Z343 7)⟩,⟨Z1606,(R (R Z5425 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2401,(R (R Z6016 u68 68) u108 108),Z2401,Z2401⟩,⟨Z3424,(R (R (R Z6844 u28 28) u68 68) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4820 u29 29) u93 93),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u107 Z1808 107),(R (R Z5531 u29 29) u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2630,(R Z6300 u80 80),Z2630,Z2630⟩,⟨Z3689,(R (R Z7038 u75 75) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5225 u29 29) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1984 7),Z5646,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),(R Z6506 u88 88),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3876,(R Z7294 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4370 u29 29) u93 93),(R Z7594 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5346 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z5838,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3259,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z431 65),Z4668,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),Z5454,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2444 107),(R Z6112 u80 80),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3509,(R Z6871 u68 68),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z720 7),Z4847,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1847 116),(R (R Z5559 u29 29) u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2694 116),(R Z6360 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3737,(R Z7096 u88 88),Z3737,Z3737⟩⟩,⟨⟨Z1023,Z5245,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z5687,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),(R Z6560 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3995 u29 29) u93 93),(R Z7361 u28 28),(R (R Z3995 u29 29) u93 93),(R (R Z3995 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4206,(R Z7463 u80 80),(R u65 Z22 65)⟩,⟨Z1108,Z5276,Z1108,Z1108⟩,⟨Z2071,Z5725,Z2071,Z2071⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6632,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4407 u29 29) u93 93) u117 117),(R (R Z7690 u28 28) u88 88),(R u7 Z310 7)⟩,⟨(R Z1443 u90 90),(R Z5375 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2319,Z5926,Z2319,Z2319⟩,⟨Z3325,(R (R Z6795 u68 68) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z547,Z4779,Z547,Z547⟩,⟨Z1744,Z5492,Z1744,Z1744⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6192 u75 75) u88 88),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3572,Z6898,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z840 65),Z4897,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u117 117),(R (R Z5586 u29 29) u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2781 62),Z6418,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3789,(R Z7175 u75 75),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4266 u90 90),(R Z7515 u88 88),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),(R Z5308 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5752,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3124,Z6708,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z331 71),Z4506,(R Z7736 u28 28),(R u71 Z331 71)⟩,⟨Z1585,(R Z5403 u90 90),Z1585,Z1585⟩,⟨(R u62 Z2362 62),(R (R Z5990 u28 28) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,(R Z6817 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z598 u68 68) u80 80) u108 108),Z4803,(R (R (R Z598 u68 68) u80 80) u108 108),(R (R (R Z598 u68 68) u80 80) u108 108)⟩,⟨Z1764,(R (R Z5516 u29 29) u93 93),Z1764,Z1764⟩,⟨(R Z2581 u52 52),Z6248,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3645,(R Z6972 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z882,(R (R Z5208 u29 29) u93 93),Z882,Z882⟩,⟨Z1952,Z5625,Z1952,Z1952⟩,⟨(R Z2877 u117 117),Z6460,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3858,(R (R Z7241 u75 75) u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4314 u29 29) u93 93),(R Z7561 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z5785 u117 117),Z2171,Z2171⟩,⟨(R u126 Z3206 126),(R (R Z6738 u28 28) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R Z4575 u117 117),(R Z7799 u108 108),Z387⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5430 u29 29) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6030,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3433,(R (R Z6852 u68 68) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z4825 u29 29) u93 93),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1820,(R (R Z5536 u29 29) u93 93),Z1820,Z1820⟩,⟨(R Z2637 u52 52),(R Z6316 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,(R (R Z7043 u28 28) u75 75),Z3696,Z3696⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5230 u29 29) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z5657,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),(R Z6514 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3880,(R Z7322 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4378 u29 29) u93 93),Z7607,(R Z268 u14 14)⟩,⟨Z1369,(R Z5353 u90 90),Z1369,Z1369⟩,⟨Z2254,Z5845,Z2254,Z2254⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R (R Z6760 u68 68) u75 75) u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z460,Z4686,Z460,Z460⟩,⟨(R u65 Z1700 65),Z5459,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2455,Z6124,Z2455,Z2455⟩,⟨Z3517,(R (R Z6880 u68 68) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),Z4853,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R (R Z5564 u29 29) u93 93),Z1871,Z1871⟩,⟨(R u116 Z2700 116),Z6370,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3756,Z7101,Z3756,Z3756⟩⟩,⟨⟨(R Z1049 u29 29),Z5251,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2030,(R Z5694 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2964 121),Z6580,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4006,(R (R Z7400 u80 80) u88 88),Z4006,Z4006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4030,(R Z7418 u80 80),(R u1 Z11 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5260,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),Z5701,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6600,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4384 u29 29) u93 93),(R Z7623 u108 108),(R u78 Z288 78)⟩,⟨Z1389,(R Z5361 u90 90),Z1389,Z1389⟩,⟨Z2259,Z5855,Z2259,Z2259⟩,⟨(R u126 Z3303 126),(R Z6776 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4730,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨Z2467,Z6148,Z2467,Z2467⟩,⟨Z3530,Z6887,Z3530,Z3530⟩⟩,⟨⟨Z777,Z4862,Z777,Z777⟩,⟨Z1893,(R (R Z5570 u29 29) u93 93),Z1893,Z1893⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6382,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3762,(R Z7120 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4224,(R (R Z7479 u80 80) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5291,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u120 Z2076 120),Z5731,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6652,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4418 u29 29) u93 93),(R (R Z7701 u88 88) u108 108),(R u71 Z319 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5390 u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2339,(R (R Z5964 u68 68) u75 75),Z2339,Z2339⟩,⟨Z3339,(R (R Z6802 u68 68) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z555,(R Z4787 u90 90),Z555,Z555⟩,⟨Z1752,Z5498,Z1752,Z1752⟩,⟨(R u57 Z2515 57),(R Z6208 u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,Z6920,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R Z5195 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1927,Z5596,Z1927,Z1927⟩,⟨Z2836,Z6428,Z2836,Z2836⟩,⟨Z3808,(R (R Z7197 u75 75) u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4284 u90 90),(R Z7522 u28 28),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),(R Z5316 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2140,Z5767,Z2140,Z2140⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6718 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4524,(R Z7745 u28 28),(R u7 Z336 7)⟩,⟨Z1598,(R Z5417 u90 90),Z1598,Z1598⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6002 u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3388,(R (R Z6832 u68 68) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R Z625 u29 29),Z4812,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1790 u43 43),(R (R Z5522 u29 29) u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2586 u52 52),Z6268,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3663,(R (R Z6988 u88 88) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5216,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1965,(R Z5634 u117 117),Z1965,Z1965⟩,⟨(R u57 Z2936 57),(R Z6478 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3863,(R (R Z7254 u28 28) u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z163,Z4338,(R (R Z7584 u88 88) u108 108),Z163⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5338 u29 29) u90 90) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2187,(R Z5824 u117 117),Z2187,Z2187⟩,⟨Z3231,(R (R Z6744 u68 68) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z402 1),Z4627,(R Z7814 u108 108),(R u1 Z402 1)⟩,⟨Z1659,Z5437,Z1659,Z1659⟩,⟨Z2435,Z6056,Z2435,Z2435⟩,⟨Z3470,(R Z6860 u68 68),Z3470,Z3470⟩⟩,⟨⟨Z705,Z4832,Z705,Z705⟩,⟨Z1829,(R (R Z5543 u29 29) u93 93),Z1829,Z1829⟩,⟨(R u116 Z2646 116),(R (R Z6334 u80 80) u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3712,(R (R Z7072 u28 28) u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z971 20),Z5236,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2007 71),(R Z5668 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),(R Z6532 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3885,Z7337,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4190 u90 90),(R (R Z7444 u28 28) u80 80),(R u1 Z15 1)⟩,⟨Z1080,Z5266,Z1080,Z1080⟩,⟨(R u120 Z2059 120),Z5709,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3019 57),Z6610,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4396 u29 29) u93 93),(R Z7637 u88 88),(R u78 Z293 78)⟩,⟨(R Z1393 u75 75),(R Z5366 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2264 u43 43),Z5862,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3318,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z490 u90 90),Z4771,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1726,Z5472,Z1726,Z1726⟩,⟨(R Z2480 u64 64),(R Z6172 u75 75),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3550,(R Z6891 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z782 u14 14),Z4877,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1898,(R (R Z5575 u29 29) u93 93),Z1898,Z1898⟩,⟨Z2738,Z6400,Z2738,Z2738⟩,⟨Z3778,(R Z7130 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4240 u117 117),Z7494,(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z5297,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z5737,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6664,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4470,(R Z7713 u88 88),(R u71 Z324 71)⟩,⟨Z1562,(R Z5395 u90 90),Z1562,Z1562⟩,⟨Z2346,(R Z5974 u68 68),Z2346,Z2346⟩,⟨Z3353,(R Z6809 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z564,(R Z4792 u90 90),Z564,Z564⟩,⟨Z1757,Z5508,Z1757,Z1757⟩,⟨(R u121 Z2542 121),(R (R Z6220 u75 75) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z6929,Z3619,Z3619⟩⟩,⟨⟨Z859,(R Z5200 u90 90),Z859,Z859⟩,⟨Z1936,(R Z5604 u117 117),Z1936,Z1936⟩,⟨Z2843,(R Z6434 u108 108),Z2843,Z2843⟩,⟨Z3825,(R (R Z7204 u75 75) u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4293 u90 90),(R Z7530 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z1193 20),(R Z5322 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2149,Z5773,Z2149,Z2149⟩,⟨(R u126 Z3195 126),(R (R Z6727 u68 68) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4551,(R (R Z7755 u28 28) u108 108),(R u7 Z340 7)⟩,⟨(R Z1603 u93 93),(R (R Z5421 u29 29) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2391 126),(R Z6010 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,(R (R Z6839 u28 28) u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4816 u29 29) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u107 Z1799 107),(R (R Z5527 u29 29) u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2611 u118 118),Z6284,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3672,Z7024,Z3672,Z3672⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5222 u29 29) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1976 u118 118),Z5642,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2941 57),(R (R Z6496 u28 28) u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3873,(R Z7273 u75 75),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4350,(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R Z5342 u90 90),Z1358,Z1358⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5833 u117 117),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3255,(R (R Z6750 u68 68) u75 75),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z421 65),Z4650,Z7824,(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),(R Z5450 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2440 107),(R Z6102 u75 75),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3500,(R (R Z6865 u68 68) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),Z4842,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1839 u52 52),(R (R (R Z5547 u29 29) u93 93) u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2658,Z6350,Z2658,Z2658⟩,⟨Z3729,Z7090,Z3729,Z3729⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5241,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R Z5683 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3982,(R Z7356 u28 28),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4197 u29 29) u93 93),(R Z7456 u80 80),(R u65 Z19 65)⟩,⟨(R Z1098 u30 30),Z5271,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2067,(R Z5713 u117 117),Z2067,Z2067⟩,⟨(R u57 Z3031 57),Z6620,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4403 u29 29) u93 93),(R Z7651 u28 28),(R u7 Z305 7)⟩,⟨Z1439,(R Z5371 u90 90),Z1439,Z1439⟩,⟨Z2310,Z5898,Z2310,Z2310⟩,⟨Z3322,(R (R (R Z6789 u68 68) u80 80) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z518 u43 43),Z4776,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1735,Z5488,Z1735,Z1735⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6184 u75 75),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3568,Z6895,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),Z4887,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R (R Z5580 u29 29) u93 93),Z1919,Z1919⟩,⟨Z2745,(R Z6410 u28 28),Z2745,Z2745⟩,⟨Z3784,Z7158,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4254 u90 90),(R Z7508 u108 108),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R Z5303 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z5746,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3106 116),Z6688,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4490,(R Z7733 u28 28),(R u71 Z328 71)⟩,⟨(R Z1577 u29 29),(R (R Z5399 u90 90) u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u62 Z2354 62),(R Z5984 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3373,(R Z6813 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R (R Z4799 u29 29) u93 93),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1761,(R (R Z5513 u29 29) u93 93),Z1761,Z1761⟩,⟨Z2560,Z6238,Z2560,Z2560⟩,⟨Z3641,(R Z6961 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5204 u90 90) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1949,Z5611,Z1949,Z1949⟩,⟨(R u120 Z2857 120),Z6448,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3840,(R Z7220 u75 75),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z88,(R Z4308 u90 90),Z7547,Z88⟩,⟨(R u57 Z1244 57),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2160,Z5778,Z2160,Z2160⟩,⟨(R u126 Z3202 126),(R Z6734 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4562,(R (R Z7765 u28 28) u108 108),(R u7 Z344 7)⟩,⟨Z1614,(R (R Z5426 u29 29) u93 93),Z1614,Z1614⟩,⟨Z2404,(R Z6020 u68 68),Z2404,Z2404⟩,⟨Z3425,(R (R Z6845 u28 28) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4821 u29 29) u93 93),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1814,(R (R Z5532 u29 29) u93 93),Z1814,Z1814⟩,⟨Z2632,(R Z6304 u80 80),Z2632,Z2632⟩,⟨Z3690,(R Z7039 u75 75),Z3690,Z3690⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5227 u29 29) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1986 7),(R Z5648 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R Z6508 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3877,(R Z7295 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4371 u29 29) u93 93),(R Z7596 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1365 u28 28),(R Z5347 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z5839 u117 117),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3260,(R (R Z6756 u68 68) u75 75),Z3260,Z3260⟩⟩,⟨⟨(R Z436 u75 75),Z4670,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u65 Z1694 65),Z5456,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2446 107),Z6114,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3510,(R (R Z6874 u68 68) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z722 7),Z4848,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1850 116),(R (R Z5560 u29 29) u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2695 116),(R Z6362 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3739,(R Z7097 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z1044 u29 29),Z5246,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2022 71),(R Z5689 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z6568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z3996 u29 29) u93 93),Z7364,(R (R Z3996 u29 29) u93 93),(R (R Z3996 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4212,(R (R Z7464 u80 80) u108 108),(R u65 Z23 65)⟩,⟨Z1119,Z5285,Z1119,Z1119⟩,⟨(R u120 Z2072 120),Z5726,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3048 121),Z6634,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4408 u29 29) u93 93) u117 117),(R (R Z7691 u28 28) u88 88),(R u7 Z314 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5376 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2320,(R Z5956 u68 68),Z2320,Z2320⟩,⟨Z3326,(R (R Z6796 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z548,Z4782,Z548,Z548⟩,⟨Z1746,Z5493,Z1746,Z1746⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z6196 u28 28) u75 75),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3574,Z6900,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),(R Z4900 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),Z5588,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2789 62),Z6420,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3801,(R Z7181 u75 75),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4270 u90 90),(R Z7516 u88 88),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R Z5309 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5761,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6713 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4510,(R (R Z7737 u28 28) u108 108),(R u71 Z332 71)⟩,⟨Z1586,(R Z5406 u90 90),Z1586,Z1586⟩,⟨(R u62 Z2365 62),(R (R Z5992 u28 28) u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,(R (R Z6818 u68 68) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z599,Z4805,Z599,Z599⟩,⟨Z1765,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1765,Z1765⟩,⟨(R Z2582 u52 52),(R Z6252 u88 88),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3647,Z6973,Z3647,Z3647⟩⟩,⟨⟨Z884,Z5211,Z884,Z884⟩,⟨Z1954,Z5627,Z1954,Z1954⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6464,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3859,(R (R (R Z7244 u75 75) u88 88) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4315 u29 29) u93 93),(R Z7563 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,Z5788,Z2180,Z2180⟩,⟨(R u126 Z3209 126),(R Z6740 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4582,Z7800,(R u1 Z389 1)⟩,⟨Z1633,Z5431,Z1633,Z1633⟩,⟨(R u107 Z2428 107),Z6032,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3443,(R Z6853 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4826,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1822,(R (R Z5537 u29 29) u93 93),Z1822,Z1822⟩,⟨(R Z2638 u52 52),(R Z6318 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3703,(R Z7048 u75 75),Z3703,Z3703⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5231 u29 29) u93 93) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5659 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R Z6516 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3881,(R Z7332 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4379 u29 29) u93 93),(R Z7608 u108 108),(R Z269 u14 14)⟩,⟨Z1372,(R Z5355 u90 90),Z1372,Z1372⟩,⟨Z2255,Z5846,Z2255,Z2255⟩,⟨(R u126 Z3293 126),(R (R Z6761 u68 68) u75 75),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4688,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1701 65),(R Z5460 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2458,(R Z6126 u88 88),Z2458,Z2458⟩,⟨Z3519,(R Z6882 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),Z4854,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1873,(R (R Z5565 u29 29) u93 93),Z1873,Z1873⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6374,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3757,Z7102,Z3757,Z3757⟩⟩,⟨⟨Z1050,(R Z5254 u117 117),Z1050,Z1050⟩,⟨Z2035,Z5696,Z2035,Z2035⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6584,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4010,(R (R Z7407 u80 80) u108 108),Z4010,Z4010⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35175 ok35175)
