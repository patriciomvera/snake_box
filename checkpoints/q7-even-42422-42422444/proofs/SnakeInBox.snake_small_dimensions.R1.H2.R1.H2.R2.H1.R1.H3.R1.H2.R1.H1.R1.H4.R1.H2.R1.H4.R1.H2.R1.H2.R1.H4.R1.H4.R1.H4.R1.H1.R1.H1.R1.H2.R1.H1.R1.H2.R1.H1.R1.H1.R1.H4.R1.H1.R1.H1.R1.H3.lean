import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s24272 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918820091930968092) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 109958679838792) (lf 26941055131661) (lf 26941055131661)) (node (lf 120960574963908) (lf 7674728314962298044424) (lf 120960574963908) (lf 120960574963908)) (lf 3482023)) (node (node (lf 95118293082253) (lf 15435874362) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 1026938370301657174) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967029918) (lf 8560009908611962896406) (lf 14967029918) (lf 14967029918)) (lf 3391821)) (node (node (lf 118209782145171) (lf 7822320301741961707564) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681115943860034904068) (lf 1130534357749841932) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642343) (lf 1071984267011932264) (lf 66528037642343) (lf 66528037642343)) (lf 85769020735495)) (node (node (lf 12819095703) (lf 9150593966940080570422) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921925) (lf 1130534359494672422) (lf 44535388921925) (lf 44535388921925)) (lf 2056419) (lf 123151745499143))) (node (node (node (lf 1335443) (lf 963856089278496796) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 112157300310092) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967255) (lf 7453160222693544607756) (lf 8120967255) (lf 8120967255)) (lf 3293455)) (node (node (lf 1433745) (lf 126457528238156) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 9150612004428334268512) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 6272613645666841002010) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 1269787) (lf 963864885371519020) (lf 1269787) (lf 1269787)) (node (lf 7822338331541218279556) (lf 1130500273559961622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61030076604459) (lf 1138794)) (node (node (lf 2885984291) (lf 1117002666804314170) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323589) (lf 1130534360165761072) (lf 130306155323589) (lf 130306155323589)) (lf 7986798647) (lf 94568469331996))) (node (node (node (lf 10000375941) (lf 9150611967044938924060) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 8265105231896812109908) (lf 7449600047) (lf 7449600047)) (node (lf 50033349713947) (lf 8560081960708442816524) (lf 50033349713947) (lf 50033349713947)) (lf 3162407)) (node (node (lf 9731940489) (lf 136353804124246) (lf 9731940489) (lf 9731940489)) (node (lf 12819308705) (lf 138001460928574) (lf 12819308705) (lf 12819308705)) (node (lf 128108474425541) (lf 8191210137324945391642) (lf 128108474425541) (lf 128108474425541)) (lf 3457393)) (node (node (lf 15944730714125) (lf 1116987273641803820) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 1130514567479771162) (lf 44535120437257) (lf 44535120437257)) (lf 15906676941) (lf 94567328989228)) (node (node (lf 15369281699) (lf 1026943867054456890) (lf 15369281699) (lf 15369281699)) (node (lf 7449731147) (lf 1130531063375659082) (lf 7449731147) (lf 7449731147)) (lf 893021) (lf 774704903854850076))) (node (node (node (lf 109960827576452) (lf 11543642156) (lf 109960827576452) (lf 109960827576452)) (node (lf 1369155862660497424) (lf 1035944470044786772) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 15101305045) (lf 7010456383720266088468) (lf 15101305045) (lf 15101305045)) (lf 3424567)) (node (node (lf 10403111059) (lf 15435907174) (lf 10403111059) (lf 10403111059)) (node (lf 6644392003) (lf 1130531058946473992) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777123) (lf 1071957877524906022) (lf 131407277777123) (lf 131407277777123)) (lf 3441021)) (node (node (lf 2214846491) (lf 9150503894947532996662) (lf 2214846491) (lf 2214846491)) (node (lf 128107132035209) (lf 1130494776941264932) (lf 128107132035209) (lf 128107132035209)) (lf 62129856913489) (lf 963880280748900424)) (node (node (lf 126456052433063) (lf 8412670170690432434248) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912656949392) (lf 5682272789415183171592) (lf 114912656949392) (lf 114912656949392)) (lf 210014640521278) (lf 85767947239452)))) (node (node (node (node (lf 548871) (lf 918820093407363100) (lf 548871) (lf 548871)) (node (lf 59926403964941) (lf 954875277229064268) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960574849172) (lf 8781695088973470040072) (lf 120960574849172) (lf 120960574849172)) (lf 3227913)) (node (node (lf 6346382602072256233604) (lf 112163608428616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974287310998) (lf 117655261233238) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6510338129) (lf 828753600967917590) (lf 6510338129) (lf 6510338129)) (lf 3244369)) (node (node (lf 117659959222418) (lf 918828888023990316) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111747289283) (lf 1130494775867523092) (lf 117111747289283) (lf 117111747289283)) (lf 62129454227529) (lf 11543085063)) (node (node (lf 1318945) (lf 1035927976967716918) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 1130507971483648042) (lf 42336231399437) (lf 42336231399437)) (lf 991349) (lf 136348770959450))) (node (node (node (lf 1089541) (lf 1026906483659063324) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 1008918473831350348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 991319) (lf 6125012663782550487052) (lf 991319) (lf 991319)) (lf 3293463)) (node (node (lf 95668115996810) (lf 117661971955796) (lf 95668115996810) (lf 95668115996810)) (node (lf 11584825526706189451290) (lf 125351842627684) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15369789635) (lf 6272631660065350516762) (lf 15369789635) (lf 15369789635)) (lf 3506533)) (node (node (lf 85231410240267290920763402) (lf 94565516918828) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172896167501956) (lf 1130517865746268182) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13355929156955920744490) (lf 16644137080)) (node (node (lf 11208532131) (lf 112157702848570) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 138003608961118) (lf 121509793800333) (lf 121509793800333)) (lf 16712130743) (lf 112160655638556))) (node (node (node (lf 13221666949) (lf 85769424027676) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 9150548947436481200212) (lf 16040468655) (lf 16040468655)) (node (lf 12765561280206010400794) (lf 1044936278015803404) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162411)) (node (node (lf 10805715081) (lf 868442) (lf 10805715081) (lf 10805715081)) (node (lf 12416589985) (lf 1130485978969063432) (lf 12416589985) (lf 12416589985)) (node (lf 130307766132933) (lf 8781532972581023940640) (lf 130307766132933) (lf 130307766132933)) (lf 3252619)) (node (node (lf 85837127663781805736230924) (lf 100061598400566) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5436416009) (lf 1130534358689366042) (lf 5436416009) (lf 5436416009)) (lf 1957999) (lf 100064886734902)) (node (node (lf 15369281669) (lf 125351842578490) (lf 15369281669) (lf 15369281669)) (node (lf 62127843418185) (lf 1130534362313244752) (lf 62127843418185) (lf 62127843418185)) (lf 2105595) (lf 774704905331245084))) (node (node (node (lf 352267) (lf 12214550582) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 1008923970718351446) (lf 3959873587) (lf 3959873587)) (node (lf 14832803997) (lf 828753600833699860) (lf 14832803997) (lf 14832803997)) (lf 3473723)) (node (node (lf 5704491029) (lf 16643981418) (lf 5704491029) (lf 5704491029)) (node (lf 15235326147) (lf 1130488178260787212) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 1071957877793341482) (lf 131407277777063) (lf 131407277777063)) (lf 3359103)) (node (node (lf 4228112411) (lf 954863183674900534) (lf 4228112411) (lf 4228112411)) (node (lf 50032947060803) (lf 1130514568150859812) (lf 50032947060803) (lf 50032947060803)) (lf 13577312605488510992464) (lf 112159514902604)) (node (node (lf 90067113590792198824411146) (lf 8265105225299742343240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 8559964864919107715080) (lf 5839167571) (lf 5839167571)) (lf 2105569) (lf 1116978477548388380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265096193911231774748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 954875278705459276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134423) (lf 7453151215494289850380) (lf 14430134423) (lf 14430134423)) (lf 3244301)) (node (node (lf 7527046286980775231620) (lf 126457259802696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622839) (lf 123152416637018) (lf 16711622839) (lf 16711622839)) (node (lf 123710025113761) (lf 1071957876451164182) (lf 123710025113761) (lf 123710025113761)) (lf 3490133)) (node (node (lf 188437) (lf 9150503889449974857772) (lf 188437) (lf 188437)) (node (lf 125907840344261) (lf 1130514567077117972) (lf 125907840344261) (lf 125907840344261)) (lf 128108608659657) (lf 1138746)) (node (node (lf 15100813471) (lf 1116992771199942710) (lf 15100813471) (lf 15100813471)) (node (lf 100344827939109294114947140) (lf 1130531061228175402) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 991351) (lf 125353654567012))) (node (node (node (lf 1409392645) (lf 8412724189696705167388) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 1026932872743518284) (lf 3288719399) (lf 3288719399)) (node (lf 991317) (lf 7010456379322219577356) (lf 991317) (lf 991317)) (lf 3293467)) (node (node (lf 3288473613) (lf 126458065109076) (lf 3288473613) (lf 3288473613)) (node (lf 4094009373) (lf 1117019159479009382) (lf 4094009373) (lf 4094009373)) (node (lf 1035953273856082082) (lf 6494019610548032061466) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391851)) (node (node (lf 711654513434574986) (lf 8486529189186280128556) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15503909059) (lf 1130493676758532122) (lf 15503909059) (lf 15503909059)) (lf 7315742797) (lf 900814492802809900)) (node (node (lf 15235080355) (lf 116555346772026) (lf 15235080355) (lf 15235080355)) (node (lf 8707800064226900869260) (lf 1130514569895690302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1117028512710705334) (lf 125354795368476))) (node (node (node (lf 319495) (lf 11543199788) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 116555749474388) (lf 12819226791) (lf 12819226791)) (node (lf 6241869901) (lf 8781695091172493295628) (lf 6241869901) (lf 6241869901)) (lf 3309867)) (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (node (lf 104465954111648) (lf 1130494775062216712) (lf 104465954111648) (lf 104465954111648)) (node (lf 1062977070778040484) (lf 828755801064947750) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3449251)) (node (node (lf 121506840682645) (lf 7822320307239519846454) (lf 121506840682645) (lf 121506840682645)) (node (lf 15638012101) (lf 1130500274231050272) (lf 15638012101) (lf 15638012101)) (lf 7584211047) (lf 100063074762763)) (node (node (lf 10847144907794593103878) (lf 1117019159478976570) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553901350691461298487312) (lf 1130534363923857512) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2105565) (lf 7527091322972686172188))) (node (node (node (lf 1400971) (lf 12214730806) (lf 1400971) (lf 1400971)) (node (lf 12349374612) (lf 117655261102166) (lf 12349374612) (lf 12349374612)) (node (lf 6510338135) (lf 7674755343157132083220) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 10537312389) (lf 918828887084318764) (lf 10537312389) (lf 10537312389)) (node (lf 14161633475) (lf 1130496974353940492) (lf 14161633475) (lf 14161633475)) (node (lf 15504007335) (lf 8560145030894435418160) (lf 15504007335) (lf 15504007335)) (lf 3473791)) (node (node (lf 6375858207) (lf 8486466144289054965814) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 1130496976098770982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947) (lf 116557561544788)) (node (node (lf 96218878664867) (lf 1008916274136957000) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916739) (lf 6493974564656153624584) (lf 14295916739) (lf 14295916739)) (lf 3227907) (lf 900805693421453340)))) (node (node (node (node (lf 1597573) (lf 9150539909450900865052) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 8412679180088710447180) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553951382) (lf 6272568601973985820684) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162383)) (node (node (lf 647215) (lf 116561923440716) (lf 647215) (lf 647215)) (node (lf 34638710399019) (lf 126451354222682) (lf 34638710399019) (lf 34638710399019)) (node (lf 9445746397716005126304) (lf 8781532967083465801750) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490139)) (node (node (lf 2214764553) (lf 8412670155297269645356) (lf 2214764553) (lf 2214764553)) (node (lf 125908377247941) (lf 1130491477466808342) (lf 125908377247941) (lf 125908377247941)) (lf 136355080093896) (lf 15033171975)) (node (node (lf 15100813457) (lf 1008916274136809530) (lf 15100813457) (lf 15100813457)) (node (lf 121509793849541) (lf 1130511270421233712) (lf 121509793849541) (lf 121509793849541)) (lf 974951) (lf 7517061131))) (node (node (node (lf 9463472261) (lf 9150593952646429409308) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 112157703094348) (lf 4228243499) (lf 4228243499)) (node (lf 991305) (lf 828753600296828940) (lf 991305) (lf 991305)) (lf 3178785)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (node (lf 12819292335) (lf 137998776573974) (lf 12819292335) (lf 12819292335)) (node (lf 107598678076773038304280612) (lf 909828290133966874) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3285391)) (node (node (lf 1286173) (lf 1035922479409578028) (lf 1286173) (lf 1286173)) (node (lf 15436792008) (lf 1130500273828397082) (lf 15436792008) (lf 15436792008)) (lf 7584194605) (lf 94564040146951)) (node (node (lf 1315075282931302404) (lf 117655261069370) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5436465227) (lf 1130514570298343492) (lf 5436465227) (lf 5436465227)) (lf 1153058410315186360) (lf 136349911810076))) (node (node (node (lf 109960827576452) (lf 11543461932) (lf 109960827576452) (lf 109960827576452)) (node (lf 1450033) (lf 9150593983432754987092) (lf 1450033) (lf 1450033)) (node (lf 6510321693) (lf 8559964871516177481748) (lf 6510321693) (lf 6510321693)) (lf 3260721)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (node (lf 140749837828256) (lf 1130507969201946632) (lf 140749837828256) (lf 140749837828256)) (node (lf 1892455) (lf 909828290939273254) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 990879889489084556) (lf 900819988549009462) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15638012041) (lf 1130514567882424352) (lf 15638012041) (lf 15638012041)) (lf 16040902830) (lf 7114014727)) (node (node (lf 127005875364007) (lf 918844281186779208) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724066449) (lf 5534689829625983565832) (lf 114912724066449) (lf 114912724066449)) (lf 7986864191) (lf 819740901202378780))) (node (node (node (lf 42334217805837) (lf 14227767354) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578662) (lf 1008923971389489238) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 5903651740395191353366) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211)) (node (node (lf 1237015) (lf 1035922479140782124) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 1130514566540247052) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 1044946176573243466) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 819740903416971292)) (node (node (lf 14966595743) (lf 100062672404534) (lf 14966595743) (lf 14966595743)) (node (lf 112163810721930) (lf 1130514568285077542) (lf 112163810721930) (lf 112163810721930)) (lf 13651122103079349665842) (lf 117653784674315)) (node (node (lf 95668988559498) (lf 9150593976835685220424) (lf 95668988559498) (lf 95668988559498)) (node (lf 6241820741) (lf 6493992579054663139336) (lf 6241820741) (lf 6241820741)) (lf 3293443) (lf 900805694897848348))))) (node (node (node (node (node (lf 286725) (lf 8412634117704157593628) (lf 286725) (lf 286725)) (node (lf 59926672416811) (lf 1117002666804592712) (lf 59926672416811) (lf 59926672416811)) (node (lf 120960574963860) (lf 8560172030501967134728) (lf 120960574963860) (lf 120960574963860)) (lf 3547567)) (node (node (lf 112711552868493) (lf 868410) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642742935) (lf 9150611998930776129622) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 8781370837496880168982) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 118209782210711) (lf 900814490588217388) (lf 118209782210711) (lf 118209782210711)) (node (lf 112713432342723) (lf 1130485979774369812) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243913) (lf 8560226106682844512324) (lf 62129454243913) (lf 62129454243913)) (lf 85771235967004)) (node (node (lf 14966579351) (lf 8486529194683838267446) (lf 14966579351) (lf 14966579351)) (node (lf 51132727140427) (lf 1130500274902138922) (lf 51132727140427) (lf 51132727140427)) (lf 2056403) (lf 123151745499147))) (node (node (node (lf 1597587) (lf 963856089681149980) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 112157702963276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 794711) (lf 7674521151578461880332) (lf 794711) (lf 794711)) (lf 3326223)) (node (node (lf 1302667) (lf 13691076684) (lf 1302667) (lf 1302667)) (node (lf 32439015923739) (lf 1035951066711900256) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181475939) (lf 828750302701420570) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 50029725442067) (lf 9150548925446248644652) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412634141899923931268) (lf 138001058545686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13355938164705535475786) (lf 1138800)) (node (node (lf 2886000675) (lf 112156226453562) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 138001461477438) (lf 114912724033677) (lf 114912724033677)) (lf 7986667575) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 1035913683316555804) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 8412679184486756958292) (lf 11879702699) (lf 11879702699)) (node (lf 12765570287955625001034) (lf 8781442889593360089100) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211559)) (node (node (lf 10805715085) (lf 15033172058) (lf 10805715085) (lf 10805715085)) (node (lf 17248542905) (lf 138003608412254) (lf 17248542905) (lf 17248542905)) (node (lf 128108474425509) (lf 828753601639006240) (lf 128108474425509) (lf 128108474425509)) (lf 3482023)) (node (node (lf 18143888187405) (lf 1116987273641852972) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028805) (lf 1130517866014703642) (lf 7047028805) (lf 7047028805)) (lf 15906676909) (lf 94565516541963)) (node (node (lf 11611185285) (lf 123152416636986) (lf 11611185285) (lf 11611185285)) (node (lf 7449862223) (lf 1130534361910591562) (lf 7449862223) (lf 7449862223)) (lf 892989) (lf 8412490002516081475612))) (node (node (node (lf 1138699) (lf 136350985551916) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 116555749605460) (lf 11879702701) (lf 11879702701)) (node (lf 15101305037) (lf 6272613642368306118676) (lf 15101305037) (lf 15101305037)) (lf 3522871)) (node (node (lf 14161207443) (lf 15435956326) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 1130534357481406472) (lf 1614019) (lf 1614019)) (node (lf 15638257891) (lf 8560081977201117233194) (lf 15638257891) (lf 15638257891)) (lf 3473789)) (node (node (lf 2214846487) (lf 7896161326730020814902) (lf 2214846487) (lf 2214846487)) (node (lf 1044949476249731208) (lf 1130496975964553252) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129856913457) (lf 109960491647048)) (node (node (lf 1400875) (lf 954873079682203720) (lf 1400875) (lf 1400875)) (node (lf 123159329734800) (lf 5903633718300100444168) (lf 123159329734800) (lf 123159329734800)) (lf 210014103650366) (lf 1026906483658801180)))) (node (node (node (node (lf 286739) (lf 9150503880653881835548) (lf 286739) (lf 286739)) (node (lf 33538393350181) (lf 8265096220299510841420) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 6272559594774731063308) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 7526974222789667537028) (lf 116561655005256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107986675685179542) (lf 1117010363386036310) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332689952801) (lf 6494019608349008805910) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 117659959279767) (lf 8412634126500250615852) (lf 117659959279767) (lf 117659959279767)) (node (lf 125907840311491) (lf 1130496974890811412) (lf 125907840311491) (lf 125907840311491)) (lf 66527500738633) (lf 11543085067)) (node (node (lf 6509830173) (lf 1035927977370370102) (lf 6509830173) (lf 6509830173)) (node (lf 59928820162629) (lf 1130514568553513002) (lf 59928820162629) (lf 59928820162629)) (lf 958565) (lf 123154631311456))) (node (node (node (lf 872488965) (lf 85769021243420) (lf 872488965) (lf 872488965)) (node (lf 1062946280693858444) (lf 1008918474234003532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120967253) (lf 6272586616372495335436) (lf 8120967253) (lf 8120967253)) (lf 3195163)) (node (node (lf 1187857) (lf 14227816532) (lf 1187857) (lf 1187857)) (node (lf 11584834533905444192282) (lf 1117018059967381604) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369789603) (lf 6493992588950267789338) (lf 15369789603) (lf 15369789603)) (lf 3424615)) (node (node (lf 85232590831888008332066826) (lf 8412724198492798189612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14430052547) (lf 1130525562327777302) (lf 14430052547) (lf 14430052547)) (lf 1941613) (lf 819749693805658123)) (node (node (lf 11476967587) (lf 1117004865827602490) (lf 11476967587) (lf 11476967587)) (node (lf 130305886822541) (lf 138004280049768) (lf 130305886822541) (lf 130305886822541)) (lf 16577781975) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 1116978477548781596) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 1008922871206723668) (lf 11745452199) (lf 11745452199)) (node (lf 1810525) (lf 8560145011103226118156) (lf 1810525) (lf 1810525)) (lf 3195179)) (node (node (lf 11879456905) (lf 917594) (lf 11879456905) (lf 11879456905)) (node (lf 17248493745) (lf 1130488177992351752) (lf 17248493745) (lf 17248493745)) (node (lf 128108474179749) (lf 828753601907441700) (lf 128108474179749) (lf 128108474179749)) (lf 3375481)) (node (node (lf 88521223397525) (lf 1035927976698921014) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729796874249) (lf 1130493677161185312) (lf 57729796874249) (lf 57729796874249)) (lf 62129856929895) (lf 918834388870463542)) (node (node (lf 1026915284114751620) (lf 1117018059967332410) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62128917192781) (lf 1130531064717836382) (lf 62128917192781) (lf 62128917192781)) (lf 2056429) (lf 9150359765465805717532))) (node (node (node (lf 614411) (lf 125356540198966) (lf 614411) (lf 614411)) (node (lf 12416491669) (lf 1026938369496268886) (lf 12416491669) (lf 12416491669)) (node (lf 14832738461) (lf 828755799856988180) (lf 14832738461) (lf 14832738461)) (lf 3506491)) (node (node (lf 10537312403) (lf 16643981424) (lf 10537312403) (lf 10537312403)) (node (lf 1663171) (lf 1130491476795719692) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 8560145027595900534826) (lf 16577798375) (lf 16577798375)) (lf 3383707)) (node (node (lf 6375596059) (lf 954863184077553718) (lf 6375596059) (lf 6375596059)) (node (lf 58829979623499) (lf 1130517866685792292) (lf 58829979623499) (lf 58829979623499)) (lf 13577312605488510992432) (lf 1008918476045942860)) (node (node (lf 90068884478223274941366282) (lf 8412679177889687191624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 8781325793804024987656) (lf 6107603027) (lf 6107603027)) (lf 3187075) (lf 7527172387765978988572)))) (node (node (node (node (lf 1138821) (lf 8412670146501176623132) (lf 1138821) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 9150539935839179931724) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16577716439) (lf 7674512144379207122956) (lf 16577716439) (lf 16577716439)) (lf 3260685)) (node (node (lf 253969) (lf 13422641224) (lf 253969) (lf 253969)) (node (lf 16711622839) (lf 123152819290202) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564942032) (lf 7453367393773962166294) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359067)) (node (node (lf 2214780937) (lf 7896161321232462676012) (lf 2214780937) (lf 2214780937)) (node (lf 125908377215173) (lf 1130525562193559572) (lf 125908377215173) (lf 125908377215173)) (lf 136904835915977) (lf 13422911560)) (node (node (lf 10805813393) (lf 1116992771199991862) (lf 10805813393) (lf 10805813393)) (node (lf 100344827939107644646129676) (lf 1130534359763107882) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8121147495) (lf 125351842578443))) (node (node (node (lf 2483134469) (lf 8486511165991677591580) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 9150611993433217990732) (lf 4228259887) (lf 4228259887)) (node (lf 8120967241) (lf 6272613637970259607564) (lf 8120967241) (lf 8120967241)) (lf 3375389)) (node (node (lf 5435957261) (lf 14227947604) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 1117019159479058534) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 828755800259641370) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 86871888846986) (lf 1026915280154820652) (lf 86871888846986) (lf 86871888846986)) (node (lf 14362935490) (lf 1130494776270176282) (lf 14362935490) (lf 14362935490)) (lf 7315742765) (lf 918828891312324652)) (node (node (lf 15235113123) (lf 116555749425210) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132620) (lf 1130517868430622782) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2039929) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 109962706092076) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 1117009263874228308) (lf 16040452263) (lf 16040452263)) (node (lf 6241869853) (lf 5682272796012252938260) (lf 6241869853) (lf 6241869853)) (lf 3391789)) (node (node (lf 14027202705) (lf 15033253984) (lf 14027202705) (lf 14027202705)) (node (lf 140750240546992) (lf 1130496974085505032) (lf 140750240546992) (lf 140750240546992)) (node (lf 1044961022799544484) (lf 828759099599880230) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473785)) (node (node (lf 121506572181645) (lf 7896107283534492270646) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495625) (lf 138001058627616) (lf 13490495625) (lf 13490495625)) (lf 7449960551) (lf 1116992772475125814)) (node (node (lf 10847144912193109417990) (lf 7517061178) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 101553901350691461298454544) (lf 6051162634893771505672) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1941725) (lf 819740900128636956))) (node (node (node (lf 1663115) (lf 136351656640566) (lf 1663115) (lf 1663115)) (node (lf 1343636) (lf 1117010363385856086) (lf 1343636) (lf 1343636)) (node (lf 6376087639) (lf 8781559987581718446100) (lf 6376087639) (lf 6376087639)) (lf 3547567)) (node (node (lf 14295474325) (lf 94564040261676) (lf 14295474325) (lf 14295474325)) (node (lf 15235375299) (lf 1130500272888872972) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 999903583229689918) (lf 16577847527) (lf 16577847527)) (lf 3506559)) (node (node (lf 10805829787) (lf 9150548930943806783542) (lf 10805829787) (lf 10805829787)) (node (lf 99740291179273090748661770) (lf 1130500274633703462) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931) (lf 116557561593940)) (node (node (lf 783720904639398026) (lf 109958679707720) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 8560009900915381501960) (lf 14295916691) (lf 14295916691)) (lf 3252619) (lf 8265042150715703230492)))) (node (node (node (node (lf 1204363) (lf 963856088204754972) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 963882477557563468) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510272597) (lf 6493929530858903093260) (lf 6510272597) (lf 6510272597)) (lf 3211535)) (node (node (lf 81605370723245044590002182) (lf 13690945612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638710399003) (lf 1117019159478976602) (lf 34638710399003) (lf 34638710399003)) (node (lf 1153045214564843680) (lf 7674755344256643710998) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277151)) (node (node (lf 270357) (lf 9150539918246993887276) (lf 270357) (lf 270357)) (node (lf 125907840311429) (lf 1130493676490096662) (lf 125907840311429) (lf 125907840311429)) (lf 136355080077512) (lf 15301959780)) (node (node (lf 1008894837821505680) (lf 1026930672914726970) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 130305886871749) (lf 1130514568956166192) (lf 130305886871749) (lf 130305886871749)) (lf 974935) (lf 9329049706))) (node (node (node (lf 10000343173) (lf 8486529180390187106332) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 1117004865827848268) (lf 7449468971) (lf 7449468971)) (node (lf 52233044189211) (lf 828755799320117260) (lf 52233044189211) (lf 52233044189211)) (lf 3277089)) (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (node (lf 12819292319) (lf 137999716098084) (lf 12819292319) (lf 12819292319)) (node (lf 107598678058756990325784612) (lf 936849887898239002) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375473)) (node (node (lf 18143888236565) (lf 1035922479812231212) (lf 18143888236565) (lf 18143888236565)) (node (lf 15436792002) (lf 138001058578458) (lf 15436792002) (lf 15436792002)) (lf 7315693645) (lf 94567328858156)) (node (node (lf 10773348923200854310916) (lf 123151745499194) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6376005711) (lf 1130534361507938372) (lf 6376005711) (lf 6376005711)) (lf 140754200477880) (lf 6715389547731715719196))) (node (node (node (lf 109960827576452) (lf 123156845821996) (lf 109960827576452) (lf 109960827576452)) (node (lf 1369121227842879504) (lf 8486529211176512684116) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6241820749) (lf 5903651739295679725588) (lf 6241820749) (lf 6241820749)) (lf 3309873)) (node (node (lf 10134659219) (lf 15301689444) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 1130514566271811592) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 936849888703545382) (lf 61029942616103) (lf 61029942616103)) (lf 3375485)) (node (node (lf 990878240020267148) (lf 9150485880549023481910) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107132035269) (lf 1130517866417356832) (lf 128107132035269) (lf 128107132035269)) (lf 1958062) (lf 9329000506)) (node (node (lf 100067236438178) (lf 9150503904843137646664) (lf 100067236438178) (lf 100067236438178)) (node (lf 123709085556881) (lf 5903624711100845686792) (lf 123709085556881) (lf 123709085556881)) (lf 7449862207) (lf 819740901605031964))) (node (node (node (lf 80999653353768227677749252) (lf 737338) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578646) (lf 1008923971792142422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025162911) (lf 6272586621870053474326) (lf 123710025162911) (lf 123710025162911)) (lf 3260747)) (node (node (lf 5838921751) (lf 94565114003500) (lf 5838921751) (lf 5838921751)) (node (lf 55531042054213) (lf 1130517865075179532) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 1044949475108126800) (lf 1908841) (lf 1908841)) (lf 918820095219302428)) (node (node (lf 10671579287) (lf 100063075057718) (lf 10671579287) (lf 10671579287)) (node (lf 13691871370) (lf 1130517866820010022) (lf 13691871370) (lf 13691871370)) (lf 2056439) (lf 117657073041494)) (node (node (lf 1417261) (lf 1026930673317609544) (lf 1417261) (lf 1417261)) (node (lf 5704818709) (lf 828753600028393480) (lf 5704818709) (lf 5704818709)) (lf 3318163) (lf 9150485866255372320796))))) (node (node (node (node (node (lf 548869) (lf 8486421093999130017820) (lf 548869) (lf 548869)) (node (lf 33538124898341) (lf 1117002666804641864) (lf 33538124898341) (lf 33538124898341)) (node (lf 117112082825364) (lf 8781532959386884407304) (lf 117112082825364) (lf 117112082825364)) (lf 3383707)) (node (node (lf 112711552835717) (lf 917562) (lf 112711552835717) (lf 112711552835717)) (node (lf 855785096552431766) (lf 1035945569153761366) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6510338141) (lf 6272631657866327261206) (lf 6510338141) (lf 6510338141)) (lf 3178833)) (node (node (lf 100066162565266) (lf 900814490990870572) (lf 100066162565266) (lf 100066162565266)) (node (lf 117111478853827) (lf 1130488178797658132) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755017) (lf 8781650089261079969866) (lf 66527500755017) (lf 66527500755017)) (lf 85771236016156)) (node (node (lf 14966841503) (lf 1026920778115612726) (lf 14966841503) (lf 14966841503)) (node (lf 59928820162635) (lf 101166479220778) (lf 59928820162635) (lf 59928820162635)) (lf 1859795) (lf 123154631229530))) (node (node (node (lf 1597603) (lf 9150548916650155622428) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 1117004865827717196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8120885321) (lf 8559964867118130970636) (lf 8120885321) (lf 8120885321)) (lf 3227927)) (node (node (lf 1433739) (lf 13691125836) (lf 1433739) (lf 1433739)) (node (lf 11584834534455804051498) (lf 9150621011627589025888) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 7181492323) (lf 7010483408616565243930) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 50031738724379) (lf 1008900880974168108) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670170696942895236) (lf 1130507970141470742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13355938164705535475754) (lf 16643981319)) (node (node (lf 3422904355) (lf 1035940071326974010) (lf 3422904355) (lf 3422904355)) (node (lf 121510062301325) (lf 138002266783818) (lf 121510062301325) (lf 121510062301325)) (lf 16712130791) (lf 10469457948))) (node (node (node (lf 13221601413) (lf 1035913683719208988) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 963886875604074580) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287955625000986) (lf 855785093665898508) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227943)) (node (node (lf 11879456909) (lf 15301640282) (lf 11879456909) (lf 11879456909)) (node (lf 12819243169) (lf 1130480481410842632) (lf 12819243169) (lf 12819243169)) (node (lf 130307497681061) (lf 1044936279357980704) (lf 130307497681061) (lf 130307497681061)) (lf 3359091)) (node (node (lf 33537050976269) (lf 900819985864540214) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899512329) (lf 999883787524096026) (lf 4899512329) (lf 4899512329)) (lf 15906480301) (lf 1116987274916986924)) (node (node (lf 15369347237) (lf 123152819290170) (lf 15369347237) (lf 15369347237)) (node (lf 1712209) (lf 1130525566220091472) (lf 1712209) (lf 1712209)) (lf 761917) (lf 8486276978811053899804))) (node (node (node (lf 106507) (lf 109963377180726) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 1117009263874359380) (lf 11879686289) (lf 11879686289)) (node (lf 15101304989) (lf 7010483405318030360596) (lf 15101304989) (lf 15101304989)) (lf 3359035)) (node (node (lf 945840594210685075) (lf 136354877866086) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 13624713411) (lf 1130484879725854732) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 855785095679164458) (lf 128108608643239) (lf 128108608643239)) (lf 3506557)) (node (node (lf 6375612447) (lf 8265096208204882935862) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 1130500274499485732) (lf 1663051) (lf 1663051)) (lf 62129856716849) (lf 1026930675532202056)) (node (node (lf 58827831877675) (lf 9150539933640156676168) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159329702032) (lf 6493929528659879837704) (lf 123159329702032) (lf 123159329702032)) (lf 17249018081) (lf 1035913683047759900)))) (node (node (node (node (lf 548883) (lf 7896161312436369653788) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 8412670172889455689804) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376054807) (lf 7010429357724455305228) (lf 6376054807) (lf 6376054807)) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 117661166649416) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107989974220062870) (lf 1026943867054456922) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510223393) (lf 999900282413105174) (lf 6510223393) (lf 6510223393)) (lf 3375445)) (node (node (lf 2214780949) (lf 918828889097732140) (lf 2214780949) (lf 2214780949)) (node (lf 125908377182403) (lf 1130500273425743892) (lf 125908377182403) (lf 125908377182403)) (lf 66528037642313) (lf 11543863340)) (node (node (lf 10625756950164884652048) (lf 9150620988537844842550) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388872717) (lf 1130517867088445482) (lf 44535388872717) (lf 44535388872717)) (lf 958549) (lf 1117015862219309152))) (node (node (node (lf 2483101701) (lf 85769423896604) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 8486529206778466173004) (lf 1433647) (lf 1433647)) (node (lf 794709) (lf 6493947545257412608012) (lf 794709) (lf 794709)) (lf 3244315)) (node (node (lf 1140957193) (lf 123159530176596) (lf 1140957193) (lf 1140957193)) (node (lf 4094124077) (lf 1117018059967430756) (lf 4094124077) (lf 4094124077)) (node (lf 15504007363) (lf 6272640667264605274138) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 85232590957989897477251082) (lf 1008900882047959084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15503794371) (lf 1130534358420930582) (lf 15503794371) (lf 15503794371)) (lf 7584194667) (lf 819749699509993516)) (node (node (lf 15235063971) (lf 963886874261880890) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898132676) (lf 138004682702958) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577781943) (lf 10469720092))) (node (node (node (lf 73735) (lf 1116978477548830748) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 1026937269984641108) (lf 12819226795) (lf 12819226795)) (node (lf 6510321755) (lf 8781587004781436207116) (lf 6510321755) (lf 6510321755)) (lf 3244331)) (node (node (lf 14026940553) (lf 16643981402) (lf 14026940553) (lf 14026940553)) (node (lf 17248493729) (lf 1130491476527284232) (lf 17248493729) (lf 17248493729)) (node (lf 130307497435301) (lf 8560054952304818077732) (lf 130307497435301) (lf 130307497435301)) (lf 3408249)) (node (node (lf 88521223397517) (lf 100062672142390) (lf 88521223397517) (lf 88521223397517)) (node (lf 7047028745) (lf 1130494776672829472) (lf 7047028745) (lf 7047028745)) (lf 7584211051) (lf 100064886997046)) (node (node (lf 1368103) (lf 126450951569466) (lf 1368103) (lf 1368103)) (node (lf 101553310987325458780586000) (lf 1071978764957499486) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056413) (lf 819740897981153308))) (node (node (node (lf 1155211) (lf 126456051843126) (lf 1155211) (lf 1155211)) (node (lf 1507492) (lf 1035945568885227606) (lf 1507492) (lf 1507492)) (node (lf 1826911) (lf 7453367392674450538516) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 117108525670547) (lf 819749694074175532) (lf 117108525670547) (lf 117108525670547)) (node (lf 1728707) (lf 1130493675819008012) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 8781505956480817807402) (lf 15638257831) (lf 15638257831)) (lf 3408255)) (node (node (lf 4228112407) (lf 9150539923744552026166) (lf 4228112407) (lf 4228112407)) (node (lf 58829979639883) (lf 1130525563267301412) (lf 58829979639883) (lf 58829979639883)) (lf 13577312604388730732592) (lf 1117004867103031372)) (node (node (lf 90068884532267570048622602) (lf 963880278936961096) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 5903651732698609958920) (lf 6107619411) (lf 6107619411)) (lf 3195139) (lf 7822320292945868685340)))) (node (node (node (node (lf 1204357) (lf 954848890023739420) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 963882476483821644) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967038103) (lf 5682272791614206427148) (lf 14967038103) (lf 14967038103)) (lf 3293453)) (node (node (lf 385041) (lf 13422690376) (lf 385041) (lf 385041)) (node (lf 2039993) (lf 1117015860944044122) (lf 2039993) (lf 2039993)) (node (lf 1013431976714698912) (lf 7674728322658879438870) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391835)) (node (node (lf 270359) (lf 954857685043019820) (lf 270359) (lf 270359)) (node (lf 117111478853765) (lf 1130534358286712852) (lf 117111478853765) (lf 117111478853765)) (lf 136904835899593) (lf 13691347020)) (node (node (lf 123705863938193) (lf 954873077803057210) (lf 123705863938193) (lf 123705863938193)) (node (lf 100344827939109294114897932) (lf 138001058758704) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8121147479) (lf 125353654616164))) (node (node (node (lf 4630618117) (lf 1008892085552283676) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 1035940071998275660) (lf 7449485359) (lf 7449485359)) (node (lf 794697) (lf 7010483400919983849484) (lf 794697) (lf 794697)) (lf 3490077)) (node (node (lf 2214731785) (lf 14227996756) (lf 2214731785) (lf 2214731785)) (node (lf 4228341815) (lf 136347495825514) (lf 4228341815) (lf 4228341815)) (node (lf 57731139018789) (lf 7010528444612839030810) (lf 57731139018789) (lf 57731139018789)) (lf 3457387)) (node (node (lf 85772310036618) (lf 1026915280557473836) (lf 85772310036618) (lf 85772310036618)) (node (lf 15436677314) (lf 765696606900404250) (lf 15436677314) (lf 15436677314)) (lf 7584194661) (lf 954857688331354156)) (node (node (lf 1017906985415508131) (lf 1117009263874179130) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8707854107422429315212) (lf 1130525565012131902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1693419988264583272) (lf 10469851164))) (node (node (node (lf 9740205138888510980100) (lf 112161729380396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 8486511196778003169364) (lf 16040583343) (lf 16040583343)) (node (lf 6510321749) (lf 5903633724897170210836) (lf 6510321749) (lf 6510321749)) (lf 3457325)) (node (node (lf 1204243) (lf 15033303136) (lf 1204243) (lf 1204243)) (node (lf 140750240546976) (lf 1130500272620437512) (lf 140750240546976) (lf 140750240546976)) (node (lf 1062975421309026468) (lf 855785095410728998) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3539321)) (node (node (lf 720662262378037388) (lf 900819987072614454) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638077641) (lf 1130507970812559392) (lf 15638077641) (lf 15638077641)) (lf 7449960527) (lf 112159514787898)) (node (node (lf 88859811120685952352403462) (lf 136347495776314) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901350691461164236816) (lf 6272523563778688778248) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 140754267504860) (lf 8412535038512355262492))) (node (node (node (lf 1155085) (lf 13422362682) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 8412724221582542372950) (lf 1499191) (lf 1499191)) (node (lf 6376087631) (lf 8781650059574266019860) (lf 6376087631) (lf 6376087631)) (lf 3227973)) (node (node (lf 14295408773) (lf 1008900880973905964) (lf 14295408773) (lf 14295408773)) (node (lf 1613893) (lf 138001058463756) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1071961177267748926) (lf 16040911015) (lf 16040911015)) (lf 10470121500)) (node (node (lf 10805829783) (lf 1008906378532306998) (lf 10805829783) (lf 10805829783)) (node (lf 99740291233317385855918090) (lf 138001058676774) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 811091) (lf 1117009265149542484)) (node (node (lf 95669055742090) (lf 1117002666804461640) (lf 95669055742090) (lf 95669055742090)) (node (lf 14430134467) (lf 8781370829800298774536) (lf 14430134467) (lf 14430134467)) (lf 3260675) (lf 8412616103305648078876)))) (node (node (node (node (lf 1335435) (lf 8265105201110486532124) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 963882477960216652) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120885333) (lf 828744804203675660) (lf 8120885333) (lf 8120885333)) (lf 3244303)) (node (node (lf 1187979) (lf 123158993305676) (lf 1187979) (lf 1187979)) (node (lf 33539064422427) (lf 7517061210) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214430625952) (lf 8781695096670051434518) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3318163)) (node (node (lf 172041) (lf 8265105209906579554348) (lf 172041) (lf 172041)) (node (lf 125908377182341) (lf 1130494776001740822) (lf 125908377182341) (lf 125908377182341)) (lf 61030211084363) (lf 15436177510)) (node (node (lf 1335331) (lf 109958276907066) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 1130517867491098672) (lf 112713566560397) (lf 112713566560397)) (lf 974903) (lf 136348770959466))) (node (node (node (lf 11074084997) (lf 1026906484061798428) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 1117004865827897420) (lf 4228243495) (lf 4228243495)) (node (lf 51133398212635) (lf 7453250294686092181516) (lf 51133398212635) (lf 51133398212635)) (lf 3178789)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (node (lf 105015575691422) (lf 138000118751274) (lf 105015575691422) (lf 105015575691422)) (node (lf 107598678076771388835266596) (lf 999900282681540634) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408241)) (node (node (lf 18143888236557) (lf 9150620983040286703660) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646665) (lf 1130507970409906202) (lf 1646665) (lf 1646665)) (lf 7315693613) (lf 1008900883859898412)) (node (node (lf 11611185315) (lf 7114276922) (lf 11611185315) (lf 11611185315)) (node (lf 7449747535) (lf 1130517869235929162) (lf 7449747535) (lf 7449747535)) (lf 136905708339384) (lf 7527046286976412385308))) (node (node (node (lf 13422895236) (lf 125355869110316) (lf 13422895236) (lf 13422895236)) (node (lf 11216124826914795126800) (lf 1026937270387376212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6241820701) (lf 6125012668180596998164) (lf 6241820701) (lf 6241820701)) (lf 3359031)) (node (node (lf 10403094675) (lf 15301738596) (lf 10403094675) (lf 10403094675)) (node (lf 5033730115) (lf 1130517864806744072) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012188368994) (lf 999900283486847014) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3391869)) (node (node (lf 990879889489035404) (lf 918834385582129206) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 114912455598217) (lf 1130525562998865952) (lf 114912455598217) (lf 114912455598217)) (lf 16040902830) (lf 7516667915)) (node (node (lf 126455515504802) (lf 7896161336625625464904) (lf 126455515504802) (lf 126455515504802)) (node (lf 123709085524113) (lf 828743704423596040) (lf 123709085524113) (lf 123709085524113)) (lf 210014640652382) (lf 9150404801462079504412))) (node (node (node (lf 81000833945388945089052676) (lf 15033172026) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 9150593984532266614870) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034212566) (lf 828747003898052630) (lf 15034212566) (lf 15034212566)) (lf 3342667)) (node (node (lf 84023517546408279781031942) (lf 94565516656684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042086981) (lf 999876090942701580) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 1044957171689521246) (lf 62129454243941) (lf 62129454243941)) (lf 85771235835932)) (node (node (lf 12819095707) (lf 1116992771199811638) (lf 12819095707) (lf 12819095707)) (node (lf 13624688778) (lf 1130525563401519142) (lf 13624688778) (lf 13624688778)) (lf 2023651) (lf 1026938372113596502)) (node (node (lf 26941055131685) (lf 1026930673720262728) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726246480931749908) (lf 6494019600652427411464) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3350935) (lf 7822338307344378200092))))) (node (node (node (node (node (lf 286727) (lf 918820093004709916) (lf 286727) (lf 286727)) (node (lf 24741897609229) (lf 7896161338824648720460) (lf 24741897609229) (lf 24741897609229)) (node (lf 990909030104334484) (lf 8560226073697495678984) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178761)) (node (node (lf 112711552966797) (lf 16643981370) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 9150621006130030886998) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332690051153) (lf 6493992586751244533782) (lf 53332690051153) (lf 53332690051153)) (lf 3211601)) (node (node (lf 117658348609682) (lf 9150485875051465343020) (lf 117658348609682) (lf 117658348609682)) (node (lf 125907571876035) (lf 1130491477332590612) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642341) (lf 8781695125257353756746) (lf 66528037642341) (lf 66528037642341)) (lf 1116978478823964700)) (node (node (lf 8191210140627843104918) (lf 9150611981338590085174) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388921869) (lf 138001058709546) (lf 44535388921869) (lf 44535388921869)) (lf 137455464104146) (lf 9329000538))) (node (node (node (lf 873787397950750852) (lf 1008892084881145884) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1062946280693907596) (lf 8412724216084984234060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 712777) (lf 6051225687487578062860) (lf 712777) (lf 712777)) (lf 3277079)) (node (node (lf 1433759) (lf 136353133035596) (lf 1433759) (lf 1433759)) (node (lf 11584834534455804051482) (lf 1035953266137808996) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15504023779) (lf 8191075029336124031002) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 50031738740763) (lf 94565114265644) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172895966150788) (lf 1130514567211335702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13355938164705535279146) (lf 16643981323)) (node (node (lf 6644129827) (lf 112157300195386) (lf 6644129827) (lf 6644129827)) (node (lf 130306155323533) (lf 138002669437008) (lf 130306155323533) (lf 130306155323533)) (lf 16712130775) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 9150620974244193681436) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 963886876006727764) (lf 12819243183) (lf 12819243183)) (node (lf 12765570287955624935450) (lf 999900281742016524) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3309863)) (node (node (lf 14026940557) (lf 15435874394) (lf 14026940557) (lf 14026940557)) (node (lf 17248542881) (lf 1130484879457419272) (lf 17248542881) (lf 17248542881)) (node (lf 125909316706469) (lf 8560172043696106668064) (lf 125909316706469) (lf 125909316706469)) (lf 3391859)) (node (node (lf 85837127663781805736280084) (lf 918834384642457654) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047094345) (lf 1130525562596212762) (lf 7047094345) (lf 7047094345)) (lf 130307430383788) (lf 100059450884103)) (node (node (lf 125905692565637) (lf 1117015860944044090) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535523156041) (lf 1130531063778312272) (lf 44535523156041) (lf 44535523156041)) (lf 1711431637323710524) (lf 774704904928591900))) (node (node (node (lf 221195) (lf 116560447045686) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 1117009263874408532) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832804045) (lf 8560009907512451268628) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 1220629) (lf 917610) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 1130485979237498892) (lf 14161584323) (lf 14161584323)) (node (lf 16040927463) (lf 1044936280029069354) (lf 16040927463) (lf 16040927463)) (lf 3539325)) (node (node (lf 2080595991) (lf 8412670160794827784246) (lf 2080595991) (lf 2080595991)) (node (lf 50033081294923) (lf 1130507971080994852) (lf 50033081294923) (lf 50033081294923)) (lf 62129454063665) (lf 109960491778120)) (node (node (lf 58827831894059) (lf 963880277460566088) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 828744803935240200) (lf 1728595) (lf 1728595)) (lf 2105593) (lf 85769020981276)))) (node (node (node (node (lf 548899) (lf 954848888949997596) (lf 548899) (lf 548899)) (node (lf 33538124849165) (lf 954875278302806092) (lf 33538124849165) (lf 33538124849165)) (node (lf 14967038163) (lf 7231790286609372577804) (lf 14967038163) (lf 14967038163)) (lf 3195149)) (node (node (lf 7527046286980976582794) (lf 125357748158536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515703) (lf 1035951066443415642) (lf 1515703) (lf 1515703)) (node (lf 123710025212065) (lf 1044936278686892054) (lf 123710025212065) (lf 123710025212065)) (lf 3391829)) (node (node (lf 1543675913) (lf 918828889500385324) (lf 1543675913) (lf 1543675913)) (node (lf 117111747322053) (lf 1130507970007253012) (lf 117111747322053) (lf 117111747322053)) (lf 136904835916005) (lf 12214951990)) (node (node (lf 123705863954589) (lf 100063075188790) (lf 123705863954589) (lf 123705863954589)) (node (lf 51132727140365) (lf 1130525563669954602) (lf 51132727140365) (lf 51132727140365)) (lf 2023543) (lf 1035953267949748324))) (node (node (node (lf 4630585349) (lf 1116978477548650524) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 1026932872340865100) (lf 3288719403) (lf 3288719403)) (node (lf 696393) (lf 828747003226963980) (lf 696393) (lf 696393)) (lf 3277083)) (node (node (lf 2214731789) (lf 125358553464916) (lf 2214731789) (lf 2214731789)) (node (lf 4094124061) (lf 126451354255462) (lf 4094124061) (lf 4094124061)) (node (lf 15504007331) (lf 828753601236353050) (lf 15504007331) (lf 15504007331)) (lf 3359083)) (node (node (lf 85232590957989897410068490) (lf 9150593961442522431532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503909065) (lf 1130491477735243802) (lf 15503909065) (lf 15503909065)) (lf 7315742821) (lf 94561892663303)) (node (node (lf 11476983971) (lf 116554273030202) (lf 11476983971) (lf 11476983971)) (node (lf 8117504253868195217548) (lf 1130511271360757822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577650871) (lf 123155772080156))) (node (node (node (lf 188423) (lf 100067101294636) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 116555346821204) (lf 16040452267) (lf 16040452267)) (node (lf 6241869909) (lf 8781650055176219508748) (lf 6241869909) (lf 6241869909)) (lf 3260715)) (node (node (lf 11879587985) (lf 125359358771296) (lf 11879587985) (lf 11879587985)) (node (lf 17248428193) (lf 1130493675550572552) (lf 17248428193) (lf 17248428193)) (node (lf 1062977070778040516) (lf 8560081973902582349860) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424633)) (node (node (lf 88521223348365) (lf 100063074795574) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027399365) (lf 1130496975696117792) (lf 14027399365) (lf 14027399365)) (lf 62129856929871) (lf 100064887128118)) (node (node (lf 10846928735012479320070) (lf 126451354222650) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 101553901283135817486237712) (lf 1130534363252768862) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2105581) (lf 7379517370382741323804))) (node (node (node (lf 1269899) (lf 12214681654) (lf 1269899) (lf 1269899)) (node (lf 1507476) (lf 117654858448982) (lf 1507476) (lf 1507476)) (node (lf 6510338139) (lf 7674728321559367811092) (lf 6510338139) (lf 6510338139)) (lf 3277119)) (node (node (lf 14295408787) (lf 900814488306401324) (lf 14295408787) (lf 14295408787)) (node (lf 1859779) (lf 1130494775330652172) (lf 1859779) (lf 1859779)) (node (lf 16040911075) (lf 1044936280431722544) (lf 16040911075) (lf 16040911075)) (lf 3441023)) (node (node (lf 6375596055) (lf 8265105215404137693238) (lf 6375596055) (lf 6375596055)) (node (lf 58829979607107) (lf 1130534359360454692) (lf 58829979607107) (lf 58829979607107)) (lf 958547) (lf 1008922874092453972)) (node (node (lf 90068884532267569981440010) (lf 9150548940839411433544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 828747002958528520) (lf 14430150867) (lf 14430150867)) (lf 3219847) (lf 7896107269240841109532)))) (node (node (node (node (lf 1335429) (lf 954848890426392604) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 8265105227498765598796) (lf 97318390292621) (lf 97318390292621)) (node (lf 16577650839) (lf 6051207673089068548108) (lf 16577650839) (lf 16577650839)) (lf 3326221)) (node (node (lf 385055) (lf 136352864600136) (lf 385055) (lf 385055)) (node (lf 34638710399027) (lf 1117018059967332442) (lf 34638710399027) (lf 34638710399027)) (node (lf 1153045214564941984) (lf 8560172038198548529174) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3473755)) (node (node (lf 188425) (lf 8265096202707324796972) (lf 188425) (lf 188425)) (node (lf 125907571875973) (lf 1130488178931875862) (lf 125907571875973) (lf 125907571875973)) (lf 136355080093924) (lf 1138778)) (node (node (lf 15100813469) (lf 963880277192015930) (lf 15100813469) (lf 15100813469)) (node (lf 114912724082829) (lf 1130507971886301232) (lf 114912724082829) (lf 114912724082829)) (lf 8121147447) (lf 126453166194790))) (node (node (node (lf 4630814725) (lf 1008892085954936860) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 9150621000632472748108) (lf 3154468903) (lf 3154468903)) (node (lf 991329) (lf 8560027917512914272268) (lf 991329) (lf 991329)) (lf 3522845)) (node (node (lf 3288473609) (lf 136353669906516) (lf 3288473609) (lf 3288473609)) (node (lf 11732412989545260630046) (lf 137998105485324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 107598678076773038304280644) (lf 828759098794573850) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506539)) (node (node (lf 86871821664394) (lf 9150611975841031946284) (lf 86871821664394) (lf 86871821664394)) (node (lf 126458200129730) (lf 1130496975293464602) (lf 126458200129730) (lf 126458200129730)) (lf 7584194637) (lf 963864887586111532)) (node (node (lf 1351717) (lf 117653784674362) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898083468) (lf 1130534361105285182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140754200477928) (lf 10469900316))) (node (node (node (lf 9664798852) (lf 116559775957036) (lf 9664798852) (lf 9664798852)) (node (lf 8781505959783715651750) (lf 1008922871877861460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510321741) (lf 828744804740546580) (lf 6510321741) (lf 6510321741)) (lf 3178801)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (node (lf 140750240481440) (lf 138001058430984) (lf 140750240481440) (lf 140750240481440)) (node (lf 1062977070777794724) (lf 882806693175001126) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3187075)) (node (node (lf 990879889489084564) (lf 8412616117599299239990) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14027399305) (lf 1130511269347491872) (lf 14027399305) (lf 14027399305)) (lf 1958118) (lf 9328869434)) (node (node (lf 127005875298467) (lf 136347495825466) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085556937) (lf 6493884492663606050824) (lf 123709085556937) (lf 123709085556937)) (lf 7986864223) (lf 8486322014807327686684))) (node (node (node (lf 24740152582149) (lf 13690830906) (lf 24740152582149) (lf 24740152582149)) (node (lf 34638307581975) (lf 8486511197877514797142) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087583) (lf 8781695095570539806740) (lf 6376087583) (lf 6376087583)) (lf 3162443)) (node (node (lf 954848892909928580) (lf 1026915279751823404) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 46734412161093) (lf 1130507969470382092) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1044942878038360132) (lf 16577781927) (lf 16577781927)) (lf 774704907143184412)) (node (node (lf 12819112095) (lf 1035927976699183158) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385788735498) (lf 1130507971215212582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 679987) (lf 117653784674311)) (node (node (lf 94569476931722) (lf 8412724213885960978504) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 6272631650169745866760) (lf 14430134419) (lf 14430134419)) (lf 3285391) (lf 900805694495195164)))) (node (node (node (node (lf 1597579) (lf 8412679153700431380508) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 1008918473160212556) (lf 130304007577741) (lf 130304007577741)) (node (lf 712789) (lf 7231799293808627335180) (lf 712789) (lf 712789)) (lf 3260687)) (node (node (lf 1302673) (lf 125358016593996) (lf 1302673) (lf 1302673)) (node (lf 34638576115739) (lf 136347495825498) (lf 34638576115739) (lf 34638576115739)) (node (lf 1859683) (lf 6125039693076896153626) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 270345) (lf 8412679162496524402732) (lf 270345) (lf 270345)) (node (lf 8412670172896167502018) (lf 1130496975025029142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61030076801099) (lf 868363)) (node (node (lf 2617548835) (lf 109958679560250) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301381) (lf 1130525564072607792) (lf 121510062301381) (lf 121510062301381)) (lf 7986798679) (lf 136348770959472))) (node (node (node (lf 13221568645) (lf 1026906484464451612) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 963886874530332756) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 8560054939110678544396) (lf 52232909840411) (lf 52232909840411)) (lf 3227941)) (node (node (lf 5436219409) (lf 14362214486) (lf 5436219409) (lf 5436219409)) (node (lf 12819308721) (lf 138000521404464) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076773038304034852) (lf 1044936278955327514) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3441009)) (node (node (lf 51129505521691) (lf 94565517049900) (lf 51129505521691) (lf 51129505521691)) (node (lf 5436416069) (lf 1130511268944838682) (lf 5436416069) (lf 5436416069)) (lf 7315497005) (lf 1035922481624170540)) (node (node (lf 125905692565667) (lf 7516930106) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 1130525565817438282) (lf 6375989323) (lf 6375989323)) (lf 140754200363192) (lf 7822194192156302082076))) (node (node (node (lf 13422952585) (lf 11543593004) (lf 13422952585) (lf 13422952585)) (node (lf 11216124826914795126800) (lf 1035944469642133588) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6241755165) (lf 6272586620770541846548) (lf 6241755165) (lf 6241755165)) (lf 3408183)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (node (lf 5570650179) (lf 1130525561388253192) (lf 5570650179) (lf 5570650179)) (node (lf 108203214782563847118798886) (lf 1044936279760633894) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479)) (node (node (lf 1302559) (lf 8486421108292781178934) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 1130534359092019232) (lf 128106595131529) (lf 128106595131529)) (lf 16040902830) (lf 136348770959418)) (node (node (lf 126456052375714) (lf 954873078205808712) (lf 126456052375714) (lf 126456052375714)) (node (lf 123159329734856) (lf 8559955857719852957704) (lf 123159329734856) (lf 123159329734856)) (lf 210014640652350) (lf 918820090991296540))) (node (node (node (lf 81000834017446539126980612) (lf 15301640250) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015777091735) (lf 1026938369899003990) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034212510) (lf 6493974572352735019030) (lf 15034212510) (lf 15034212510)) (lf 3375437)) (node (node (lf 118208171532435) (lf 1116987273641410604) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926681079912863791333380) (lf 1130525561656688652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 1071978769453793374) (lf 66527500755045) (lf 66527500755045)) (lf 1026906486276390940)) (node (node (lf 14966579355) (lf 8412724203990356328502) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 1130531060959739942) (lf 1679437) (lf 1679437)) (lf 2023635) (lf 117657073172566)) (node (node (lf 33538393350187) (lf 9150611991234194735176) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510330671253) (lf 1044936277747367944) (lf 121510330671253) (lf 121510330671253)) (lf 3416479) (lf 7896125283639350624284))))))
set_option maxRecDepth 524288 in
private def p24272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fc32c825102ee24b457a4d7f91ce07944424d3d807a34f212fc0bf077a097a496c2011afe02a40688199174e11fc2b28ba9125211bc4964d7f80e61d042908ba4924f079c00485ff1729197e01d80568cb701cc05445ff8cb236ac12885cd04fa0b0415e81db0146057c0c2817d004a06740d4815906fa17fc32d8b5116722bcc5b28b83173e2e6c09e843f040e1f0232dc04f0cb6197c49381fd04022bb232fc04f0cbd196e2e6815915e22d8c59b8b4f17162e3c106813d087e1f022ffc181014636ac6bf8b1e8013094400481a91b4a00242ff865b030205dc6e5804300ad373e3128dcd8d9218726e5cb2315ae044c5a9465b84a217fc2fdc06d0151097e04d85650c42097c2fd865a8c9314844644007846a096c6cf8657000e013c2f58b1f0c92355c0f58dc98a422c9a6e3c06700d22cda6e2c0bf016e2b726e1cb3902ce2c826decb3702ce2c7a39cc06d029e3662004c00904a21ce40ed4db184a2369613e81da8c5f1ae43174927847601a41e08521124e07ac32585ef0c36026c05d8b2f087e2d726bfc0211b7200940c2818106fa2c8458d8b17164e2cac0fe8521087e249a004c1e700121ce613e826c8bff172406182d8801300846dc8025002e172c128806d1b4a08940e682b31b220af4046808902be06140c0817706fe04e41be800916422c7c58c8b2b16362c5c593823500d202ec1e1843f03fa1ce46cf40098b96089402780090cbe14842ff886e8cbf08ec0348b9b16d22d645df81fd01760f0c6cf45ff8a42217c44188c9055a09a42ce82790cbe17fc33382a7087e2db40fe8b9e80132d3c5c18b37171e2e2c05d823500ce03641e1843f0011079e2e581e71b7a01b46bf85f704a236c41128da5835e07e201bc1a100d20e8c1cb8bbb178600dc16e80108bef35fc5b78b81033e01440f381fb0b9617dc049809702be36945af82c51742089412682bd1b4f09d427545f78bee36c45d045f79afe2e046de806d03ce07ec2e58259044a09340fc80211b722d2403385f71b8202ec6d345f7849a36f403685f71b2e02a40c28bce9b8308c46dfc0511b3d36de13a81ce9aff36f40f381fb0432086c5c98ba100d208bc6bf815f030a06040bb8bcf165a2d7c6cb804f0176367a0a6c14d1b7535fe6d38d7f1b7e2b8a6bfcdb7022635fa6dfcdbd008617dc02b44eb84b613ac0e74dbd83ce36c432cc5cb044e08ac038824d0cb117de0f385cb013a028413285f7044e19ee1158659835607e22fbc1e704ca2e846c8809d03f6172404180c7018603041bd8bc916be0b645718bc31b4a09f4026806b170208c432c4009825618ac31785ef0bee186c33d809b00120dc20f3c1e71759362e2e48d8a9b7701bc0994d9b9b3604f40368b009b7305f46c14db78232044c58a8b2d1b6b036c08241e7851e079c6d58b931b220b0415f8b5f174207f41008b6f160209ac0218b1500ae04645714db386fe0dc26d8c2bf175936ae0388daa9b530e5c1bd41e790b2079c0c2817d179e2d24385c43f1b291c2601c80568c771b7c35841e7975a217c428870d1b562e4c0f387090e1621646d482c1057e2d7c5d0865901762f246cf8d9706da18ec5e78bc308fe0f6c1bd4daf84fe04126d6c647013617ec3104dab849a07d26d4cda51b4f2d7c1608bac9b4b057c0b0816316922cb46d0c06f1b41368e0d181ce9aff35fc5964da181c204da6cfc25b1b3b026c32b86d70c31196605f825b0cae17ac30c809b0772365231dc0bb04b6195c32c85eb0bee186431d809b1b2e2f3c23f8483031a04e46cd81331691366e09c813b027a2c545808d99808202226cbc3bf1b2b355c5e14d939b1e2dba6c8c09f01420af26c7c1a903b5363612886c183520772300c6010d81362e06582d89b13172c2c0803d007e13526c3c0c100b536162e68583062610026c1c06f026d36060c284809a2316446884d7f84fe2eb26bec30f0cc7119c20046038c06198a0d8c1b10b0d35ee09281468c0b1b2c30286e91af316442f04d778b52179c14985ba9aeb352c0134d6f87de35ba6b9c59d0bc135c61f784691adf03cc201465d8dd61972349c0fb04f518ce34986eb0c6519ae34c869f0cd535b637586929ad7008401184b09ad3092c0f94d6788ce150418c83ac9acb133c6b1c5d30801358600a80230641357e03881ab049a07ca6aec0cb00ad356e2e88461033605dc1694d5985d60de26abc07305d60df26aacd551aae13f42838a369aaf28f427f8a349aab28cc51885011459354e2f285be9aa30974275c6410dae195a271c33509c613ac2c34d4f8b1612fc6a6c5c70d4a1b443704d4b835a161a6a4c07306f9351e2be8585083135162f385be8b7b16942de4d438192015a6a0c0db01ed34fe23183b69a7b0d8402d4d3b8196016a1afc35f00b534e6124855c86f301cc1bc4d378b92173424e4d3595b610fc56f448f82f2066c2f4848f0ba934ce20c85ab1a630d3c697c2e3066934b60bc849108fd34ae1ab83349a5303341ae80589a4f0d5c1994d25839207040134d2388d61752690c5c70d26347e37586da9a3b16242da84b90d471b3432ac6df0d450846228853f0422171c32a86c30dc5346e2c18d198a8a345e23185d49a2b11342224d1387ba02a2688c5b50bbe1b2c687c6eb0dd134361f883f3004d34266848d0b8a66239a684c1c510c10e4629b84570721) (q (ReplayFast.packedGroup 6 0x2c147188e37167a0b0459d4e379c6e2c143908173026e04cc00a80dd0326015c08b8111158d38c671b80f9110615ec15982b510de38c414446cf8da21b3a71bce391c6d38ee310809a9c732c144418e31058238ce59e817b164938c615a8e30960f0b1432c4b059106172458282b3056a21bc14782d4960b1c842e68e33160a2cbc0bd8d5102fa36e40998b19160e00540ae8361021e2b32582c1151c6638dc08d8e39030205ec13f810501b62c1271ccb171aa22c0a71bcb231c6b05ec59d468f8dbe1a3a719cb3d16aa05ec5928e2f0226043456c8b0f0196197a718c28f10dd38be2e482d69c5b07e45c44e2b8aca274a714c5db168d389e15f8b3a9c4b065c16b4e2383de193436486451baa388626c85569c3f166c23885e09c3b355c5d84e1b97620f045db4e0980de3822705c17d057938260fb81f50042029c6c14e05833a07da6fec4ff1a39376e39c82d882f705ec6d04dd384d20ad4153473981861ce2572c113021e2c1c0a68ae49b831c040f3885f0a9a21826d7cb370a422d026c5c0c91b1534d669a8aca9b33049c23b8b468ab313d42ac4d89845e08c45b84d5181ba36e269bc09f014636625e3cbc71a6e2b9409d8ae89a6f050c09e8b04978f2c1c597814115d52d8e0c08dae8e0309542ad463996b2058c59345eb9bfa2c5c0b08b188527057c5a7816102c62cdc6d08b1e817715346ab8d50800f09640f3800700a208d438080bb0c72382469b806b013618642f5868505252bb65b18aed15e10a4e1498057051e3642149c189000e00240f385cd002a00e401d8db902ba362414985810af60d641ab84f91c0a2d0c5e384db1bb5362605d81e70aca0a4c19e848d07a50a4e6c48019001216042bd805f1b220cd4149851b09f134de31c870103ce001c02882350012355c6e08d3700be0174060803d15f2374c032825e9a6f0f146ab81890b0215ec1ac84f9178234dc26d848d11a138261de83c11b83355c5de80cd06ae017a6c3c0391b0d18e638081e7000e18e47048dc1078206326e0c1e7000e18e43808e090176370456980690be53706038824d03ea07e40fd80211b7237040338aca9c1302ec7048071049a07d40fc8659004200946dc8e0b1c22019c0898b169c170ef41e083c306fa2ef45df80c7030a02a2704ce0b1c1238661e08d571c2f044c5934e159aae2e2a705c0691bfd382605d85f31bff044c58f45f380a208d404d861d0be6191430c85eb0cae3822380c00703ce1c041608dff1c16384e6ab8b589c17014411a806b0782026c30c861d0bd617cc32b86451c162d3c708c071049a07d40fd8dc09c17014411a8e099baa380e2a882609c0302dc0588ac49ba7380c5b44b63841a08045b1470185821c02584c0151b051c0602882350e02015c06080cd0cb22bac5ad8dab00ca097c1008b4e8e03173400a8039007a00ec6dc865915d605645a58b07165e050410687a08c73060413f82c11b220af4052824d0c722d3c082801501b6015c585811915a5182636486088c73368431c8b2f1b42041400a80db00ae2c1408c8aca8c7336842e681050046036c1be81570e02046c31c8b108e032d6431cc5211106232409287b4831b355c56d400783ce08d40048e011ba6001c0c0827f05820af4052824d16e204146d08b33169a058470785cd0046036c1be8b0902ae2de409d85210e0220ac04d843f0c322df42f5847f0c72120c0c64dd380c6019c0348b3316e205f46e94e018156382269ec52116f10d860608056800f002458e804f03ce383c11a800716e201c412681f503f237e40fd8659002e00845a68db90176058c59980670226097456885650ac6030402d8b7b06c22dfa003c009163a380402781e71c1e08d403481e305822d3405d8163013618642f586571c1609d46c8800704c207f42b2856316c22dec5bf8d3d02262b42705c06902c6383c6e78113021a2b44584803b00ae027c7054e0f878238366ab8b789b9f013c04d8dcf01f9382e205848116fa355c5bc852108e62322704c0b701622b443848aee9c03035406c8e009c0f02fc04d46658dd61992702c5650ac62f1a701c1fb03fa36ac5c54e019b722cca6ffc0bb016e2b326fec16302ce2cba6fdc40d14dd2bb60fe8aec931f263c2a889889bf315ec0bb82c105160af26cec6d90c1d09766ce825c9bef09d46d14d1f8af2171c68f86c49beb1784374c5c71a3e1ba26f9cd0f0d4137c65ca8bc49bdf2e5457f4ded818e37ae02180889bd301ac6f4805103022e545c7816b1bd6367a6f4c0ab017e02dc0588b8d15a637a45784deb83022e545c7843f02d601ac0288da103f617bc04d80ab017e02dc0588b8d15a62bc46ef83571bb117be0fd806b00a2186c30e85ef0be618ac33c864503a6074413a800b001e364415e812b06e2029409c837f00f2023c57846438c861b643254de98072379e1ab80589b9b37343224de5832e0b626a8cb7915b6375405b8d509bc7058409e809b00fa378630c86d70c19377e0368039011137762a689cc9bb72a644e781251089376602c8dd78b9a00e401d815a8bfb026c2fe86229bab068c0e84da980da36a26e9cd83049a374601081f89b9709340fc4da5829a2d425cac41509012bd61608b94924f0f042ffcd571735002600486591b56079c2ff8b8703ce00242ff85c9124e0b62496cd571681249e49381e70012) (ReplayFast.packedGroup 6 0x3aac5c94e379c6e09ac1444e97963e2b9c58d8d3703423a5a753c09f1d4b029c1334ea1834e0694741c53f1a3d39fe09f8e611b9a36be5828daf16910dde29083769c2704fc7308ea09b2f04fc7308ea5169d364e11c8e82957f0afc5d44203827e029c1018abf172e2db62ac8008957f080c0538abf124e156c5d04abf827e39841018b830472373459c82a1157e371c0af80a7009a026c30d86d90c56192c33c8d57173619bc2ac8ba10a4226f40f781ed06e6176421e84410016069c0d2853f02520ac468f466f84720a84006800f025e0dbc0f742b78bb62e7a101c0a70ab63a9c6e6813f1cc2371c0af804d00122ae415b8e9b16aa2cf45608bb717122ed40ba83c3164a026c06c861b1c3a1b64290843f0c56192c33c812f02560dd41bb82a3053a117c2eb800f05c20b7c10181ea856f04fc730800915723a9c2e48d9307860adc16b43c387820f0a15bc1791d4e04fc0048e611572364c6e68dc702be013404d86190c3e1b5c35c86570cde176c74a8b8f05420adc13a8e7f1c262db26c9cdcd027e39846e3815f009a2d7c5c98e6b02f22f3c6cb809b0c32187c36b86b90cae19bc15b8d931c2707f412d43c39c260f0c7544eab8bb62e3a754c1791d11080e1018d1e9d4f04fc05385c90312156c00482d69d4b176c5c78ea1830637fa74ccbb503062c9273bc61901352ae67458233171104fe053855b027d18f61df892c8c2b0a844dd413f9572060409f81b9837208fc1208b7683732e0411e8bb6827f39dc55c8175030218546e6815f014e028c026813f17022d245af8bb7179e365c033809b0c321b5c31e8e99172607e40fa819d035607ec5b7802d03713a666e68b4900ce057c0268d970136186c36c864b0c56027c15081a303d207ec6cd870b025904fe73b8ab9030218546e6813f16fa2ed45a38e99171e0a847508ea387823a22750ce99171e068c6e68b4700ce057c026809b0c361b6432581ef1d3f14847444e999b9a2d1c033815f014e028c02681f9004a06740d5837d16da2efc01683c11d3104fe2e48ab9030205d416b83c31cee373409f8b0516663a7c6ab8dae9d3f37340af80a7014601340fc8e67004a0674574806500563a6604d8e8f9b5a186426c86d70c0e3a6209fcab902ea060409f85db16a904fe1e18e7702be0134033809b027e186436b860d157206042ed8067014e028c5c481f51cce07ec7478af69c5b176c5c4413f878639dc0af804d00ce026c30d86d90cf2192c3158ab902ea06046ab80670786057c71c85db16ee38b45608bb1087e14844de81eb06ea0ddc14e82a30bae04fa71cce3916a939e629089bc9cef2ae40ba81810c2a373405380b5016e02b405c8b2f16aa2d745af8b5115d62d6c7338da9169e38e65ac82a10a4210fc4de4ab98c2a045c6e6815f014e028c0268b17163a2cac0338ea11cee2ae458f81f9004a3a4c596823f1c7236b405b80ad1cf22c8271cc57b0b06136420c833a9b5b36b40e84ab9822e029c71c8117163a08dc30a8b2b1cee3a846e68b1700ce2ae40af80a7009a355c593843f0a4226f42eb85db053a0a8c5928df9163202d404d861b0db218ac325867903d60dd41bb813f8a7e003416f82e11a3e04fc0954615822e060c58e8ea11b9a2c5c0338185164a08f40bc8b19016a057c053804d0c2a074426c8ea30abe2c845968d57164e0f0404d86190c361b5c36c860d0c963a7c58f82a10a4207ba751c5c904b20b5a750c0a7014606740d181f9163d18560c281790b920b5c0c1811702f22c6405a8dcd162e019c58e8185164a08f40af804d0c8e1a74310809b0c8a1b243268615014e3a7c58f81a3054207bc2aa8e389d3f37340c18b1700ce05e458c80b5014e028c0fa8e6703f63a3c5734e138782384a74ec52117113a6e0bc818516a93a6619a833d00a91b1e36f86c70af13a5e0fd81e89d2b2d1c0bc8b2e8a9f25e42a7897a9d27029c2ad4e2d814e028c0ce81a31c593a4617183329d1f00ac09e807a9d1b2e4c72f8b6e9d1708e41178b969d0f3a1c744cd57177d3a1e05383c10ab22f3a742c521177d3a0e1208b929d03044c5ac4e7f814e363a6c9c275014e364a71ec11316bd373671e817302fe373473ec11316b939ee1e18d969b9b39f40898e7a83a737340e94e7b82e6029c73d4e7d82fa05cc73a4e7b8bb6156c5af4e3d82f605f459280a71c7939e67338ae69cef0efc6ab8b269ceb044c5aa4e73877e3872738c2471c1539be06d826e9cdb18840f486518d3a1942735ce6b1691397e0d58e5e9cd70a845c946758d9219d2734c0db16c5399e036821703e93996124855a9bc3378404d4e6397060a845cb4e6180e2092a72fc071042a07da6d8c1a91b61397605a80ad16a22d2c6f58aea9cb718243084e59854207a272bc06903d138c62c48e309cab047408b8b029ca7172c11582291ca3090c0fc4ae58dda199e36f8666826701bc09985cd1b0603740ae807502f62b9458181191631393e01d8d429c9b194434e86149bd701b4062821b1bd5392e1628b388bfb17f43454e498b9a056c6eb8360849706bc12581f88bf31944008869d0bf138f60bd8e3c9c8f16d42e386cd0dbe1b72722c03d04e5390e0ae81349c83390458c811f1591390608b8115159938fe04f865e9c7b05fc59585db1c73156c5964e37848a363a718c5910b691a5636f8694960b))) (q (ReplayFast.packedGroup 6 0x15942b18bc51796388c050835507c20dfc1e0809b0c361b6433c854d0aa20dcc0078dac9c4700dc10145ed8482026c1b4c6190dae195c130412380e2186c36c85ed0c321b5c306823b00ce01341218e6703ea07e457f81fb033a00ac5ab807b06d2048c0084dfb805a01526e6c0731b37034c054423b9aae08ea5dbc1e7176d2d5e015807e847710fc2ac8e7b02d6019c5e1823b1b362e2c5ab8bb104a2091c4db8e3896af10fc2ac8b569b3708ec2ac843f1c6d26de05a80b7136e2d6211dc559087e2f0c6e68b8b047639ec0b58067009a366c04d80b5016e2d645cd82c51c45366e2ac843f178637345c5823b006e1874364864516ae2ec415e82751b362de46fd80089b9b156421f8bc31cf605ac0338dcd016e02b45cd8e6715f138e65bc85f3173538de5e1824d1c47176c5d84dfb85060b14740870a9b9b0134038824b03f22de4012819d035608fc5b4809b005a3a3a6cdc04d1b452d5e2ed8bc28ab3355c5ab855900ce01345df855b045a09241298255049e2e7c5be8bb5171e02dc0d181691b2e0db47114d97809a2d2a5abc55b087e05ac0338d5716ad34de05b80ad15e52d5e1278253049208b40268b8b17362de405b81a30aae136423a8dac969738846d649b7858a2e6a101c5cb00e207d40fc80a90356080a2fcc1fd1b8115662ac87011d6d156615080951d69080e063822a827f13646d64095849e156a01bc0a71b9a00dc05680b9012a2ba45a18da90ab639fa04ac0a7012a05dc0bc8d570406156c09f8559176a2efc5e782a11cf1156609f82031aae02540bb8559137a17e42ed8eb28bf3080c2ac80a70ab602540ba8b2d0bf210344db45f9812a05d40bc857b0b0610622acc13f014e156c1018d57012a05e40bb81750af6160c1508b25176e2ec429084191bf504fe053813f0ab602540bc81771cc2364a101c09502f200dc05680b902ea045c3858ae71b522ca204ac037016e02d45a88095057e2d4a04ac037016a02b457580b916b636a45ac813f1cc22d3c7498b5f0a422d5404a82a105ba26f45ab83690746269a04ac037016a02b457580b916b636a45ac813f1cc22d3c7498b5f0a4202dc5a880951b9a371c2e6857b16aa38e41508b5d03062c6406c82031cba2d2c71b81568407013401681a10bf207ba01bc13f014e00dc6ab85591cfd00de6e6813f1cc2371c0af80a7009a00dc101817502ee05e42f88d370136186c36c862b0c9619e42ac8d970256366c7574d979aae364c1e18e1301b204bc15782a105462b045da8bb10a420ddc1ba800f05be0b8422f85d71d0607aa1e1cb2d176e0364150812e840700dc6e6813f1cc2371c0af80a7009a080c0c281830be23a4c6cb8d570786366c31586d90c3639d404d4d9b825604b406c82a11649365e74982030306061401b8d971b36355c73acb031c360a844de85551c79366e6cb8e93014e04fc10181850be2060c01b8dcd1cc2371c0af809f009a026c30d86d90c56192c33c8d9b1aae384c06c812f054239d2709cb25164e19bc1bb4d979d26080c0c28d96840704fc7308e131d26029c2f881e70476080c15f8b869c273a4c09f82031a6e00dc6e68e611b8e057c026809b1c260afc0c08e1996a6044c5914e138c361b6433c864b0c56371c0af8e13025a04ac0068d9305422edc6ab83771761384e0af809f014604e46c98d9b1c262d546ab813b027a2ec45878af70a4201041ba837f0115384e15089bd1aae37262ed8e849b372d7c5db8d9b054207ec097800b03d1364e7548b888c47188c04d40379b9a04fc7308dc702be029c026803702ea05dc0bc8eb70be23ad469b82a10136186c36c862b0c9619e47498d5706ce1c2c6c980d90251364e5618b138bb62efa561c4530542148421f84410cde07b40f78373158617641588ea08e172cac21f8b2686cf1c2c5e74037827e029c5898185030617c401b8d570ab22c0c089836696072cb41e08b268c9b39842ac8e7c8be317c411c823b0ab22eda2f8ce61171215646c94037806e2c4c0c18dcd027e39846e3815f014e013404d861b0db218ac3258d570ab20f0c2f88129001603640f78dc9165917c658983c3030a11b41508e9916a90f0e09f8e611c262d3a01bcb1303062c0c749803706cf0f0c5af4037827e398473e82031b9a371c04f804d1c3204f404c8123024a36546cd8b0107720db41b381fb04362f244d381ed16de00dc32686c90be139f670a83c117252c0e5898185027e39847438b031c2f364c7564b039626061474381250272373409f8e611b8e057c04f80a3009a026c30d86d90c56192c33c8d971aae2c0c5af8e9b16b219bc290837303da0dfc03c81fb011e2baa581c1250272060c1018dcd027e39846e3813b027a044c5818ae71bd63a5a6cbc13f1cc22e246cb8b9296272c4c70b8e7d1655385e589843f1aae385c5ac4e87827e029c2ac4b13827e34dc7308eb51b9a371c0af804d03023adc150823901362c4c30d86d90c56192c7498129001607bc75c8e9f179d34de053855b1cf63a1a589c139027e398475a81811d6e08e41508dcd1b8e057c026809b0c361b643258e931d762f3c5ae8d57027604f45df8b1315fe148469b81fb03d93aee75b8eb9887e176c6ca4eb7976a355c21f8bb09d6b385421f8b8e9d6714845d84eb18a9a26fa757c0d9163d3ab65c4823b176d3a660898e989d53) (q (ReplayFast.packedGroup 6 0xdc026816b1cca06e45db809b0c361b64315864b0cf2355c5d88aeb0152090c5c481a30a420ddc4de81eb06ea003416f82e105460a742eb853f0256117c68f4aeb80e23a743c3454f824600dc2bd8aeb179639946ab8b95051a2c0c55d8e0f04ee153a5e5ce651cf63a8c5e74aeb95d60904575813f006e39940dc8481081611b402981a71c4608ea575ce651c8204fc73281b90246355c57582db054237244de42db806e176c5e28b8f01a60b6a575c16900ce013404d861b0db219e4325862b02462f245e58d9501a60a840d1866f06e21d5c09681e906fe01e409c81fb011e2c0209fcaeb027e00dc7474af58db219e2575caeb077a0ee47328d9495d705a409f83c50246019c01b804d0b9a1724240847f081639940dc809b0c361b64315864b0cf22aec1208d57172a069c709849d1b32033c16dc071048602a209fc12300ce01347418af5176a2ddc0b58d57176239940dc8bb70136186430d86d70db2181c33c8e9705b6003c575833d027e0cd2741c3bb07723a2257ace650372019c0b4804d01360d246ab861b0db219e4091806715ea3a0c74685fb1d5f0b245d64e839aae186c36c86790246019c7418bca9d37013404d86190dae181c02a80031b593a5e1bb837117120e1c2ac8af69d1b0ddc5894e838bb62efc5c783710ab20e1c57f4e4196fa176c5c04af58c321b5c3038aeb809a3a3230acb710ab22bba2fdc3c50b92173424c8123179e2d7c5e5848b0c29074657b85591711048e01b812303a22bd405580b5016e02b405c8e8716a22bac12385fa95eb3a6c57a8e9716db09445b64af59d362bd4091803703a2014c1228e831d2e0af41418e409d372bd4091803708da014c74d8e971d5e388c033803716f62e7411d8d5702ce2ef41e085f31c222e32757ce97024600dc240857b048e0af415f841505153ab66ab8e1a9d3707445db87011d353a863808bb69d37048c0e8803715ea3a660298e2317652bd657a82531d32002474b4e99824600dc23f83c50b9a172474d8e9695eb0f14091803708fe120c0e885cd0b923a645db8e971d3e39d424e8af50aca3a84093c12711093a862b283bd00ce013404d86190dae1a141a483d29d3f11fc2e685c91d370b1424e4e998e023a5e091803703a23a3e5ca811716493a3600280549d0f2ecc6968b549d0b04840b085eb16aa0a0c15e4e839a5a0b145d94e819a5a05624e7c8e30aa6239a2f6c5ed139d39d611a823f16e5399e2e685cb00ea0e1c1d989a70aa626920e8c123006e15ec15981d1015602d405b80ad01722d4472e82a115d601b47338d571cea34b45ac8b4d172a39941468b1916be39fe13b8521129939d6159846d0af62ef46f8823b16f60a3413b8e65129a14845e44e67848a02a2575cafb1a5a2baa5a8cb511a5a2e7272ece3d1a5a2d3c2ac8aea9c7b2bec2ac8b8c9c732e4c2ac8b009bbb0a842908882834b18ac3258679034907466ab81d086fb0ef41bdc2531b290dce1a083cc83db01cc1be82e506f6172c1228dcd0152031469f41d1824600dc6ee812303a20dcc15083c107720db40f682531575388e5ca8d2d1c8107b601b82b30af6388c73281ed17022e5413b828d1299388e159846d006e172416b8d2d022e08ea1b9c1d1047205a40918067006e013404d861b0db218ac325867906e606946eecb95022e2c9a1b9c1231576094c1b94abb806e045c0f64ab7848a156a1b9c123006e120420581d10472019c0b482410346069c6cb81ec847737c459441ef809a04fa0f6cb951659069e0b4806704750696150823902d2019c220843d0cde14841b981ef0eb607b41bf853f001606840d381a503f617640948139056201e468f8ab71576010c04849cf9bba273a358c6b10dbe37ee37685dc83a3355c09180371752388c0e883bd07822e545de8b031a5a3a020e8c123006e07447308b1b972a2b0a0e8ce230246366471c812302d2019c0e88241806e2e5408b8b1c83a301c4120804d0136186436b8657006e2e5459081d104b707dc0fd825a83a3187436486450c321b5c303804d004a06740d581d1039e136413b833516360cf46fd4b21822e2c8271cc071024600dc1218e378b9a172423f80a901a6033c24e4d998482019c0b4803716e22e546cc8b1e9c47048c5d480371786388c1dc8b9517922cb46968e3c9c472e4c038824b17020acc0dc816900ce00dc5ca8b2d1b33120406c82770816373a5e5c61d0d9219145c9807104962e0415981b9006e01347468243033e07e40e7802104ea09dc0828b2c84a7094c2ad4ba9806e2e5404a8ac3822e2c7a320c233047a2dca310c481081605a40338b95012a2dc458f823b81b209dc6e741239aae08ec09180b5016e2d745cf82c9175117b62a889d28ab3090c73341238ab208ec5e78bbf0782048c5da85ed171e14843108b7d157e0022310c55904762f3c2f68b8f00ce048455f8b9f0be6366444145ed80ce00dc0268071049609346d58b7d03f20af40fd823f033a09d40e786470c821a7436b86210cae026c12d8161173e0b145ae41238ab208ec5e783c100ce01340b482410136186c36c862b0c9619e40918e61171e14841508ac303de002c09441238ab208ec5e783c100ce05a402682410136186c36c864b16fa048c5c785210542068c0f7412384762df42ac8bcf0782019c0b4804d0482026c0918b9f0bda) (ReplayFast.packedGroup 6 0x4e40f481fb040207f46ab825b1c26176c5ca82a284b72c545808b6f008e17da120c9bd1d622f220f7c0d5000a3984091803717262e240f78481158107be5c9812305be2b0206ac253000b0df411f82b70246019c02681ef0372026c30c861b0c3a1b5c36c86c90cae18ac33c8645000a03545d98b77176e355c5d88dd506ee136416e8d31175d035609181b9054226f46ab80d51a7a2e0206ac37d047e019c09182a1025e035401b804d1b46375413a8e03020a0f0a002c37d047e019c02681ef0372026c30c86d70c0e04fc0918037000a2ecc5bb8b891aae080c5d880a1048234c45d7802f068a0152120c09b0c361b6433c85810af6136427c8dad06aa17fa002c1ef000a2e041208b86800b0df411f8067009a07bc0dc809b0c321b5c32b82b702461934337807104b6136470182b700ce013404d86190dae181c6ca80051a6201541a28bba8cdf07bc0918b931b322b02326cb8d1792096c26c855106f5096e038809b0c321b5c32b8dad033a096a2fbc0c701110e0e0fb81fb04b907be1be823f027e019c0f78e8b070617dc5928b768bef019c026809b0c361b64325862b056e048c1508757025e04b4005813903d207ec10081fd1b2e17da1c1c37d047e019c09f81ef1d162c945bd41ef83de02545c441ef87060df411f82b70466025470a8b710c9a0cf4033804d0136186c36c86790246156c2ab80a103de17fe1f0800f1b6508fe0b481611d0e08fa2fbcaef1bda2d821c1c2b706fa2dec5c68bb3047a01c412781f502d207ec33742b786fa04fc0918037173a0adc1c18ba10bfe0f261c2864917050e16126820287070adc15985491d410ade09f8b59056d0df609180370af60e0c1de83b91d0636541be87011aae2e545d88b7917520a3459382a104ee25221c1c13f02462d6c1c180090bee0e142b288ca870b04fc5ad8383001217dc1708067024200dc0268b73070a026c0b58dc3172a2e7a1c2c037009a18743648645070a2e0c038824d03f20af40ce8db6870b355c5cd81230c910e0e5ad8123006e2c841e48e61070a0e0c2b285db137e0a8c1508b1a87072d6c1e48e611c2e019c026812316420e140b4809b0c361b6433c864b0c56186436b860702420e0a1e4c0370bae2d6c0dc8b210246019c02683c9176e2ddc1c28565158601c426c825d1b5a07ec70243c996b606e4033804d0136186436b865716420f242b2826087930f240388b5b0372019c026809b0c321b5c3038b211b2a00141a48054800b019c026809b0c361b6433c862b024600a4002800100560dc4095866f16020dfc09c81fb01210f265ad81b900ce013404d861b0db219e4325862b0246355c01b83c90902090455d8d99082a102c0d38e12870b2edc5c485651aae0e125c3c5db16f919be033804d1b3d0f26033804d0136186c36c86790c9618ac30c86d70c0e2d6c09181210546176c1c1cd95172639ac3378383137e0f241b84b21827e2d6c15bcb9717420adc01b8481082a2c825adc70104a600dc5ad85d782d2059c2eb4b5b96b2019c5ad8b77012a08c45928b8896b7019c0268b590466026c30d86d90cf218ac30c86d70c0e048c2ab8b5b05420e0c09789bf001a002c1e481ef06e238325adc5570ab6093c32684e706962e425acc13f00ce2e5c0b4809504a62e0c5b98641164b068c6cb4ac38aca0dea37ecb97056e2e82326c06716e2388474d43859762148454e43838246019c026812f000201521bdca9d0aa62a62170c1b91cea17da14ecd89046e2dca0f6c2a110f504fe0918037027e3984122829d06f619342ad8e7b05c22edc1e081ed01a602a42aa878685c339ec091803705c20a8a0f6cbc5177a07b423f437b877a0ee41bd429d853a04fc1228e610246048401b85cd07060b1415e82830ab6079c2f8838501a63734054806d0f0e056429086fd16b204f457c45f19bfe2d3a1c2cb5b02262ca21c1c29d027e09147308123006e156c1c283830be22b0a1c2cbb3176e034c6e6838501512b0e7168b929583176c15145fb81362bd430d45f185421d5c2ed80a901a62f2214ec13f048a00dc14e816902ce3a1416285d7847e153e5ca8b24853b0a7409f8037048a0af414182bf058a386214ec13f048a048c01b829d04a60e0c5db8bb51aae38dc1c2caeb17610e0e1228e61024600dc151848105be0b8615087571c6d0b7e20a8ac285472e3c5e78d57054239e45df429d80ce013409f82450be2026c30d86d90cf2398409182a305be2b045c48bb71aae0a745d842df827e09147308123024200dc16f80cf01521d5c2ed8e6a85bf11b42ed85fa85472adc09f429d8a423a5c4de837505be0b84151829d0bae0e0c1c28d1e847f05a40b58bb4827f00dc2bd813f048e0af415f828b047e153c732824703ce39ec1e08df11b9a2e545df454f878a3a7c741423f827e048c11f8e6503ce091c01b82bf174e355c0698ba5015201c43c38521170d08fe09f8247006e0b1409185cd0b920f1474f8499047e2d345be848b1522156c549854d03cd08fe162854f048e0acc11f855b176d2afe2c48d10847f2d4c1e28037048e0af413a82c50b9a172424c823f157d2d4e15f82c516a508fe033804d047e048c2458a910aa6074e0e9809a8a9f05ac0b08b5c827f153c09f8e651d5904fe09f854f006e2f2c74c8bb4979704fc2a78bb301a62b045bb812300ce)))) (q (q (ReplayFast.packedGroup 6 0x1c2c13b8b7c80230a843a38749129225341b6843f01aa14841b780d917022f3c0d184810816069c07e86270c4a1ae436485f50c9e18b400881e9025200a403b81fb02720224580413f800a2b445648e7f15c502d67328daf012600dc0028ad317122e2c5b88b1f1726032c1e08eab0902102c0d380b51a5a0d5c5a780af15e203e601c805a816b11fc0028ad3019617342e485cb171a12740598af1007202d41d680bb86a6016a05ac03900da032c045814f1c91025e14f829b088210f42ec851f0a3a347a049c0931cca36bc05d80b5012639946d78b950176032c01b80f917622d5475b8bb70a4204b41ab8dd9012e20ac09e8af6825b2ed45aa85cd0b9212645d9848b152103e65ca8daf1b8e04fc09682a1172a03e41e085210eb226f421f81a516ba1b6430d809b015e02f457f823b06ae025a09fc2a1172a032c5af836702560d5c6ec80970fc204ce09e8b0082572f3c2e685c9025502d62bd80b4825712640958bc8825f14842f6412b8542176c4dd848b16bd02ee0028ad915b62b8c1508521137a2e5469a40b585920a1c08280151a8502662b0898a812739940494097807234ea049cb951b25018601f806080a700e41b04037806e08e411b8b76806f02ec5c44005806e014c05a800504a20af41418093058a02642f54093800a2db402940059aae014c01b809300de04dc0108dcb012600dc0bd81cf00a6001458281d103ce090404b814d0cb23704095852104022be204bc0b5000a2c1414985210c71024e0e780b50126025c0298005006e01345998b39025e01c46d5824d03f207ec15e819d1b4d04be0298701025d02d66ab8053016a00dc12882bd04fa1724099806f1b7604fc16c8193015104fe01b805304a20262099c053016a00dc12882bd04fa001459d40b580a615ec09980b502f604fc73882bf051502d605b80b500a600147258b2e8267014c01b857b026608b415e81ef00de05ec09b8df90516008415f81f9053a17c20f7c053000a2ccc1188e27167104ce0998053000a2c140e8855503cd07463808052826707440298133049a07bc034806b171507be0028b05039e014c0e88133049a095412081e7025614842f98b78826700dc0bd80531bf204ca0e8c1cf00a60acc0028b3916822ccc0e883c11d4107460028b4100d6014c01b804d0136384430e812f166e1b2412a86451bee0af20e7c053000a00dc2bd8247057a0afc71a828a80a700140298e33167a01bc01b813701ba043c58740539aae014a091c565079d014e0e880531cc204bc0378037026e03740bd820303a2014c730812f00de00dc09b80dd02f600145828e6101aa048c290810f1615014e0e88053006e06e40f78005006e2d240978b3916822ccc03583c1039e05b400681d3972a2c5a0e7c0b700e20014582804d01361874364864504962c5c13b81d3039e152c0ce83828497001401b8b951c51035606a8b2c84832e6c5c18521174107461298053006e07440f7c06f02f604dc06e8e5483a31904002803716822ccc0e88481082a045c58b41d1800a025459b81a300d62ce405b800d168e18f46cb413f806e02d405b8da51a6d04ae0378037026e03740bd81d080a700145828e6502562edc02985211c39014e095805304862e22095cd571cca00145828037027e01bc0bd813701320374121812b03de1484101cb27021e2c420f7cb8b00de00dc09b80dd02f60014582852103a32c2c0878b1e827f001401b8b49025e01c41218e371c5102662e68098825f00146d7412d8bb63a22095cb2d0247043c58a40d58a422c7a05dc23d16e102660378dbb026e037405480c5019e0572029c005006e2cf45c4806f1ba204da006c16d02e22cac0bd8b46800b00dc0918005015602dc05c800d00a634dc5ce806d1b5226dc04c83c903cd026612a80a880a7003400280b516a5003604c8123000a02dc05680b9001a014c05d8af7176e36a43248bb08177048c0f68099800a02dc05c800d016a02645a886fc8133001405681d1000a02b405a80b91cba003416d8e3880a72e745d98bc91c7a0a844de8521025900367328005016e00dc09180b9001a07b45cb4005824600dc09f80050132014c06a81e7001204ac0978385017639f206ac70100a7001409f81230b9203540298e7b025e07bc15089bd0aaa080a0f7c0051d5a014e0f78005006e014c1208e731c462ed2120c0d50542048c43d423f840223ca0f7c0d5000a0df409180370af62ecc12982a116f6355c5de83bf047637c413b828d12910356002813f0b92035473d812f047e0f040f78e88847f1724101cbcf03df34b416b412f800a0df45e483c1025b355c5de412b924e2e8206ac005012a38541df8ba9171d00365ce8b83049e080a002c13f02460adc00280d503ce0024170800d01770134029887b1192154c0f285210175003609f800501aa002417081e7056e0df40918067024200dc026800d070a2dc446485530a9a38546f48dbd013617bc12e400d971a093400640d58e020012006c037057a09d40268b8d00e2092c6d581f916f607ec0ce823109d5001615b837d027e048c0338037009a08fc0028e611572026c30d86d90c56192c33c80d503de04b45d98bb71aae2ec4575852106ee0dd4006800f06fe04ac0f5813903f6080457b80c7011d04b655c823f00ce0a843ab812f025a090400580d701b2) (q (ReplayFast.packedGroup 6 0x19040b48067000a00a456d8b79171601440d182a11c5e02f45c58b9b000a2b6c2e685cb044e2be410080b111e607a432586d90c36026c23a8bbf1a5a2ef41d988f1078e0e344778353177100a60088029006e34b407c8059012e02f469680051a6a07b204bc2a1002219040b480670b96089c07e8097040202c4479872f11f610fc1b68b7d0136068c73640fd800a34d411f8ac480b30a840688d2d000a172c2c18ad5173e10fc3ab8093044a2d94479820715e600e4046873900b234a46be8b0d17320fec4d740f99a5a19040b4800515a62e0c5b88b8f00a20efc21f80bd000a2b4c6968b8f01a2019c57880b10136187c35c869b01f2066c24184790816103458f81070046349a07ccdd71a85035630f809a8053004401480d516e20a8401b80bd16e62dc45bd85cd0b96089c1d98aef070e080447840d5802200a401b8099017a035206bc3b91c0d0356240840b08fe120c23686410b9a172c11383b301aa0a8406b8b9d15f6080447d88f306d623c206bc3b901ae2bcc05f81a71bde2b9a06bc3b905420324028816900ce02cc1c3809b11e2186410082070dae2d94342803d079a0cf402c40d58c822e0c5788b8d01620ee43104099813202f601c8d42813317342e58227076602641508097017a2e745e28201087e23ca04bc5cb044e2bcc57f843f012e23ca05ec38711e2268c100843f173d02662e5822717062bc45c78b8d087e0e1c484809795da024e01e8d42806f004471740298c8205a4033800515a22b745698ad500a202fc1dc82a10346026c30d86d90c56192c0f481fb040207f45628acf00da010c014873901862b1c04480d7027204a2014c2a10b9a17240f7849d08fd004600880a3014e057c0148b3d16822ccc0358051047a3a4c6d78b491cbe15640fa81f907822cc457481fb002e00cc0498037015e176c74a4093800a2b2c1c48387167e34a45a14029802200a40028ad9013e015c71f8e4480ef00f46ae40298022029c05180050b0215ec149802915b62de45e18077051a2c9c13b8093171607e4012824b09f22f0469584db01322ef2049cbc3054225342a6894e80ef0a4c0148bc301fa0042014c2930372004405380a30b9a16042bd80bd051a00a40bc80771cbe15640fc8159004a024c0958067000a2b445648ae3159a2b3c562805104ee0f04019813d015e1f646f1836b0fa5024e00880a7014601dc0fc81f503f6173401481790ab2056472f81e30af602f4146829300ce057c2c085c90b96024c1d9824b09f213442db809703a20ad4141827716f6399c30a409797922c045e883871aa901de008802902f215ec05e828d0526027c06a807706ae03e42bd828d01aa17340ac8097054204bc29087e71c7e2f1a097cb8116be2c045968277027a1f3204bcb93157a2dc45788b1f169e09dc09e87d30f9a025c3ec407781aa05e404f85810af6080c01c823b09f2096c150812f0b0215ec27c85cb0b9a2e045968bd104ee252c09f894f075a140c1a98944805315ec05e828d052600440af80a7014616040c3807703c6397c2ac81f503f207ec0128029033a04ae12584f91a5500a603385810af6024c12584f9005101de75482a100ee04aa05ec2930022027c05380a302ea060c05e819d06ae37640d28017007207e409941a5813e016a099cea90542069415185db0fc204cc5af41a5887e0d9c5ae8aff0a4204f43f3412b929a25242908366817b00440c18175052606e40af80a70146067414d81cf00ce08e4150812b179e0a8c5ae8bc5078214840d280bd0db2186c3ac809a825710fc2ed812a8537027c08185810af6015c02f801906b213e419d42939d26004212dc09f000a1c2456942038b9a172c1d9815904b60a8409f828304ee2dec5a6820315dd0a0e58c8b2904062b9a12dcb8d169e2dc45788b1f070e04f413b87d0847317242e68499171a2d3c75a8b8f091625d415a89ba840704f41c387de83df17242e68499000a34d456f8add159a122c4dd413f929a25241b5894681fb060c58940d5800a2b4c150813e8023004400281ef15950046008800503de2b62008c06701fa0044038824303ea07ec2ac8e5f02d2366c0f782028053172c2e683b301aa08e40e8802904ee0dec5bd856116fd07460e88553131d08e65c082770471092e065801704770d6402d4239979238e41b3838712b9080e002809315b507be00880710486073e0e781f88127001457183c115a2014404941d192ee26241b5895e839f032c05a419d800a2b8c096c5db15bd03f600882430ab503562e585cd07661c2c5948ae7070e268c15a895c816b005c02b4093800a2b4456e8acf158a08f40198387016600de6f0807e8023004473285d71b5d00466e380050b9a17242e580931cca36bc05a801115b22ec45db80cb0a422e8c164803708fe12741ab805b007600f401c8dd7178e08a45b38af7040e1f1a01bc00515b23adc096835700b600ec01c8dd7178e20aa008c57b051a00dc150801116f22c9c5e180510346036413b894d0bb6154c5df81d50902191c205869d0c5203f2008c2a10af60a3401b813f019600440ce89bd01aa148413b8b80833b0a8409f80cb002200a423f819d163a2dd416481151699067606585cd0b92014413b8b2d16062c8c0d286d90c360b2404d849d16320d5c057805b00722b9a03bc0290546176c7574029887e) (ReplayFast.packedGroup 6 0x9ca303c52b0ba917fe0d581f28bef01ac03484a30a5117d62f485d4855709a415a82aa8be70fac22445f1849a382a2f7c045011517b6232815c807300e4045449b8a8a0ed224ac49b0ba212521afc0cb007e0d7a2f5c14b0261176e1718415066517660598035071a01fa279c0d304cd13be27784f30b0d12c6258858685db0bbc17685868b8f1ce4020821f02a6171a2ebc2e70641171e16785d48b6b0fbc2004579859617522b0c3eb0885157623385d48ab3091c0c28d9a8a9f0fbc6be451f85ce0c9228ec38d00f9088611085d482a7031c0a983a50115140e332824089d70b8c19044db804a0c8a12ac2550ab913663048054897f14d412544bd8d0a0f321e3cd4d078d12ee17183228973031c1d1808c85cf0ba41738586896f010c11083ab0119122e08384418b5e0a1a21ec0691cb10dce05c837287fb11a46ad43cf80ca2d5a02ac04d00a90f262c584ba878f162c25e412980ce04a203fc06500fd07ae03481ea80f7019403d41d580a207521b8c06b06e101f6032807c87230f2c1c843c38b1a0ff21c2c5890b690e0e2c584be86fb162c25b437b8b1612e21bbc6d10d550dd6368866086df1b44352424b8dbe092a1b6c6df0d010da636f865286cf1b2431f43618dae39da170c6d70ced0b7e339866c85b719cc31b42b78d3e1a62151c69f0d210a7e34f8682853b1a7c31a429b8d861ad2149c6c30d590a0e36186a684731bac11c42618dd61aba12fc6710d15096e35c869a84af1b9c2e342538dca171a125c6dd0b8d090636d85c6847f1b8c2e3423b8dc2171a11cc6c50af108c62d385ba840701c46b4409180da0242046c06d011907e603881f883e701c40f941f580e207d20fbc07103ed022e036808a811301b4044408f80da023a098c06f026104d60378134831b01c47284005800a06320f7c00515c507b60028ade83d3001456e41d3800a2b6a0e8c00515a9073e0028ad28373001456841a7800a2b3a0d2c0051599067e0028ac8833b00145634187800a2b120a6c005159504fe0028ad8826f0014570413382ea36d2097c5e91a2d04b62a282248257169c2db40fd8bd2346206bc545075902f60118334813705e424040298ce219f2008c097057e0036008800d00de00140148173026e00546a18adb15b201ac0b98dbb029604e40a6817b000a2b545648e01158a2b1c119804f02da00c405e807b0c1e1b6430d80d701362b741df8d2d15bd02f600281fb0402382456940298b920b5c008c00d00de00440b9813700423944006801100de05cc09b8015024200a45824097800a2b5a014c0cf00ae001456d8ad30a4239945714011801a0044002802915b1004600680110053032c03785cd00ae1c2400a803b1c8500460908b0500de001456d8e6515c61484569824303f200846c1817f025900360068e610022094c6d740118052003404b8011172e001456c80c91cc22e245d885cd0b96024c02b8b67044a00ec01c8dd7007e07f45878af7017a2eba008c00515b2032473085cb002100a604b80290192024c07cc057007609ca014c029012e00347308253000a2b5456d8ae3026634b407e40bd876a05041c487bc8023024c00880b5819e0914133409982ea02a204bc5c900520b5a01bc1a9039500a601b800d000a00a456c4037806e001456d8029001900de00680370052001457180051cc237745694037956e0032014c0770196091473085cb04ce00463848228801b00440148b41006e00345998b3d0c8205e423f8b391a5a2d0c05f83b9000a2b2c064805100d62cf40cb80931662025c0b681d2812f00145658d9f027e07ec6ef8ae8801b00dc0148b4100d6004459e8b330c822cf40068b3900a22d1c31e80051596024c598813f00a62ba202cc183172900a6008806700522ec45bb8b97006e062404c8bb71c3601640bc8e87017e159405a800515b2024c5b3823100a209740fe8097171102660c48b77172e001456c805902f23a1c04c809316cd02660338099016b059c2a74099833e02fc1dc823100a22d2a02ccbb5087e001456c8093012e2e5c5b385cb171208940fe88588053019c00881690c8200a401b80591a5a02645bc8b9b17862ef402883bd017e159404d86190dae195c1308b9a81330044014803700b234b4320816900ce02f41e080f9013204ac0298093019201c42e580b4825700145688dc515ba014404d856506d103e603381690c8202f42e58d2d01f203f4049822502562dc45b08b7b054207f42b288fc825734b407e8093078205a4033805300a22bb412f8afb027e2daa07ec00515a62b7415085211c5503e612b8179000a2b541208e6301921d6c05440bd9a5a05e40028ae317422f240648093077202fc09580fd160207ec6ef819708fd025e0648071012602f402b4059806e00a4008864102d2019c002805915b62de45cd8bbf0126014473d8b69027e014c57c4059802200dc0148059025e025c03885cb01f202840998093016b08ac05a81f6827f08340588d9e82670014096412f813219040b48067000a2b8c5e780931cf604ac0298b0082572dbc058820d01f90266038800515aa03240498099017b005c01c8e5303ed0266002805715a90166014803700b2025e05e819c80b3004401b80590052025c6c94059800a2b545c18059013103f66df8b8081f301c42e5867b03e900a604a8e930022))) (q (ReplayFast.packedGroup 6 0x140c38181e5057a0ad4672450382aa17a411880a300de140c0928481197a15540f284730efd1556038806f1965140e0aa82b50a0607943c34503814a028c03882bd19c908263878209014a028c03887450f3e0af42ad86dd0f390d76104835d02aa1c3c13485550a061e243a2806d00de1ae43cd87068d731db4036806f00f2049461745038f1a1e743c4844d0e8a14cc0f284670f120ab4036806f0a0604943c887068aab08241ae87450f1a1c3c2aa87748c0f144426745558f3a11542c686b886bb179c0aa80a50146027415e826705a50b7e16f8c230702307a16fc38707123252104c15506ba10dc36882090df21d34092807100de32cc0f2874e84131b5c3ac815506ba10dc36885550c0e1b8c104866d0f0908262c480a500da01c400e806f08a6049413482ad196630bc63e820904ae0b7c153827703b632ba371c35d086e1b5c0aa86d10c0e09a4156858900da01bc29585cf0dc6114c09282570a0630bc63e82df04020a9c65b82b304ee0b5405a8cae8dc705541ae84370aaa1b44303806d0dea10e421487630ef60fbc3718d7d0dd2311237ac0a501460af22aac35d086e05543688607014a028c37a86f7057a0ad405280710ee6156c2aa46b984d21ae237bc1e50a6609a4156806d0036004c038845d0a0630ec0a080f718d51bd621887708de70f5c24e46e79a1e177a36ec2b50aa91ae615a86b88da31f643ab84310edd189623583b28c0f02940518071057a156c38282b50aaa1c0a1aec7590e5a0d7439a86d10dee10ac39e85e90c0e1cd4399862508ba0abc36e46078e7a117415784630c0e1b7636e81250e751b463ab842b0e790d7639681550dae1cec1ae846908c21bdc09286e686bb1cec039806d00de1b4437b8125185e32e463e80fb0e6e0fbc37386610872045c3988bef1afa0d74399838719751b9e37b80a3013a01bc39e819b0316328a368c06d00de1e420aac6d7052a1ca4368871102aa1c3236ec5890d8b095c16f8dd28c4b14c43a041558e1e1d9439180a5003a076c16482bf0dc205542cb85890d8a14ac2a286f5055e1b74125871b0d9a189236ec45f08a61da2362c59700da01c411481b704d61c2436686550d8a1bfc29a86dd0e051b8603680710a861b82362c6e70d8a0a84379476580da01c411382230a56150c39181b70e421c6c38784a30a0e165c68e4709870a141c280850d0f1e1d94214832f0ef90556384826b00da01c4037815502b60b242e982268da31b4438847d980da01bc3cdc4690f2303cc0ad475780da01bc3ab478b88c218aa3a4c589056a3442379c06d00de1bcc36246d18dae0a5439486d105821d243c581e50e411e2e052801d03b601c40378c7b195a32d413b870e8e931d243c546d18dae0a5439487490f221b443c5c6f5024a1c5a385c4370f151b4604e801300de1f640f286d10f361c2c13580570e061e2c0c58c7918b6043c5f647d9814a07ec04e806d00e201bc6158c7b0fb232a4106826719611f66038806f194209ac0868c5e8f3701b4037820703fa30b23cac4a306f51e462f481fb014a028c04e8267057a0b5a373c0710dce1e4409e814118c51e46373806d00e2302c09d8c328eb302940518073057a0032368c1fb0da11d26036806f0e921d5e232819702b11d263ab84690e911d5e036806f02b603cc3a4c431086e1dba3a3c36b08851a4e2d186928e1701b4038806f184e32a41008caa8e1301b4038806f044608a416486fd8ba60562379c6f304ee314c63c814318291bce036806f193e31740a18c288dd708fc30085688a0701c403782a9166a140a334c29b0cd11ba603c87688dcf01b4038806f185632840a18c5e8dcb0a6c29246e3856a1d3236ec4a30db91b860e282288c0709ec30183848dbf1ba42ef46b9855a1ae236ec37b0dab141c39146c98d9214d4297879a8d931e4429687948d8b01b403786c90d8a31940a08c348d931b2465246038c061b5236dc1250a060a9a36cc3e507651b5e00d80a302091b46052809d04cd1b26630814318611b1609d813d18191b0e12286c085f322bc44c82f911151ae629981e50482199415241b38366161a35ac069045e38ea359c5990bbd1abe067817901511a0601186811a1a03da356c5350cdd1aae28383830d471a8c1c242ef87ea104c17785868d4f0cac01346a588ca35ba34fc3870702303a34ec56b0d3718043694699887e0dc2348c20100f6393472b468b80e20934054468385c601141d5808d0a860c9a340c4ad0cff16b42c3467d84ca151404182268cf713542a0854301210ade15b86f30d2e0a6c2a685230ae2177233cc0c5011915560f2854d19d911d623a85550bb919de235808702b919ce12382bc8ce30b642acc559093919be250837a8cdb11842fa466188c2100232bc0dd0261194e2a685de8c9f0c3c204464d88021614267464b85d60cd2324c37d0c3b0dbc35943298c3a0e4a18fc31f00320ca2323c0c701191916022839d06430b9419045f78a5e17da310c52d0c4119060e282728c7f0c6420345278a66090413085268c7b16bc1444639862618de1f784048c6b0c4c204462d8bd2124a315c3ef080518a62368d788c4f0c6426a46258a0e0e12310c54d0a4d187e2f4819705a91876130867e8c370c4c6b246198956009a2f9c4ab0952009a0cac44f0be5063e0ca818f015118560db860f81e6) (q (ReplayFast.packedGroup 6 0x65c232849c96c3151c2ea4b33966609025afc46d092d2d762cd859d12e529d614a82d493b7191c2f642fb85f6276a0ffc4fd0a9607fa4fbc42914ea153c4fb4b5b894a14925acc45114512d5e1f8833295f716ac2c38735895a1cd2566c47312391e5617a8afa8dcf012c19186bb804a072a328c507128e2c2a130c45511550816170860c83ff14f42c581ff0496090456686bd04c215ac0fe8b4a83ff07fc35e86550c761e541028b4a88f308bc328425d817e159411a825c84b71b9c35d40d581aa096c23c4b5585222d4e28985bc93d327a44564b518bce0a541184b4f8846286249ac0f304dd18760db826c83ff128c2b581ff041618745a54933926614b4299852f12692d36237847114e12d2e25185248ab7156c2b646e5847e128c372464f88d603cc32746978d2e148a517c2e70645242e4858a2e96930bb419d447f88fe10625a1c435084627725a0c46d0c0927a6217841f13d12cfe21a89e4967b0fd46924b3b885622ca59bc3f50b0d10ce2198b369673153457c4433885610cc4454b37886222b259ac36505ea0eb2599cd6d08892cc60788b2f839209ca596c04502b52cae18b84d29653092c6fd4b27894e134a50fca1f164e115c2268a08964f282c2288a4a964b129c33f4b238b3a177a590c42d085e27e258fc1331a651b660368073013a1b6258ec4a50a96149258dc0f3163311a42044b178846248a58ac42314e52c4e214843913d12c4625581b4961f35241da4b0d8b2a165c4b74b0b8a9a1362486c90d0a6214cc296890e96072c0c298853312212c0e4a0853f14752c060c982d695ff129c19a4afb87ce100257cc69d1c612bde2a885010ad12ade2a08ab695e711542268a4e921b243451c853f127d2bc622c8457100d243629b8539121924ce57885390a6a24ca578caa90a7a24fa577c0410111288622b844d144120ae22c844d10552b062378ac095db0104575c0c501112ba6239846f14f920e65748a9508a620e2574c44d08b220ba573c44d0f592b962398a7495c716ac2c34adf95be115c22c880295c3117c3d74adf944e117c41846a38a5e1a8c2b94add8a7a092a56dc44f08aa2a4250fc44f08b6115450f42f38b5e0bca2eec4710bb92b6622d823e95af12842c98dfc8c33135c268831b0c312b562d6828a95a7010c048490b8a5e242a517ca2f0a7a14ec4864a2f926614fc517490b8a6614c44854ad18086022a567c0c701152b36251852f159735341bd46f9894614bc37c4ac9989a310c2b38c50958f0b2402b8096958b166c2398df49587141c28587f893ef10e44fb4ac188e229aa55ec66b05512aee1fa8026832b34840ca4ab98a0226dc4a3c9470ddd2ade188860694ef141c2b54a318c7626ee35e8568936f16642a885dc935f298c2a88a5e931f15342a98a60931311bc2388a3e8dbb0fac36e497787ee161a4bac47314ed253e132822a929b0c4426a494b863625260e384d4928f1b3c718492d8aa21aca493c24b11fb1b3471842578a6a095a479c4a311dd187630e837a91e314b455648ef8b223472400c54d0e911e6e57285de8e6f2ad429a8aaa80f702e403d470988ca1c22000c23300011bde27f86f68e1f1664387451d855e1cda03fc03300fd0ade2a682b6877302cc28e437181a60f82098c3b906e102be0bf8130806300c4057479182ea041a36bc52d0dad1ab627e86ac879f02b41e7478f80ce01ac4964135826a008c6dd8d4902fa00323c6c5e50461054e02081528efb174c2e784928933065c24c477b848a07820efc1a903bd1dd6063808e8ee7061423f41d5834607523b1c44f0ec51dbe67c8d010a42339a3b2c7650ede14dc29a8a2e8edf1d94554853b14711d9629685310a5e28c23b1c45d08b620023a0c4610805142628487408eb3225c28088908e9b223c3a0c50d11bd1cfe17e82fb11111cf620784808073030401c473b8356072a39bc4531af51cd6257802686e30b741c083708407139c19a41af835e080a399c0e116c51cc620f842308522962396c5f503351c7629d837c8def164c25086f707090d9e29d8d1c837718441b381ba8d6b119c20346519cae194435a45fd85661812057c143015e01f203fc20d00fd0f462fe83d08e1f154426e46058c0a38c22fcc5f9039d1a46251852f06f518fe25384d08c63146c28c84a709a918be233862a8c270fbc233863e89b316442ee41ed88fe07b221ec11517cd076e2a184d6825316140da407b879a1364344400b85ca0de2001c1b103b500061508201000604a4000800b0d21000e318862f0ca2184c21e800300f51a46117869085e70fd4179858683ab08dc0ea470982b217b406e8d828e0b0bcc1bc46ff831e126237cc23f0536148a34bc29b0d2d1bde366865506f91bd61f786e98b5e161a358c03b00b915ce251837c8933119424c42b78a5a11bc15b85750ae61ac429142b788de14b415b86dc8c0f129c303432189a2133c02583208c9314d42a684a30c92148a371c0ef04e51b76226846f08851b5e2a584a50a451b462a28087044d0c1e1838317004d1ae616982590ad5156e1b786be8aab140438e45038e22055405280a3057a1c8c052870f056a1c842ad854d19e90826104871086bb339c624820119dd08260aa870f06ba17a410485030b761d0405280a30b4a1cfc2af82bd0aa60ad467a450382aa1d5c05280a300e2) (ReplayFast.packedGroup 6 0x189260bc3bb02e20d821cec39d0015081e60b8ce3040e333a60bc20d040233325fcc5d102b900be017834117f1304e1f08bfd07ca30462a285f497af0d245eb41b1836207725ebc0550c16097c5eb4a5985c629625fec3e108c60f9227bc4f109ee161a04cc0cf0131060e0c18106805b00b45fcc0b900a92fde05f856707a501861a9806097af12241e94ae386b2017a52cc35104050206040815c886710cc52c49c784da09bc497c04701ed178e2ef85910bc5245e4da842d138d1e1608b811d023e31521ccc3990af11dae3b5820703fa306a3b5cc170402321a390c917125d040e081871b8b5e106234fc69f18dd1c5e38b8c710712304a38bc38d0702304238ac45508b21eaa389c3ef15c51c362a0870c8e2301cc036807100de01e461e8c2b06d604943ad470d88ce0c641da46d5862616d22aac4610c69149e293876b089a1da2293c45108ae1e12108c5031772007436a80130396140c36a8bb9036e2f5c2c487170e421c8c388870d03ca155428682ad0e262adc38a836b042211442b185268dab1b8438d86d517af2f5c394469786d614c434b844297af13ec00f8bd7067604ae2f3812a97af13ec14a85bc8df3162c37c4bd58a8a348a5e9c3ed08892d665ac8bd517a607f45eb4bd58402081c5fc4b5997aa2fdc1068bfc8c33150430c4a918a82133a510c53108be092a324c3b707660bd41b28648929328845ac8a90863b150c18e8948994b08a4062808a905720ac41a84531521328e15884590495328617e857294ef14d453b4c9f80ee0b62355c5350d5532560cb849698fb0e8c2f74a55886e295263dc5ad05192dce5b9832f0a350a0e12c828285e30bc46a44b8396fe009a0c0c287051606045c186f5020d31e60de854689b7005c26d4c6b80820242632c543038a18fa631c54309a13186064819a98bf119c18c840098bb2a94013455b8ab60e0a62dc5cb044a069a26cc46f09b12f162348bc498a7010c32342e5971a0b940064c518f16118402484008e8f0fb43a34c4d8a9a1492622c54109ad310e2348406987702b402a4c3588ce1022619c58d08ba092a46cc1bb11be23ac27e88e48d371a6c2b641bb8376237428088d8837713fc28388e2806700cc10681bb00fd10f608f843c97cb047c08a8be49863007c1914c2f8bd2118424b4c2d85d20c8a614c2bd01420f82613c13502992f8608f811517c1308e04f83e0983f17a4230849c982b09a41534c0f8306042a606c543099d1fce3f9846f0fe1302e6c7803d0142015a175c2eb06752fbe01b8bed851e011c1374bcf81a6379a5e5c56902622d2a5b5c0db021124be48d842d125d245e21b8431122d248e4898922938315442808748925b1544337892d0caa1ae615986bd0d7125fe4e082b512fd2be655f8b6b15f12f265b58652978f15343518b4b070215a25b5c2b316d52f166868400925b24b46f986ac97870a3c1374bc1855e092a5dfc589055e117c4934bb9851e09b25ccc0bf0776367a141c4a305060a6c5dc837a946315345cc82d704b22be2448ca310a4519ae33584448dcb162c37241239122224c2a5889481c302fc09140af81c202ba163c2c70ba90bfe33a82fe977b115c125469b8d360e12086c10f021a2fca5ddc57d05152ee64a581b703c608925b5c25905a5181e1898606958b021c5624b4b8a5e2daa4a5c52f169512662f484988c4f15144a545738a5e15ca058c5410c4d01fe058807e973b150c5ce479181b61e42340cd5700190ec60128680875f0ec42e983ae95bb162c56e4bb784ca098c0544bb588a208ea5d9c0491ac203da357c1b70705092612486ae97632ec455a853714752ec6296853114792ebe115822904c607e25d4c46f1ae5253e040894e876b01b403983b4974f04041454ba589520c342674001816200025d1c2c500192e862be82888ec310a421c8760973f065c2f64b9d895606fc2684a9582e6360a525cae914962a525cdc581099d2cde2d78b36941710dc5054b17962e24ba5cbc1d1172e061a4bbc30d07e2101a2fcc5ab12ed069e0e8800d0bf2069a121c24303e900fe01f805c97330acc55f4b979b56370410081ce877300d41dc4b95835607da5c9c15902ba01bc5c780dd1aa2012400682e5004d093612681f897230ad44ca45f99b5617e25c7c025004236e45c6cd4900192e2e14582870302041a59ec6e9154a2cf25c4c09f09012e1e12881dc8917122c1424b13886e2c4a5c1c28b1703038c2c34b3f89a212a42558273164303ac01344b9808a12e2525c47114e526264c48a4a94b32c8459f8a58954b16bc4bb40ed88d2343401380ed08051ace0e2822a8bc7178c3598a9b08de2a92312c0870c49292e520847314952d0e2168b428baf01242eb4b7f81be161a5aec59116b92b16235849a8eb31d6444a470988a22b120c7c18f015202043844947928e13625bdc43116f52df62c886a296f310c45bc4b7b885228fa5b8cb71085e107c4f74a6794ce107c5454901886210e44804913886210a44894b79885229125bbc3eb089e2cca5b9c5ab09f12dc6524842713c9248e48d841f12452dbe232830f07ae35f420483f116de173c6a483ac96df119424e814f1a920eba294c1e30a512db61d0849c8a530d942944b6b8946148a285c50b0a0e22525b4c5ad09f10bee17e82fa96c317a45b049bb8caa26ea5b3c5e916cb))))) (q (q (q (ReplayFast.packedGroup 6 0x4843fb82af08621fb23fbc43113291f3e2a687f68c3f251415787ce824314246428121168227944ff8a0512b626844fa859d0a6a09a41f5844f048208e42518a0285f7065c3ab861f192904862e28b4113ca27fc502895b134227d42ce82b5055a09a41f5890717221bb4377868f0d2a0dd413d8bf102420bec08883c2972316743298a0296832d044a8843117212546218895096832d045f8cc9508652af65f886049483290455e87ec8db732144f289ff140a256c4d089f50ff6290429a86da957b117422989de889307942244ab380f22aca224c36b07da049455e84489a6711646884a95809634324a9c95b0852254a4ecc2f50d5525561f78afa8fd7343420144e988a6117c4ec44e188a21faa221c7cf08a62552203c40704e60fcc1f881c3037a009a0c0c4e909c20602085c17502150c8e234840307e6056e54a815a808b11a4201840907e60fc41918443008a2a52694c9ff085227aa221c4430645349e27783348dff349c4d0420d841a214a051c0a3014e05f40bb8d290dfe0e9c37e4d2b85f209ca694cc230dfd29062278a409a4f266c283899e9a47151404382288507180429a82830ad5347e4ac850712b534561e2846d0931326e1568d1093df1464268493793de24da54aca9502b931fe2a08d3e98c30c243314b2181e22c825b4c1d716d1317606d810697032e04083492d89fa24b2610c541025d302e2f48de497e311b464a42c385861752354c26b04422e7a14ec0f704e505263548079053a05225accbf1022e31fa3b5cb59022e1daa5c1c0870a8a08aa596c5a50b7523b62308492904f14b42a585688f9b114c5e04445894213f41be444380922cb2090c08708d611b42e28443088a0d940908e810c491f2e15682af0f951d3647682b10f99193628a83130b6e173c2e8864c87170e2c2b4450b904e11cc40e45098a12142c3a688dc8a1323ac28488968013002461f4b559712125259bc5b30e612a8623084088e7f3434203473d966e317234ecaa1155a2aac15b8a96850310ac45a400980120a0401e805701421b04137832f0d390026605803d00ae02843608b55007a015c04e80a10d82302c00480931b6216b4066809f035213c4196832f18c23434398873d09290b7e16f873f17063082004c03d00ae028436084f500112e0e1c68c9a8013302c01e805701421b042d6809d00ee06a4278832d051200245c1826e95c31ff4405841d0ffd0f4e1de856507a51a7606d8e3f020d0a061408c0a83cf079c006445788a212942a5869683fb0e14366863b0d3a07f429241eb88ae2b820d1c1a3046e07aa671cce3101211645154d118b12391a1c5c38b0702148a5c1c03b1705309617b8cf693f301e4612496392c6107c218897292c7258c214896c81a7034c1f249ef88162c4c21189f8926f2c4c4f7843514f924464888a330a7e24da488c53d0a7624422bbc53b10a902c662f8585016115b62c5853517810a9e3338695054e15dc68a43cb879615b24f8c45313e130c60098c30820711ec0814bd9822a2f6267ac10101c919ae3358c1481ab019c21f83bf01a933be0a0800099cb34b467243c18782373a676c3ef0cc133961f78d330cc1338e22b845f106d319e633810d1901282e2188a0a999f13541a884d0999b0ad470f4c4d856a35ca2eec59b0bb91d1e2968c4c869711443a340e1877a0382000c169000100b61a5802c992b17a464a4c1188c63042597c0f5165d2e5e32c8b96987700ac61d4cab829e32aa628c3ef18a131f66ab870100192dc60638c7c8763007c1d8425d877a097258ac43716292d0e5a18b708de7118c3794cbb89522bfa2ffc0471ae9093e12785fe873f0e7c2bc4c3788d216d2349c537186d19c613486928c3f17a423286710c3d2cce229812516651a7634e8384924f16244934c9588ca325265cc2b10a7208ea36dc2690db52c7e58f8660956703ec60e4ab195622acc2a98ab4956315342a88ab0996f122c0824c858b1616344f04c198a7e328a4ddc5350a9a26ec2b9425b84b615a25a1c43913bb10a421889dc93d32d0c4f4476b990a1dac60c4b1f89262c7c24b41b185120a2c12881b08ce7091c133809f0ce532d614a826c8d8f09a43634b5b8aa62d6a659c3e10939324e135828a94eb179c53a4c8b86223112353c71b02021a9a47fc2b1055e23fa39fc2df19250bde39f82f7113d321603a876b190a0834645488f85da0cca17cc017004203da17bc2f90e7e0bdc447473f8e7e0be2047c0c3011d32c66a483ae929715344a54699877e1a6255dc0df157519a62928669054932b62f981c518e12b3e0208ace9957030c654c041011531865c68586982315ec6084c41804200540e54c3f807a017261bc3cb0ad11b9629786e48e3b0bf438e4b2b894e144459543b78ba20eda5f6cbed177129b60e180f104e502d614782d305aa02d41434a4188ba1fc2398c73114da10c421b8a4094ab10c452a4207840e310461b81fd187d29b63988a6d14f92a3e1eb8d3e94db1cc42168a4888e329b42388a8e98af2d345494be782e631825eecbdd18ae04745f34bdd822e04445ee41dd814e07720f3c70103cd2c762968b1c990f0c3c61a4c718a861352637c57d0afe186a62ac27b081a35ca61ec2f506ca2b12615c1e504d20ad415682a48d5f09cc17a86ae9837070c07a827296ef16345bb46258a8a) (q (ReplayFast.packedGroup 6 0xfc4692450189c227cc19785008a1b0c3c20344b781e6183c62181c90a19020623480f30c1e1d0455085e9032e2e7c2c184b90baa020425b47938f3217dc3c94679843619e24fec9fd1402280e270831313ce07040e482111a1a13ec30dc313080a186c25487f294031404270832f140927f62d988d909c20cbc4a249fb82122dac1f98740934310a4411499f87da11cc59949778a5615743b24975886222d24b8c1c91655228621b88a0901f1d8c407845f12cb114c504489b91361ea422887ac9137117c229889a92b7256c40a845b100d256e22e845f141d203e3b1880f15c1200e4ad8802925f1ec422f889e91f30abc3624871807e21c2401ca1108be205a3fbcac1133d1f9640187e48b27164c3fb48a188622592238c47108de25d2440c87f09fe22023f2c9a110251f163f287c5055e23e23f2c2b1055a1f9214ec025004600640e5829c91332c8413741eb83d6227422c87a89007117422d8802912709b4449826e902310c44084893988224ba41acaf1106921d63b188988e2b228c22f87b488ab115438a88ac89c3138428248658f66117c45047f78b2a165c4b844e1807e16cc27d843909c23194022450d83823432270c4e10a1a10e401f85b3008a0844332c46901e625dc307840307e63492270c4fb0a1a10e401f85b3008a1fdc270843913f6219448185890482199421c8853112630ac43a49fb90a60ac43d3486588722192446c429111927ae2a2855c93bb277440484511059277622f845314451fde25387f6888711ec221495d972e0b5a445c45f08a62572286c431111610c428688b4920b1edc15888609207240c50085331209219601f886489732d9425c8b9e920714b429c890292b7117422d880888ab117422a87ae889309a422442a791a6220c3da82a711911e8615782ad0f41060e06d818281db0c34076495386162a4249cc229044a0314654488f96fe03da414c043008e05720ebc1d713f91fde18c8a908baf150c2fa41d78a5a14e449c403f905227ac01f85d703ae1414189866106770fc419d41d7905227ac01f85d7094e084427d87f70b962cbc4ad81d713f51fde41484fb0c0e2e9419945d788c220a427d85af0daa0fbc2828c5f0cc2129c33f800b001a254c13e87f6807f00fc280c4310a0100fe01f88290b96277427d84a70422175c59e888e807f00fc4eec32f13e518fe0068ba3172d00fe41484fb0c7e08442538c65007e280c59e8a050a1a2772502c8b5083a22fa501cb95039e280c28688531126079443a4a039afe2182280c8b10a0222d22acc2d50ab2125a4fdc4a70b5a27ea4f9c431115310a445448999132117c3d546b38a861aca4f5c9f30a0a20a410884fb14060c4c6378d85140a27ac5a44a0589a6135c2c28d6294070a042808a5485030a0446a49eb8c72361407789ea93cf084427d84d304e617be25489e689e702842f74245848a13ca4ffcd0b10c127f655785331275141628285b30eb11416286850511c527ce41489f313fa181c2e584fb094e0cbc2d689ff13f727ec27c49ff93e620a44fe831309f6129c26986070b9608440eb81c912b527f64f9832f166d27ee2d68e930e022e0463d49f3962620a425385b3042213ec21987130b962e944f945d7894e16b42688b270b9615042eb8272911f16b444749f58fe61902081c3ef020527ce5dc8bc301de34924f8c5af07de265201fcc3f007e135a4f5cd2509522cf24f3c4ab0fe527966b58b7e93c710a42188a4293c335ac55242ef85de0cd24efc30501d9276601280190395268622f8a0c933f2b94546499d8f220a124cdcd310b6926666ac800c932f0a3c5dc8bef050d25664ac828a901f114440741938326055a4cac5870b9a100a4adcd0d0cfd0ec600c83b092b309fc73781068fe703d43f9495794422ed4407495388061ac404b867e905316cc46c88290b660cbc2844951886e2352414c8290a0e251621488be920f0a3c49a48298b6623642d985090ff70cbc3e747f9886222ba3fbcc7d09f11fd62148a808fe703bc01347f1997221723f6c45d089e20a23e7c42911751d2621b88ce8dff036c14544e9857602a21fac3f515f5138627484e10fe11aae5db86da8c3f164423281970bd2187c36d82590d360f1424e461f85662af2153c2af056a2ea42378125054e1bb2221c3ef08c22c7c3c5443b85622b72191c463093904861568adc808b225c2848323008a21d430f8121056a1aac21d87f91c621b343338c15024a27ca21dc5350b2e110c2f4843b0dfd1b1609284530d8910ee23082690b2e38c430289270d9a1b2c23686671a1e197424b8493182a31540998ce50876279a37fc46108121fb413946ab93fa1d242a689fa88871814493848513e21fca191c0450c3e25644ab8d1f0a6a110c4934045824203cc23484031632011431583230b060eac2fa89368c3f1aac30f86ff055e1fe43fa8ac30f9e1d2237fc1210c3e165c4cd86ff086e10a44cc899719da0bd4351899c8db717a471246ab8242187c2cb80f30db621d4156860f1632011419181b705ea021c35589048fdb06dc4ec46db81e611a4214862b13d5187e090861f08d203cc315895285071534141412182421fb44ad89a10ff60ad415786da8fdb14243fb8121148232144838951128a10c44f189df0fda14d409286c4928b10c44f049079336267c29a89268fef) (ReplayFast.packedGroup 6 0x17e2172c20704d60cdc19882e50c6e0c361868334886b276419a4331840e10d4160833707de09ac2d58331171a2b843734435852a081c17281c5066e0724048869f15c210d234fc5c912b90b96103826b066e0b940e184bb897618da261c71703920704261869e8e2f0a5428d46e7880a26540258c2c8d3f14642fcc5f907ea009a282c8970a0a214a18cc2950a310bde38b869f18d90b963738636840f0b9410382f7184202c46958d57001a093462d42f784e60cdc172820705ee2a1465d84d309a22ecc2e5830d14420cd217bc27305ca0cdc147820705ee0a5428c84a70b562ecc26a85cb0ba6161c599819907c2103c31642f7866e0c64676420784e60b9414a851b0a1204dc2f482f71a3204bc147833713d234ac3d38739008a07dc10347a788c6142428d85e905ae125c24e847b07b60e9c022868b040f081c3d349e9950a0cdc3718c5119da25664aa830906690bde13982950a12146c17285e9051e256418f82f7033201141f0834593d20d1419f8c0693d3300c1a48d0285ef0c7c284851b05ae39a417b8c03022e325a4acc2e5066e240662884bb19d91e9e480842f12350b9614a82e513d202c4219431b8a822c34185831b004e32ec2fc89ee85cb09cc14a843312b21e9c1608a85066e0fbc37180f513d217cc54a82e5061a2bec19a4a958802174c26a49e9852a0a3c25c4959950a0a5419b85cf0b92174421983ef0dc603d42008afb0a3212ec2f984d09113331c6018113192d1e9e14a843305ae0a3c3d38d9119511e9e07a86e3066e0fbc16b8a85052a0a3c5cb8afb09721acc21ac90d086a1d643d344b9808a10d621c843511ad028e0c280a2866f0cdc25c829505f609bc07989e889730cdc5a98a951112256419b826b084e065c2f4867709712a5619b860f168522264ac8337169a222418f8c3109b603cc3078a9508052d4e17d8426969b19945a14b2184e612ac2548b2092b30cdc58d8b4292070a3c5f78958911311a4235831e821b04345f4485392061e9e4448853112e1e9c22f8b4b8562249a18cc2950631228e33988a296931edc2c488cb0f9a221249bc45f08750cde7488337126e2d5c3304a7b9bd6376a49bca7b084f109c49b43ff87fe0c2436c87f28ecf1dbc3b344279626109a596c5e716592d0608b8c88853b012414e8324967f0124192486f808e352c2c385ff0952072a153c2a710dd2cde6798c8d04ee337235dc6bb06492cd6157899e8033008c00c80f6966717a424e8371184630a416b4b318142029c0cd49598b5a0a1c15d85ad12b12cbe752819a95d72e5c1694319851e11842f4851b063213242fa800b001a0b046c88cb2950b0a3c0aa45478a8e2bac1d74a7d950611cc54b425b8a9a096a213c435084e29f253dc2950bce16ec2d2833892132d3448444af895a12bc528c7f304dd0cde4f485e9168632d414a85bb0b4a09bc02380f700460cda526c87301f6230250cc8a706d623324d1ca7d031620924bbc1e51235259622e844f105d242653d847318ad222e136826f008e3502409c4f1051515d6189851112e2181c59385d304d615d23cbc8e911ce0a545a985e7046232d46a285150b7615fc2bd87971aee06dc4458d7d12ee204c21188d308c219842fa8547037a140c48c488b9166224c21688d318221d9420f8813925a29fa3cbca850f2e107c2118a5f154635f43308461123231e42fa46738f6a0abc44142d98a56157448642d585b219cc16a437d85fa0df23ffca5108a6205a3feca1508a61ffa298c5c50a6225943fe47e1885228623dec7bd08be11443e047bd8f7a114c48447df8fbe117c22887e08fbf268c22987de8f571eb422787aa8fdb195431d8573166a2d2a3e9c7ed149a114c40947d18f5e114c46140b9877602e2347c88b0fa211443e9457583821cfa1bec6550d1e0df42ba83c292af01c403682288a6314c44ab4b2b814207e23cacd8706be08aa30ec6550c3a1a4211cc4a306fa1e5411c44b792a6349425b4b1f9542246458cc1bd04e52c362a0863118892bce23086d494131c340588c5f0632282461a4af1903a114c5344ae5838a0c4c4fa43e785ea0f9a451c8a3176a2322570c4a70e252b6e61f86b104e50f9e1f3866093cb279407b4ac38dc2150c5988b3e958314cc65149f58dc6306c52a46198dc2150c5d28b9d13e90f4e05f83d2896f254c30c44438fb212da081c103088519963ec8664955f12bc5b4417d82fa36ea222c53508892a9628a8c6e951b17345c949538952254a540c535179502e605c8bd6912314b4448469788a21a5a52ac6e1195914a66918529158929065b5826e8fcf290415882ad0fcd290e15787ba948323ec15787c6935b10c421489ac864f0b9c0248326947f38c414186d2945f306c5174a2392321982510c3ef0f1631440778afa901b20342298a3e94072b6c5798a568ce30ad433846ed8a9a1af43768bc90ad527f66888437161920d6578883508be28a248cc315060a1fcc6868740921f06ec4934409880210241f887f291ef1eac15888568f431e843d282b110a120c60498c9e81bb065c2328b9f01ba05623fdc8090562243a3e1c831056224aa280c5010fc60ac447b4501855a0abc3e144e192320ac440941bb93fa138428085070ff606ea280ca030a01283621884371159281e2148a0693cf084418985550cc2279c504c0ef1403))) (q (ReplayFast.packedGroup 6 0xbb6227845d10350b96532897713690a764c789ae83a7074c55685350a7628f2103cca5044907fe4b28a5308a620620f6c74503ca1d7a0e9c5370a6a28ca0e7cd0d144506a66758cf10402312a0cfc5e50b7506762c58aca830f2ac467f417b954610ac52f4161945610ac508414d8862281a063c99d05a102d62e882cf02b1028e5ff8cc50226323a048c429086e285a041c9050a021f9c0ff87c4808b364416b400195b6011400082fb0105022613681bd1131020e0418001066e031c2194083808a000449a404580020cdc022878d011209b40418001011209b413780450bd229ec5758d570021020e0e28082811301142f48001066e02245dc8bc317da02442d78d19038a028c4e3888b07ee05340d840a3945e33b2048c0450bd2000404882d3066e02242d78bed17862ee4051828b035202d45c384a70e26223a05ac08917720cdc2d78001008a028c5f7828a81470cdc5dc85af17da222c1f78ced0dea352c26381ca81230cdc04485af177201142f4800101220b1405180b519da34640e28a2e8123022402285e900020cdc04880a38b5e2fb45e18bb9111e222c14584f10d8502462308ced01222db42ea4089808a17a400083370f1a028c0448d19038a146c284890102c1022604480a3008e08240228001066e05ec61085ab030e13343368bb2830f33b405e80f682f7224c510843482c30c7c612409188c20242022c001012e0112041c51b0f4d01160008337018e020c5dc8187038a06f40228545066e16bc5f68bc30002067428f817b1576058444581b082f701b40bd86d8833b020c5dc8187037a01142a2833717860fbc1ff8662830f0cdc0418bed17862ee402280010b5e061c4498cbb111d061e1f780ef1a9621bc38681ca82f701cc04e8bfd075d058e3e588ff0fd104fe4208a97139623e44c3408388660114000833708ce04fc0b1851904da09bc19b81630c9603d407784b7066a119c18489d902f6126c0418c1282f70eb41d785cf0a8a151c6ed413f827e08220b1c4af0e2504fe2a286d8808b000419b80c7066e01142d782ed066a0cdc00083df008a2ee45e18bed027e05862d7814d911e222c409413f8b5e0bb41f786f501de17fc65d833500e201cc1088c310a3613bc1a18766808b000419b8045018f179c11840a3800209b2022c433008a0226000826e808b00041368045038a12e2022c00104da03bc07a833707de08244aa886f0a3215f419a82e31aca2762000c337000201140518089032e031a091c197034a034c36d80dd83a21c0400340d382c2058c0a6817b033d031e0d285cd0b92127424b8d5707b611ec0f3800d03a61a2c38082bf039e0744290800702c22c12051c04500020a3c6ab800d1b22028c1f08b668147355c00682bf03a20b040d28701000e057c0b281ec808b000419b8045011204bc05185e9032e11ac24e8497027e11ec06340a3808a0004044812f0bd21b6c05185e9032e11ac24e83a7018f03746c186fc81230dc424e408980020a5419b8d71086501160008295066e35c40228b670865011619b8001150a0f7c0cb84650bd2125c20783e1018e2e7c06e80f115f60bba000c001057e1a04000829501120114069819d0122359c17240918002022402280d305960b2414a8323024601140448337012209ac025862f0d75024600082c90596022402280d306462a1419b8187066e0a540488088833b0e6c1cc418780920a74371895881a70e841cf404581120114069895315fe2a42069c08900020b2c14a80d31a32048e2a2855d0865034e0448001024637ac0694123824609ca09fc3a7074a15e2091c00115da0224069c0d31aae0eba069c001052a0a3c19b80d319da17e2044ca85066e04fc0448123039207041988d2e8247022409f833704e62ecc570830c811304fc0228001150a0a5419b818704d607240e0833101120d0c69c8759024631dc08e8c08830f32ec269413f866e061c135813f063e012c25d418784e62a1409f831f09b60b8c3f9413f808a0a54147831901130dc40004045950a0a5419b84c304e61c5c5428295066e0114695831b011104ee50c88e881131c5c19b829500020b2c0228bb3059218c42e98371093a10ca022cae10a31000614a8337040e09ac0008089008a160409a814d03a2067409b813b0582003409f87a7038a184c5488b950c8a073c6778186827706ec09a814d034a04ec3dc40458002081c1358295066e011430982e5984210ca08cc11918cd0116103826b052a0a3c19b82e505ee011208cc1190226316217bc78b085d0b96103800104d60a5419b80918c5e10ca044c207051e1c5c0e481c505ee022416086808113172416b869f1b220222000c20704d60cdc172878b01220b0400086e7068a172c2c0832100190d1610386e7038a07040e4800105ca0cdc048819904d61e2c542829506620f8428284eb06870d141a68343068e30023d3c509026d0c6628483450089000610382e50122066456882c104d61c5c0e282f7026a05340e8819d027e061c5ca81410002073a17bc2070e2e07040e48337150a0c6216fc2df02220bda048c2070dce071419b82e50392024434f8a8503820cc43d382ef09291e9e17285e905ae0a3c6118c2886330cc418c46e785ca081c147826b066e1e2c14a85f9808a10be21c842f116d0b9614a82e5086516ae0e08331894e) (q (ReplayFast.packedGroup 6 0x23c60f40838376082c04180010252183c19782a50b1238c436683350a7a0d346518448869b227449b87ae866b000419783fe854b164408c8589070a1b3419a82a5169e30643d842a595be289c3e182a4866b24ac211891e8253020c1058a1f02320004094834d041f0ab42a340838b66082410780810105083e00081191216082c19a834d06fa083c30f88a4841f04641be8e310d9a1954485836d041e0f2c1c1436d88b60e6a107c11906fa38c4366836d121604a4107839507970bf41cdc61f11690e561ca83c516cd0df643a8129086223da19ac335023210c44b3837109c21f944934371957a0ad430f89c8869b0cbc489420b823216cc46c834d02320dc430781eb121638c409486d30c020df415887b10f5e1ea43d98ad704160f2c482437d886e216a1b8c34d0b6602041048082869b04642d988d9141a04644858e310da618041a68431116222d455c8d1515ed0d3671886cf0d9a0464485858910ea09cc49380e711ee24141a6837d06b71ea465c8854869b1fc43d843358232242a186c10103610b6641a88071782269a0ebc04103ad0a9629f8926853b16241c283351a2109ee21c84290fdd03b618e80ec84f30d6c24942438626090a128c2b51751090e2888b2683ef121c2b441f5887210a44f641e182fe02a208cc1190dc206345618b2118e20d4400041d78b56081a0c6c11903ae31c425582730a86129c2be85810b0a27d40dd8baf008229540c68c210862036c14e894708da10644c441d7823200045728d2b0a860c5c1888207175e13cc0fc41199772046209fc86911922164615887a8233046430781bb0b220e1436686670862219c42b8879185622ca08ccbb9041216cc0dd80830162000455b859109a2160461083850d9a16243d084550986249c4ff81d70a7227044274083810604643d0813f0252242c0f084ff0002162419788810f6621b436288c683c3162443f886b0f621b14462413f800217042258875125e16d417a832f0dee2192094c5911c623444366813f15ba15da08cc083023200041f783130dc618e41978ced152a15f409441cd856a1b7a09fc85d0a7e227a041c083036a0464041c6e3027e020c0dac8c1083e22da041c13f04e6020c07b800112e221d448587a1061a249a09fc1e1036a058c488888709e204fc420882f0fba2094405858b056a1c2209fcb5d027e162c120865d039a25cc4cf897c839b09a415a86c5073609ea09fc13f130e2a5c53e856f056a049433541b5810609cc0f080f50e6a00040fb87a1121616440fa868f125e1f7c4ee82690a0e0e1436686cb0cce1974152827903c607340da82ef03d507de3d0890b03ea1a3c15a87de83eb164468885890f9e141c44288710f6e1b1446541e1810600042ba826c823324342c881bb021321d421740838232042448581eb11b2168404189fd07b5046608482730b620464094c0f50be6000418984d50b96173c2c382511a1a04a40fa82431b560f1a084c27318d6078408481f70a2e23641ef88d90b2210ca0fbc5e903c209cc07a846105ee118428b88d9026e2d820f0c1e1023304641ed41e1821217a400081f704e631ac07a846113ce0c4c17785f31b0a0bdc58884d505b207343bd81e1014e12043be83c50f4200042ea8797086a13c41a68ab106e2129426f83770d7e209a2eac5911a221dac3de41f78baa34ac0fb45d58002078c13980f513ce0c4c2f984d50a561e841ed85890b2234444ee83850d9a1b3c31d88a3163a21922d1c8d7085a22da173c2e7096106362a182f90b46063449c45a385f21acc2d185ab965632a22d1c2250446150c02089e48abb317c058870d14010bde17b86b089a315042ae84d08b430ffc58b459f80a601dc11341a38c86068a1f1c3e30b27230421188d680f31ee4453807910c515c65198a9706d62aaa2aec94d0a3112c66a584b081f7291c07d896a83272c64013415b81e611a4332855d02b615c404f8d83032515c62b8808c8087010c33c45718086183a2aecc410dc5151e43c842b10f914de21889b08a6310dc4084521886e271228fc59704d2180a28dca350a762a9a284c74d055a290a282cae50a321862278c4f1105e114440544f188be114c51244ef8a223192275c9c5055e20da26dc5390a6a2172269c1e50dc9130e428887d11062b043d244bb83be09b2224c437089112e613182c91a26127225bc53b142112be13681bd14a11126214881c886b10d44b9859f131910d62d085a3150d10ce407890b085f1e8468843ff886e10a448e43e3886e10a445c42518ef6078412883c687c31eac229845d11550f7e52688a710c627e43dc42f79c9e0bdc02b437182c60dc21edc16310c623343dc8453119a23a43dc88c110e6221c22488a6878f2cc416b4119901e164c0dd8923023214e464d89ac874f10a453c43a587ae0de21cfc7370a5e23c21cdc0fb14e50e662c583c686e327444238a871536263451b844912790d3655a8a3d13262a2c4a1884d13ba2a7c22489d6868b32ac567849c8687009c55d80db08310cde1f18362866b256c3b186cd0d9e14c2198c5b3087234a2191c57103390c8625084de863f15a41e287ec86371ffc22e844f10590c6618c845d08a62452175c2eb07590c663df844f0f810c364f18507140904665028a66821b04640868bde861316d421342f787ba1272177c0f5039d) (ReplayFast.packedGroup 6 0x2340e181bd0052040c3ec846901e61faa081c121008a06dc0b085911c62347436684a30caa06dc0b08383020610dc52b410388560bf4514408d824201140148103008711940cb88290bd20b541358b9f011a010c19a4103824200a40ad84b31216282c1408283020504862d9802902420db471886cd0caa00041b382810e6214d417883710b920b341678b830da206dc0de81c300e205ec0b5889886e3021c5ea8b070d010bc6043846b000219dc0ac806f06e21724178832b01110dc65ea8d510d010db60438545000217a468c8197151a2a3a1b3c46b0fb203cc28641218052000409083558bd2065c37941219c621b3401480010c9e199c2d987211142151c0908c2b140505ee337869102f50cd66c88b0085e31514235857904d62e0a170c5cf05ad0a0e71886d30c021b3431d8591178d073e734873302ad00a60dd802883430c3c153413f87ae118c1878661154212741788739075d00a60e780290b2204fc35182f500020684153854f1c621b343698545050614bc2c589a1053a2f0429042a78bd2346c33041a1839e00a409f8e310da6151414181a11c621b34297858b06362f0419a41a1839e00a409f8e310da6151414187b6827f073c01487b5054e000471886cd0bd2346468d8b051afa04fc0928536827f2a744de8a4f08ba15b2014ce310d96343c36681cf06fe162c259893306aa000419e813f06ce0684430854d00521f3426c88f48053194471886d30c0215342b483bb0b221b2c687865302e22ce411980bf0d9a18ec2fb86a30b160b84540845900522f043978622834338c4366865506ce1a44251813f00020d5425989330d96343c36986010c7616442c5836d0f9a11d4430854d0ca22ce43a3856908ee02fc39781a108f10db60e78483067a12cc499837f10c20b862c886a31c621b4c30086cd0c7615343288b390ad22a0405f83bb05c212f21b3c85f027f0d5471886cd0caa10ec229813f09461a440fe88ca827f0d5471886cd0876114c15881cf027e20ac225800107ae25e415a860508da18b20fec5910a9a07f21aace310d9a199c3d283550f6a30ac3d143558f8e1eec40087c8827f38c43668667027e114c56e89270a5e23ea16cc7d108b22b9a14ec29d089a114c41b429d9526116441641cf89660d5414e8045036e0d9c2e184b306aa073c2c585911c62347436684a305b10d9e2598045036e073c1b6836702510db6259876486cf01140db88f310690d560dd8045036e14ec0e7859106ce128c3da8bbf086e270a1a6c4211489073e1a6829d00020d34022858906aa06f40e1876506da073c3a587690df623e43aa436d869a01140db87650b2234742518431141d0d56022835508c206dc4858e310d9a19541c182f50cc20d6e2c18b6086ab0d342c48e310d9e0d542e2835b0ff50d5602281b7121621d4094434d83760d342cb80010a7601140db858906ce0e1425186cd0caa0e0c17a82fd0e2a04a43f381bd03860d5467681cf0efe1e1c3818b350eb50d5640a82af13610d36000853b008a06dc34781290a1206f40e1834c82d7008c0b5434d8a76164471883670d9a128c32a874f0706073c17e896886970bd45be41d783ae2eba04dc47301350c8e17e83c2854b00fc493429d8a0e22920b0c53b0a6a058214cc1c515850a2e1f88c60848f2a9432640599aae2e8c00687730b9217340c28481093a091c15f8559042201642bd82bd0516004c5e7813706aa1e342768518852f17242e6847d093a0f5c6ac8d81001907f629981fc830316b40c042518a5a28c2105c535125905ae00f83f481ab05ac06a415d865e266a07dc1591aa2057204dc3ed0d2d020e2f886fc808b06ec1058119008a183c041809b1c621b3432a857309461d943658d0f0da6180431d8591143e249c140894b0ca60a9414c88768137082c02280830c1e040a041c60f02321d9471886cd0caa2ee404185e9032e026c518825101f632842148a1c81f726cc4b580fb056a147a128c757157a3254159847b0d55026e30781190eca187c2188a62808b046410587651c621b3431d86d31772020c04d8251052e0a0c59c894b0b9e09640f1804504e50a5e08c8765013620d43398926847310dc1d34045844632a4655804482072cec469409b82321d945dc8591010617a41b68259053a118408182390d360f14476809b093908e62f484611c621b3434a86550d9616442c489dd0646249c1be82390c3a0b2424b846d0c0a0a5c4df834b1371040e2f481030a062eda14ec25902321d9471886d30c0200042c8834d14ee2ce414e855116f20cbc29b82af10850db62f481190eca38c4366863b0d9e020c2c4837108c209cc1a2822303c60db408c876516910df62148a8886e317a408c87651c621b34367834d06e2089411185d3068a09ca1b8c1190eca18ec2c481e306db252c451434d9c621b3432a858910060c8c1a68bbf13a632844d9434d9092328440b42519c621b2c68786cd0b12338c49384eb0a422f043ed825110590cd621889b2864720245e089a8854b15341c5420b83762ee410581190e91082e1058119113d082e08c820b054a0204191887f177e1f54400883c864720fc5df89c8854b082c08c82a50c3e0dc44c242a58416046415283230faa20fc40087e286472efc43f42a588622972105c1190ec904a61918d1081072ee4041408f8eea)))) (q (q (ReplayFast.packedGroup 6 0x3c66b802d002604146da801518d2047405d8bfa805f04745fd40138026013c66182c50881004e0078cd7187200b4669806117f600ac171802f19be159c009402f805e00b40078cd700c22fec08e8c6906920d4401880f3167d00c66698c3909961324665822b041900be0078cd719a600bc2b2856719c2337c016806117f6013c6618b75168204740ba8c6903361e4409980491a82067c1f786e903020ff45dc85f5098a145a017c02d001e335c0308c3917f600ac009cbfb009e330c5a0811d017231a466e80310f21003e016800f067a0d0402f8bfa801f30e41c682f5078a013c661800f002600cc162802e80672fec01981fb02061762019c04f19860b1466a809917f601340598065005a00cc09c83b90c1a099c753822d06c205b40b48c891b4232ba019c04f19860b1466a809917f601341c680b300ca00b4019868504ce08b41b08c1702da05a466e8c89015e32ba019c37309062cba017ccd500de01c40398caf19a20ebc15087548027003c5fd8cd3187200bc1c686110d120f3c03f80e103f6080466580df19c1003e61c838d006a01ec009803d0076332c63480ab19be12d40608cd300fe00cc308800f05fd03061c68035009e330c04c80c10cea0fec18040c1871a02cc0278cc30c221a241dc83cd027205042418be7195d02ae0168ae281330ef41dd8ce10492337203dc02d00ad013e027811b18d10156016805e809f047c5fd802d0cbd00c620a8b40805b00b40188bfb013e2d0408e8c69082a3172018c09f0182032461c8cc3006204e40a1813d040631a2018c0c11872033466d803119ae0e340648cc3091a032c669802d045202ac1dc861704be0f54070856719c2337c08a83590672105464440318196334c0168229019a336c5ba82e306a60ccc1ca8cdf0ace2252016c0cd19b633742448cdd009e00b46ab8cd8805f182461d402d819a336c1dd807b0d121a1c3048af51b3a00b466980cf01960152016c229019a336c5ba8233046a08bc66a8ce119a200b461c838700fe332c0d5809919ae012c61d8bfb019200bc0188cc2813304c41dc843f027205f4657402f813a0b8c1a980d1004d00b666880cd19b603045fd802f19be00b466582191abd00be67080cd19b629640178cd680f708a40668cdb01560f341c383811872335c0628cd3046a0622027c04f18720304061805583ee2fea027c0cd19b633741dd82290156019402a8c89009e05bc10b4055819a336c66e83bb045202ac050809d02ca330c064809917f6334c015805500f6182c1c6825f19ae0f4c0c4cbf7040a33820b2ccdd02ca01940668cdb077608a40558189042f0d843428217079906260c480cd092a1c62114c0cd19b62dd419e8349067e0d1c5fd8cd719be032c06080c905c629646698c3919860ccc6708565091a08d41278cdd02ca138c1148411009e3222127c0cd19b60d245fd833f19ae0cf40648cc30bb604546444229819a336c1dd806501560f4410bc37f070e356466c420594b2337a101c657195d037e1278cd081a3037c69340cd819a2fec06881f7823e330a018c03118d107a625180870c920f1413841b98b8215340fb8b0a834b0a54596412d807e1812093cd25031900462c08011038a318a008c5cd025a004426582191aae126a008c12d07ca04d43c785810af6160c2a1820506220c2c3ca8c27024e08ac6a48010824f39840dc805103f60e8c10b81e903a2049c10181ee824f159412e8127119504b62c0862707ca150c0e282290cf604b41ce835f0021034e06981a48843305c25e43e5884201cc04e87570c4a2b1418883e48843150c0e28b2109aa0c44000419d91b20672203c46901e6101a1edc59d07b505ae7308bc3051e2ee40d58e5f02d609342d780c68713106c457420589aa172c2c3407d85ba0e2434c820500f9103e3568908861b169418643ff838a04621fac1b700890f7e15a866887b730ac15a879a879706ec47743c98a5a06ec59c43c3914225b42168980876f0ad42a3891684ef307413b8c388767173c1db43a780da01cc1d9439b822a045c5f94395881e138a1c5c4ef00010df62c68ad886e30c4c221433989ce0ce21b3c78506ce044408d8be286cf1e145ec8bda800b00341b28004866b150468b41878aae11f4525818683db07b43ce4325842201cc18fc0710ede1e7216acd8b00ad011e137804703820b5459e41378a2e236409b430d8a1e16e2167c5710d39026e47288e9094a026a078c5a901e209bc07780a704d90a2616782890cc10be62ab81ee85e3009c39e813504350b562c28581095216bc1868026859f150c25581bf09a90a262c2831d1a190a0e2d78ba68137230445388cd013623a20cfc5a9033d08862d6822083bb1ee4157888681e303c413781dd050306f4136426184c222b422788c284c311341304271937630f444840f181d60a041388c41014f2e2c6c686c10512029c08340eb84da09bc07880eb006e2e2a140c2f903bb07745c386ff17150776144828703ba3172113c5350a7a21820d9c1b3040d088656a80db1715086e1fb8cf482f701c4036822682d70934730828682c314d42a6831e803f004c00f83250769056e4ef8bc4824312cc1e48383094214d428d41039cb630ea046c1bb000200a40908045011a070c08185e908ca2d9c17d83dd04d6015c5cf82210436048a081c121008a) (q (ReplayFast.packedGroup 6 0x2ee2148a6e817301440318665085229aa028cb7b08a2053405c8091089616cc4f18b430a82014205ccb79037622a41fc8b7c80c706ec05d8063017e107405c80bf0b2a0e1436686550d22128c36986010b66203c225831b03fa05842a283188173293c229881480c710a42e280b90182114c21c87770ef2018c53840c1817202ec04881bb103611443fe827b190e017c4118545147d02ee21480bf0182206c40f845101761ff2060c0bf08be114c50a80bb14d502fe176880c81770a2c3868c5f07e6049a05cc82108a629ba048c0b91626098405d842914d211443278090817716cc2268b14817302e40dd89471056153414e40b98b8a121405d80b904c216cc05f852701821fdc08c81bf038e056c21340c1817e252413085c1094618541e540bf81721214130844b03760f940438545051610a44fb8b0f069629e205cc1bb11fa121405c80bf10fa199c214826114f230ac483896e817f12142e280bb9056142c5788453084a1e0c3c08063121102e65668924816f32646028113199102ce5fa8117190502be3ec8406815b162c25f40ab88c2246420440638a5a06ec71885910a9a0f2448786d31a662afc4a3823308be18040318568814b0ad459140a185ea2c6a04ecb1b01e61aba04cc5070085014655b831100a101c614880f0808702644758b51008622fa023c047094e2cf2021c04300e10266021895080ff0c4c144407d88b60c8a03dc44f0ac101d629686ec80e70b2c25c403b80760bda036c52d04b5010e03682fb051e01cc475806d032e17a4046800111ba1bcc08c83ff008501ce036829505f501b63db85e90e4601d403980e716a20a540d2800111c635dc6a98cb50b76290427d8515036e20c42bf806d087a237445a84a1006a35f44308227120a22941bd845f029101d6475897511d62514475807511ba00a403086cd0caa00fc2c888e70d221a8c0db82f5008a33b4233854f061101d64758075037638c203ac18d0d9a34245a44073852a09ba038c42311a901b65a8841f117d00c6156803080c702fc1dd842080c300fc718405f861e153c1eb813f07662bbc39c8b5480930ac40244057862231fa02ac4a3073101461eb82ea809f212c417836b1015013629989268093117c29f823a80831534235854503d100f6157823e806b2c7c14082ee806706ec351402b8056273a018c4a50aa614cc0f2826907bd004e197802f0026025c0238031001e09d4009840b00de01c4031806d00e608446248bff19ce33e465f80ad046e00d40198c8f1a02059c06c83c0806b004c018800f00e20844673823717fe01b462480ad00de32fc0398cf900a204ac2058033064a105467e843701a900ce052832f0abd00c6197802f0026077c36080a5012e011a017cc8b023204ac5d8802f11d223ac4538863065e239401884d70ba61b5445b8a190dae0a6c44382ad06f900c60958c8b02320cbc472802f062622dc453845b05ea23a447584a5119a00cc50c83eb08ae01e436b846d0d6e0a7c1c88c9511ad000e33f8002805f04ac645811903b6318c2a182f5062e0c4c25388e5005e00c414c820680672ec447488eb114e28642a583290a4500c603a8bb103c623a447588a7116e2c7422d86b7053e28641c9402f8a862e745d7401386a6004c26b85cf01f2028404f80cb01920b5c5dc82bc8027004c01e8057013a00b61958d2480270d4c009402b8aa2153447040138012004c141803d00ae01dc049809f01420af4168401387ee006c0108009065e00f40958357002616bc08086a7051a11b4011826b080a19046a4826b0566024c096802e80270d5c04983f7004200f4095802b082a036c07f8077092a014c02b84050c8202840f982bd00261c841e183b7035100ae0e2832f07ee00ac1ab80930046006c010812b04d6186c6a4802d005f2ac42ab805300ee0ebc01782df147900be56485a30bda01e2016c3f7083209ac072817f08da024c0dd8077005a17a42fe82d6805b0fdc23f402b86ae024c197812b18de104c24a855704d6004c0158a0d156100ae63b81111939004e0dd85a2801f00040278cc3005e2fec5a0811d18d2036c0ba85eb0066334c0278cc3005e2fec5a08175001e336c015802d00621a2c668822f09223374241811d18d21e442058133002630e4056804d16ea32bc06a8cd905e60e92015c04f198600bc5fd8b4102ea0474634813301b6122c0278cc3005e2fec08e8c69005a2d040ba819b029632bc0a881390f2204cc2d78013187200ac056800f19b62dd415c82c70cb633646968cdd02ba01f466b83a1064e13341364033809e330c1628031809e330c0178bfb1682047463480db02ea32da017c00f19b60d5c02a4013809e330c017814f18d20474009402f801e336c0278cc3005a014c5fd802f033604746348cab07ae0002017c05317f601340078cdb16e2335c0278cc316ea057c0b9817902ee05d46578cdd19aa3224033810f18d2171c6558cd306fe0e5c05b823319b20b741df85fb0d31004e0298bfa801f003c029800f009e330c0178c690e7201040a78cab17f6004c016803302ea3504153819a8027003c0278cc3005a2dd40188cab029e0ea41d5872d02ea2d02007c013001e00ce5a08bfa801f003c66b802d00c1004e0278cc300261e44634802f009e330c0ba8107002a01ea018c11d18d1004e0278cc302ea) (ReplayFast.packedGroup 6 0x70439f85d30c0e23942cc8ae506e2343435a8ad30b9a2a84525883908fa2c0c03c828f0b62161c38285571562341404f8c75189e2ca40a2804e80f30dc45728313154218e423e8a4b0382072468686b515a601e4623402d8626198401688cd08de235a016c0ef01ea17cc18980a1005a2a52050c31301ea17cc0508d2515290286189866108fa0dc441c8ae5065a2394050859901622c0c2ab8ab1179a058c59440a1862619841358186813f01e457e406d909a1534425406b8166045408f8bea80d3150c5cd85d680cf14cc5ad406585ea02ba02cc05900ca019c1c281bb00b1019e2c8805880cb1b3431d806b0f261d7402c86cd00ce0da4032806907fe2ee40db8743055a084c299879880cf01641ff86670eba019c036872a80cf019c03482ad055209a43a8406d80ce01a4155406b8d9a18ec03580690c421c7a02ec58b04ad016e2a8804280b30244393404b88fa11c467e4039809602344838059011a01843668655007e012c01c853d03f612cc2c48045036e2b5c1c182f500022f0c1478bef00b600bc110405b8f8a20145de883280b3012c01c80590002153c22440598096164429e80f304e606dc04c83850d9a1954050838280970234107803f04c214f44934039827200a40318139005200fc158853d0252116471886cd0caa1a444694023828e18cc5e94021857213a200dc59d00d9002e0068503065e002c0de8023060a1fcc189802107de12c42d3862b0ba2174c18a8027144635c428b88d90036167c20b80e51b7605cc086401b842a09341e381f8801709cc1978d7100460c4c010854f07de011400583510072169c2db85cf003500e646c8557156204ec68340238b6a174c01c817b0c6e008c135832b095d008e01180398a9e0cbc31b8ced0122099428285170cbe0cda011c5b50ba630dc2a786370ba200341978ced045600e40a98ca906c6027c27d8db5045632ac16b82b3008a024447280b90b32351c5588ccf059e128426e82930de2178a010c5cd0b6a02446c2832f06a604da006c3ef0b5e00845dc80010a9e00bc18280590b0226541bc800d065e16bc6c68c9300960404011827f05a901665dc8021000200bc2d783ef065e0b9a017c5af07de16d42e6832f065612c2011cd570045006e00d81d68047025c5b1800c8043190401086f50a8607144ab85ee8043173436a8581063a00442e4854307de27c4200800b001a008413f827d0e3601643b9818502f619641a2818f01da07c40df8b108043025c6c5805a8037005c0d94015865e017410d813513c2017405e80150042006c011802f05e102f602e8023002a006c01084c705e1017602e81010b5e0d4c1fb832f177209ac04b81b080bb017405e826b187e030202ec02300ba03bc59f40bb873602ea060c3f70506025c27b405d802a01741fb8023003600842d787f31ac20d0c05e8b251a92004402c81a68013002404b402f898200ba05fc10b181e125a05dcbe9023e3202048c295012102e63b982d6810708ac04182228123179c2df80010a2a02ec17d8091017e224a048cb2d0aae179c11880910b7e000428a8cb5036e010c10580b9017622ec2dd855109f6163c06082b30bbe1bbc1bb84dd094a236a060c5e7046235dc52082fb196a2cb425d85bb0af629d41698c9103320874206848f166d02fe2f385bf000202ec2dd857f06a2198205dccb5036e02442f38043041616fc0008515046222ec65a81b70122179c021820b0aa216fc00085150b76163c6bb80bb0bba25fc2ef40bb996a06dc04885e70086082c2df80010a2a16ec27d857f046202ec1c488ce817715440008d7d119e1bc43008693169d02e665a81b70122179c021820b0b7e000428a8d7710d5027636f824b0d7102462f385bf09f62cb404e8001196a14540db809114b602e43488a5e81730244596809d0bce16fc53084fb0b76163c32a807514bd024665a81b70bce16fc00085150b7609bc6bb8b2d0a0602e417d809109f6163c2bf866108c202ec01a8d7d05ea09e44858c6b08da030405f8983107624c45598a2c817f04843508d0f017d03064c58a35108a2acc49d40bf8976178415982d304b21f142ad8d4f017e257c22f87d6817f313413b838f134902ee2f382311aee27ea05ccb2d11a2108c048409d883e02462f38231165a22f2028c5c9052e125a019c033037616cc4f9809100a202743a4866507fe11242d085331695027605c89f3013a046423080510cca0ffc0e081c90176100c31a87611a1902ee2e181bb04d624142a685e915f102e64f9809d00a200cc0dd89270a5a07d4189866107e60ffc2ae890c813b0144048803303760274493852d0fe9027604887f5037627cc0488051013a065c21c888d0a020684022854d0bd2170c0dd81bd01562a1457c409d8bd209443fa405193e608e421c888d01220144189866107e60fc408c84290efe3492048c0330376024404e8429124e14d4544409d812210e4446823913e610a40dd8e310d9a19543bf85c3011a06ec5dc809d015620840de82b112410246251852f011a06ec2c88d1d00c706dc5dc4051885229fa019c091017602e4228805100c610a450d8b1b05ea164401940918122018c0288b6f05160cca05dc0510122018c05d8b6f0cca0cc205dc05100c6199405c84510fc102e605c8063037616441c286cd0caa014405d86150d21))) (q (q (ReplayFast.packedGroup 6 0x162402281b70d2200644ad824a80330054022803f00c21b3432a81b70d2217140104015811a00540008041001e00fc03086cd0caa18ec181801f0a5e128c34881b704e614a400c401f886222ca00ac001004e0f5c231800f0082023400f8037007202142a280151aae0eb200ac001002a003a013c00f011a007c01b80010082009a01cc00f00020104046801f006e01342a28baf00722a3c013c261001e009c1528531055e151a01cc00f0386000400ac015006500de1478088803f0004020800f00c21b3432a803f0a8a12cc4ab801f036e1a443854021936220542b68a62802b005407b8192801f023403086cd0caa00fc00780630d21003e01c8021011a01843668655007e09d425985b317722f0c5f6828f036e2fbc0e5873b0d5a003c0d6809f19ce145c2d68037132e0aec02e854916e6317202ec03f19ce139c67440398042023403086cd0caa00fc0318691127d008601c808d00c21b2c68784b300022ee45f680071882072c15982bb057200746898629051e17a424c88ed138d001e2f48bb9051e0b4c5f78c41050a3a9c65b4005800a172c010822b00a600142e58021044a2e0c2e481d1012e017406982d7012a001a02ec2c1133100862e58005129e01745d78021002e2b1a02ec08700a6025c15f8998804317342e58baf171e0562002c00500ee17342e4809305ae014c07d4005812e001416082bf01a6037200dc5e908ca006c029803b173d006e00d846500ce065c36d8c0b039e017200dc0670db6000404882b306da1d5c02f84fb00d201145b383c507ba00840218873003623a2034c06700d2302c2f484650d51017e038846500ce065c04886db1816073c1b680bb0376020402f407180ce1b6c2328001032e01a438085f51816073c3ab8b6707ba0d9c010826b0102020c34180431112158c05b40698246302a033c00100ce1d5c0cb846505f63254039847b052d019e13182650eae065c23285f5043e05640f08c9480bf13ec17a8069015901360de8d2a80830244020805f009a02345048748809b013402fc05f0b9e151409f405f861e19842c1812e809b153c2c94041809a01041ec854f178603d40778bb9051e28240e58bef003a00842458ea7018d013618784670a8a0ed45dc81bd081101060208467014500de5f68bb9051e00dc56a4041809a01042a783e2809b0c3c6be83f1009a014c658404d848e0c3c2a783630a2601c2025c28f044101065b7804c805f14d425b4029812200bc01488cd011a026c03086cd0caa00fc0204029919a00bc04680610d9a195401f802900832ee40db8691153900a6466802f011a12cc01488c70082012c0004041919a00bc01488c9011a01843668655007e1a4402083f4809716b4147832f01d500be462887b005e23340dd8e310d9a18ec333804b12522a740f28c2b0002019c4bd8079153100be46681bb0052017c46488cd037638c43658d0f0da6180402588c310b206e40174079851e01e202fc5e9032e0944464404b87fe2332014c091119a017c014804b0086216429c890e80bf017c01482d907c20134000405f9136017c025890e80bf2434014c029004e00a402582a5014201843668655007e017c053c045036e1a4438a405f8052012c152844b00be0f840538000814300a4000805f07fe012c05082a5089624bc3e980a787ae028e1878d5701ad0286013802987fe00a202fc3ff00be00a601488c480bf00040258027054a09840f5854f0065013602f8c8680971eb4157887a805f06ec156804c804f2ee40e286c9177207140de828f17862fb40518027009615f439a82e9000203dc01780a680972ee40de8bed0146009c295804b02d60a3c5e18bb90762167c04b404b977206f40e287651aee2ee40db828f17da14ac1cf855711b2145c0308d0117561b34097873d0caa11f40258cfd081e0282051cbb9038a35dc0de828f17862fb429580db01de1d940b5867d0b3e025c097839f007e028c39e8730814735ac5d08bbb057613940cd80a2815f162c2c688df116e00b400040ad91be22dc17e88a68153275c2a689d48143154c2a88aa880b315442cc823b0dbe02b43758b2906ee1af40b883210ad608f402c401f88c6007c1eb83a6813f068c0ea409b89fa128403086d305261c3a008c4630022175a02cc0591731000e13684a70a22027c26785cb000608442d6832d0136349204fc51100f20c4c19785bd0369000e00184f50b5a1c04143400380f2144455b84a70b5a13e455781d91ab2000c1a785bd164e30341228c53035e0d743b789408007144467d84a709f22adc6ac809f06a6000a04fc51119f22adc2538c0d099e33dc0d785cf07021dbc1868a3a8007129c28884f9175616f41b1831f00060c1c0718b7f17b9026e5bf826e80f31444009803280bb2f945ac40238272002c394802308da292c01a8461163e02ac1358c2f059a0b240d0819103320d14027c22303e202a2011c125055e114c0058729005a013c23e8b89163e197c073818317c2008c28e8a8315160b6c02e404f809e049465e8b45168e002c016828f059a0b044f58cc1056a261c4b989610a762cd2027c125197a0abc22981390016329c0c5828f185e268c4c083ed056a19aa016cae506e200b438687450e0e1e243b681ed0e2100b602780ef005a0fc41f78d251412090c558809a809f18e418982730392) (ReplayFast.packedGroup 6 0x4013802900de00fc0118078800b001402a8002800b00a40018461000217a40058015000a2c7c01d80ab008200b404d8007017e0204006858b00220124749806b001e01b447c80a8800b17a4001800716ba0004016800d042201dc01f81550106001403a401183220664001800108c202040208017003a06f4045803500e6013a005c00108c2020401680410412023c055802516c20104003858300a21d041bc8e4f0c7d0016251858b0caa1b1c1f38572800702bc009804300320004147801f000602b42a8859917da2f0c0028011012a002c03286df1652027415985e91a8218f400d401380320004147801f09f60084009804a803f006414780050022224a00cc04300f600e400f82b5000a00640568001065e2d7400880950016019405286df0dde16341ba867100e1007e00c80ad00020cbc4b140198086154400f4011802200e4021800b000a00542a6802b005e0064006402f82d60a3c5dc8001000a000c2ab8ce9175a029c023402b808600542a680110002007c0184019803200ba00fc5990072002c0028065005e008401582ad0b1a073200dc0850051006615684d280231cc42f48465032e00545af804b0086153401c800b000a019402e809900e20f6c156859b00c62ca4147816b1709002e130806900020d5404b4005800a000400c8061065e0042002c0330016003400280a10e61002e010807f08360182002c02107d2002c0158005006e01a402f806500fa1a341518d0f04a6028c01c801b199a0182005c021000a00dc5dc81c5001a0bf40db806900ca002c051842d00360182002c05f0052010c00a854d003e0d9400281e701f9001600280650072019c0108125055e01842378b76803f00a400280670086001404b801f00a6003400a854d01461be200fc09700ca00f4456804508de0abc690801e807b00f41578058807b0194120803d1ada049402640058a8a0004021801b000a2f54043846b00b6027c044802906062b141b28015056e018204fc06f016a05ea02dc00505860b341658bf904d6016a02bc9031771014e0008c2100ae2adc029808d05f101fe1c5801080f7153400a4069806e116c0104065808614b400a405787ae015a02dc2e10455015600383e28097107c019400b80aa0052003c0010122002c579832f000d002e19780910016010404f80ad005a35c404b80950b3200342c5802900b6012c594401f80f6111c092801e80bf16340104059885a21f2026c87d0dba0112025c46f00c101262408496807b113c0ca4031865e02b200cc42d004100460038543000200c44ab807f009a08940f180070052004400d80a1003202b400a84a5012e150c2ab808d00921494032806900960a6c2c6803c809b000400385430062255c03f8029003600440508d39006e012600a8d59011a0dac639804d03ad00c60e280078092145c46c800701fa02342ab8bd0800f236428b80ad002a0234003802b005e00c401c40498136003446c80490036010c02f809703f6162c05680a300b1012646c809b015a0034250858b0086016c01b802f0092111438e82f50042118433085b506750126350865506de343c35e8049136e15a468a8066800f001c14782551a01028604880a10042024405880e900cd02c664a80e7173e2d9c232819702ae05fc00d800107ae2c2432340a181ce09bc23080e700022a1402085550e822c7c1ad40518b9a0142016c2470059025e050809700820002006c00d11bd02be00680ae815300340544023801a008a016c00d005901b6006806c815b003447240a7801a07b2051c00d03b9028600684f0813f0034581409b801a074a04cc00d05c9025e00681fe812b00340b14093801a2442046c00d156102160068ae8810700343a94079801a1c1a03bc00d0f3d01c60068a4880d300345094067801a1ee2032c00d1015018e006896c80c3003446b405f801a1c9202ec00d1235012e00689aa808b00344da403f801a1d7a01cc00d110d00de00688a680670034460402f801a218a015c00d10e5008600688b6803f003440c4019801a0064008839e803300345d84015801a23a2007c00d132215344c9400d886e00040068043001e233c1ff859110b614e400a80190f5e07ac15881bb1a210066007800d119e1994506401580822832007c00d001e0ffc3e7800d07fe000400587f8801f00cc0dd800100860034007885d09b638c436686cf002a1ec435287f8802b00342c482b1009230cc44f8041115d003e08c81c90002005400782fb032e2d9c13589da802b17a419a86f3156e155c015809303dd003e2c8800115e62434084400d803e14ec046803f00c21b3432a8015004201140db8691003200341f8800f004e1c0c5df875a804f0a3c2574021804e06dc0104027803e02340308019001e1b3432a803f0a7601941c140218c1e0062006c08d0032241c00f853b007e01843668655002a01140db80190d22003c006837b093e19bc01f800910862efc4e64009851e2f0c2d6804b0012161a00fc019011a241c00f8507011a01843668655002a01140db86910042201c2b689a68043023400a801f0a0e01843668655014d007e04c8e310d9a195400a8a3907ea1a4200cc08d0862006400a800f14da00bc03086cd0caa00fc00d8005177222b40db81bd0d220dec24f87710e7a0d3200cc015005e01843668655007e)) (q (ReplayFast.packedGroup 1 0x24d404a80410126025c5dc81b703390026002828f00060004016800700160fc400488d90a2e155c0468d0080132ee42568008801700141478003126a) (ReplayFast.packedGroup 0 0x2440018001005a003400380050012015c05684a1051e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24272 : (runProg 6 (evenMask 217) (s24272,get4 s24272 0) p24272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h84 h89 h90 h93 h94 h96 h99 h103 h108 h109 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24272 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5004 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R (R Z5702 u117 117) u120 120),Z1079,Z1079⟩,⟨(R (R Z2183 u108 108) u122 122),Z6858,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3335⟩,⟨⟨Z287,(R (R (R Z5110 u20 20) u84 84) u93 93),Z287,Z287⟩,⟨Z1375,(R Z5804 u120 120),Z1375,Z1375⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z7200,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3672⟩,⟨⟨Z535,Z5248,Z535,Z535⟩,⟨Z1738,Z6100,Z1738,Z1738⟩,⟨Z2671,(R Z7768 u28 28),Z2671,Z2671⟩,(R Z4105 u117 117)⟩,⟨⟨(R u71 Z748 71),Z5492,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1925,Z6448,Z1925,Z1925⟩,(R u121 Z2958 121),(R Z4621 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5025 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R (R Z5728 u109 109) u117 117),Z1121,Z1121⟩,⟨(R u44 Z2248 44),Z6911,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3388⟩,⟨⟨(R u71 Z321 71),(R (R Z5143 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,Z5841,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z7295,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨Z599,(R Z5281 u117 117),Z599,Z599⟩,⟨Z1760,Z6192,Z1760,Z1760⟩,Z2735,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5530 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1962,Z6532,Z1962,Z1962⟩,(R u57 Z3033 57),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5045,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),Z5754,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2313,Z6990,Z2313,Z2313⟩,Z3498⟩,⟨⟨(R u71 Z361 71),(R (R Z5163 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1638 96),Z5918,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2589,Z7367,Z2589,Z2589⟩,Z3829⟩,⟨⟨Z657,(R Z5308 u117 117),Z657,Z657⟩,⟨Z1831,Z6272,Z1831,Z1831⟩,(R u126 Z2815 126),(R Z4240 u117 117)⟩,⟨⟨(R u90 Z899 90),(R Z5566 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1993 7),Z6668,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z3191 62),(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5780 u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u126 Z2386 126),Z7059,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3575⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1678 1),Z6024,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2640,(R Z7596 u28 28),Z2640,Z2640⟩,Z3876⟩,⟨⟨(R u7 Z707 7),Z5462,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1863,Z6352,Z1863,Z1863⟩,Z2884,Z4480⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5666,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6748,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4971 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5009 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1086,(R Z5709 u109 109),Z1086,Z1086⟩,⟨(R (R Z2188 u108 108) u122 122),Z6883,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3353⟩,⟨⟨Z294,(R (R Z5127 u20 20) u84 84),Z294,Z294⟩,⟨(R Z1390 u89 89),(R (R Z5811 u117 117) u120 120),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u44 Z2459 44),(R Z7217 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3691⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5260 u109 109),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1743,Z6120,Z1743,Z1743⟩,Z2678,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨Z758,(R Z5499 u117 117),Z758,Z758⟩,⟨Z1931,Z6460,Z1931,Z1931⟩,(R u62 (R u57 Z2966 57) 62),(R Z4644 u109 109)⟩⟩,⟨⟨⟨Z35,(R Z5030 u109 109),Z35,Z35⟩,⟨(R Z1127 u94 94),(R Z5734 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6919,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3428⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R Z5148 u20 20) u84 84),(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R Z1472 u61 61),(R (R Z5857 u117 117) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2541 121),Z7308,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩,⟨⟨Z620,(R (R Z5289 u109 109) u120 120),Z620,Z620⟩,⟨Z1764,Z6216,Z1764,Z1764⟩,(R Z2744 u61 61),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5539 u93 93) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,(R Z6560 u28 28),Z1968,Z1968⟩,(R u121 Z3048 121),(R (R Z4910 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5051 u117 117) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),Z5759,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2320 u61 61),(R Z6999 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3517⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1649 96),Z5964,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2598,Z7467,Z2598,Z2598⟩,Z3854⟩,⟨⟨Z678,(R (R Z5423 u93 93) u109 109),Z678,Z678⟩,⟨(R u44 Z1836 44),Z6292,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2825,(R Z4316 u93 93)⟩,⟨⟨(R u90 Z910 90),(R (R Z5574 u93 93) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2042,Z6688,Z2042,Z2042⟩,(R u126 Z3195 126),(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5789 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2393 126),(R Z7097 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3594⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1695 65),Z6040,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R Z7651 u28 28),Z2646,Z2646⟩,Z3880⟩,⟨⟨(R u7 Z719 7),(R Z5469 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1876,Z6380,Z1876,Z1876⟩,(R Z2899 u64 64),(R Z4524 u109 109)⟩,⟨⟨Z1044,Z5673,Z1044,Z1044⟩,⟨(R u57 Z2086 57),Z6762,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u96 Z3306 96) 126),(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5014,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R Z5714 u120 120),Z1098,Z1098⟩,⟨(R u99 Z2230 99),Z6895,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3375⟩,⟨⟨Z298,(R (R Z5133 u20 20) u84 84),Z298,Z298⟩,⟨(R u90 Z1424 90),(R (R Z5819 u109 109) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2489,(R Z7256 u28 28),Z2489,Z2489⟩,Z3713⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z5266,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨Z1750,Z6148,Z1750,Z1750⟩,Z2695,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u96 Z794 96),(R Z5504 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1945,Z6488,Z1945,Z1945⟩,(R u63 (R u57 Z3019 57) 63),(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R Z5740 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6923,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3447⟩,⟨⟨(R u7 Z337 7),(R (R Z5152 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1520 62),(R Z5864 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2556 u117 117),Z7332,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3803⟩,⟨⟨(R Z646 u93 93),Z5298,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u99 Z1805 99),Z6240,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u62 Z2780 62),Z4208⟩,⟨⟨(R u65 Z853 65),(R (R Z5547 u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1973,Z6580,Z1973,Z1973⟩,(R Z3069 u127 127),(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5765 u109 109) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2356 62),Z7036,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3524⟩,⟨⟨(R u71 Z369 71),(R (R Z5173 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5980,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2608 u122 122),(R Z7568 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3861⟩,⟨⟨Z691,Z5444,Z691,Z691⟩,⟨(R u99 Z1847 99),Z6308,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u63 Z2830 63),(R Z4359 u120 120)⟩,⟨⟨(R Z940 u20 20),(R Z5579 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2054,Z6712,Z2054,Z2054⟩,(R u126 Z3202 126),Z4955⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5793 u109 109) u120 120),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u63 Z2407 63),Z7158,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3613⟩,⟨⟨(R u90 Z483 90),(R Z5224 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1703 65),Z6056,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2655 99),Z7703,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3884⟩,⟨⟨(R u7 Z725 7),Z5476,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1893,Z6404,Z1893,Z1893⟩,(R u57 Z2939 57),(R Z4576 u117 117)⟩,⟨⟨Z1050,(R Z5680 u109 109),Z1050,Z1050⟩,⟨(R u121 Z2117 121),Z6782,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321,(R Z4994 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5019,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5719,Z1108,Z1108⟩,⟨(R Z2238 u108 108),Z6905,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3382⟩,⟨⟨(R u7 Z316 7),(R (R Z5138 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1449,(R (R Z5829 u109 109) u120 120),Z1449,Z1449⟩,⟨Z2504,Z7271,Z2504,Z2504⟩,Z3739⟩,⟨⟨(R u12 Z557 12),Z5271,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1755,Z6176,Z1755,Z1755⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4161 u20 20) u84 84)⟩,⟨⟨(R u96 Z804 96),(R Z5525 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1955,Z6504,Z1955,Z1955⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5040,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R (R Z5747 u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6961 u28 28),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3469⟩,⟨⟨(R u7 Z341 7),(R (R Z5158 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1584 96),Z5886,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2582,(R Z7356 u28 28),Z2582,Z2582⟩,Z3823⟩,⟨⟨Z652,(R Z5303 u117 117),Z652,Z652⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z6252,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,(R u62 Z2787 62),(R Z4221 u109 109)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5556 u93 93) u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1981 7),Z6608,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3119 u122 122),(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z5065 u20 20) u84 84) u109 109),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1182,Z5772,Z1182,Z1182⟩,⟨(R u62 Z2364 62),Z7051,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3548⟩,⟨⟨(R u1 Z398 1),(R (R Z5178 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5996,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2613,(R Z7591 u28 28),Z2613,Z2613⟩,Z3868⟩,⟨⟨(R Z702 u94 94),(R Z5451 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u99 Z1854 99),Z6328,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z961,(R Z5655 u109 109),Z961,Z961⟩,⟨Z2069,Z6731,Z2069,Z2069⟩,(R u63 Z3229 63),(R Z4962 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5105 u20 20) u84 84) u93 93),Z267,Z267⟩,⟨(R Z1363 u28 28),(R Z5798 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2423,Z7173,Z2423,Z2423⟩,Z3663⟩,⟨⟨Z493,(R Z5230 u93 93),Z493,Z493⟩,⟨Z1724,Z6080,Z1724,Z1724⟩,⟨Z2661,(R Z7757 u28 28),Z2661,Z2661⟩,Z4064⟩,⟨⟨(R u71 Z740 71),(R (R Z5484 u109 109) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6428,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R (R u57 Z2948 57) u61 61),(R Z4591 u109 109)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5691,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u44 Z2147 44),Z6795,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3325,(R Z4999 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5006,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1080,(R Z5703 u117 117),Z1080,Z1080⟩,⟨(R (R Z2185 u108 108) u122 122),Z6861,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3339⟩,⟨⟨Z289,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z289,Z289⟩,⟨Z1384,Z5805,Z1384,Z1384⟩,⟨Z2454,Z7201,Z2454,Z2454⟩,Z3677⟩,⟨⟨Z538,(R Z5254 u117 117),Z538,Z538⟩,⟨Z1739,Z6104,Z1739,Z1739⟩,⟨Z2672,Z7810,Z2672,Z2672⟩,(R Z4108 u117 117)⟩,⟨⟨(R u71 Z749 71),Z5494,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1926,Z6452,Z1926,Z1926⟩,(R u121 Z2959 121),(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5026 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),(R (R Z5729 u109 109) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6912,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3390⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1464,(R Z5843 u117 117),Z1464,Z1464⟩,⟨(R u57 Z2512 57),(R Z7297 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨Z606,Z5283,Z606,Z606⟩,⟨Z1761,(R Z6196 u28 28),Z1761,Z1761⟩,(R Z2740 u61 61),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R Z5534 u93 93) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,(R Z6536 u28 28),Z1963,Z1963⟩,(R u57 Z3034 57),(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5047 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),Z5755,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2316 u61 61),Z6991,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3500⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1639 96),Z5942,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2590,(R Z7413 u28 28),Z2590,Z2590⟩,Z3830⟩,⟨⟨Z663,(R Z5310 u120 120),Z663,Z663⟩,⟨(R u44 Z1832 44),Z6276,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u126 Z2816 126),(R Z4243 u120 120)⟩,⟨⟨(R u90 Z907 90),(R (R Z5568 u93 93) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1997 7),Z6672,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3192 62),Z4931⟩⟩,⟨⟨⟨Z194,(R (R Z5071 u20 20) u84 84),Z194,Z194⟩,⟨(R u96 Z1210 96),(R (R Z5783 u117 117) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u126 Z2388 126),Z7070,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3579⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6028,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2642 99),Z7641,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3877⟩,⟨⟨(R u7 Z710 7),Z5464,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1870 u108 108),Z6356,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2885,(R Z4484 u109 109)⟩,⟨⟨Z1023,(R Z5669 u120 120),Z1023,Z1023⟩,⟨(R (R Z2080 u103 103) u120 120),Z6749,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5010,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1087,Z5710,Z1087,Z1087⟩,⟨Z2189,Z6889,Z2189,Z2189⟩,Z3359⟩,⟨⟨Z295,(R (R Z5128 u20 20) u84 84),Z295,Z295⟩,⟨(R Z1391 u89 89),(R Z5814 u120 120),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2463,Z7227,Z2463,Z2463⟩,Z3696⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5262,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1744,Z6124,Z1744,Z1744⟩,Z2680,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u12 Z771 12),(R Z5500 u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1936,Z6472,Z1936,Z1936⟩,(R u62 (R u57 Z2970 57) 62),(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5032 u109 109) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1128 u94 94),(R Z5735 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u44 Z2254 44),Z6920,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3443⟩,⟨⟨Z334,(R (R (R Z5149 u20 20) u84 84) u109 109),Z334,Z334⟩,⟨(R Z1473 u61 61),(R Z5858 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2542 121),Z7309,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩,⟨⟨Z621,Z5292,Z621,Z621⟩,⟨(R u99 Z1793 99),Z6224,(R u99 Z1793 99),(R u99 Z1793 99)⟩,Z2772,Z4195⟩,⟨⟨(R u65 Z843 65),(R Z5540 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1969,(R Z6564 u28 28),Z1969,Z1969⟩,(R u121 Z3058 121),(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5052 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R Z5761 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2348,Z7007,Z2348,Z2348⟩,Z3519⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1650 96),Z5968,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2602,(R Z7491 u28 28),Z2602,Z2602⟩,Z3858⟩,⟨⟨Z679,(R Z5426 u93 93),Z679,Z679⟩,⟨Z1837,Z6296,Z1837,Z1837⟩,Z2826,Z4328⟩,⟨⟨(R Z913 u84 84),(R Z5575 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2044,Z6704,Z2044,Z2044⟩,(R u126 Z3197 126),Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5096 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 Z1328 90),(R Z5790 u109 109),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 Z2394 126),(R Z7108 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3595⟩,⟨⟨(R u90 Z472 90),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6044,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2647 99),Z7658,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3881⟩,⟨⟨(R u7 Z720 7),(R Z5470 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1879,Z6384,Z1879,Z1879⟩,(R Z2900 u64 64),Z4528⟩,⟨⟨Z1046,Z5674,Z1046,Z1046⟩,⟨(R u57 Z2089 57),Z6763,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5015,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,Z5715,Z1101,Z1101⟩,⟨(R u99 Z2232 99),Z6896,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3376⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1427 96),(R (R Z5820 u109 109) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2501 u108 108),Z7266,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3733⟩,⟨⟨(R u12 Z551 12),Z5268,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1752,Z6160,Z1752,Z1752⟩,Z2700,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R u96 Z798 96),(R Z5506 u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1949,Z6492,Z1949,Z1949⟩,(R u57 Z3020 57),(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5037,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),Z5741,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2259 44),Z6934,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3451⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,(R Z5866 u120 120),Z1553,Z1553⟩,⟨Z2560,(R Z7333 u28 28),Z2560,Z2560⟩,Z3805⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5299 u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z6244,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,(R u62 Z2781 62),Z4212⟩,⟨⟨(R u65 Z856 65),(R (R Z5548 u93 93) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1974,Z6584,Z1974,Z1974⟩,Z3071,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5061 u20 20) u84 84),Z141,Z141⟩,⟨(R u71 Z1174 71),(R Z5766 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2358 62),Z7037,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3528⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5984,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R Z2610 u122 122),(R Z7578 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3862⟩,⟨⟨Z696,Z5445,Z696,Z696⟩,⟨(R u99 Z1848 99),(R Z6312 u28 28),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u63 Z2836 63),Z4364⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5581 u93 93) u117 117) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2055,Z6717,Z2055,Z2055⟩,(R u126 Z3207 126),(R Z4958 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5100 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5794 u109 109),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u63 Z2413 63),Z7162,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3620⟩,⟨⟨(R u90 Z485 90),(R (R Z5227 u93 93) u109 109),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1704 65),Z6060,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2656 99),(R Z7738 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3885⟩,⟨⟨(R u71 Z733 71),Z5479,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1894,Z6408,Z1894,Z1894⟩,(R u57 Z2940 57),(R Z4580 u120 120)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5684 u109 109) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),Z6791,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3322,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5021 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5721 u117 117),Z1114,Z1114⟩,⟨(R u44 Z2243 44),Z6906,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3384⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1450,(R Z5830 u109 109),Z1450,Z1450⟩,⟨(R Z2505 u108 108),Z7278,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3754⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z5275,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨Z1757,Z6180,Z1757,Z1757⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R Z806 u76 76),(R Z5526 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1956,Z6512,Z1956,Z1956⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4712 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5042,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),(R Z5748 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2299,(R Z6972 u28 28),Z2299,Z2299⟩,Z3472⟩,⟨⟨(R u7 Z342 7),(R (R Z5159 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1585 96),Z5898,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2584,(R Z7357 u28 28),Z2584,Z2584⟩,Z3826⟩,⟨⟨Z653,(R Z5304 u120 120),Z653,Z653⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R Z6256 u28 28),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,(R u62 Z2789 62),(R Z4224 u109 109)⟩,⟨⟨(R Z887 u20 20),(R (R Z5559 u93 93) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1986 7),Z6628,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3120 u108 108) u122 122),Z4922⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5066 u20 20) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5774,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u62 Z2365 62),Z7053,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3550⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,Z6008,Z1659,Z1659⟩,⟨Z2620,(R Z7592 u28 28),Z2620,Z2620⟩,Z3873⟩,⟨⟨(R Z703 u94 94),Z5452,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1856,Z6332,Z1856,Z1856⟩,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5661,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2071,Z6733,Z2071,Z2071⟩,(R u63 Z3231 63),(R Z4963 u120 120)⟩⟩,⟨⟨⟨Z268,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z268,Z268⟩,⟨(R Z1364 u28 28),(R Z5799 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2434,Z7176,Z2434,Z2434⟩,Z3666⟩,⟨⟨(R u12 Z503 12),(R (R Z5231 u93 93) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1726,Z6084,Z1726,Z1726⟩,⟨Z2666,(R Z7761 u28 28),Z2666,Z2666⟩,Z4080⟩,⟨⟨(R u71 Z742 71),(R (R Z5485 u109 109) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z6432,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,(R u121 Z2954 121),(R Z4592 u109 109)⟩,⟨⟨Z1076,(R Z5694 u117 117),Z1076,Z1076⟩,⟨(R u44 Z2151 44),(R Z6808 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3326,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5007,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1081,(R Z5705 u120 120),Z1081,Z1081⟩,⟨(R (R Z2186 u108 108) u122 122),Z6862,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3341⟩,⟨⟨Z292,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z292,Z292⟩,⟨(R Z1388 u89 89),(R Z5807 u117 117),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u44 Z2455 44),Z7203,(R u44 Z2455 44),(R u44 Z2455 44)⟩,Z3689⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5255 u120 120),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1740,Z6108,Z1740,Z1740⟩,⟨Z2674,Z7841,Z2674,Z2674⟩,(R Z4112 u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z5496 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1927,(R Z6453 u28 28),Z1927,Z1927⟩,(R u121 Z2961 121),(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5027,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R Z5730 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u44 Z2250 44),Z6915,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3425⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1469 u61 61),Z5845,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 Z2518 57),Z7298,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨Z609,(R Z5285 u109 109),Z609,Z609⟩,⟨Z1762,Z6200,Z1762,Z1762⟩,(R Z2741 u61 61),(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R u1 Z828 1),(R Z5537 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1965,(R Z6548 u28 28),Z1965,Z1965⟩,(R u121 Z3046 121),(R (R (R Z4907 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5048 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R Z5757 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2318 u61 61),(R Z6992 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3501⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1640 96),Z5956,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2593,(R Z7451 u28 28),Z2593,Z2593⟩,Z3833⟩,⟨⟨Z669,(R Z5419 u93 93),Z669,Z669⟩,⟨(R u44 Z1833 44),Z6281,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u126 Z2818 126),Z4248⟩,⟨⟨(R u90 Z908 90),(R (R Z5569 u93 93) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2030,Z6680,Z2030,Z2030⟩,(R u62 Z3193 62),Z4932⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5090 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1222 96),(R Z5784 u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u126 Z2390 126),Z7073,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3589⟩,⟨⟨(R Z436 u89 89),(R (R Z5185 u20 20) u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1692 65),Z6032,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,(R Z7643 u28 28),Z2643,Z2643⟩,Z3878⟩,⟨⟨(R u7 Z714 7),Z5466,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,Z6360,Z1871,Z1871⟩,Z2888,Z4492⟩,⟨⟨Z1032,Z5670,Z1032,Z1032⟩,⟨(R (R Z2081 u103 103) u120 120),Z6753,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u126 Z3302 126),(R Z4974 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5012,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,Z5711,Z1088,Z1088⟩,⟨(R u44 Z2196 44),Z6892,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3372⟩,⟨⟨Z296,(R (R Z5129 u20 20) u84 84),Z296,Z296⟩,⟨(R Z1393 u89 89),(R Z5817 u109 109),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u44 Z2472 44),(R Z7254 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3707⟩,⟨⟨(R u12 Z547 12),(R Z5264 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1746,Z6128,Z1746,Z1746⟩,Z2683,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R Z782 u32 32),Z5501,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1937,Z6476,Z1937,Z1937⟩,(R u62 (R u57 Z2971 57) 62),Z4668⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5033 u109 109) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z5738,Z1129,Z1129⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6921,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3445⟩,⟨⟨(R u7 Z335 7),(R (R Z5150 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1509 62),(R Z5860 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2547 121),Z7320,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨Z623,(R Z5295 u120 120),Z623,Z623⟩,⟨(R u99 Z1794 99),Z6232,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u62 Z2774 62),Z4196⟩,⟨⟨(R u65 Z847 65),(R Z5542 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1971,(R Z6568 u28 28),Z1971,Z1971⟩,(R u121 Z3059 121),(R (R (R Z4913 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5054 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5762 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2351 62),Z7030,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3521⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1651 96),Z5972,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2605,Z7510,Z2605,Z2605⟩,Z3859⟩,⟨⟨Z680,(R (R Z5427 u93 93) u117 117),Z680,Z680⟩,⟨(R u44 Z1838 44),Z6300,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u63 Z2827 63),(R Z4340 u109 109)⟩,⟨⟨Z917,(R (R Z5577 u93 93) u117 117),Z917,Z917⟩,⟨Z2052,Z6705,Z2052,Z2052⟩,(R u126 Z3198 126),(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5097 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5791 u109 109),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2401,Z7146,Z2401,Z2401⟩,Z3596⟩,⟨⟨Z473,(R Z5208 u93 93),Z473,Z473⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6048,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2649 99),Z7659,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3882⟩,⟨⟨(R u7 Z722 7),Z5471,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1885,Z6392,Z1885,Z1885⟩,(R Z2904 u64 64),Z4548⟩,⟨⟨Z1047,(R Z5677 u120 120),Z1047,Z1047⟩,⟨(R u57 Z2095 57),Z6764,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5017 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R Z5717 u109 109),Z1103,Z1103⟩,⟨(R u99 Z2233 99),Z6901,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3378⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5821 u109 109),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2502 u108 108),Z7267,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3735⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R Z5269 u109 109),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1753,Z6168,Z1753,Z1753⟩,Z2706,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨Z799,(R Z5522 u93 93),Z799,Z799⟩,⟨Z1950,(R Z6496 u28 28),Z1950,Z1950⟩,(R u57 Z3021 57),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5038 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R Z5744 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6937,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3456⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u63 Z1566 63),(R (R Z5869 u117 117) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2576,Z7334,Z2576,Z2576⟩,Z3806⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5300 u120 120),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z6245,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,(R u62 Z2783 62),Z4216⟩,⟨⟨(R Z859 u89 89),(R Z5549 u93 93),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1975,Z6592,Z1975,Z1975⟩,(R (R Z3093 u28 28) u64 64),(R (R (R Z4917 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5062 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),Z5769,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2360 62),Z7038,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3531⟩,⟨⟨Z387,(R (R (R Z5175 u20 20) u84 84) u120 120),Z387,Z387⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5988,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R Z2611 u122 122),(R Z7588 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3864⟩,⟨⟨(R Z699 u94 94),(R Z5446 u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u99 Z1850 99),Z6316,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u63 Z2839 63),(R Z4380 u93 93)⟩,⟨⟨Z943,(R (R Z5582 u93 93) u117 117),Z943,Z943⟩,⟨Z2056,Z6719,Z2056,Z2056⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),Z4960⟩⟩,⟨⟨⟨Z247,(R (R (R Z5103 u20 20) u84 84) u93 93),Z247,Z247⟩,⟨Z1341,Z5796,Z1341,Z1341⟩,⟨(R u63 Z2415 63),Z7171,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3635⟩,⟨⟨(R u90 Z486 90),(R Z5228 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1712,(R Z6064 u28 28),Z1712,Z1712⟩,⟨(R u99 Z2658 99),(R Z7740 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5481 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1895,(R Z6412 u28 28),Z1895,Z1895⟩,(R u57 Z2945 57),Z4584⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5685 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),Z6792,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3323,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5022,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,(R Z5722 u120 120),Z1115,Z1115⟩,⟨(R u44 Z2245 44),(R Z6907 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3385⟩,⟨⟨(R u71 Z318 71),(R (R Z5141 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1455,(R (R (R Z5832 u109 109) u117 117) u120 120),Z1455,Z1455⟩,⟨(R Z2506 u108 108),Z7292,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3756⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z5278,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨Z1758,Z6184,Z1758,Z1758⟩,Z2722,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z811,(R (R Z5528 u93 93) u117 117),Z811,Z811⟩,⟨Z1957,Z6516,Z1957,Z1957⟩,(R u63 (R u57 Z3031 57) 63),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5043 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R Z5750 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2304,Z6976,Z2304,Z2304⟩,Z3488⟩,⟨⟨(R u7 Z343 7),(R (R Z5160 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5906,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2585,(R Z7359 u28 28),Z2585,Z2585⟩,Z3827⟩,⟨⟨Z654,Z5305,Z654,Z654⟩,⟨Z1818,Z6260,Z1818,Z1818⟩,(R u62 Z2790 62),Z4228⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1987 7),Z6656,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3121 u108 108) u122 122),Z4926⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5067 u20 20) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1205 u20 20),(R Z5775 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 Z2367 62),Z7055,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3572⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1666 1),Z6012,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u35 35),(R Z7594 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3874⟩,⟨⟨(R Z704 u94 94),(R Z5456 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1857,Z6340,Z1857,Z1857⟩,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5663,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2074,(R Z6738 u28 28),Z2074,Z2074⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4964⟩⟩,⟨⟨⟨Z269,(R (R (R Z5108 u20 20) u84 84) u93 93),Z269,Z269⟩,⟨Z1372,Z5800,Z1372,Z1372⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z7178 u28 28),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3670⟩,⟨⟨Z519,(R (R Z5232 u93 93) u120 120),Z519,Z519⟩,⟨Z1729,Z6089,Z1729,Z1729⟩,⟨Z2667,(R Z7766 u28 28),Z2667,Z2667⟩,(R Z4092 u109 109)⟩,⟨⟨(R u71 Z745 71),(R Z5486 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z6440,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,(R u121 Z2955 121),Z4600⟩,⟨⟨Z1077,(R Z5695 u120 120),Z1077,Z1077⟩,⟨Z2161,Z6818,Z2161,Z2161⟩,Z3328,Z5002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5008 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1082,Z5708,Z1082,Z1082⟩,⟨(R Z2187 u122 122),Z6876,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3351⟩,⟨⟨Z293,(R (R (R Z5113 u20 20) u84 84) u93 93),Z293,Z293⟩,⟨(R Z1389 u89 89),Z5809,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2456,Z7204,Z2456,Z2456⟩,Z3690⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5256,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1741,Z6112,Z1741,Z1741⟩,⟨Z2677,Z7842,Z2677,Z2677⟩,Z4116⟩,⟨⟨Z754,Z5497,Z754,Z754⟩,⟨Z1928,(R Z6456 u28 28),Z1928,Z1928⟩,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5029 u109 109),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1126 u94 94),Z5732,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6918,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3427⟩,⟨⟨(R u71 Z330 71),(R (R Z5146 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1470 u61 61),(R Z5854 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u121 Z2535 121),Z7304,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨Z615,(R (R Z5288 u109 109) u117 117),Z615,Z615⟩,⟨Z1763,Z6212,Z1763,Z1763⟩,(R Z2743 u61 61),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u1 Z830 1),(R (R Z5538 u93 93) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1966,(R Z6552 u28 28),Z1966,Z1966⟩,(R u121 Z3047 121),(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5049,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z5758 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2319 u61 61),(R Z6998 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3505⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1642 96),Z5960,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2596,Z7466,Z2596,Z2596⟩,Z3835⟩,⟨⟨Z675,(R Z5420 u93 93),Z675,Z675⟩,⟨(R u44 Z1835 44),Z6284,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z2821 u117 117) u120 120),(R Z4313 u93 93)⟩,⟨⟨Z909,(R Z5570 u93 93),Z909,Z909⟩,⟨Z2031,Z6684,Z2031,Z2031⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5092 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5786 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2391 126),Z7080,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3591⟩,⟨⟨Z440,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z440,Z440⟩,⟨(R u65 Z1694 65),Z6036,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2645 99),(R Z7650 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3879⟩,⟨⟨(R u7 Z716 7),Z5467,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1873,Z6368,Z1873,Z1873⟩,Z2897,(R Z4500 u117 117)⟩,⟨⟨Z1038,(R Z5672 u109 109),Z1038,Z1038⟩,⟨Z2083,(R Z6754 u28 28),Z2083,Z2083⟩,(R u126 (R u96 Z3303 96) 126),(R (R Z4975 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5013 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1093,(R Z5713 u117 117),Z1093,Z1093⟩,⟨(R u99 Z2226 99),Z6893,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3373⟩,⟨⟨Z297,(R (R Z5132 u20 20) u84 84),Z297,Z297⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5818 u109 109),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2484,(R Z7255 u28 28),Z2484,Z2484⟩,Z3708⟩,⟨⟨(R u12 Z548 12),(R Z5265 u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1749,Z6136,Z1749,Z1749⟩,Z2694,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z788,(R (R Z5503 u117 117) u120 120),Z788,Z788⟩,⟨Z1939,Z6484,Z1939,Z1939⟩,Z3018,Z4676⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5034 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z5739 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6922 u28 28),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3446⟩,⟨⟨(R u7 Z336 7),(R (R Z5151 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1510 62),(R (R Z5863 u117 117) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2548 121),(R Z7322 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3801⟩,⟨⟨Z625,Z5296,Z625,Z625⟩,⟨(R u99 Z1799 99),Z6236,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u62 Z2777 62),(R Z4197 u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z5543 u93 93) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1972,Z6572,Z1972,Z1972⟩,(R u121 Z3060 121),(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5058 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5764 u109 109) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2354 62),Z7035,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3522⟩,⟨⟨(R u71 Z368 71),(R (R Z5172 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1652 96),Z5976,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2607 u122 122),Z7520,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3860⟩,⟨⟨Z689,(R (R Z5428 u93 93) u120 120),Z689,Z689⟩,⟨(R u99 Z1845 99),Z6304,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2828,(R Z4356 u117 117)⟩,⟨⟨(R Z938 u20 20),(R (R Z5578 u93 93) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2053,Z6708,Z2053,Z2053⟩,(R u126 Z3201 126),Z4954⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5792 u109 109) u117 117),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),Z7147,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3610⟩,⟨⟨(R u90 Z476 90),(R Z5223 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6052,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2651 99),(R Z7695 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3883⟩,⟨⟨(R u7 Z723 7),Z5474,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1888,Z6400,Z1888,Z1888⟩,(R u57 Z2936 57),Z4564⟩,⟨⟨Z1049,Z5678,Z1049,Z1049⟩,⟨(R u121 Z2112 121),(R Z6769 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3320,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5018 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5718,Z1105,Z1105⟩,⟨(R u99 Z2235 99),Z6903,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3380⟩,⟨⟨(R u7 Z314 7),(R (R Z5136 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1448,(R Z5826 u109 109),Z1448,Z1448⟩,⟨(R Z2503 u108 108),Z7270,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3738⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z5270,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1754,Z6172,Z1754,Z1754⟩,(R (R Z2714 u84 84) u120 120),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩,⟨⟨(R u96 Z800 96),(R Z5523 u93 93),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1954,Z6500,Z1954,Z1954⟩,(R u57 Z3022 57),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5039 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),Z5745,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6957,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3458⟩,⟨⟨(R u7 Z340 7),(R (R Z5155 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1574 u32 32),Z5878,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2581,(R Z7343 u28 28),Z2581,Z2581⟩,Z3808⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5301,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6248,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u62 Z2786 62),Z4220⟩,⟨⟨Z864,(R (R Z5551 u93 93) u109 109),Z864,Z864⟩,⟨Z1976,Z6600,Z1976,Z1976⟩,(R (R Z3118 u108 108) u122 122),(R (R (R Z4918 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5063 u20 20) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1177,(R Z5770 u117 117),Z1177,Z1177⟩,⟨(R u62 Z2362 62),(R Z7043 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3545⟩,⟨⟨(R u1 Z392 1),(R (R Z5176 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5992 u28 28),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2612 u122 122),(R Z7589 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3866⟩,⟨⟨(R Z701 u94 94),Z5448,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u99 Z1851 99),Z6320,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z958,(R (R Z5584 u93 93) u120 120),Z958,Z958⟩,⟨Z2067,Z6720,Z2067,Z2067⟩,(R u63 Z3228 63),Z4961⟩⟩,⟨⟨⟨Z259,(R (R (R Z5104 u20 20) u84 84) u93 93),Z259,Z259⟩,⟨Z1358,Z5797,Z1358,Z1358⟩,⟨(R u63 Z2417 63),Z7172,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3661⟩,⟨⟨(R Z488 u76 76),(R Z5229 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1723,Z6068,Z1723,Z1723⟩,⟨(R u99 Z2659 99),(R Z7746 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z4056⟩,⟨⟨(R u71 Z739 71),(R Z5483 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1897,Z6416,Z1897,Z1897⟩,(R u57 Z2947 57),(R Z4589 u109 109)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5687,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),Z6794,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3324,(R Z4998 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5023,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,(R Z5725 u109 109),Z1118,Z1118⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6909,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3386⟩,⟨⟨(R u71 Z320 71),(R (R Z5142 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1459,(R (R Z5835 u109 109) u120 120),Z1459,Z1459⟩,⟨Z2507,Z7294,Z2507,Z2507⟩,Z3763⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z5279,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1759,Z6188,Z1759,Z1759⟩,Z2731,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨(R u1 Z814 1),(R (R Z5529 u93 93) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1961,Z6524,Z1961,Z1961⟩,(R u57 Z3032 57),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5044 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R Z5753 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z6980,Z2310,Z2310⟩,Z3491⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1637 96),Z5910,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2586,(R Z7360 u28 28),Z2586,Z2586⟩,Z3828⟩,⟨⟨Z656,(R (R Z5307 u117 117) u120 120),Z656,Z656⟩,⟨(R u44 Z1829 44),Z6264,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u62 Z2792 62),Z4236⟩,⟨⟨Z897,(R (R (R Z5563 u93 93) u109 109) u120 120),Z897,Z897⟩,⟨(R u7 Z1992 7),Z6664,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3123 u108 108) u122 122),Z4927⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1206 u32 32),(R Z5779 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u62 Z2368 62),Z7056,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3574⟩,⟨⟨(R u65 Z422 65),(R (R Z5181 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1677 1),Z6020,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2635,(R Z7595 u28 28),Z2635,Z2635⟩,Z3875⟩,⟨⟨Z705,Z5459,Z705,Z705⟩,⟨Z1860,Z6348,Z1860,Z1860⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z4416 u93 93)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5664 u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6746,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4968 u93 93)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5109 u20 20) u84 84) u93 93),Z270,Z270⟩,⟨Z1373,(R Z5803 u117 117),Z1373,Z1373⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z7191,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3671⟩,⟨⟨Z532,(R Z5233 u93 93),Z532,Z532⟩,⟨Z1735,Z6092,Z1735,Z1735⟩,⟨Z2668,(R Z7767 u28 28),Z2668,Z2668⟩,Z4100⟩,⟨⟨(R u71 Z746 71),Z5488,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,Z6444,Z1924,Z1924⟩,(R u121 Z2956 121),(R Z4608 u117 117)⟩,⟨⟨Z1078,Z5696,Z1078,Z1078⟩,⟨Z2180,(R Z6846 u28 28),Z2180,Z2180⟩,Z3331,Z5003⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24272 ok24272)
