import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s30689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900814492802809900) (lf 1044936280431722544) (lf 57349)) (node (lf 90068884532267570048622602) (lf 105559827677236) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750395977) (lf 134701583253512) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 936845484885409800) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835717) (lf 1008911876090232843) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 1035944469373550650) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769417) (lf 1103500666028621846) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007229) (lf 675621310113693716) (lf 2007229) (lf 2007229))) (node (node (lf 116558702747780) (lf 1117019160754192486) (lf 116558702747780) (lf 116558702747780)) (node (lf 175926223028272) (lf 123158724870216) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 1130531061228175402) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 8560027923010472411158) (lf 3309863) (lf 3309863))) (node (node (lf 1302679) (lf 1144000075715608604) (lf 1302679) (lf 1302679)) (node (lf 57730333745161) (lf 1053962166686400598) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084331) (lf 82465519747080) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440993) (lf 130854232637472) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 112155286732811) (lf 1071975470918910040) (lf 1335435)) (node (lf 11068532859376786292772) (lf 1144026463994478644) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1008921229322158224) (lf 1103463281961631756) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 936857579513495560) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 1117002668079775816) (lf 1695883) (lf 1695883)) (node (lf 12416606375) (lf 15033172026) (lf 12416606375) (lf 12416606375)) (node (lf 51133398212635) (lf 138000118136864) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249067233) (lf 7969687075554907602964) (lf 17249067233) (lf 17249067233))) (node (node (lf 5972959241) (lf 85765799706652) (lf 5972959241) (lf 5972959241)) (node (lf 5033746499) (lf 1035940071327055948) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 138001998348358) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 7969849206241004863510) (lf 3473717) (lf 3473717))) (node (node (lf 6644097059) (lf 11543199788) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 1008926170010091610) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444022773874507946) (lf 792718200033984520) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3482023) (lf 8560036937906308562980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 139646432870411) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 123152013983796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308438262509879316) (lf 1130485979774369812) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693419988130267224) (lf 6272559594774731063308) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288604689) (lf 1117009264881107028) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287171734) (lf 954868679890862144) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510321749) (lf 1130494776941264932) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 7674593213570546450452) (lf 3195149) (lf 3195149))) (node (node (lf 981870491076804746) (lf 864776897073512476) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14295834757) (lf 1144026463994675276) (lf 14295834757) (lf 14295834757)) (node (lf 131407143526599) (lf 1130534361910591562) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522881) (lf 828755800259641370) (lf 3522881) (lf 3522881))) (node (node (lf 6778363941) (lf 8043735273822407524396) (lf 6778363941) (lf 6778363941)) (node (lf 8634058123378647646346) (lf 128657893703776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438291503) (lf 127550328406024) (lf 69826438291503) (lf 69826438291503)) (node (lf 3416479) (lf 1044936279626416164) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155211) (lf 6711361547) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1053947873035026490) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 1130534358286712852) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 7010456379322219577356) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 123154362826848) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705583) (lf 126456722931776) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465285836958) (lf 1103478676869480486) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3277083) (lf 738672804677025814) (lf 3277083) (lf 3277083))) (node (node (lf 86321998758028) (lf 8043735265026314502172) (lf 86321998758028) (lf 86321998758028)) (node (lf 127007486189767) (lf 123159530176596) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 675621309442588680) (lf 7047274597) (lf 7047274597)) (node (lf 3391829) (lf 101166210138144) (lf 3391829) (lf 3391829))) (node (node (lf 2617548809) (lf 126455380754476) (lf 2617548809) (lf 2617548809)) (node (lf 5436465223) (lf 138001460928574) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 855775192826560520) (lf 974947) (lf 974947)) (node (lf 85770967138332) (lf 7969885243834116915238) (lf 85770967138332) (lf 85770967138332))))) (node (node (node (node (lf 548883) (lf 94567060504620) (lf 8781695110963702595632) (lf 548883)) (node (lf 783720904639398026) (lf 981894675969933364) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396644407632502259728) (lf 16443179016) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056371) (lf 104465953177608) (lf 2056371) (lf 2056371))) (node (node (lf 7527046280383705464964) (lf 1035933476740448320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 1144030862041055290) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103972048137830297584173128) (lf 137999044313114) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 69826975227967) (lf 828744804740546580) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10256777031044682629126) (lf 16644104312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691421873) (lf 1117002666804543560) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 1130507971886301232) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 7969741119849947774998) (lf 3195179) (lf 3195179))) (node (node (lf 4362346525) (lf 94561892728876) (lf 4362346525) (lf 4362346525)) (node (lf 14027399367) (lf 1053965465221333078) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133265261609002) (lf 792716001010696200) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375461) (lf 972886377069330464) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 5771788299) (lf 7969930293024530235454) (lf 1597603)) (node (lf 97318390292621) (lf 1053958868151468084) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1130493675819008012) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 936859778536783880) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 981896878281670732) (lf 1433759) (lf 1433759)) (node (lf 16577454265) (lf 139646433263674) (lf 16577454265) (lf 16577454265)) (node (lf 12765696388745191309338) (lf 138001460477984) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17248821441) (lf 101165002129428) (lf 17248821441) (lf 17248821441))) (node (node (lf 50029725442067) (lf 85767678754844) (lf 50029725442067) (lf 50029725442067)) (node (lf 1728707) (lf 8265123241897275113548) (lf 1728707) (lf 1728707)) (node (lf 65428391780423) (lf 138004682702958) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391803) (lf 8560226081394077073430) (lf 3391803) (lf 3391803))) (node (node (lf 11476967587) (lf 105564659515436) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 14630551642) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742765) (lf 936833390257324040) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 8560054952304818077732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 105562444922938) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 128649974808628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916693) (lf 137998641659924) (lf 14295916693) (lf 14295916693)) (node (lf 141303956185305) (lf 7305577262904345001996) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14026940557) (lf 6711590923) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 116561118134336) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 1103486373316771876) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 891813891221798932) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 8043681221830785957916) (lf 18143888236557) (lf 18143888236557)) (node (lf 112163609395332) (lf 139651667968076) (lf 112163609395332) (lf 112163609395332)) (node (lf 135805726941351) (lf 1103512766159634536) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227975) (lf 8560054946807259938842) (lf 3227975) (lf 3227975))) (node (node (lf 94569074278532) (lf 9371900847131911159852) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 15704342628) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 792723697592205320) (lf 131407411994799) (lf 131407411994799)) (node (lf 3539325) (lf 7969930278730879074340) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1155085) (lf 128652189450298) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1117002666804314170) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348809) (lf 1103472078725873686) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056411) (lf 6493992581253686394892) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 15033171979) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719620923834398) (lf 9372062987713613070400) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332555800657) (lf 1130512369261789222) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440925) (lf 855766396733489174) (lf 3440925) (lf 3440925))) (node (node (lf 103364630315148) (lf 116558702215196) (lf 103364630315148) (lf 103364630315148)) (node (lf 1035941177416278150) (lf 14227898452) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500738633) (lf 747678904554258440) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539285) (lf 101166478606368) (lf 3539285) (lf 3539285))) (node (node (lf 7046750217) (lf 139649520484396) (lf 7046750217) (lf 7046750217)) (node (lf 7449731143) (lf 134700106678280) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 972868784883023880) (lf 1007699) (lf 1007699)) (node (lf 954848891969896476) (lf 8560262118987189125158) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1138821) (lf 3892740107) (lf 936857586492899398) (lf 1138821)) (node (lf 1053937981793255562) (lf 1117002666804314164) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123709085556937) (lf 138002265882632) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056518695862450) (lf 118759604551688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81605370723245044590002182) (lf 1144019866924613643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 119853479051322) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 1130500273828397082) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884832075838) (lf 8559964871516177481748) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1543675913) (lf 774704901304713244) (lf 1543675913) (lf 1543675913)) (node (lf 141300197695665) (lf 139651399532616) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418583777378) (lf 1130514568956166192) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3506477) (lf 828759098526138390) (lf 3506477) (lf 3506477))) (node (node (lf 6509830161) (lf 981879282806980652) (lf 6509830161) (lf 6509830161)) (node (lf 14564335817) (lf 136347495727190) (lf 14564335817) (lf 14564335817)) (node (lf 131407411962059) (lf 909809593067159560) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506533) (lf 1044953867785797664) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409392645) (lf 6711312395) (lf 8560262136579375169606) (lf 1409392645)) (node (lf 130303739125925) (lf 6711590964) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 1130507969470382092) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 1044953867785797640) (lf 2040055) (lf 2040055))) (node (node (lf 1187857) (lf 13691347020) (lf 1187857) (lf 1187857)) (node (lf 12819259559) (lf 1117021358502264890) (lf 12819259559) (lf 12819259559)) (node (lf 14698569883) (lf 114357464334368) (lf 14698569883) (lf 14698569883)) (node (lf 3252619) (lf 972858889278324756) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 1053928081825628188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 1008918473428697164) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 1130531062570352702) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522875) (lf 101165404782618) (lf 3522875) (lf 3522875))) (node (node (lf 12013854883) (lf 8043681230626878980140) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 139652607492186) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726093) (lf 91262015504392) (lf 15906726093) (lf 15906726093)) (node (lf 3449251) (lf 7453277329477995986980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73733) (lf 112155286781963) (lf 73733) (lf 73733)) (node (lf 3288719399) (lf 15435874356) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 134702523645972) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812360920) (lf 8781316788803793485836) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812111379) (lf 136348502523990) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 8265123235300205346880) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101288607) (lf 1130514568150859812) (lf 15101288607) (lf 15101288607)) (node (lf 3293455) (lf 8560145015501272629268) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875818004) (lf 7822338307344378200092) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 14227783764) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 76967961526280) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490121) (lf 8560262112390119358490) (lf 3490121) (lf 3490121))) (node (node (lf 94569074278532) (lf 1144008871808516140) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906480331) (lf 136354877866086) (lf 15906480331) (lf 15906480331)) (node (lf 140203773452463) (lf 909817289648668680) (lf 140203773452463) (lf 140203773452463)) (node (lf 3441023) (lf 828759099599880230) (lf 3441023) (lf 3441023)))) (node (node (node (lf 81000834017446539126980612) (lf 139647305891898) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 112156897542202) (lf 12819226791) (lf 12819226791)) (node (lf 5973401673) (lf 1130496975025029142) (lf 5973401673) (lf 5973401673)) (node (lf 1711434936395595868) (lf 7453250294686092181516) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5704687637) (lf 1106020) (lf 5704687637) (lf 5704687637)) (node (lf 17114341567) (lf 954873078876897352) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401323098192) (lf 1103509463195516966) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211553) (lf 1044917583901622294) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 10469687324) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874311) (lf 126458065109076) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 855765297221763080) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178841) (lf 936845484885409824) (lf 3178841) (lf 3178841))) (node (node (lf 7046832137) (lf 119852807700532) (lf 7046832137) (lf 7046832137)) (node (lf 16040730831) (lf 137998775795720) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 101166478606344) (lf 679987) (lf 679987)) (node (lf 1008892084880637963) (lf 1044936280029069354) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 1204359) (lf 105562444922932) (lf 1071967774337515594) (lf 1204359)) (node (lf 24741897609229) (lf 1008918473160097844) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322191048) (lf 138003205521416) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958517) (lf 936853181466918920) (lf 958517) (lf 958517))) (node (node (lf 1433745) (lf 109960491728968) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703188) (lf 1117012562409111610) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136354006204616) (lf 1130534358689366042) (lf 136354006204616) (lf 136354006204616)) (node (lf 17114783935) (lf 7010456383720266088468) (lf 17114783935) (lf 17114783935))) (node (node (lf 5972877321) (lf 8043555121041219354652) (lf 5972877321) (lf 5972877321)) (node (lf 1153027620231151792) (lf 116561923440716) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13134604257418583777316) (lf 1103509463866605616) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3309873) (lf 936849887629803542) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 1144008871808237612) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874766045382) (lf 1144040757645852758) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9224444023324234498250) (lf 1071939182068416520) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457387) (lf 7305658340891777351716) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155205) (lf 425995) (lf 1155205) (lf 1155205)) (node (lf 130304007577765) (lf 1008926169741606964) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 1130517865075179532) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 116557293060180) (lf 5435957261) (lf 5435957261)) (node (lf 855785096216887446) (lf 1144050653250650170) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510321755) (lf 138003205521440) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 828752501322055700) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 918820090991296540) (lf 120407060603027) (lf 120407060603027)) (node (lf 14295834819) (lf 1035940071327170636) (lf 14295834819) (lf 14295834819)) (node (lf 131407277777063) (lf 1103500669249847366) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309887) (lf 8560027925209495666714) (lf 3309887) (lf 3309887))) (node (node (lf 8338730055520019054755) (lf 112161729380396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 1117015860944076896) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 104457765650440) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 8781442902787499622436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106507) (lf 119852807700491) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 17046683700) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419557713788950) (lf 1130517865612050452) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445854496202495295672) (lf 6493929530858903093260) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10134659219) (lf 119853479051275) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 8634085138372831739968) (lf 12684992669) (lf 12684992669)) (node (lf 17114554527) (lf 1103509463061299236) (lf 17114554527) (lf 17114554527)) (node (lf 3408153) (lf 7969930269934786052116) (lf 3408153) (lf 3408153))) (node (node (lf 86322065875085) (lf 918820092602056732) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 119860995244116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 792710503452475400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 936838887815544864) (lf 3178833) (lf 3178833))) (node (node (lf 15503515811) (lf 123156845821996) (lf 15503515811) (lf 15503515811)) (node (lf 15906480269) (lf 139654620758136) (lf 15906480269) (lf 15906480269)) (node (lf 1144045712696787118) (lf 1071946878649925640) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 774704906874748956) (lf 8560081975002093977638) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 95118293082253) (lf 954868683179196480) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477613) (lf 1144026463994478650) (lf 4362477613) (lf 4362477613)) (node (lf 6510288981) (lf 138001058545686) (lf 6510288981) (lf 6510288981)) (node (lf 2105589) (lf 7453376395475658784780) (lf 2105589) (lf 2105589))) (node (node (lf 85771907383428) (lf 136348770959460) (lf 85771907383428) (lf 85771907383428)) (node (lf 17114325151) (lf 1117002666804428872) (lf 17114325151) (lf 17114325151)) (node (lf 17248821457) (lf 1130507971483648042) (lf 17248821457) (lf 17248821457)) (node (lf 3326241) (lf 6493992586751244533782) (lf 3326241) (lf 3326241))) (node (node (lf 10671579287) (lf 1008892085149630492) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 136353669906516) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093896) (lf 972858889278226440) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539291) (lf 111063023042592) (lf 3539291) (lf 3539291))) (node (node (lf 32438747504683) (lf 139646432919604) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695943) (lf 134701180551176) (lf 1695943) (lf 1695943)) (node (lf 2007251) (lf 101166881308680) (lf 2007251) (lf 2007251)) (node (lf 1116978478555529244) (lf 891813893100847152) (lf 1116978478555529244) (lf 1116978478555529244)))))) (node (node (node (node (node (lf 155659) (lf 954857684640038923) (lf 8560181059691454447664) (lf 155659)) (node (lf 90068884532267569981440010) (lf 12885426228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553310987325458780586000) (lf 138000118136840) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 972874282441244680) (lf 2023603) (lf 2023603))) (node (node (lf 112711552966797) (lf 105562176782400) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 1053958868151468090) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288969) (lf 1130522263792844822) (lf 6510288969) (lf 6510288969)) (node (lf 1941693) (lf 6051207677487115059220) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 1144040758518464614) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 9150593976835685220424) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 1130534359763107882) (lf 7181492323) (lf 7181492323)) (node (lf 3408169) (lf 6494001593950499291158) (lf 3408169) (lf 3408169))) (node (node (lf 1564831) (lf 128653330300956) (lf 1564831) (lf 1564831)) (node (lf 12101532535098593321030) (lf 14630469718) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61030076801067) (lf 738672804676943880) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490145) (lf 972881979022753824) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 116557292929076) (lf 1071984267011932264) (lf 1597579)) (node (lf 11068532857727317475340) (lf 116554004594740) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229187940496) (lf 1130484879725854732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147495) (lf 972886377069330440) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 954875276826345483) (lf 1302663) (lf 1302663)) (node (lf 12416606359) (lf 128649974808634) (lf 12416606359) (lf 12416606359)) (node (lf 50033349713947) (lf 138000520839200) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249067201) (lf 738671705165398036) (lf 17249067201) (lf 17249067201))) (node (node (lf 1261025489326342152) (lf 864776894657495068) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 5570617411) (lf 1053954470104973388) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365639) (lf 138002266783818) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506485) (lf 7674737329858134196246) (lf 3506485) (lf 3506485))) (node (node (lf 3422904355) (lf 1116987273641410604) (lf 3422904355) (lf 3422904355)) (node (lf 58829979639883) (lf 8634085152666482901082) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 101165404733448) (lf 1941613) (lf 1941613)) (node (lf 3359091) (lf 8781397866791225835556) (lf 3359091) (lf 3359091)))) (node (node (node (lf 73735) (lf 139647305891892) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 1035951066443415604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308438262711230484) (lf 693635714730115092) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 141303956300009) (lf 6493920523659648335884) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5436088337) (lf 1144030862041055243) (lf 5436088337) (lf 5436088337)) (node (lf 1107989973884518550) (lf 8043735284817523802176) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510321741) (lf 1103478676735262756) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 7453250299084138692628) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 8633941003393546321948) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295867525) (lf 126457528238156) (lf 14295867525) (lf 14295867525)) (node (lf 131407143526567) (lf 1103509466014089296) (lf 131407143526567) (lf 131407143526567)) (node (lf 3547567) (lf 7010528444612839030810) (lf 3547567) (lf 3547567))) (node (node (lf 3557072901) (lf 954857685714108460) (lf 3557072901) (lf 3557072901)) (node (lf 8634058124478159274122) (lf 136354475212896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503516619794991923246) (lf 130849265942536) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441021) (lf 7674737337554715590692) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1269899) (lf 9328951354) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 12885426234) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 1130488178931875862) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007675) (lf 7453178237092054122508) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 123152013983755) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705567) (lf 128655746220096) (lf 69823216705567) (lf 69823216705567)) (node (lf 139653010800798) (lf 1130500274633703462) (lf 139653010800798) (lf 139653010800798)) (node (lf 3293467) (lf 747680004065984534) (lf 3293467) (lf 3293467))) (node (node (lf 103364630364308) (lf 954848889621086236) (lf 103364630364308) (lf 103364630364308)) (node (lf 927851487757353094) (lf 9150593983432754987092) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755017) (lf 693635708220506120) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 936839987327189024) (lf 3424597) (lf 3424597))) (node (node (lf 7046750245) (lf 9371981911925203976236) (lf 7046750245) (lf 7046750245)) (node (lf 7449747535) (lf 138002266234954) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 891803990382395400) (lf 974931) (lf 974931)) (node (lf 85765799510027) (lf 8560181054193896308774) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 548899) (lf 11543085067) (lf 891817192172601406) (lf 548899)) (node (lf 8633859947400709554314) (lf 1008916274136809524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912858317001) (lf 16845832200) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 108863999754248) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980976582794) (lf 12886007872) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995960976) (lf 6711590970) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709622493385) (lf 1130493676758532122) (lf 123709622493385) (lf 123709622493385)) (node (lf 1720444884832141422) (lf 7305586274501646270484) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10671546515) (lf 16643981323) (lf 10671546515) (lf 10671546515)) (node (lf 106115691389105) (lf 126457259802696) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442819) (lf 1103490772168654896) (lf 15772442819) (lf 15772442819)) (node (lf 3260715) (lf 6494019608349008805910) (lf 3260715) (lf 3260715))) (node (node (lf 6509830173) (lf 864785690750517292) (lf 6509830173) (lf 6509830173)) (node (lf 14564270279) (lf 15033172054) (lf 14564270279) (lf 14564270279)) (node (lf 109412288167125515646877738) (lf 101165136265224) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391845) (lf 1044943972181000224) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 119852807651339) (lf 8560262132181328658494) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 14227767348) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 1130494775330652172) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 972888576092618760) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 1008918473160097803) (lf 1695903) (lf 1695903)) (node (lf 12416508055) (lf 1053968763756265530) (lf 12416508055) (lf 12416508055)) (node (lf 104576584816600607743361050) (lf 138001997414432) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1157564758855778496) (lf 855765297221861396) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 50031738724379) (lf 981870486713958428) (lf 50031738724379) (lf 50031738724379)) (node (lf 1859779) (lf 981896875664425036) (lf 1859779) (lf 1859779)) (node (lf 61029808136231) (lf 1130512370872401982) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440955) (lf 8560262110191096102934) (lf 3440955) (lf 3440955))) (node (node (lf 12013838499) (lf 9150449846254446313516) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 126458467762266) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693645) (lf 972862187813158920) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 828759099465662500) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1237127) (lf 109960223064122) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 819252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564368533) (lf 1103472078591655956) (lf 14564368533) (lf 14564368533)) (node (lf 141303956185273) (lf 7453151215494289850380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027202705) (lf 1106006) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 981890277923536960) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 1103490771363348516) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 936849887495585812) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 109961632350236) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561655906436) (lf 1008922871206690900) (lf 116561655906436) (lf 116561655906436)) (node (lf 131407143297191) (lf 1130534363923857512) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 8781415875692177211418) (lf 3342663) (lf 3342663))) (node (node (lf 11544076450) (lf 1008900880974135340) (lf 11544076450) (lf 11544076450)) (node (lf 12249124504285601153036) (lf 16643981412) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203773485263) (lf 101166075904008) (lf 140203773485263) (lf 140203773485263)) (node (lf 3359103) (lf 8560226089090658467876) (lf 3359103) (lf 3359103)))) (node (node (node (lf 42334217805837) (lf 475147) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 954875276826345530) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 1130493676490096662) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007725) (lf 7453223273088327909388) (lf 1007725) (lf 1007725))) (node (node (lf 1220629) (lf 1144037459110920203) (lf 1220629) (lf 1220629)) (node (lf 11732696719070832476190) (lf 918844280918343752) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332555800609) (lf 1130514568285077542) (lf 53332555800609) (lf 53332555800609)) (node (lf 3490077) (lf 891795194289324054) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 9150539909450900865052) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 1117009263874310228) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 765693303332175880) (lf 8121032805) (lf 8121032805)) (node (lf 3359063) (lf 909820588183601184) (lf 3359063) (lf 3359063))) (node (node (lf 3288637449) (lf 105557411708980) (lf 3288637449) (lf 3288637449)) (node (lf 14027448523) (lf 81372115009544) (lf 14027448523) (lf 14027448523)) (node (lf 1007667) (lf 1044926379994693640) (lf 1007667) (lf 1007667)) (node (lf 954848888546885643) (lf 8781695105466144456742) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 1204357) (lf 9328607284) (lf 972886383511928902) (lf 1204357)) (node (lf 1417261) (lf 954875276826345524) (lf 1417261) (lf 1417261)) (node (lf 114912724066449) (lf 134704133701640) (lf 114912724066449) (lf 114912724066449)) (node (lf 991349) (lf 127555697704968) (lf 991349) (lf 991349))) (node (node (lf 1187979) (lf 109960223178824) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 1035947767908483130) (lf 1466531) (lf 1466531)) (node (lf 1117015867454554312) (lf 138001058578458) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 14093884496544902529086) (lf 6125012668180596998164) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972877333) (lf 7084324429206577840156) (lf 5972877333) (lf 5972877333)) (node (lf 869299194305118384) (lf 8043735291414593568844) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304280612) (lf 1103496269726875696) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 7305703369191469744150) (lf 3522861) (lf 3522861))) (node (node (lf 6510092321) (lf 1008900880973856812) (lf 6510092321) (lf 6510092321)) (node (lf 15638077641) (lf 139646433263702) (lf 15638077641) (lf 15638077641)) (node (lf 131407411962027) (lf 936831191234035720) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539301) (lf 1071975465952673824) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483134469) (lf 126452897726516) (lf 8560262138778398425162) (lf 2483134469)) (node (lf 130303739125901) (lf 704564) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 1103490769752735756) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 1071975465952673800) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140957193) (lf 1117004866834595916) (lf 1140957193) (lf 1140957193)) (node (lf 12819259543) (lf 1144042956669141050) (lf 12819259543) (lf 12819259543)) (node (lf 14698504347) (lf 138002668584992) (lf 14698504347) (lf 14698504347)) (node (lf 3293443) (lf 1044916484389994516) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897477251082) (lf 10469408796) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 8486511192379956658252) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 1130534361105285182) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162431) (lf 855768595756744730) (lf 3162431) (lf 3162431))) (node (node (lf 15235080355) (lf 8265042159511796252716) (lf 15235080355) (lf 15235080355)) (node (lf 129206509478091) (lf 1035951066443448416) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726061) (lf 93461307195400) (lf 15906726061) (lf 15906726061)) (node (lf 3473785) (lf 7674638258362913259556) (lf 3473785) (lf 3473785)))) (node (node (node (lf 139273) (lf 116557292929082) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 15704342580) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 101165002874900) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 6051207673089068548108) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812127763) (lf 139647037456470) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 981890278594658368) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114603727) (lf 1103496268921569316) (lf 17114603727) (lf 17114603727)) (node (lf 3326223) (lf 7674737328758622568468) (lf 3326223) (lf 3326223))) (node (node (lf 10478164982626875817996) (lf 918820091662532636) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47833655337027) (lf 1117009263874195540) (lf 47833655337027) (lf 47833655337027)) (node (lf 8781695141208057757862) (lf 738667307118723080) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195211) (lf 747687700647411744) (lf 3195211) (lf 3195211))) (node (node (lf 11544076420) (lf 981879283478380588) (lf 11544076420) (lf 11544076420)) (node (lf 13758980237) (lf 139653412798566) (lf 13758980237) (lf 13758980237)) (node (lf 1144045712696983758) (lf 936838887815544840) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3506559) (lf 7305703377987562766374) (lf 3506559) (lf 3506559)))) (node (node (node (lf 81000834017453136398098442) (lf 900825487650652224) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 1035940071326974010) (lf 16040452263) (lf 16040452263)) (node (lf 8120901719) (lf 1103478675795738646) (lf 8120901719) (lf 8120901719)) (node (lf 2105595) (lf 7969759128750899150860) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 819211) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117039) (lf 116561655005256) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401323098144) (lf 1130534359494672422) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244321) (lf 1071939182068498454) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 8265123215508996046876) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 128657088397396) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093896) (lf 891794094777597960) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359067) (lf 972874282441244704) (lf 3359067) (lf 3359067))) (node (node (lf 1333122666856742920) (lf 6711361588) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 13893198023) (lf 137999044263944) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 909820588183601160) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85770967482396) (lf 7674755355251759988778) (lf 85770967482396) (lf 85770967482396))))) (node (node (node (node (lf 1335431) (lf 109960223064116) (lf 972891881070067792) (lf 1335431)) (node (lf 59926403964965) (lf 112156897542196) (lf 59926403964965) (lf 59926403964965)) (node (lf 8265082710607389065360) (lf 134705744510984) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 972881979022753800) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 1035937874518523976) (lf 1695889) (lf 1695889)) (node (lf 11363716796102272647188) (lf 1144034160575987770) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354476007624) (lf 134701180551200) (lf 136354476007624) (lf 136354476007624)) (node (lf 17114718399) (lf 7305604288900155785236) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214764553) (lf 8264916049926136627228) (lf 2214764553) (lf 2214764553)) (node (lf 1153027620231119024) (lf 9150539935839179931724) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 1103512762401538096) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 972878684648833046) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 954857684640153644) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 15704342614) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 84664543035400) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3539307) (lf 7453232293481722200100) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074183301) (lf 1138740) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 119853479051316) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262711230546) (lf 1130534357749841932) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13872496543863466164312) (lf 666609712812425228) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731785) (lf 116554944118795) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974287270054) (lf 109964048269376) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6241869909) (lf 134705744511008) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795))) (node (node (lf 711654513434574986) (lf 85768618328092) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14295867587) (lf 1053954470105088076) (lf 14295867587) (lf 14295867587)) (node (lf 135805324288199) (lf 1103509465343000646) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 6272640667264605274138) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 1144037459110953056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 108856349032456) (lf 69826438324327) (lf 69826438324327)) (node (lf 3219847) (lf 891813892295540772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 221195) (lf 119856096297018) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 900825483422728250) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 1103500665894404116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056315) (lf 8559964867118130970636) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 1053962168901124186) (lf 10403094675) (lf 10403094675)) (node (lf 105565801250972) (lf 123158187999296) (lf 105565801250972) (lf 105565801250972)) (node (lf 139653010899150) (lf 1103512761596231716) (lf 139653010899150) (lf 139653010899150)) (node (lf 3424537) (lf 8560226080294565445652) (lf 3424537) (lf 3424537))) (node (node (lf 103914386186389) (lf 8486421093999130017820) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 9150566961834990714964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 909804095508938760) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 972867685371379744) (lf 3211601) (lf 3211601))) (node (node (lf 15503581351) (lf 11543543852) (lf 15503581351) (lf 15503581351)) (node (lf 1062963875027697804) (lf 137998105485324) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1144045712428351662) (lf 765703198936973320) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 774704907143184412) (lf 972878685722574886) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 112710479126669) (lf 954868679756480523) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477585) (lf 981901273039798330) (lf 4362477585) (lf 4362477585)) (node (lf 66526426865737) (lf 1130507970141470742) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 8781559983183671934988) (lf 2105581) (lf 2105581))) (node (node (lf 116558702747794) (lf 139647037456484) (lf 116558702747794) (lf 116558702747794)) (node (lf 1144019871287591070) (lf 1144024264971305032) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140752589619408) (lf 1130512369530224682) (lf 140752589619408) (lf 140752589619408)) (node (lf 3211559) (lf 828752501456273430) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 8634085118581622439964) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 139652204838996) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093896) (lf 1044916484389896200) (lf 136355080093896) (lf 136355080093896)) (node (lf 3318163) (lf 114361557975072) (lf 3318163) (lf 3318163))) (node (node (lf 58827831877675) (lf 900825483422728244) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 137999715434504) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 855780690384781320) (lf 2007219) (lf 2007219)) (node (lf 94567060111404) (lf 909828291610361904) (lf 94567060111404) (lf 94567060111404)))))) (node (node (node (node (node (lf 286731) (lf 94563771711499) (lf 7969930285327948841008) (lf 286731)) (node (lf 129204361732267) (lf 918844280247222324) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396576851988690042896) (lf 134701985955848) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 1044931877552914440) (lf 2056419) (lf 2056419))) (node (node (lf 6346382602072256233604) (lf 105562445217856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 14227767354) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120967257) (lf 1103509462121775126) (lf 8120967257) (lf 8120967257)) (node (lf 1153058959936815292) (lf 6124994653782087483412) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 5838659603) (lf 15704342539) (lf 5838659603) (lf 5838659603)) (node (lf 175926222913568) (lf 1035937872303915080) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 134702523875376) (lf 15772475619) (lf 15772475619)) (node (lf 3424553) (lf 828753600967917590) (lf 3424553) (lf 3424553))) (node (node (lf 2214846493) (lf 136349911810076) (lf 2214846493) (lf 2214846493)) (node (lf 12101532535098123534344) (lf 1117012562409111638) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 61030076604459) (lf 747680004065902600) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 1044939574134423584) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 116553870114827) (lf 7674737351848366751806) (lf 1335443)) (node (lf 97318390292645) (lf 981901273039798324) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1130485979237498892) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1044943972181000200) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 112159514869836) (lf 1433735) (lf 1433735)) (node (lf 12819308711) (lf 819258) (lf 12819308711) (lf 12819308711)) (node (lf 12765696388745191374922) (lf 16443179040) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17249018081) (lf 747678904554356756) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261056276323008520) (lf 918820090991247388) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1630403) (lf 13690912844) (lf 1630403) (lf 1630403)) (node (lf 61029808365607) (lf 138002669437008) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522869) (lf 7969885235038023893014) (lf 3522869) (lf 3522869))) (node (node (lf 6644129827) (lf 8265006130714777223212) (lf 6644129827) (lf 6644129827)) (node (lf 58829979607107) (lf 123159932829786) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742821) (lf 855768595756695560) (lf 7315742821) (lf 7315742821)) (node (lf 3424627) (lf 6494019616045590200356) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 105562176487482) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 15033172020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564368595) (lf 1130488178797658132) (lf 14564368595) (lf 14564368595)) (node (lf 141303956299961) (lf 828743704692031500) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5436219409) (lf 123154362794070) (lf 5436219409) (lf 5436219409)) (node (lf 16711688377) (lf 8265096213702441074752) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 792723702625468452) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 828759098391920660) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 116561924391106) (lf 128656551526476) (lf 116561924391106) (lf 116561924391106)) (node (lf 127008828350631) (lf 1130534362313244752) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162439) (lf 7305676349792728727578) (lf 3162439) (lf 3162439))) (node (node (lf 6778429477) (lf 116559775957036) (lf 6778429477) (lf 6778429477)) (node (lf 1679437) (lf 139653010145376) (lf 1679437) (lf 1679437)) (node (lf 140203773485287) (lf 747687700647411720) (lf 140203773485287) (lf 140203773485287)) (node (lf 3473789) (lf 7969885242734605287460) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1400971) (lf 126453166161978) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1116998268757737530) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 134700240994326) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 101164465258508) (lf 2089211) (lf 2089211))) (node (node (lf 14161207443) (lf 1035951068658057312) (lf 14161207443) (lf 14161207443)) (node (lf 11732417495893935505438) (lf 136352327729216) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 139652608147614) (lf 138001058676774) (lf 139652608147614) (lf 139652608147614)) (node (lf 3375389) (lf 792716001010778134) (lf 3375389) (lf 3375389))) (node (node (lf 103364630364300) (lf 8486457122796149047324) (lf 103364630364300) (lf 103364630364300)) (node (lf 8486430125394151096454) (lf 1035944469373681748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032807) (lf 81366008102920) (lf 8121032807) (lf 8121032807)) (node (lf 3473749) (lf 972868784883023904) (lf 3473749) (lf 3473749))) (node (node (lf 3288653833) (lf 128654404042796) (lf 3288653833) (lf 3288653833)) (node (lf 5302214727) (lf 137998104625160) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 909818389160312840) (lf 974899) (lf 974899)) (node (lf 864776894657298443) (lf 7969930279830390702118) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 972881985465417790) (lf 77978150488493595035746308)) (node (lf 1053937981860438154) (lf 1035937872303685684) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 123709085573325) (lf 138001460477960) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 111063023042568) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 12885426187) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 704570) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930389) (lf 1130494776270176282) (lf 136904298930389) (lf 136904298930389)) (node (lf 14093884496544902529086) (lf 7674521155976508391444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86871553228934) (lf 16644137080) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197744817) (lf 128656283091016) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772442787) (lf 1130512369932877872) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 7453250300183650320406) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 954857684640104492) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012103) (lf 1117015860944044118) (lf 15638012103) (lf 15638012103)) (node (lf 131407546245291) (lf 855766396733407240) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424613) (lf 972891874627551264) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 123154362794036) (lf 7969930297422576746566) (lf 872488965)) (node (lf 103915460059301) (lf 1117009263874179124) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 1130496974353940492) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 972891874627551240) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695919) (lf 1008918476045942860) (lf 1695919) (lf 1695919)) (node (lf 16577405095) (lf 15435874362) (lf 16577405095) (lf 16577405095)) (node (lf 12765696388194831515674) (lf 138002265882656) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 891794094777696276) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 1008892084880834588) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 119860458373196) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 1130514569895690302) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473723) (lf 8781623039076013375510) (lf 3473723) (lf 3473723))) (node (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 128657491050586) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693613) (lf 1044919782924828680) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 7010555471708161441828) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1368199) (lf 109960491499578) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 136347495727156) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109332) (lf 1103473178103300116) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303956054201) (lf 7674512144379207122956) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 114361021636748) (lf 704523) (lf 114361021636748) (lf 114361021636748)) (node (lf 11585104751532957909034) (lf 105559827857472) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101288655) (lf 1130512369127571492) (lf 15101288655) (lf 15101288655)) (node (lf 3244303) (lf 972878684514615316) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 9150485866255372320796) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561924341892) (lf 116554944135252) (lf 116561924341892) (lf 116561924341892)) (node (lf 135805189808295) (lf 666609712007053320) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408201) (lf 7453277323980437848090) (lf 3408201) (lf 3408201))) (node (node (lf 94569074278532) (lf 94564711579692) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027432139) (lf 17046683748) (lf 14027432139) (lf 14027432139)) (node (lf 140203773485231) (lf 855774093314916360) (lf 140203773485231) (lf 140203773485231)) (node (lf 3383707) (lf 8560262117887677497380) (lf 3383707) (lf 3383707)))) (node (node (node (lf 80999653353768227677749252) (lf 1138746) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 981896874993221690) (lf 12819226795) (lf 12819226795)) (node (lf 6510288983) (lf 1103473178237517846) (lf 6510288983) (lf 6510288983)) (node (lf 1007709) (lf 7969732107153134878732) (lf 1007709) (lf 1007709))) (node (node (lf 3557007381) (lf 126453166162020) (lf 3557007381) (lf 3557007381)) (node (lf 12953575599) (lf 112163608428616) (lf 12953575599) (lf 12953575599)) (node (lf 53332555735073) (lf 1130517866820010022) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522845) (lf 936831191234117654) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 9371900838335818137628) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 1144030862041186388) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 792714901499052040) (lf 7047258185) (lf 7047258185)) (node (lf 3408215) (lf 1071950177184858144) (lf 3408215) (lf 3408215))) (node (node (lf 7046832165) (lf 112155286782004) (lf 7046832165) (lf 7046832165)) (node (lf 14027448519) (lf 137998641561608) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 1071947978161569800) (lf 811091) (lf 811091)) (node (lf 85767678558219) (lf 7969786166841337839658) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 1335429) (lf 105562176487476) (lf 1044943977549987910) (lf 1335429)) (node (lf 26941055131685) (lf 112155958018100) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 138002668584968) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 891817184522125320) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 109960491614280) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 1053962166686400570) (lf 1466515) (lf 1466515)) (node (lf 123159866671304) (lf 1130512368456482842) (lf 123159866671304) (lf 123159866671304)) (node (lf 17249067247) (lf 6493947549655459119124) (lf 17249067247) (lf 17249067247))) (node (node (lf 2214780937) (lf 7379472334386467536924) (lf 2214780937) (lf 2214780937)) (node (lf 9445602264933595545776) (lf 954875277900152908) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134604255219359170596) (lf 1130517867491098672) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3178801) (lf 7674638250666331865110) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919820304) (lf 11543150636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15638143177) (lf 1053968763756265558) (lf 15638143177) (lf 15638143177)) (node (lf 131407411765419) (lf 972859988789870600) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359083) (lf 6494001601647080685604) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000375941) (lf 126453166161972) (lf 8560262142076933308496) (lf 10000375941)) (node (lf 103915728511141) (lf 136347495612468) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 1130512367516958732) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 1071984262045827080) (lf 2089207) (lf 2089207))) (node (node (lf 2214731789) (lf 981901273039798283) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 16643981370) (lf 12013854871) (lf 12013854871)) (node (lf 120410684874907) (lf 134704670638112) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 6125057704176870785044) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 1116978477548339228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 123158993305676) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 1130514570432561222) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211583) (lf 6493992588950267789338) (lf 3211583) (lf 3211583))) (node (node (lf 12013887651) (lf 109962706092076) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 1053965465221365856) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 96760244731912) (lf 15906480301) (lf 15906480301)) (node (lf 3506553) (lf 7969786163542802956324) (lf 3506553) (lf 3506553)))) (node (node (node (lf 598025) (lf 116553870163979) (lf 598025) (lf 598025)) (node (lf 7449485359) (lf 1117021358502264884) (lf 7449485359) (lf 7449485359)) (node (lf 65426780905495) (lf 138001058529300) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812229816) (lf 6124994649384040972300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3422740499) (lf 1008926169741606923) (lf 3422740499) (lf 3422740499)) (node (lf 12953559213) (lf 119859653066816) (lf 12953559213) (lf 12953559213)) (node (lf 17114603679) (lf 1130517866685792292) (lf 17114603679) (lf 17114603679)) (node (lf 3227927) (lf 8560181044298291658772) (lf 3227927) (lf 3227927))) (node (node (lf 10478164980977407000588) (lf 8043699236229295472668) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47834058006599) (lf 981901273710936148) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 747674506507681800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342667) (lf 792723697592205344) (lf 3342667) (lf 3342667))) (node (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 15906513101) (lf 136355146301546) (lf 15906513101) (lf 15906513101)) (node (lf 1144045712696983726) (lf 972867685371379720) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3539327) (lf 7453277330577507614758) (lf 3539327) (lf 3539327)))) (node (node (node (lf 86321394720901) (lf 918839886160166976) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040583343) (lf 1053954470104891450) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332425) (lf 1130500273559961622) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056429) (lf 7453277316283856453644) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670547) (lf 1138788) (lf 117108525670547) (lf 117108525670547)) (node (lf 140200686117023) (lf 1008916274136924232) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944727638820388896) (lf 1130500274902138922) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277089) (lf 6125057705276382412822) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 981870487385358364) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745223) (lf 9150639019429028773972) (lf 57730333745223) (lf 57730333745223)) (node (lf 16644907238) (lf 909808493555515400) (lf 16644907238) (lf 16644907238)) (node (lf 3391835) (lf 1044931877552914464) (lf 3391835) (lf 3391835))) (node (node (lf 1333122667527831560) (lf 475188) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1695947) (lf 16441933832) (lf 1695947) (lf 1695947)) (node (lf 2023669) (lf 972870983906312200) (lf 2023669) (lf 2023669)) (node (lf 10469212171) (lf 7969903260431649685546) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1597575) (lf 109960491499572) (lf 1044949475108126800) (lf 1597575)) (node (lf 26941055082509) (lf 1035940071326974004) (lf 26941055082509) (lf 26941055082509)) (node (lf 941365585509941392) (lf 138004279394312) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007253) (lf 1044939574134423560) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 13422878792) (lf 1302667) (lf 1302667)) (node (lf 1387172460461588500) (lf 123152013983802) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1117015867454554312) (lf 137999715434528) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9445881521099734106302) (lf 7453178241490100633620) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5972959253) (lf 774704904525938716) (lf 5972959253) (lf 5972959253)) (node (lf 1153027620096901296) (lf 1008918473160179788) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029942616135) (lf 1130534360165761072) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391797) (lf 1044936278686892054) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 981879282807029804) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 16643981398) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 738675003700232200) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3285391) (lf 7674593222366639472676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 136348502523956) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 14630469684) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 1103464382010146836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583272) (lf 6051198665889813790732) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974287270038) (lf 918839883811356736) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6241869901) (lf 138004682096672) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 6494001592850987663380) (lf 3383707) (lf 3383707))) (node (node (lf 8043492070650799079562) (lf 10469457948) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295867593) (lf 13691027532) (lf 14295867593) (lf 14295867593)) (node (lf 135805324288167) (lf 1130534361642156102) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408193) (lf 7453232287984164061210) (lf 3408193) (lf 3408193))) (node (node (lf 3557072931) (lf 9371864818334892130348) (lf 3557072931) (lf 3557072931)) (node (lf 8634004080183119200394) (lf 8634112177562782056544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 114354578259976) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375485) (lf 936849888569327652) (lf 3375485) (lf 3375485)))) (node (node (node (lf 352267) (lf 123154631229498) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 918839882200645690) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419557713690646) (lf 1103509461987557396) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1040507) (lf 6272586616372495335436) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 14630469639) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1035933474257403968) (lf 1564735) (lf 1564735)) (node (lf 123159933730974) (lf 1130534359360454692) (lf 123159933730974) (lf 123159933730974)) (node (lf 3490073) (lf 8560262109091584475156) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186381) (lf 112160655638556) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768226848774) (lf 1008922871475208276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 972854491231649800) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 1044925280483049504) (lf 3342673) (lf 3342673))) (node (node (lf 1035923583015338118) (lf 1116987273641754668) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 137999716098084) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 792724797103849480) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 85770967089180) (lf 1044936279760633894) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 112711552868493) (lf 105562176667712) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 1008922871206674490) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973385289) (lf 1130512368188047382) (lf 5973385289) (lf 5973385289)) (node (lf 2105533) (lf 8560262104693537964044) (lf 2105533) (lf 2105533))) (node (node (lf 116558232961156) (lf 139647305891940) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 119860189937736) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1130514568553513002) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 7674584207470803320854) (lf 3227943) (lf 3227943))) (node (node (lf 1302683) (lf 123155772080156) (lf 1302683) (lf 1302683)) (node (lf 48933703852041) (lf 1008926169741606998) (lf 48933703852041) (lf 48933703852041)) (node (lf 16644907208) (lf 1071938082556772360) (lf 16644907208) (lf 16644907208)) (node (lf 3375457) (lf 118759604551712) (lf 3375457) (lf 3375457))) (node (node (lf 90067113590792198824411146) (lf 918839882200645684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 134701314785288) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 891809487940616200) (lf 2056439) (lf 2056439)) (node (lf 94567060160556) (lf 936849889374634032) (lf 94567060160556) (lf 94567060160556)))))) (node (node (node (node (node (lf 286739) (lf 981879282806915083) (lf 8560262124484747264048) (lf 286739)) (node (lf 129204227498147) (lf 109956934729780) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396644407632502292496) (lf 138000520839176) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056403) (lf 1071953475719790600) (lf 2056403) (lf 2056403))) (node (node (lf 7526974222789667537028) (lf 1035933476472012864) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 1117009263874179130) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120901705) (lf 1130534358420930582) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 6493929535256949604372) (lf 2089087) (lf 2089087))) (node (node (lf 5838725143) (lf 15704612970) (lf 5838725143) (lf 5838725143)) (node (lf 106115691421881) (lf 13422592072) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 1103486374122078256) (lf 15504007363) (lf 15504007363)) (node (lf 3457321) (lf 7674593214670058078230) (lf 3457321) (lf 3457321))) (node (node (lf 4362346527) (lf 139648446742556) (lf 4362346527) (lf 4362346527)) (node (lf 12101532535098593320968) (lf 1144034160575987798) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 109412288176133265261609034) (lf 765694402843820040) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539297) (lf 936857579513495584) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597587) (lf 9060401204) (lf 7969885257028256448574) (lf 1597587)) (node (lf 103915728511147) (lf 116554944118836) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839167571) (lf 137998104789004) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 1071965570347876360) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695879) (lf 981896874993221643) (lf 1695879) (lf 1695879)) (node (lf 12819308695) (lf 136347495727162) (lf 12819308695) (lf 12819308695)) (node (lf 12765696388745191374874) (lf 16845832224) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17249018049) (lf 792714901499150356) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 954848888547082268) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1144026463994560588) (lf 1663171) (lf 1663171)) (node (lf 56631493189671) (lf 118759604838488) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359035) (lf 7969930271034297679894) (lf 3359035) (lf 3359035))) (node (node (lf 11208532131) (lf 864785693166534700) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 9150593986731289870426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742797) (lf 891797393312530440) (lf 7315742797) (lf 7315742797)) (node (lf 3539315) (lf 7969759141945038684196) (lf 3539315) (lf 3539315)))) (node (node (node (lf 319495) (lf 105557411708939) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 1144037459110920244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307530389) (lf 134700106776596) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775456441) (lf 7010429357724455305228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456909) (lf 9060515926) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 954868680830386240) (lf 16644571321) (lf 16644571321)) (node (lf 6241820749) (lf 134702523777060) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 8560081965106489327636) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 900805693153017884) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284611940484) (lf 136353133035596) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 135805726941383) (lf 1103509466550960216) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211591) (lf 7453250302382673575962) (lf 3211591) (lf 3211591))) (node (node (lf 55528894341157) (lf 9150539918246993887276) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162635) (lf 15435874404) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407411994831) (lf 765702099425329160) (lf 131407411994831) (lf 131407411994831)) (node (lf 3506557) (lf 8560181053094384680996) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1663115) (lf 128649974464519) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 13422362682) (lf 12819243183) (lf 12819243183)) (node (lf 5973401685) (lf 137998775877654) (lf 5973401685) (lf 5973401685)) (node (lf 2056427) (lf 855760899175350284) (lf 2056427) (lf 2056427))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 96114251527134608856825886) (lf 139650862661696) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 101165136347158) (lf 3391773) (lf 3391773))) (node (node (lf 846763051944411276) (lf 8634031075386093895708) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035937878814244998) (lf 1053958868151599188) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274569) (lf 738671705165299720) (lf 7047274569) (lf 7047274569)) (node (lf 3490133) (lf 1044926379994693664) (lf 3490133) (lf 3490133))) (node (node (lf 7046832167) (lf 136350985551916) (lf 7046832167) (lf 7046832167)) (node (lf 7449731147) (lf 81371712356360) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 936839987327189000) (lf 1007715) (lf 1007715)) (node (lf 900805692213133319) (lf 8560226090190170095654) (lf 900805692213133319) (lf 900805692213133319))))) (node (node (node (node (lf 1106053) (lf 9060171828) (lf 1044939579503476798) (lf 1106053)) (node (lf 1053936882281627786) (lf 13422362676) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085573321) (lf 138001997414408) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 114361557975048) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 1116998269764829248) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 1008926169741606970) (lf 1466419) (lf 1466419)) (node (lf 136903762026697) (lf 1130496975293464602) (lf 136903762026697) (lf 136903762026697)) (node (lf 1720444884832141374) (lf 7969669061156398088212) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214780949) (lf 17046683659) (lf 2214780949) (lf 2214780949)) (node (lf 106115557171377) (lf 136352864600136) (lf 106115557171377) (lf 106115557171377)) (node (lf 1053968771877191842) (lf 1103492971191943216) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3457325) (lf 8781415873493153955862) (lf 3457325) (lf 3457325))) (node (node (lf 4362346513) (lf 94563771777068) (lf 4362346513) (lf 4362346513)) (node (lf 128107668906183) (lf 819286) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307900334283) (lf 891795194289242120) (lf 130307900334283) (lf 130307900334283)) (node (lf 3457381) (lf 1044949469739221024) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483101701) (lf 9060515892) (lf 8560226107782356140102) (lf 2483101701)) (node (lf 95119232770189) (lf 1144030862041055284) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1103478675124649996) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 1044949469739221000) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 13690830859) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16577405079) (lf 15704342586) (lf 16577405079) (lf 16577405079)) (node (lf 14698569931) (lf 114357061681184) (lf 14698569931) (lf 14698569931)) (node (lf 3219847) (lf 936830091722489876) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 85768618278940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 9150566957436944203852) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 1130517868430622782) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506491) (lf 765696601867157530) (lf 3506491) (lf 3506491))) (node (node (lf 11476983971) (lf 900814489246040108) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 136354072559706) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315497005) (lf 90162369658888) (lf 7315497005) (lf 7315497005)) (node (lf 3424633) (lf 7305703376888051138596) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1630343) (lf 112159246352442) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 139646433263668) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587207) (lf 1103478675661520916) (lf 48934106587207) (lf 48934106587207)) (node (lf 136904835801273) (lf 8559955859918876213260) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1204243) (lf 1138774) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 12885606464) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114603739) (lf 1103492970386636836) (lf 17114603739) (lf 17114603739)) (node (lf 3260687) (lf 1044936278552674324) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521677) (lf 9371846795140289593372) (lf 51129505521677) (lf 51129505521677)) (node (lf 116561924391044) (lf 1053958868151484500) (lf 116561924391044) (lf 116561924391044)) (node (lf 9076870068535266394310) (lf 675616911396012040) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457353) (lf 1044936278955327514) (lf 3457353) (lf 3457353))) (node (node (lf 11074289796) (lf 11543429164) (lf 11074289796) (lf 11074289796)) (node (lf 114912724082829) (lf 128658296356966) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452495) (lf 891802890870751240) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408255) (lf 8781695104366632828964) (lf 3408255) (lf 3408255)))) (node (node (node (lf 81000833945388945089052676) (lf 136348502523962) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 1008918473160097850) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 1130494776001740822) (lf 66526426882121) (lf 66526426882121)) (node (lf 893021) (lf 7453232280287582666764) (lf 893021) (lf 893021))) (node (node (lf 5704491029) (lf 819207) (lf 5704491029) (lf 5704491029)) (node (lf 12953575583) (lf 8265096218100487585864) (lf 12953575583) (lf 12953575583)) (node (lf 53332287299617) (lf 1103500667102363686) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 972859988789952534) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 85768618557468) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 8634112170965712289876) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032777) (lf 101165002031112) (lf 8121032777) (lf 8121032777)) (node (lf 3490135) (lf 101166881308704) (lf 3490135) (lf 3490135))) (node (node (lf 7046733833) (lf 5771837492) (lf 7046733833) (lf 7046733833)) (node (lf 1712335) (lf 134700240912392) (lf 1712335) (lf 1712335)) (node (lf 811059) (lf 792726996127137800) (lf 811059) (lf 811059)) (node (lf 981870486713761803) (lf 972878685991010346) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1597573) (lf 105557411659787) (lf 972888582535184458) (lf 1597573)) (node (lf 26941055131661) (lf 981896874993221684) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 134704670638088) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 909831583300042760) (lf 958549) (lf 958549))) (node (node (lf 1302673) (lf 1008916276754251848) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703204) (lf 14630469690) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136354476007636) (lf 1130514567479771162) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114783983) (lf 828747003763834900) (lf 17114783983) (lf 17114783983))) (node (node (lf 5972959255) (lf 7822194192156302082076) (lf 5972959255) (lf 5972959255)) (node (lf 1153027620231151800) (lf 8486457149184428113996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13134604257418382426148) (lf 1103500667773452336) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244337) (lf 7969786155846221561878) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 1116987273641361452) (lf 1335331) (lf 1335331)) (node (lf 128107668971721) (lf 15435874390) (lf 128107668971721) (lf 128107668971721)) (node (lf 129207851638955) (lf 1044917583901540360) (lf 129207851638955) (lf 129207851638955)) (node (lf 3441003) (lf 828753601907441700) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 1105972) (lf 8781695132953935151192) (lf 11074117765)) (node (lf 97318390243469) (lf 139646433148980) (lf 97318390243469) (lf 97318390243469)) (node (lf 981901281160872082) (lf 1130514566540247052) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023655) (lf 5534689831825006821388) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 12819161239) (lf 17046683706) (lf 12819161239) (lf 12819161239)) (node (lf 1126020317460381850) (lf 118755510911008) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 1144000075715215388) (lf 120407194837147) (lf 120407194837147)) (node (lf 13758963907) (lf 9371954907919625748556) (lf 13758963907) (lf 13758963907)) (node (lf 131407277777095) (lf 1130517868967493702) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277119) (lf 7453223280784909303834) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 9150485875051465343020) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 15033204832) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307833036972) (lf 12348293128) (lf 130307833036972) (lf 130307833036972)) (node (lf 3539321) (lf 8560081973902582349860) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138699) (lf 5771837451) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 16643981364) (lf 3154468903) (lf 3154468903)) (node (lf 12618104419557713788998) (lf 1130512368053829652) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9187586568371679461560) (lf 6272568601973985820684) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5570224147) (lf 1008926172627337306) (lf 5570224147) (lf 5570224147)) (node (lf 12953559197) (lf 1008911876358930496) (lf 12953559197) (lf 12953559197)) (node (lf 17114554575) (lf 1103500666968145956) (lf 17114554575) (lf 17114554575)) (node (lf 3277079) (lf 8560199058696801173524) (lf 3277079) (lf 3277079))) (node (node (lf 10478164982626875768844) (lf 8265060165114212745244) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 56630687899719) (lf 8634058127770183745620) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 765688905285599240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 101166075904032) (lf 3490125) (lf 3490125))) (node (node (lf 10847144907794593103878) (lf 1008900881242652716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027432077) (lf 139653681234026) (lf 14027432077) (lf 14027432077)) (node (lf 1076488969238724782) (lf 1044925280483049480) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 9060401163) (lf 7969786164642314584102) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 112709673787525) (lf 918839882200645643) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 13690830906) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 134702523662358) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056381) (lf 7969786150348663422988) (lf 2056381) (lf 2056381))) (node (node (lf 117108525670533) (lf 136348502524004) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325167) (lf 13422477384) (lf 17114325167) (lf 17114325167)) (node (lf 15101272273) (lf 138001058709546) (lf 15101272273) (lf 15101272273)) (node (lf 3293473) (lf 6272631657866327261206) (lf 3293473) (lf 3293473))) (node (node (lf 4228112407) (lf 119857237147676) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 9371999948313946046548) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638249672) (lf 936830091722391560) (lf 15638249672) (lf 15638249672)) (node (lf 3490139) (lf 108863999754272) (lf 3490139) (lf 3490139))) (node (node (lf 1400875) (lf 136347495383092) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 16844587016) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 1071950177184858120) (lf 2007267) (lf 2007267)) (node (lf 1116978477548142599) (lf 8560262121186212380714) (lf 1116978477548142599) (lf 1116978477548142599))))) (node (node (node (node (lf 1204363) (lf 112159246352436) (lf 1044953873154637912) (lf 1204363)) (node (lf 59926403915789) (lf 13690830900) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229322190992) (lf 138004682096648) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 909835981346619400) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 1117002667811340360) (lf 1433739) (lf 1433739)) (node (lf 12819308723) (lf 1035951066443415610) (lf 12819308723) (lf 12819308723)) (node (lf 1794139) (lf 137999849668640) (lf 1794139) (lf 1794139)) (node (lf 17249067257) (lf 7674539170375017906196) (lf 17249067257) (lf 17249067257))) (node (node (lf 5972860937) (lf 94568469331996) (lf 5972860937) (lf 5972860937)) (node (lf 1597507) (lf 112156897624140) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 138001461477438) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424565) (lf 1071957876451164182) (lf 3424565) (lf 3424565))) (node (node (lf 3422871587) (lf 94564711350316) (lf 3422871587) (lf 3422871587)) (node (lf 50032947060803) (lf 17046683734) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224435015574619766954) (lf 747682203089190920) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3309935) (lf 7969741127546529169444) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1351813) (lf 139647037456436) (lf 1351813) (lf 1351813)) (node (lf 130303739076749) (lf 1117012562409111604) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623764) (lf 675621316220600340) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988264583256) (lf 6124985642184786214924) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957257) (lf 14227767307) (lf 5435957257) (lf 5435957257)) (node (lf 1107986675349635222) (lf 112163071557696) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6241869853) (lf 1103473179177041956) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 981871590655615114) (lf 8043645193033766928412) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13758963845) (lf 1117004865827799116) (lf 13758963845) (lf 13758963845)) (node (lf 128108608413863) (lf 1130517869235929162) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440961) (lf 6494019610548032061466) (lf 3440961) (lf 3440961))) (node (node (lf 3557138469) (lf 954857684774584364) (lf 3557138469) (lf 3557138469)) (node (lf 8634058124478226456714) (lf 126458870415456) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438291535) (lf 118753161641992) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391869) (lf 972878685588357156) (lf 3391869) (lf 3391869)))) (node (node (node (lf 614411) (lf 9060515898) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 105559827677242) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 1130531059751780372) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 828747003226963980) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 14630871130) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 12885721152) (lf 69823350956091) (lf 69823350956091)) (node (lf 139653010899102) (lf 1130496976098770982) (lf 139653010899102) (lf 139653010899102)) (node (lf 3195163) (lf 7969687076654419230742) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 9150503880653881835548) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821735768159698950) (lf 8634085149367948017748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 1044912086343319560) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 792724797103849504) (lf 3375445) (lf 3375445))) (node (node (lf 3288653861) (lf 1144008871808630828) (lf 3288653861) (lf 3288653861)) (node (lf 5436465227) (lf 137999850315814) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 101166210138120) (lf 1007735) (lf 1007735)) (node (lf 85765396856843) (lf 7674737338654227218470) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 95118293049477) (lf 981890277923356683) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 116554944118842) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120901717) (lf 1130514567211335702) (lf 8120901717) (lf 8120901717)) (node (lf 2007277) (lf 5682272796012252938260) (lf 2007277) (lf 2007277))) (node (node (lf 954848892909928580) (lf 15435874315) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356162593) (lf 1008916274405441608) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 1130517867088445482) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 7969732112650693017622) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 10469802012) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 119853479051350) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 693636807732150280) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 127555697704992) (lf 3408225) (lf 3408225))) (node (node (lf 90068884478223274941366282) (lf 105558888153140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 137999849668616) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 909823886718533640) (lf 2023651) (lf 2023651)) (node (lf 94561892663307) (lf 972878686393663536) (lf 94561892663307) (lf 94561892663307)))))))
set_option maxRecDepth 524288 in
private def p30689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136a359c70d001a1dec3595155846e0a1a8a9c63d22a319c43d687c10f7d453e39087078f421c1a86cd0d9032932e665c8c6702422fc265cc119022e2fda641cc831972045460c463f8c2610a423f84bb0c7d453621184f2a297188431e47758f821dd23d7c7b10f5d1b463688090a2931dbc3c287d28ec31f043b051478c320a4414c468f8c521a3a8a2c291052d450e69683e71a6545060318667041e083401280a9219d44fe2ae904c828705e40a14c49822a0444624513d8cca199c13a83f10bb11f2e3e687cb217d074e13b90d103a633940f28c0aa2770ff42ec513381a61b520e9c1d304ee31ba897c6650cce1762894c0db0dfd435e04b809d21ad440e30c9102a24f026c2ec41d383a60a9c0f2912b17ee2fc401d9123821e2fb20e9c1d32255442689a8ca0a2070a4489341cd804a004c0e650f1a246318c0b68c668f3f05ac650816d02de323c0a18c708af709dc2bd46b583fe1ac604890ed0e111abe03385c3864e0f0a2bdcd2918de07942bd83e707d244a22bdcd2918de0a9c89981e517e20304023825521a243c4601805d01221b2c36686d10d5e1ac435a87090dfa1e7c89781e7183a09548818279221230442c285c30a3614ac60790ff058a045c2bd838f1831442633486670c0a17f41cd9089225215642959108a207067402e86690cce18142fe81ff0b0a30448448559220544be0ce805d008e095410981ff0b0a44bc89450f18cce0194136820d21e208bc8955139822a31fa89bc11518f944d608a8c70a26731bc0f28bf6a2630674897c52b03ad44b63d486fca257077c0f28bfaa25319a43338c112112303a637c2a721a231bc64f811517fd1b5602280910daa0422893c29721520b3a393c7cd0e4d0f3e334866700ce42241df8c35079e34da892c619052e42f431e512382de05cc644512199d614ac69a511f8f761b02829c5f30ce2414c3d146bd8d7a1a3a873c5f321ce1e2288ec0c9223700dc04251198df6445e3dd8708a22b0fe488351098cce44245e751138d921ee435f50e387d6438a3a5c3e707d234d235bc74b01221adc36951118d9a0242887c09106b61b34886c7a90e91442e023804919d1438e03086690cce438a884c1fb1559441e334866509c94416334866707ce0fa468890891a19050e0318142a207199c33289e113ca16ec4f45101818a0f8c38c50d1854a060c86850ff8cce19945738ae30b762b8236ac6d50f521b32868c2710cee19cc33290d08e330244368827d0d6a1c6287ec58518fd43ee02d805d191d43e60e28994a1ef0a9467b46e18f3a1b82694ccbd183e045469450f58f761b7a878c6770cea199c123824b00ca09b487850f3849643c60d48210a1df0fd427247458f721d12876c7bb0d95436604890d90ddd04fe031813e98c331840a48061187543ae30485fd0096013415f50e9822a321a37fc17b219d1b5e36b879d0dfd439e3e687a2a1cb199c86fc06521bd438e1e783bea0e3019c83847018d6a1c02870c267018e0a1a0a1c6690285437e136820c8397072c00a81d2a1bb018c0a150db815a1392694cd29190d050e0708142a1b31ee43644c61828a051c0a48c611876435e01a8084a1ab34f48448d40a1a7112c07e50d1863a0bea346c6210d1a411431d4365809e0d9235ec7cb0d7a1ef63de8670a19f19a4866c0630285432e1fc84e4a08f18848234365864a0fe41b24d29854e34a2864c0ab05f542a68548726836306c40d98610a18f0b5c84946bb8c36123c2b886508c7f10f43b3863f0d761ed2862c61d0d09430e262818b09e543060958150a17f1884856509ba1361c9a85ec7ad0e3b1f0438e50bb83060bec85cc0ad09c542de318861b0d4e0b1432a50b5a0ea00aa859c037039942c60c98302a15f1d843e0877ea15b1974347471f8e3e0c0c35cc6b90e7d42ae3e590a98f9a1c6a853c29920ef19c483b871ea14b184c31f47a58f4a17ca374c6e90ec71ec43b147738ee61f3437250a38cca18b434e46dd8d761b72850c7770f0a1cba84fc75f213b1f343b9509b8f9a1eaa3b5c7cd0ed5426637490978f621c7a84ac025004e143a105c1b704de082a849c07b02c9424630285f720ad423e13682088f0313c4211c7af0f621e0220cc4190136108a846c69f0ca5422e30b8463084e10ea82fc32d20bd422603383f3065a0f0a843c0d901f142168428e2d06e2388a32cc6a50cb142161bd8e2f06ea3882841c0f9004a073a399c0970136137238ac18109b90b9e129827d05ce1c543dc8732a1031994351907f85aa1a121bdc37b06de389283ec04f06c541ee02783f306ca14ee298853b0c2141e6338878d20ef1ec43e15075835606b43085073809e0fcc1b1507187ea0f0a837c62d09b541b602786510c5e0daa835c3fd015d41a606f8436a0cf18bc32b50658c361962831c61b0c5a1952830c3ef0841417e03383f30775417627c868489bf019c193905c89b7137c05584daa0bb0f341f583baa0b716d430385f920b30b64342505785ae1a1282ac4bd0cc20e842d384a50ce21dcc829c7cd0f7916362c6905184de0832827c1af04114136309863d0a26412e3d6878b8f821e2a824c4b9094d103e2078417015d411e31e868d208b1eac821c7cd0f954106309862508e618fa81fc0e9027940f62178431005540ee25c90398cc210ac252463b8c2618ea1c1c3570705) (ReplayFast.packedGroup 6 0x42cc17d46b380ce19a433383eb01961acc1e150b386163392699cd291a6531fe016807098fb026c1454c6b854a348a630c3df00860c846304c67808631861b9835a98af010c0cb800b033a0d6c8c78cea984b0fc489746b3803a02ba2e1c2750bb116f6032866704de0844014866907ee0f0a1e7c3f10cca199c13785d887470784668408f97e60e8c05d91a9011e0a94653408f874602ec0598c27017e32cc8718cad235245b46509199197a161433486671952023c1648a95073e31aa047c3a3017602cc61380bf1966438c65691a922da32848cc8cbd0b0a02f4651808f02fa43ec65482c90302319c06983cf193a069c11b90b2879f010c017819b0d66080a1d1cbf3074643a40be91a922da43ec0b580ab0152010c33486650cce060c0c08c2523320f3c63e9089226a170c36f87bb0d9616f404845c3826204cc06982c918f50f3e8cc818103060e8c87480ab0cd2199433391350b860f3c84485bda1fa450c1648a9b152a16f408a8cbc879f34f4655874b07c605241e745c3a26a466405480ab235243a40c18c2503020e8c2e1817d22da43ec0b58097008619a433380910d961eec36f87090ea6318462b908918fe034c09a82c9022a32a263fcc7b18fe0e948c84c579a560b2462b4c61997a34cc63082c9042604d400381fc8da71b4c04843a3a1d246a405580a90cd2199c0c18181184a0e8c63e908918ea43f408a90d6a1fb321c1f38c7e98fb06048749136984b309412c825b1a5631d46994c25a2da33e467d8c7522f50e8e1d18181030643a40be91a922da43ec0b580ab0152010c334866701221b2c3dd86df0e1230948448c75226a31f4097800701a6080c87e8c8698fb44d40c182c92365309663e8cfb1a56034c8b243a3830230948cc83a321af462c65e43a3a1d202ac0a483a307c60f9c1e7913887470524095866721aa30ec1ef83a3073a3514635c3d714e930960c08183235245b48dc8c25188345ec8db4c25830246e4095814521d2170c0be91a922da43ec0b58097013a010c334866701221b2c3dd86df0e121d4c8848c572112309465e91a1195a0e942c283a904020f1403582130116309a612c12b028a06042e1817d235245b487d8147029204546208c25223631aa62bc1451956051c0a48c57186a446c86b918d199944268d4916d221146e687491a9015602a463a9137a26e32aa86ac6690cce43528dbccf904b634ca874d0e9030646ce8d991a0a337112c24a449d88961272638c3c5077d31ae6388c2518d6435c8c6c19b233543a689a919917e60b240be91a922da43ec874816b008645ec04886cf0f3a1cdc2e18097015245b48bd918d05c946d604b80a9050d461e0fe918705c9464e00a81dca32316141d65135a35245b489a8ca0a2f709648c850e9a3320fa40c090e9197932268ab840898eb19943339192874b09641648009001604d41d282028b87170c6518181022a31d22e1c0ab0152199433385d922f646848da91a922da43448bd817d0cee19cc3338cbd1912328418c82c90b8629828dad17b197a010c0be91a922f643448b691af234246d465085c38b0a02ac04e86690cce170c65651b5a1f61c34650816b059246d438487bb0d96462c04851b584f208028bdc6730cee46a433390d1063245b48bd827914c62b8c0fd9135830244d28bdd1a922da02ac33386650152176486891af0ce619dc18c817d02d6010c8da90fb0cca199c38c8ae714c62b8c2de917b1a6546d617f91b3a352347c08a8c7a8e971d2c69e83e51a8146c636480909a3f0aac68f51af9a12094c67c51ada35a097c1308ce6a35b33cc12e8d3285d70b2417551ab8cd2199c2e151a98c1217f40c191a783020b0a8c5c6690cce0f9c1f4918aa34b02a42ec51a38b0a33e28d0c1831951467e16e82c2a33b0674164919b842607f28ccc0ab015244ba8cbcd0322ce33728cac3d3077d342612c824f1a11464e2a585dca3230984681518f8a3607728c6c2fd0515462e6569089195546263ce8736a30f0bf41098282a30b099c15d50ed801a024487686aca30718242fe811b022a315463c80d92303012c086817f057545fe06c917ca2f745ec64c51678352459a8bec04b030204328bdc2c91a051b8e0ba805b0dc545e60d48246a2ef0c2c145517580c2199c114820ca2e709a42ec46e385ca04bc39c877b0dc5444e8898090a2e31b2c048516f99ea0b24684516d80ca28a28b5d159060945a60638282a2cf199c0328225041d32e61528318990732e46415165859204ba8b1c2c903f9458625c842b094d457e0bd826705f545760548966a297184c8a54c91a19e322e06d816898c709e4182470580c619dc3348013007600dc0b481408d731ae43824c4985be0c02622c263042128a63338a2897e71c340be8bf30e191ca63e0872897e7433c06d81431892310408d8c6692cf025c145470d97e61c3464881eb1916259c622803b03ca32340d381ce8e1b2fcc3868967188a012c06c8c6301520432631c967188a036433b8c63191a0784645803b01f205948aac0c722a9324e32782c698c70aac649470d98c6045464446c78eba1cec3634363809e0fb419283628d8b1c343bd86c4a2b7031c11b8282a23701840638237223545663d7873e92cf259c5f94a29835e09ac108496782363222498c967145203bc498496781da03c44b3515789ce)) (q (ReplayFast.packedGroup 6 0x1d2488d91650a56459c63083a28dfb031c05743a5a3220e9c67c83c918fe30c20cbc25d0136028402d83c5079230d463f803919f6467404440bd82ea016c1d28cfb03c2459c666402fa3220f2466f8c7f185500360478665032e003405880bb017a02cc05f8ca91946309c13382fb00c232cc18583ef005d00363348665011e00342724529824e05b487882b7195112860638be2878719a4333812d80ce0f0a017d0eb015d00360cb83f9001a34ac0178d0d21a20794674402f811e1994056819707f23484006c19707de0034697802f1a2a4344094c1e519d900be0478665015a065c1f7800d1a5e0bec1858d24801b065c1fe8d3307ea0f7402d80430cb619943338373001a096c017812921a234b45f084a10b0a2abc5eb812d01221b2436687b90f521d643a4840518c20f1c29486bc82530ff401781971a66003412d83f507ba016c02186670252161437e8091025a2aba017c19707ea00bc5308c6b1a592986539819707fa34cc006866714c129ce1ee805b032e0ff4699800d04b6010c096875b81221bf636487b90eb20dcc3348665191100be0cb800d07ea02b40478665005e1bf469682fb0616348a37ec3fd0bfa0fe43028559032e34cc056808f0cca199c2c28aab0a5642ca017c19707fa34cc006825b07ba02b402d8043025a024436687a90dfa44c486b400d832e0034017916d21a233e2017c3fd001a065c69983f507f20f7430285fd0ab21d6c017812d21d22ab2017c02f0f3f095412f8ce28eb733d4360c1e519bd00360cb800d22da43dc67c400d832e0ff469983f507f20fbc1ee805b008618142fe85590d8235043ad800d18fe337c12f91390f3e1ada006c00d02da309a3adc67500d20f241ed86650cce29d453c85bb14e51b060cb83dd015a016c0478665025a04ac3ad86c1001a31fc67c82fb061633da006c19707fa34cc1fa83dd185a0034615475b832e0ff469983f507ba33f4675800d84be0032360c02d079201bc36087bb0eb628a20cbc08f032e02ec5ed911519552f761f783f91a6d2f6e0cb80bb0166309c03080bd19462f7416480b1011e19a43338bdb17c646545ef4be3809a09940574bdb87ea2f6a5efc3510c0a17f433381a50ab232b465e8c9f0b0a33925eecca118fe309a5edc197017e02cc05e866707de44d469f8d15187231fc67f8ab3859229862c28aae811b1b7c38487530119065e3348665011e43bc0cb486980ce46aa0cbc08f0cd219940cb83dd09c91a261398c7484030bfc53041a58cca199c8b94197832e09640ba805b011e010c334866501221b2c3dd86df0e121d4c0d28201011a3342100c1a5011e19a4332820109c9128e332866722850ea60ba805b226508061fc83fd1a79069604786690cca13940cb825900b605d402180910d961eec36f87090ea630ec0468be317be013436687a90e921b243dc8759059202b41f78d3f06e6315c10190e906b6101419190548347026c0568286811b0b2412c817500b6196c3328667094612841d285850752080c434820115660f142d78007033606940d182130d1204bc0a2806b20a62f6c5ee803701192f7e61d85b906a2065c12c805b02ea010c04886cb0f761d4c38486df059218142fe855917be35068908aac97bf16e42fe83510c0a1564164825902ea016c32d8667094612841d285850752080c55582010b5e06740d281a30a522f7c8294c3b8cca199c89d8c3b1a820ff48a1c2730bb130ee04786690cca436c61d513ba276455c094513b8cca199c8c58265187644ec6a04c3b809a065c12c805b02ea010c04886cd0f521d2436587bb0e121b243dc87590592023c33486650cce450c6308a290a360f141d083c9232621a410084e50426026c1fe80891875462e332866722ae35048bdc3fd22e5455e0cb825900b605d402180910d961eec38486c90f721d641649143011e19a43328a290742080c272819d07fa33ca8a1c08f0cd21994272913587de0ff46a24a298cd219941b991570805065e0cb86690cca023c8774197811e43f489a8a2904c205d402d808f008619a433280910d921ee43ac819722da450c865d16d0cd219948659175811e441a865c3ef19fe0dcc6444197945209840ba9165001a065c3564cd1a19634d2356c6ad1853023c3348665219633a2356c08f0cd2199486581e51a19065e1308175005f00bc094cceb03ca3442017c05b011e19a4332802f19c6436c0328667042206a40f58cc0805f010c04886cd0f521d2404786690cca14ac63084e507de079468a400d80ca016c0218091011e199c131916718fe08341088213032e003488a8d350d961eec35686c90f721afc02d8043199a30d40178128801b016c02180910d961eec35686c90f721afc614802f03c233ac6158321001930a636587bb0d5a1b243dc86bf00b6010c6688c29064200b4006c00d00d94596130805b02ea010c04886cd0f521d2404786690cca33f466f91392287432c67d5139811e19a4332852b18c233fc89bc3ef09c928a687e8a28a26b44543a54a299a0601945148cf32236079468e511b9a0601945148cf303c2465a884c25304ba338a87ec6690cca023c87dc3fd09c943a63328667156e16ec5574ce58a562aaa63fc26322e904a663f806d073e0036094800c98e3085c6388c7e98df31bc6724d219a560bec1858d20a1af023c33290b399ce) (ReplayFast.packedGroup 6 0x18c0be80b8856f199c62240918016302a045c1c520990036386808b001a45b41ae800b1822024460f425b812e026c272422f8d62080a100c06520a10036386800d0115024600586671566300a047c3f90ab1023604886cf0f3a1cdc17440718016307a006c00d0c1217f48d3400d826619cc33b80710632096c3348665001a07f4046808f193e13940328667015a083411781df1939023e88486690cca0bfc04784e519e618142fe83f90ab243fa047c2ff02ea016c3348665011e139402380650cce02b41f7820d042608bc88081df19a9023e334866509ca019433380ad041a08bc0ef8cdc811b19a433290db00ca19dc33a866721e60832006c6730cee01c418c825b001a002c3338c1f18062fdc2c282c90401003688486690cce023c6718cf522de003468e8867152a02343dd86fb222a44c4686425b8cce199419180ab234907f60058c06834b1b3c048413380163042038c6090bfa0b0c0c0870d00e2022e0058c0c80e3016c04581330cce01941318211003608341098c7f22ce05d40d281fd001601c460841fd81960fb405740718016307c1f38bff008e01c20d2c1330cce019413182110036459c63f820d0426022c02d81750e96442c0058c1100e202e606583ef015d01c60058bff182a2fec5f2825d00660f2405c911300e104ce094808b0e1a002c30285fd0cce2ffc6068c11183e0b242c291150ab2339460741298016300a047cd1119ea161468e400b80162fca045c6670cca45ea017c04300be1adc630400b80a60e9c005400da20a3472005c02f0596002c86881a480170b2c047802f001a016c02186690cce0e8c094916d235e024436587bb0dbe1c243a9813303fa096c15b8d2f1a6634ac8448d2d11b616148c883ab0012002c1e2813103fe0514109821718620324045425b83fa04cc04783a300b6010c165802f025245b48d780910d961eec3a986c90f721afc00686690cce096c6978d3314f234b403390e307d631c4618425b84b607f215bc2c9056d07f68ba812922da023c1f78cfe8267023c1d1805b00860b2c017812922da46bc04886cb0f761c2436f86650cce09cc1d281331a5e0fc42ee853903e234c2099c273011e003402d86690592216c09a8133000e03440a281fd0426085c10a8c2518b230e466a84a30076026c04243a584e645b4332866719fe0fc42ee853903e23402094c129185207941654129a2ea0034047812907de17f430283510ab219a467683bf1a8904a609483a382ea05b46544129874604a40178d090596003402d80430cd2024436587bb0dbe1c240f28ce70592216c09a8133000e05140fe8213042e0854615911d19810e8e1658129079e1b02094c2cb011e04a2165c02f011e28a468a408f811e0f841f183df21fa43520d2c1e518dd023e047802f034a434435641a5a2ea43f4047800d034a45b41d186690cce34cc6958cf921120b2a1d1d16d011e29ca0d2d0fd011e00341fc86050bfa069469e435d87fa128a191c6690cca43ea0d2c5590349096e16483a2811f45d4017800d0cd2199c047916d07fa434412d81751a6633e41fa82cb9a5a16145d6425b801a00bc047916d07fa4344620837300b6010c334865b0cca199c04886c90d9a1ee43d487590e92096c1d182c9059634cc5f08bb1175a102420285830b0216ec2618c6706ba18a419190528747003415bc669152d096e33486650cce340c5d88bad0b7631841fa8cfc811f0d4400686050bfa0ff42ac808f02ea34cc0d2c6690cca199c5d88bad0b762eaa047c02f07fa023c02d80430eb5023e8d6879f1a5100be047802f04ca096c1ee82b7034a44bc04791150e8d069615b83dd04ca0d441f283a30d6606943a543a390d234fa15bc3dd07c20f8c1ef90d50d1221a469a425b805e096c0ba852884b7096c15b8bdd22e9096e04786690cca13941d2802f056e45b4006805b00860ff469483ef07ea33fc69f825b012229e41d186ca874b45d4017916d00b6010c1fe8c4101221b2c3dd8753056e00bc006805b14c20fbc1fa913514f234fa15bd175005e0e9415282b718f204546534a79864246421d2c3a514f20fe46954a79805e45b41d28a73801a19a453982c9152d29ce1fc8cfa874b00bc1d2817502e6347c63d43a5805e45b41fe8c41001a016c02180910d961eec3a98a731a660fd46968321074929ce017916d07fa310402d804301221b3c3ce87370d961eec38486df013609940068a61059204d4003918694c31b243dc8759219500be0478665005e099c17d830b2306329a514c08f0cd2199489b48db8cd2199c03291a311b51d1e334874b09be34da017c02f22ea003433486050bfa0fbc1fc83fd226a2f746768559077f14ac5d5402f805e0e9e1ee9174805f00bc673808f0cd21994272800d00b60fe41fe83f51a5634cc696852b064231841d2874707471eec3a9402f805e0f741f083e307be069486a402f811e19a4332802f09c9065e0328263015d02f603383be805f05d4006805b00860fe41fe83f5235a024436486cb0f721eec3ac8753017a33a46758cf3064200bc51440bd80b605d402180910d961eec3a987090dbe17f41fe860507f215641fa80a7001a0e8c69a8197017a0e9a1d1c05b02ea010c04886cb0f761b7c006808f0cd20e8c16481351526033c069852b021a321a1d1c05b02ea010c04886cd0f52))) (q (q (ReplayFast.packedGroup 6 0x34be6988d2f1d56052c7334d319a623cca69ec42107b534de14890a68eef1ddc3e84d35813e024c1434c7598ea1c3a699cc9f087534c674c814d1cc134be0a381491c8d34b613581af03b934ae1328d1c9a4b00e4044421f8c321c7439c821f0539348e2d481fb0f7a1c9c1664d218cf219cc68fc1b5036e184268ec1a703b934562718d11812e107a686c6270d2534261e886849a07098c143422584c608940d482089a0315a45854cff8ac6157458347cb8f961eaa67dd04b0c7933e6280851699ef16842d883ba99eb00ec07e46c584ae16143624cf38ece1d1a676c06504da02ba675c5b10b35039e07390cc99d300fc0e74ce7807e00aa672c5070c6e1842671c23b051b031c0444285851a02641424cdfa12e1cfa66ec08302d1335652b856b1495334616e8316999b13fc2894cc1884e118421e4cbd8d1e32ce27987670fa532b635386848203036c09d40fb8202004c07d4cab891a3222654c3fd0bb51e5e3b7879699470a6c1a7c5ef0a2d0d161a28017069d32860648088993f1d5c3a34c9d897213ca644c42d0899321e2d2858a98ff17bc2884c7b8ec21e2c28885ed08750b4616f82d098f31cac84b914698eb1d8c21e4c718c424292637c26d05f530a62628c2898d711dc21d4c278976309a633d1590605318621584ac98b303cc0aa47138e26088a62bc465185531163a9873698830b741814c3b8e4e1b9261cc7bd05221c9c1694c35a2a218ea618c29105a5162e02f805d0b1530ae8a890a49853016c02c818d02a5162e280858a984f10a42554c25a18e0b5c057806102c9307e192838b20f9307601c8086983300ec0e74c158a0a1662608ce7b0a5639e2607c17901c204ea360c4b10d811f1e04d80990f8e14142ec4c0d84ce0a1a605c0ad08390f3e28683ce8a8f127c26e454187de138a198c5410a8e1842197c331065e1842117c05d04b20b241174c0781960a2a601c78317ff009407c4bfb861e1a12204c73b08112fde2d8859e97e712e43874bf184d20a0a5f6c269050d2f96065841c97c3099c0c180b89557060c5554bdf8bb617645eec5050b3d2f6e195834a94e70ff45394ab387f20daa555c27520d52a56282855495270c9453cc3f920f929ce34d87c68d8b08643624a6185220b32514c6fb21520b324b3c029039d236e1f6907c90d31cf418048678c9e15f242dc23f047a1a123e6c32520f91f2601483488f8f09d42ed47c58dde06523e1c32506d51f0683a81d08f7f0fec1b447bb8d360bea122c5b304850906122868304811d663ac84028f7316c434247b1a0f2145a3d4c02503a11e9e06483d701111e96192834a8f4716cc12346c58066066c03686c503fd0cae19583290c211e8634f90628e6b036408642c1a22e1cd215cc2b90c060b0235ec65d0d7900be1f2802e8f3f0cb483d479d80ba458a1d4c25d07511e6632e90468f2b186c836478f8ab642123c6c03b21051e1633191028f0700ec0e4468d8cba1a321bdc37d06f5162e32f858a8b13197c2c445878cbe161a256c661095912a633084a8894b198425245158c2a145228bc6150a2d04be02d812e83ff01740ff413180b604c209ac05b02690d6e024835a80db0164036435980920d621afc04906bd075e02381d682130114084406f80b201ba039c05900e50a6e30c829a8533186414c429d8c320a7221fc617087d110e30b84428883185c220443d8c2e10f214bc619052d080e02e8202875b017c1d6463d8c2618f2345c65d0d150b3633182cc8957198425544a78cc2129a3bdc66120910b4e33182d285a3198c16842cf8cc60b3a320c6130c8110ee30b843a8d27197434946918cba1a4228cc6150a31144630a85108a27185428947778f621e9236dc7b10db51dbe3d8878c8e731f0439c46e78f821b9a3a1c7b923611d063a187408e631d0c39847258e861c92389c7430e251bb63a186ec8ecf1e143c1475d8f0a1dda3adc7850edd1d5e3c287668eab1e143ab47518f0a1d42375c7850dd51d4e3d087988e9f1e843a7474b8f421e3a384c7cd0e111d263e687948e771cec3ae46f58f3a1bd2338c7c90ce11d1e3e386708e731efc33847378f8a19c2387c7c30ce117ce3d385f28e131e8c2f942e5859205d412c82e48df718648a246df8cc24582347c65d0d1d1aee31786ba8417019410546cf80ca423a366c61b2119196630d86588d97186c83343bb80ce0eea044c06101110ef603383bc8783019c1e0459b8cce166a0eec04d03b90846032821084130194104420d80ca0832364c065209d083e032820e8d3b199434e46518c361942226c61d0899167e333859e896f19a425b458d80ca1632043c061010d02160308084821b012c086459d8cce16722d0c6670b41166633385988ca7186c32946578c36195a32ac61b0ca91b06031903e827b018c09e413b80c604ea0a0c06302810d9e027836686d3013c1b442b780ca0ada35fc32d20e51ace0058c188d63002c60a46ad8016303a344c00b17fd196e0058bfa8b07002c5fb458180162fc2294c00b17d9128e0058c1c880b1a8434243cf8a1600aa1dfc72107571e84387436b809e0daa18dc77b0e710c4e18d867d06250e9e39d8754874b024400682670cca0c2c4b382fa816f016405b821d006601b2006c00d0286002c5f88bf72246036c0be90ce874709241aec0c705150c8e013834c8597) (ReplayFast.packedGroup 6 0x20b4052804d0032003c8c6810f091e03f46bd8d6903ce0a2c6b6441f814646e420f80a7009e013402591a309c621f4472c5550aae183434d82c2910f013c0258d9706e2363a43ec87d00aa46ec0c99183110e23928ddc04f1b820dc46dd4887809e46ea43ec04f10fa221c02a91bb8ace0d5c71246cd8c5a1b32879c5ad21e546660259198a37320b4462864f22de2052462c631058a440a416d1b9105a003c00d91a903c2073c46251b9905a029404a804d001e006c6f490b70516380c0e781df1ba946de027804b06e646ce79288f1822a3e2244bc427087520b685b800f003620b447881cf2366225a416c82d08da209a8d9c1c5012a0294145804b2366372408c8ef8a367013c02581e51b06469c6e74ef588a23bd28d8c04f009a378c7cccf9903d63f4a8d7c04f009a0dbc1be8de2a35b077c0f08e02a34b423c14b4815814e028c271441fa34a2054052800f0036073c44b841f118a078471681df180e380a462c04b1dfe375408a8f5a883f025444b800f0036073c052804b0032231420f80fd051646ac6b381131b0546ae0f2811f1d6d107e05380a5012a224c19e828b083e3ecc0f28dd2918b029404a804b0032003c0f081df118a03f414588e19b12044c6b648c5814e029404a8893067a0a2c20f8e00912f003c00d81cf2352225c462846d105a071447051a9809a012c6f48f09022a3d92463c04d0096231c6c2811f1d09231e0268119022635a244bc04d0096225a462c00f0036073c026804b104e231c0e288979b8a046477a4893912e23142418892912f11b42388896a347029c05191a2a34b0b1440a91a4a34f114446551a5814e028c8d2869f09c5469605380a30caa468e31684e2a343384408b8d8a902b029c051881509c5466636b91991ade012c8cec10f1b1546660258db70daf1b5c08a811b1d111b5e75481111dcd04260eb86d70211465e6c9810f1aed46563a087d499bb0b6466e51938e3a0a628c6c897032621ca746c11502363a328c1c8c5032621f240ad1830c9e2054162918d232a064c44b805522e6464c7175195814e0254439805508424654717518d812a029c210918ca32b15b444151938ada238240ad1830c9e123c1c88814a323029404a828a901306fc0e28808a31f214c078880e916f01347598ea503d2359243cd047228d205600c800f058a03f48c68815116e064c43c4815809620548c7882c902b012c0c98815231f03c474681151aed46360268dbd1ec607a47c7518b83de379a8c1c62d0d9a462c1cb9182a317029c04a84212305461e0f281e11f55460e0258f191c1e04547bd517b83c238ba8bac00f0036073a8b9c0a7012a10828b7c04d00960bc415c516781e2330273cc6811cf145960bc810ca2c714fc68e51618b8e4566282854ea2af0f4c8a2c3270775450e068814b026144ee31a869ca27312c4866513781ba005407c5135812a024c193803d005544c612b81d6a12700f41a4834d08960e6282ac15b0201348e16c88cf82ca05a406d90cc8c3f189430f84cf1705187e3118625172e1a8433285e50bc6177c309861f05ba0bdc17c8a8d226a134c34d88cf0a0a348c82a85a30ce21ef4398909d059a12940fb839b0b41415628285e50bc630542cd839b03ee129485082cc9a4712f425d8b2516a216c486248cf919e232c0578a8d093e2e6c8989055164a16d44e78d23097612fc5a8897100f6424c88ad115219944d634182dd119e232c35084d30d3602bc8988505182a166c1cd81f7059a1cbc3ae84ad094a049c09584bd097625c45928b5100f6058420a844b09f544c65cd9055164a105489882cf0e5e1d7425384ad097e0e6c4b88e6780f60f6a30fc6250bc2178c30f85e50c462e5c46788cb0d42184c34e84d509a616e42e885c5015e2a345cd9055164a44d434185b5139e399c093812b212625c289ac4151736127c8988e67139e01f4899c6af07b544c624f8127025625c435791089047208c07680f112c5208e49780ef144d1fa641187dd01e21fa2411c0ef01da208a897c04d03ba00840574b398f5a1e2c28845038a02140c59c47738ee6054a83fc6a920fd328e31885770ca1145e651843f0bda17c428b908f0531328e3b287690e961c9465151238a021442890c5e30bca413a88ec6830cf60c6288dc6210c7531fe84b876f18fe0a6288ac0f502d1444e25c84a4a2170b642da8083048d442620a807b21261a0c1ed432380260c8a5eec06700ca2f72882c6192109440e3538652a2031d7c87ec76b08b143ee0118011069543de26480ef20a143ce0e0851897db2fb418e505380c2007c00880631e66414a878ccf309e543be20884faa1af019c0308023002216c486b50eb8eae10ea874c5b90d25438e7548e970292391286dc7ad0e3a451a86bc3db08220d2a86ac29921a31c943db90a4a19701840328d3f048142ce289908f8e961c82846c2d7207d421683b86faa1071eb483dc71d0df541ce2808512a0db018400f801100c6414a833c3a10949418e214843ca0a703f40b34f3380ce018c7995051884e119c21e504f887a412614c90478e4a1da281fc06100c60592799c42d096d3aae29786109d330b5473dc061002201940108e79839e0922733c5a903f60b4c2c487530e59398639b874b0a2135161238d41813e024c1454d3f802200840e74d318cc61ce2691c6631a45)) (q (ReplayFast.packedGroup 6 0x221e27b804b10fa3c1c6c9836d1ae2219c4434f0791a221f41b9804b009a3c1c8ba81e11df93ab605380a50bb135f625d8429087521f67568d7d00123c241b6811110fa3c8c24d84f71b793c8e24682349e13043c0044eeb8d1641148524ead8012043c4688d7d1d5a35c275dcdeb1c0a077c6eb4ead86e646ec3278373231a46ea679c311058d13d667984f49afb00240888d7d234e23426d0c4cf219935f6004810f1b7d35c600480eb233135761e6841c91a300244688d5d01d63ab26aec009023623426a8c2df06e92fee0f08fae97cf043c6c748f1829a02d403748d1809e0024025882d9b1e043c6dd449d893a239a1c2c63b105a0e123fec7b30c810c461888bfa89f31c9414e44559ade3b241b98eca86bf189485242898c7a42f414c41a186e6406a06bc37d202100761bb837306f240d2004c00903420d7c00e80d709f213ec1b68eeb01ae002c05280950032003c22a86850ffa46e41444783822a3caa27cc35f003a13e41bb804d00961e0c78b889383ca3c223c1c35f003a13e41bb8783022a3dca3c1c35f003a13e41bb878323511fee84785188f07079400e44f983420d7c00e80d709f60d7c00e804f009613e48d94455814e025422a44f9812a0db4053841d034200241af801d01ae006c7758c1907aa13e413b81e5236113e600586850032003c8dc804f0096464408c8f1281af035c1b98377009613e47938f8c81af035c027811911e1035e027804b1e4a0df427c8f22803b0d7c0d08009009e006c00e878301ae30646e784fb0d5246443ebc1df1bf91e0e00d87831832375427d804d1bd21aa48c881df1c051e0e025836f0753364c08b8dbc86eb1f2c8a5401d86be012c00e8d8b1c22045c6db401d86da029c04a841d001206841e683d506da3bac293905d06ea00241b68eeb07aa06841af83a9003a13e4163852d8c5a19421bac0a320aa029c43e84e5089212da00ec527003a0dd42964527814e028c8834375803641fc3c1401d809e007482e830f1c0a37f41ba8e0287530db477583d507ae0f340d0800906be028c027804d0096006c60c85270a5a007482e8307061e41546fd8dfd1bba380c6da8d891bfe35646d0845107ca02d41d4401d803a07f2296c04b0a5a155e6c18dd5022e36ba296c04d0096077c6f48db1022e3612293c36d1dd60f540d083cd0a4e41741eb800906be0294603801b1832156c1ff852d0ffa08243fd85570fad1ff600c800f05b203e23fdc8cb0ffa1fec8a3872108e21d3c1c347d7809635746a881171a9d155e10b821d1b8d14b60258e031b6a045c6c44527814a028c33282fb001911561ea841c874b0064007861d01f90076053801d07860e92229c4bb20c50d7e1af8008883f43448a3435f8032003c86941a18aae239a0cfc5e50531035e027804d1fc246bc7ef40d581aa0df41bf903081ab40b41c0902e8013002402780551ae501061b69172801300241b6804122e60dcc06a91751d75035602681e11d810106004837706e6012c0208e8d1d5d010602584f71d1e0454758400986da002411a8893093635e2004c04d1ad2012c6b08d6f014e01046b2816f022e35e427b8d77083e0f841b880c30c9e00241ab845308aa03540cf80d700b2017c02d8d4d1aea358c2599156833f01346b480a5012a09741288d7122ee35b206bc16f0da21c040eb40d59af235bc3278beb009a35a45f38199034203543c487ab0a2a18ec47b40d58342067c384400997d601346b4804b1ac22f9c02087d711a2471c6be825d22221b54886800901aa035c1af852d0a4e47126becd7d17ce470a8e3c52b04be4444886835f00121b528e2c63b0e121eaa8e1cd710f321a6c469455789ce155a8dcc2d701f1155e11a91b9046a12742ab836d014e0254210849b1c59470628085a50a2520b63a887b48aaf20b42ab4f27822a3c9a2abd1c106ee155c24e836d014e0254026801b08423f9460c81e11f91470611a91b9093a0db40538095009e108481651a3893640c22abc49d06da029c04a91a30aae0de42108edaa36f1c7414e4557893a0db40538095009e46da2a9c5570bfe154a8dbc4211da53bae00e800f0c3a0d2a24ec49d06fa0db411a849b236d3ab6027804b1dd6044475651bf8c421a2a8dec3b70b31127611a849d2373120423488d0893b013c24e882d1c45127624e91a3846a46361b6857c893b08d41b8836f06e60db47188887093a35ec08791baa3070b7c85f515b8c02183c16150db8e3a0a5a472c1c50df522f686d8640916f05246b1489b8f1621ce0e385ad0a3120b61b6849b046b20b411a864f10e6226c225919891370db443ec01d001e0d2a439c82d046a193c8dc804d00960064007919901d60ae407e82dd091e212c439918d103620ce38f9146883f013c6bd83711ae508d64168235083e04540888833089622da419c41f046a044408a88328fd3109c21f87610efe1fa2419c019001e03f445b47e9898213ca20fc235083e46e4416804d00961fa477881e91dc51fa6026804b0032003c8c6811b091e03f474881e91d0908d620f91b9012a20b4052804d0096006400788331b2e36146c0918d091e03f46b081e703c61fa46c48d83050608d48ad81689067107c051882d014e21f48d184e31b82013c6dd804d1b62148402588e50032003c44d848f117a03f441980f1116d21f620f91b9012a) (q (ReplayFast.packedGroup 6 0x11f42338af4883702ac20d529f8c661a7294ec10f09e54a6e30990a2a457064c9158670a53342742535297832643c293fc01524fd4a565a8846915e54a4e25c8b58a52300940148436a51f026c271528d87ea0ef2945c0eb02c54a262638b34a50f130c58c5285824e058a918c47f2461315e3128c56a507064c18247818f0242925d3c4c109762e9a940c27906012b4626084bb15a134f603080670126028469e527f804a03f293ec4b916b549ee3098738a4f30fd42714a07890611b4503505d8c26417293bc473090e2bd293ac009113949ce031806102cd429e30c90a6a4e319ec34e526f88022bf2936c1bf052d48ce33092328fd311843f44b57898212e45ab526b8c663bba934c3270781499e5e485ad13c946368c685df0bd64352932d14b24c741343d685ef21b549862f291a4a4bf16ac3a3525d8316054292dc1c5053949668478ccca4af130c25c8b2aa4ab18dc2848610a4a70154092518d8c264632615c6131855494659884bd17412e1e3108625170d2e663118625173130d63098c34a49f412c31d524d9912492e193921b807a0d228c6d21b0e1e17948c65249a45a3252923d0b30539491692284c3098a2562922cb31099625e2921d2431432132c496524389861314492511b8f02446a67dc5a519f6448a920c5ad0e71427e25d909ea1d743ac3c8523f8976131c595523da0f2448a91dc0f108792e8e25d84c1174548e62d58d32a46f1dbc39f5235807e0d2a919c4291a6528e625d84c1147148c607891dca45f17d42fb854ea27f13fc311913ea45b423c14e522b8e82318a36dc73f0db60492699c6171a6513e627c8670a4531c9414d522787ee1562912c477244703cc8ee522188ee477689091dca17b42f431d521f838a333290ec7230e4a1d5c33885e90881434e8698440a437186461552198b5643c290bcf990485485632f85010b4a484e83c8512a42318bc2ac520f80ce40f4226832701ea00aa906c569141d13d632e84f4a417019c904c3270055481e0c58940a40b1214901c48715fd108e27984230c75480616a8caca3ff036c07c489f8012227a8fec6130c3220f28fdd0a105a53c963128f24a3f3098c10851f7804a009c10880ad0259478605480ab23c130c60938c30a3eb009c00b80fca3e711dc63586408827104c05751f18c361a94342516ba2d6429231fc0f10c7d47be075812702cd47b619a812c98d71eb43b08c6aa15342a453051eb8cc634de30c8d36a3d31d5c3c851e7a28e42f48a551e587ee09bc8f051e38c6615628f0c211005204b28d7d1af0fa142ae8558692a3bf119451951dda14a476e3d691518e3a1d848a851d98be210f2584c65d1611067e39c870f0f5a425c0cf863c993f327c22051d78c9e36da8eac5bb177d474e2dd8a5081ab46dc3d6401d803a035284fc429184e427c21d51d199be0c128e7c56906e9022e2b5808aa39b005c0e751cb8bea1a128e4c01b014a08428e3c281049532b630d8caca38b108c32051c3986242a437d47cb8f9642928ddc2df151946e63128a36a367029401551b18e4a0a628d7c7af2295469e4c280f316f1463684b829896131ce43d6914a8f0b0b7c3c2481b8012206a23ac47508ee2c228bbc7ad0c7545ce2219167a08e0a72135c1af04d608428b2c18d15c9454621e90d38be20a6261cc6631871428e32e8621185541768a886409e4b11ac6154e7994961694529422f82ea08ba020c55d0081345633f8e789a030fbc68a42eb84b20baa017c0bf005d33e62609166998316948914c998aba340264bc4b909511e7612c879c8f33184c3cc44e182fa1382478c03111e132562d28cf8991f03848b24c8d898233022dec05b0cce19a402f8c972112325402e8c8f22da32342de8c990c0a17f486948d18cd205040138667027e02ac096817b00191d56351905c8e2705f479247118a662342296c69f0a591b060be86c08417164c10546c98d3e428a2c5c26b0d910f2e25c84c3114d088e2c588f310721c4c02c805f0b4601742d9880b038e088c3888755079544e619383bca263016c02e8c308b1724142c58838a20f0ff46ffc26f015d37466ff8dd103ca3ec26ffc1df03c237fa869c52b0ab223fa2c5c6190b1531161fc8c1e8b17197c2d188f3188a162a3cdc27706311c4e47985a300b2017486988af0b622414405858b038e1c4c3cd50d38b6a22ba868c0f120a143062468654a0c718a4345505d85e244ea82ac561038216b466650458ac207042d6902d83e633343c587029f33009400981ce99ef33dc2cd4f298c1e0afa793c19d226133fe01d80fe86f712ec1bd478f8f1e2f242d58b448f1f169c2d28b3c86f713242638954803b00743c740d5803a38bc1bd8e30803b007406a4b05961233fc5824f2581d244e2791c17d02013c2625f90c09ddf18441958bfb8a1200aa59ccf9903ca2fea270c3f50966138248ec5b10a160ed42cc45d58baa24440e2891c8bab06fc0e0892e8ba7174c05685d491a317fc2fb86050c1606c413281dc810b00e4042488788ce11b42398b6290fb16ac28840418c4613fc59c863c8013012c020887d11a2002444383771ae3046c77748878096365424ec11d1b010106025887d1ae223444438041093a3602783c1df1b0512761b680a7012a10841b6837906e6012c4338f288083002408d887d0096221c020849d1b25) (ReplayFast.packedGroup 6 0x20f4407833d0cc6207c9bf882e902b11b440a888f10de227c0c99147067a1c8c4598767098613ca40ac46d001241049c887b50ece21144258193067a213c27947e18146029c26e881510be08d441b88e726fa22e443790410f5a1d8467c87e110a522e68fe88e7272622e444f9085118122e6473846d20824e443d680eb01e21c7464486fb038a22e242fc837046a125c40a937d11ce4e0c3f0c61d0d46149c026804b05e221bc16190410c4a0a3c3d690d50f161f8416b86850b46217c2b59385838a14629c1c235092e126c473938323fa4216331833d116623dc26181c50b5642129c1c81505e21d54148861d0d46239c29390410c4a43543d683950e3a4db437d938505ae1a149c18808a727130482453918c4a107a9c7c019001e123c07e5221898248829c6d19526414e2e2618738a7130b7496d5387873616629c2c1c50fe5213e261884e8dbf04ac36f5383814e02942d985d6a7030a4416750d5890a43529bfc4c30b563c929bec635102943f687e835ea6f7149c05180190d0a0b5c09d5079a0f221f29bcc111021e37029bbc04d009618342ff82be8e13198c1488708a6eb16240dd81f704854dce2638896a6e31eb49b7c761112d4db6027804d009618dc9a1860d05854dae31b8558a6d3347c10842eb82ea0baa2c3c5a50b0d16262d28588a3cb16548f251ab83c246aa8e8d1d1228d490630a9240a6cf0a0413f80aea6cb12f43875049a1a20a44824536381da451a9b0c6330ba21a729afc0f3228d4d76784935ba132451a9acc29121ab03b486a46e9897e10a4077843d0dd23c229abc2f505e602ba9aac6a105e61a74134911ca54f4a9c9905353831a13142794ecd9d9a38440888f1aa38f01e48e35351807200f40b051278132449a9a7c06300ce12da9a6c06300c2058238fc29105be1c7a9a5c161012e0222919c4bb246546ce04f91b2a693046c0878d88a68f18342ff82bc8a931524308534585ae05a29a1c6370aa94d06216843121994cfe0b4816501b633d299ec063219a028c015519d9f9a38c40f08fe8a1570b7c85586fa855f0abc308422183f6088236bc6d71b6e46746b7531f85224cf27f6c2c720293e9e0be81609cef06fc98f4a9b8cc2198c54d4e738cfa05a2736ce6d1fda39dc10c8fb49cdb39b410a821d1ce539b673682171f4d4cf616f82cea67707f40e9800ca673024c04f8282a66f098c1064c918d0a32440b2533584c609a42cd533384c60822998c1fb0599106e04b841aa65f05ec86652098a4e05940b480630dfe036c894803d24120032996cd711d6235e408a8e8e9ae34cac6b88d94a657043c0888dbea65309b41084a5594aa265a37fc029004a19a486686ff01564c9e1e1800ca64b0ccc1dd5181a3020afa38fc71f052d3f6e7088fff03ca3f6a991c27103b91e0e7c887831c614c8616f8302a63f4a0466f86faa63b10d409c931ba51a12da98cc637260e18428c3c19318c53f467e88dcb230e3e5a93bc48524ed4c5e0df86faa62b0afc989c0e50c214c4604c809705f529564fb81fb14a94c3e1b8837f1c154c1e149930ea5df013405292ee8f4f00e43d3509ba13619027e8d3071fa14c3e14a802aa61b09cc0ee530b9fee40ac1648f509dd718847755309827212da983c1eb03be377a982d03d005603d4226530381060f6a980c60f057530e630c8c38a01b40347ff82ff1ef94bfe16f82cca52b11e494a4fd19fa2461c6fc52fd807a03f297dc63125ed4be606e80df0c211fa607887e8a5ef0a5415d52f582fa0592979c6fb05be42a2978d083229508be0ce822ea5df012c05182fb05714bb603c81649a4702bc03c8d22973318f48a58b98a5d7287c2008a0ea35f46bc8df52e98b66199c83f52e784d21a72237ca3308de283a923c1c7248d4b962328b82a5c70fe41cc49bf88fe26fa1d7c3af07b52d3e5bc846717390ebe35783af20e126be23f89ae937f11cc5a749af88e62d424d6c9ad08f611944d749ad937e11bc4d652e188fa283a3fdc7fb052d4b7e31092dd8c4a2e7a932c1c724c94b6e08692d9858e0ae296bc2c7057d161e28085868abf157c5e8519f8c52467a3cdc2dd0f351b1e21484271595101e3638406a5ab279c0e38a56a5334a643de52d38c52452434552d1a32a1a4a967c62f0d4a1244966c5710ca12cbe352849121dd2c6e59784bb097a2c6a597cb5b098e2cba965c415081a02ba964c19309e53c963098f24a4c349842894bfb8a0e2fea8cfc76b208610ac22c90ad0206467a8a4d14908b14b1e2f884a6a58b4a1436f47cb8c421f2a961c4c114554b062358477137d43f687e87aa992b469464a434f8ede425c1a78296a57f427425447fd8e961ff2839d0730c814a2e093928aa0e7412c83952bda5321c6a859d0b30a594aee280865f0c2a109c384878919294ae63b09050a56f043c22c52b5974a12ec5b051d5a3aa2f12659ccb321591ea601d87a8a56707144cc51d9838e09e4110476388f203c438790a70ec64762933d2670b5216944ed45898a021622958c4c1138948f632f923ca527130494952af898212e45aa52ad838e4aae8d29072a553198432f8baca54f337c14c52a58e3a1b628f4c3fd0d91104e1fa84dc8817102c2095123888247a489150b3852e156c85952a386560d2290ac615242941260789048a543058c0b2803501f94406213910095eb))))) (q (q (q (ReplayFast.packedGroup 6 0x112c068812f0de6101a1cfc3c9234104be09780d10d5200c422584fb011a139c30e839f07261be21cfc2fd00660e7c10c8c8307de00f457d80f9004a4ccc1e48df08df3139c17e808d0062112c35484fb01a204bc019839f0432032c37c8115022e340c6fa46f98dee340c6c346f7824207bc795439f816a1f643ed806d17c21b0c37a819502e205bc6c681211e4104be09780d10d5200c422584fb011a10241cf86f3080e087448a81eb03da0e4c6cb46f3806200f4601439f816a00c422580d1007a023417e84e702de0654378911f016e300c203412f8062112c06886a909f60234273861d06da04bc1b1839e8813102409081151e2d10263798d88825f0db464183ef007a02d417e8afb17d603e47918025019e06140b681950de243d409783c9266637c41648e08873f0e7c2738408880f101c090880e881300f405a82fd1e4603e40c2816d032a1bc488f80b708110e7e1cf81150de7045c701440980aa0734203cdd5022e360a1e4c121022a3c6a156c1dd055a06c21cfcf171b120ddc789439d80460d2218dc17d1b410ba66ca8e231c5605bc1f2874285cb4be407c4131a0ea3062068d17f006101ce16b816480df347c10440318d5201cc08e803109f63a2c996403180e6047405a808d00d24d1401884e705fa043c098814f00b2187427b8c45073e323c8be8025080e05b40ca86f10dee1bbc87a911f06360344037806d093e0f1410985af08ba0b9470783c91c190b9625e8059054e0aac1748e291c320e7417242e980b20f2470f8e1707c20b9617284090e860ba494d87f68813093412e82091bb5101e6d38da31b5201241f082a7055636946cf817104ba43621cfc0b50d520bf42738d930b02363c36b83e1073e05c40b68d8d1afe0c1c2018d910792101c47844039a120fd42599144873f00c405a81950de243d488f806f078a0f246c883f5228a127c25991431afd04c608d8073811a1aa474784fb09161234098805500e507e676d83731da901ce0468e8f0d5213ec245848d0262139c039839f1ac101ce6bb8c451ae60f8402480b500b20bf4647917d149200940098027019e05b40ca86f10dde43d488f8743025e07e403983c5069107e6126821303f235aa1cfc08d1d1e1aa427d848b091a04c40818d77188a35cc1b88d7b10ce1b5a098c6a909f6311422f8069268a02d417e84e7128e25341cf8d771ae60f840988d6102de065420486f8826331146b983e1016a323c8be8d63019e05b40ca86f10df243d439d81310806127c1e283c91aea11761fa9144873f18943f380b500b2139c01681151d2e065437986f10dde443488f806f08ba253c2678949085612f422c876d0eb61dd43da90390c760f241ce839f0aca0d6c769445d8c4a1f2c7758c7104c21eac3a1876b07d2117274bc62502e21f2c4a784cf129210ac87e4e8f9d2e045427b8e8b02423a3a74bc4f71d1635e474ac1171ac13a2e27b8181089a10c40864e7f807a03e26d5c03d069216dc0148c19048134be68f86ce988718e42be4beb86121b025f2c349004e03e257dc30f0d831a141ea8be48a5309743a1408d811a112c01e81451e4605240a280f901b206160c28121022e35fa0c2cdab022a3b7a046c08d030a13dc226421f812e02ac20e4185829a05240a284450d82358c0908ea0829f123485b408d8d5213ec245848d011a2c3c35484fb188a112c245848d029205345248c8f030a35cc6bb83710afa35ea046c14d0d5213ec22585290916311430e821f029e1a14046814500d205f409f813b0966004c01383db069106167468373022a3a2a046c14d029202d4034805905fa3a6c74f8e9700920f8418783071d2a34bc12981710119053e10f86a909f6112c222848b029a053c0a4814500d218745f58afb099e134c8519085030a14a46228e9b1d3e358c73f917d004a009c071909905e218d4155861123da34bc749850f1d3a097428d802e95f7168c35484fb0916310c2f085e50c4a2bec51b82990ade1c843a585111725310e2d186a909f6117c6154c3f8026396a5f5cbeb188604546478c3ea1471354267813ea133009c00985b10691292674d8e9f06e6358a10fc6210cba184c0a686a909f6112c294845f029e052430e90a521461eb42d1871d0eea41fc84c821f149142664ca91471341421636b8c8f1d2d29262d1806900d616b42d48a31143629241ed83b70736318451d4d6b841235aa77fc17d0275206e40d93491ad939fe73f81151ac53a1e02e805b1cb9396e01383489cab0b642d991f09ae31a9427d4d4f87e60cb41b548f7864e4a32278c3e309e1239e1db84b6919703c48c948b9a1323c22459c8b30bc24982459d2630c79227e26491dc911f00fc0e84883898a43c219ac60b096e0cd494647778eee42b243ac6670b6232b2437c61309962c2242fc5010e961d4c9ba851290a71a942488650909f14b422f90f0909711949b88c70908b14ac28f9014905f16d4142435987ca0c841ac40d181a205b4098481f841a08240db85989037046c08a8e86902b396c6a781e91ca908d611a88ca901f045477f47e1a28e411c6464235846a239c3f0880f092e126c40a888f108a198c19e887526fe220a40ac19308be47f4051804d003220544378663067a22cc47b84c32431205682087b70e824e24858480f80960064007846d1ae24cb407e88151036) (ReplayFast.packedGroup 6 0x263247ec03f069923e601c861d064e2bea476c61b058e31421b5c3fb06d5235e6968d2b04911e9601c87a4916f22dc7e08fdd03c2384a45bc8b703d2078c6e548b79f2e07bc6ef48ad81e203bc49b48a983c607a46ec488991123d4c0f48dae911307bc0f18db0906b206405746ef8dde22a441a88890dde22a441a8dc891531bbc0f681ef03c63772444c1e71b892216014888e90e313242658b1690db0634784443d884e119421e486981da4632021c04311e9219643288ad097222a2432c4bd0986235a431c48b0899010e2b580429093018403287a28087010c486484380c2019433d867d0491010e02188430ab6028404e84e3183e14b2421c0430142008c486907d259e0daa35bc5b317b90d6e2da90588583428425542838c0618342a7417397be1672059c291254d010e160809f0126243442180430516432a021c8430126027c14181ef03e2010c033806100ae0044032802100c607244248fab1f623cd47d78e691f4a077415582a507ca0c841bc80b30a363be47d6835b02e6096435b485d81420274799848d09b9212604f80930022008414181c91069210e2ad88c4906b07a40f881ef1f2914862908e2690270b6481f480da29e1bea3cec8b71ac915566ab85551aa608546ac4555842e08646e442c1901a15546d488130a3a1484343809f00c20044032802100c607740e78dc51bb6367c6aa8ded0336086434d8de105d60b043ce4813813e0044032802100c6156c476890110ca231444481dd039e20d40e286fb1b3a371c6e2871d0592079c434480d8aaa027c04e855b101a24044818865118a0bec44482df013e004401081dd039e37840f18dcc901b15546d4855b0a42158404f809d004223e447e8863118a0bec44282df03ba37822aac843101a204c03380630ab612dc300860b0a9e155415280a1013e019c032855b17be19ec329890c908720346f84813901a204c48648198142027427148138ab623140088021039e241c421881910c6204c424856d038a2134967885d032636ba40cc0110042073c032806305be221443688189087004401081cf00ca018c47e8871108621b60e2886c920f004401081cf1b9a027c04981ed051637ea436cd9d0592371a406c90d0ab61b34162855b0e76027c049801100ca00840e7828b101a371c0f68dee901b01840328241101a241c0fd886c9aaf355c6e3821d1bdd1cee31985050e7536a66d4890c9be3028404e84e49b53018404f809300220194010855b118a073c6e78da91b570a2c1204da9a67207b46fe40d58ad6071406a914a9b4f197c2d384cb0e7117966608cfb0f2617948d841978492092c8e481969b4b493c6604da38cde1bd62b586f497730b645dc44058cca10126c8c2df25a24c82388cd2d0e22166a6a1cc1b1b22350a6d0c1a719d136461b98d3a9b1f1e2c6c3d0db0bde14526bac5ab116535ae5f185509ac70fd41fe8598948329040e0899292cf00fc4b3834a93af07140df89d69ac308dc0e54c838bde0a5a601c1bf0c3a300a60ec61b0af9300e0e289c297d707044c64be18c360b1c6044bb9a6ce0c623e4c5ad0f912bfe873851095f70f4c1a64af187ae307254ac4ff1cc129262d2923c88eb2dac23a8bb892d711ec4b5498995fe11d4578496b89022d723d2c61d0f4924d64b580f11269253e2fc80a1269e13724a6c637058525262d989478a0a166a48ac1c525e123c628288938b8a166a433c61d20b1203e17c810c8fef0ccc257812c8fcf0aec15f817f262a04323edcf23096d1f260e388b28edb31ec8bb475b8c220ac42ac473b8b8a153a37ccdd306ee3f0a37bc0150f911bd60e288b28de717143aa46f187fa0fd460a46ef9d761bbc0f281e11f6d1bbe7d081eb1fb11b0e02180450092363a2e1c17302da36022b2c68302c9100e0d38c1887db18842d69264879319a43424389884e18a4347846122910ba64cf81c51311093e9938327001906563108cfa829b10ac833408d87fa170a036c14d00da02320a6c14d01190616300930082d7017402d8f4882970ff42eb414984de0842097c3ed06d10406352848d0ca1034656791bb173d02d605a8e3e816f176454a85da816b3a4c0a48ea4811b39940a38e5e80db052c7984031806600c2028c1bf03822932019c5650ad62f1a018cbcb0ac22f42016c56d1795000635482fd09ce187403480b5011a00c422580d119060e7c08082d700e61a142018001080e00b41858409016e077c36181eb0dea06540b782a51b0900b605a80310896034404681011906187435482d70d0a01a403984030002101c01984fb07aa42341cf83ef007a0bf4273831915f60ce41c98051005a084c03686c30dea06540b8816f1b1900b606585b7005a0a1a028c1150ded00b6052826904c64c1428685a080031aa484682d700020c6411c81ca80030e7c35484fb007a02d417e84e706160a9420480510b6608c4000819502de00b40908892805b0f540348d8503ce365c1c98daa800308c41098409016a1bc488f800100da093c128802d1bb501461ea888f003600a40d681a90692105c2db8aab0b410006378911f0dde10241ea80b500d2016410985b3046201b400080511b560e4c1c482e9022e36140f38d96820300c422580d1011a0bf4273812f042604043c68406820302d4019806d0d861bd40ca816b02da04040c2412f8062)) (q (ReplayFast.packedGroup 6 0x5a41d287bb0d5209d40c1869b1a060b5c04a937b1d5a16cc5f6827503061a6c68187bb05ae05a405b912907fa1394258829f0a6902de539804f009a1a6c13a83fd0c6e02da3ddc27503061eea688c69b030609d455580631a0701cc17d45f389fe18ac2f947fb85221fea67bc3b70fb515762ae862322493266351831698df42fc3e787290eea4b1c1674c23807a47d41a54c2180d2085477b821d1e152f76197907c974f02ac6884b8782ca00d40b14b638e1e179c28845698b6648022b1c32f06cd157e9378b2c834b06942af85690ac62f1a2afc55f17952d4e2d891bc841f00a4104820f04de2472582c1c50a2a0a7246dc4771869235e28682ea915322a446b8db503c23d7a46bc1eb03be36c2454cf551b5e07947a94887838a0a4489247f78fee3fac7e781e11c691fde4548ded03de3e8a3a1c5e720991c4616c81628a2b423c28a47018e022e1a164d00f1fe20b247a7470b899203bc63a47018c3e2e92370c027002e03e21eec3dd01de03c449943dd92d203b451543a7874e25840768a24874f03bc078892a827b221c09e847f090a2d2a18ac98501da295a0a0c67b0d060c5209ec887171a221c23c8b52825b050434b8141027a0f7446284970c3a126c03382b9009a102c9a3832706820e9c3708667263204b22eecb2d0b562ea20a0c14107ce0b5c18b8219062619ec0ac80db07ba231424b80f70bb9050606d81408bbb0ae413282d7268e1c0414380970bb91c0602688d703b2482a370c13d07ba23140558701062e1b840a091571ce51c0616b81410dc3009c1dd86d389360cf424b413d82fa0f9c9a382b9027a0a5415e863702591b460be8412827f05f409f45dd825a18dc07382bc87bb177415e86370c6a0f7234bcecd0d2e3a2408f8d8a8d2f04640898d6e825b34b48668025004e077498680ad19ee04b21eed34705720c4c13283dd1a5a077416b802500520c5c866867b01560664388812c8bbb0a542a6c17d2199102e300860f05790f9e35482d7062d0f760a0813f004a02a40ee43c18cce023469443ad8196418210cc39f04310e9e193833d07810dae1df82968663126c22643218306138a175c3b717ed08be5d3927d16c508962da9302840718342ff82ba83af0b5c18c41a5960a326458741998ba6176c1fb859e82eb031c1148d02826b0ecc084c5b1182903861e98d24819f06c40ee40059a9a38ec00287f7022a373205dc5b32101014e13480b8800b00146cf8e36800b00140298e5104e638fc13483dc80a705d400280e11c72016c07280e30212308c61081991c86099471f80cf00a635340f48e4f017614ec72440bb9c7e011c1f49171017638ea029c0cf000a066472182651c7e011c0708e3902ea016c08483e722e2014c6a640cf81c238e400281991c86099c72382631c820b241328e3f033a05d40568109019e009c88b90f5040604d42bf8585093e04b472541999aa635620bac0e11c7205b471d4005800a2f74723400583320ff40cc8d571c7e03940718c231842001429a8e4f03d23532002c1a50dc206640eb80e11c7205d46ab8e3f01ca038c0678027004a08941178e4b066208448388e41093e0012117c02703320dac72481d701c238e402d810902ea355c71f804701c6039411286d3074e06948c48025064208bc10885dd1c821a1c175422f808e1fdc6118c210afe0eb424f840b0c22164c117440b8d2e1392198c0470afe1654117c22f1c8108966118c2106d6392411283e51c9506960cc81d701c238e40ba8d571c7e011c02d80e501c604246118c21034a102c1f083df1c92392c1988d4e8817355c71f801f00321fdc72680b907bb354c72142258bae176c2c886970c21075e00c801f0fee02c46d480af07e239320ccc019003e1fdc0cc80b11b5202bc1f78e4c833339441ee83e7004e2acc7248d571c7e14ac02380e11c72016c08481750da21c0479381d71c8206646a98e3d044a390a1f3c3e907ce1d0a1eec6371ca2038471c81751aae38fc023805b01ca038c08480cf004e00946118c210c2214141088e41033a0b242a682030b0a392c1ee81a50dc204d424f907087bb009c00c801f0fee0f741f183e9077a3934724840b11b5153602d8109019e1c2c88b86e122e204d41f483e7093e39248448e4a849b15142a6861082133554728810918de1fdc6118c21052a09342e285c70a9210d4272424d98de093401281dc9aab09847238d5518dd0426637824d004a08447208259021115262a1854898df38fc1288e430fee007c1268ddb04ba391c00c80af04ae390412f8e51004a1b3c140869b18dd376e71f825f07fa39426e6c10d1c6d371e134906a855f0a5407282ae9b5302fc6a64d9f9c7604546a6441b879a106a3fbcd4d1c7604540c08e368dab12bc67b87f682133554723400784e60fec2eb4005859204d2001c177008a000c88886d5225a001c0eb4003800600140844d9d81c64c4a3a1ce4b1a9e3922129c17104a61d0a6acce45055638fa673c32b19cd355e1558e449aab0a947224d5383ca35325eec2a71c892c5e63c93808a6b14d47554afb85b201e40b449bd8b5a16ac4de491188fe12145ae406d80da438a483c1f103d63f32481cac705be29fa10ccf7d1b6e046477342178232047c0908e80842b085c10c82151cb1085e72982171df12406480891701e22442480c0ed01de) (ReplayFast.packedGroup 6 0x19849b24c4188d637c2445c4ff1609209e16c8083101f16d4125476d8d424a7a34bc5ab0ed90e7e2d584ff20f100260258019001e002421c839e8013012c00c800f00120e7e07e86d68013002497792751116420c025869701d60e7c026804b101e209c15c904105ba319a407c04d0032310414c828f101d3106026804b0e3a1cf46204009a4ea002446082192107122c11a421980960862620cc410571227622592fc8013002444e92ef0f424e3c8cc5071839e3f42835c5050b8a478a833c1eb1bd141862398c70a0b316642cf826f00dd182613686088803299c2008a769c773eac3278fb4993f38ec14c85eb0be2327a520c66f22e51e5e30e92f9089235722c3c7970b0d275e4eb8a408adf19f40b1402d805a15ac2b78b06805b00b45874e6380b2017c731504d8c223fc625783f526493fae4f4827915cd3f661d0909e9f8709e44f34fb180ba016402f8e7087d301241f4910e9f5b10ac561495392a6137262bc66918ad3e96350936098af18444afc435086600aa4a9c4e50d421a724a8c95112be254c1bd8c569f47301c0568f1699ff037c67f4e819d02176a1e0c3c100193e8622490688be718640e292290be53e5e01b81ce9f2b11cc45e4d9b862a2ad45728a5715b22f6255cc65d0cc62ae261cc5ab187135fe22580fa83ff067412b81fe8b87170c6cd816f1afd3df62d9850d040e166a7b2c1191f253d3e08c8f649e9347545e04f3580ca441a798c09701561082794d0830c753c8e8be82c29e3707049594daf899636ba45cc57911713c5e0658420960749dc2368b029a9b35345ec4f13a29e07d257cd27715f2120c5c64f0b8e263c8c2264f0982fa0fd4867802707853c16301860d0aa126ee4dd8b3f0b5e27724ddc5ad0b5626ea4dcc5ad0b5626e277bc1c511ca158492c4ee783761bea76fc3b702113b3617b93609d772f742ac486d81da21b2756c65108be114a0cdc19b0d691ba60c584790dd127c6330866313e1292630a8a489d571a0c899486da6b621b2753c18b01da451c952848324a53a9607884529d4342f48a3419f8c26067a74fc76726a53a762e28c1498df0b7c637439d80220e7274dc77f25913a5e0f68c4887770fdc1dd4a2f842e047474a496d80c20902456c8ad12da03b45174e93803e03e2747c1c520f503fe55785a714ed005e013801701fd3a2653b85ab15493a1e380828882a304ac07981509d03172460a4e6982564af48a34e0d838a1fea637c12b097e31ba138c40b04e2383245cc1a5203d21e68a381891171114e43c8452926b24d407780ed14591c2e07684c90e1617c48534e65a086343272fceb31aca07c47534e599d664de47784e57852238fe0e28e3e910706344414d37899203cc69b4e5596f613045e24ad9831202ca481c90316d905469ad815092f72a1449e80f313e9250e4a18ad9031225ea729cbc322ca26123c2c1bb0f0939460a393209c9f280c3b18a589c9b25fc5258b6924462f2a304c6030bf6182430793689c971834301855105621a7222bc42b08ad2c262d58b08844316a4110414d897a053248ac56b1229392616b91c698b3132462c45638bee158a2b4c6670ad10f0633283c09c8f139c38040078a96001a5f8c0cb17e1023634d808c894301842504e458cce39524a7c09d129d390e02c8e8691a305e486e46fda19e036c33b88d10a4e018c013932702d2099c37e4af181922bc2720c66524d5315e30b8c569c7f16949554e3d8b4a448a71dc617243938e633b92089c6f16a49564e2b82264caa713c29324a9385e26492249bff1afc1b183da87f716642cf83fb1bfd1b4625986d09abb00ec85a43eb80720c9c1e98348861b0fac6ae430986120c343424e0d8c023ca22b1c5ff0c1a18142b14e0981ee03d45fd49438316064c4a1476d898611dc3b64dfb890a47148614df584ee075a6f8d14d06bd37be312847709824dc48524de180f203323e1c7c30731377683083ef012e138a6edcf8f0c9e3dea6e6d055246e318a0dcc1d9037136be30a86bc9b5346548564d9f891a11326c5c48d021a0364072844c9ab312fc09592989aaf16d44334c7ba67e092a584c4c718f51c2e30b870a820f184c5844105820e04148764d5585ee44ea6a9c1ad1831054607984c902a13496289908f1a4935365e885bb17a934a61f88420969706fc0e08a4a901f18d415d880f057d2bd628285090421176e2cf859904de176a577d29515ea2bbc2388b4a9843112c61146b580ba1ad210acc21042a395a692c291053534469168ccc9a070af415f8271019d31d67b08f05022a377a32cc48d0cb12fb630b8c7497bf06c49864a738c26454a3e5c1c50e6f186439b86710e961c9464185128f8f13f42f090e90b351eee175860b11cd1d8e16f87ca8d27420c638468d898218643b142cf88d60d7a12dc2df0d1d02de167861d0cfe02dc688827503061a6c68187bb05ae05a406d83fd04b612cc5ef80fd19ea00548e386ce859f02dc688827503061a6c68187bb05ae05a489480eb024e018c16e83fd0b721c4c19086a914e61a1431b85a30f8e184414782b1053e0c74065936709f6117c5f6855b08961a4c16789e9179a296455b81c10ff50b3e34689e7059e295a349d2cf18450b3e0df829b0e36410c3938693059e18a45464bed839622da1cbc397083102de0c1869b07fa138c53987bb05ae))) (q (q (ReplayFast.packedGroup 6 0xe9419d831f19ce00ac40d8d1f07450e960a8861d0cca0d2441b832b051e1a6218fc44901ee03d431a861d0cca0cec5178ce715f2184447d8d1f09fa0c7c1d185110ffa0e92422c0a50c8241743d68845113626cc25c89b0908b282c25c8a088d330294320905d0f5a1c7414c8a0b098628121f4d07314a50c7e18f88b3161d0e964db8a1087470b641d242c98746090a159cc8f02c505ae01681510d420acc07583e902d6135407a913b059209cc96d42c982a20acc07583e902d615f426784d501ea433408684d312120b1c15c900f0b161a641648a5a8d333dfc17f828520010fa6021884d114222547ca881c82d700b40a882b301ea03dc2be844902d50c7e508913f141905ae26a84d305ee02bc05884cf12121a6c34c90cd02a2043430e86651a5e05ac4fd82b1053e3c145178f7f1fba3c748118365063e05bc12f884507d240524fdc1510c3a199430880fd23da442495142b3805a15f4159815114d22c1c16381cb050a403c7e0900113f60bfc7bf49fb838a27ea534c4d5099e1a843328d228567135426784d302a22c1c3328699058e0bdc6e3881b0afa00b430e8f7f0566182c0048f1d022a384a159cecf14d20acc0878f1c9b3b182c3078eba9a470b64691886694d31874226861108be13f428887930e961c943d9864114d236745084de58c3a348c3424dc785b249cc4844d9d8df626de0e389b69abb05ec0b14d2382d2058c1ec80391cb643323cbc62514e50016002879699db001479a4c57800a315a4afc00512bd339e0028d5c87f700141fd4c6d800a38225fdc00517f530960028ce680a700140294be3800a371a5dcc00517712c2e0029318906b001441a4b09800a4d9a581c00526ad2be60029304955700149654a2f800a4c1a484c0051a4523ee0028e4091a7001490748c7800a482a460c0051ddd224e0028cec90fb00146124875800a2aaa165c005059502e600280b8815f0014057440f800a103a015c005005520fe002903c907b459c86848378b562bb2419c5a51619206e2d689b4902b1a8427d48098d7e15620a8c15115e51fe60c480ed106505460a884cf14ce2c042608af72092283a3f9c5b521011f7618081f704ee442a3ecc5b524011a5e26386970bc2178c875887c8f3b2c248bb43cf91ca423c82a429b84220524136869c82a32bcc0a883cf068a0a6c58346e985ae21d214dcafd14ce1ba44da84bb141e0a4407881c705361c8c3ab90d115ed1ba634f861b0cca0b542da835b080a252c3748b008bb316c4449415195e60f3c316869f02a2156c5338afd141e03c47564151879e0d14533815115fa12ec58389b5141e16b40e380a50e6d149e2d88e9c82a32bf434f861b0cca0d6c55d8a0f129606240a843cf95e62c3c5338afd141e11fc75243a58b6a020c12442f58b8a2c2a11ac00519320bd49b3831c843318cc2e292711d39072699a91688277184407ec005079d02d65818af8814f16cc34240a58cc6299a051c33d01f502560658be2801336740864005800a00241628219046a00142468a2e809f109c5f6404d8d520b5c18e404b81e2107a002c00524e9006e0ef8bfc8033379c6e981df1c01003e2d9859a800b08d4026801b001e001402581c9014a025414386ef0032013c41e80f101462302027c019009a006c00781c9014a025414386ef0ab6013c3ec87dd0f921fca027c0eb009a006c00781c9014a025414386ef0ab6002435482d703ae058c4548837016a0b74093811d0916463c84d93808033013400d800f0392029404a82870dde006405180fd009e20da051c0090d52122c045c39309f5013e4048de4809700240518527009a012c8ba804f20fe17ec2fa83a505860c2c454804d0096206c0438c6d03ca2fba043c115021e2fa2027c0090d52028c8ba8005009a012c00c800f0b46013c185823b010e4d1407e848b09f60e4c9b69085006200048ce81171029021e3fc87f30dea1f72027c0a70b66168c00486a922ea0294027804d0dde156c2ba8637010e075c16e82f10bb2156427e890906ea234c41f88fb0c4a022a05ac04d1152012c2048407265a077c46340878b6a16cc04a800f010e472412040a380121aa4293804d001e006c05a813b05aa1a1405190708277029404a804d001e006c14381c91fa102d6026804b0bf617d415f40a3a6ee00248b780a7014a013c02685b30472176445b936b0ae900167369175001e00640a280f90096028c0028e831ace045475140a381da20da002c00f001200640a280f90a4e02540268005010e16d483f8be903c23132002c019028a028c09d800f0032051407c8005009a02d40f0879c9cdb029404a8287028a0064007801b106e072407c8e6d01da3792736c809106d37960268eb51ace079475b4d6d9d7a35b40f08eb69ba337447cd8fd503d63792649c491216d28be00c800f01fa4662004c0092106324c8ba8a2f1cda375483c91911c0539b678181e5232239b2781ca2f235136067838d84945f012c00d8f03183228bc6c04f03a32201340258ee5915210240908117080e077c6c24db59b6a3b9408c8f729cdb013473681191f6a07847eb4e6d809a012c77c855583c23c0a10ac5551cda046410a5085809a22264448f5d1b8207847b35083814a0254026828b22ea1bba6c0c04b042e36040898d64a0f301340f581df1bd137c62ba86ee98cf) (ReplayFast.packedGroup 6 0x3a5e4bd829c9d0718d47914e7d96120b5418c4e6d81ca0af201dc037007605a2734c63502961a7413982c29cb706fc4e24e418d52415a704ce09250e2d82704c4c12511037e06f92fc9a53449c6944de586f20dc46bb4dc783ba080a692c2650559348e84a92f8969b11cc23f8b4c92b7131c4ad4cf786722be266fc5ab271532862658b14912b198c44a4c9d8816033a606c3f50fb5302e2638b5c903f207c2ce47db885a1f6a575c4bd12c12a8e04b928e951f18e424d4a698c3a19a42168610948f28842618a4694b726dc0154a238c3a20fc5854a1185ee02ba506c4e302fa12da505c60b18da1132504cf19022a383a502c2431f2e091a4fdc4bb09822a3a4dbc03d08991e0631084b90f0126ce8ef8473144526c630f92de859f0cc4167491d87fa1d52450c4b9188100ce2b58032913f198c920463f890a11cc5c543518856227a019c63900622e3c1a8897f006618fc5e68a4b099e03b45d4842b154a227e25f8e688c7f2e3c1a880330c7200b4239897f0c7e2ea425f842b20c21eb43ba84a702562a9231fc63712fe292c31f80ed113e2da2349c4c9097625d231fc6690c3a122c19e8c891cfe036c97c85050669115e37d841f99be31221a8c6390062010c019835106622e3c3128639005a0b3c267848b17522da431f8a4a86a32e3c3128637006618e4021855b179a00b420f86a9149611cc820891d0f5a1eac5b487750ed6122c27d84111dd62cf42dc89b11752115c0a6835122b22f2220fd0410f6e1d042398adf179a2a945258e970d250b3e40a84d5081d00ce0198bb6809707649a14033949600cc31c802d1142010c5c7862508d60b3c55287ab0f6a107c3b5876700962da44d88ba908564adc64e49b18c3a19a42168e2706820cf419c802b1616141498e491d80962a922e8c5d10b9e02ba47dc4c309822c52450cbb712fe2a945258291171e189486a4899867e28ba44ac65f154521b617780ae90d311ac775485f8b4a217a426c3b90b3120de16c881b81060592025c47f0095202635481d68b93171c2e480ae8ffb171c8b083f318291f067908e1b022a3e0a3b9c80918290bd60fd82f48e93091c83a8f968e77185473046c583263732255c5ad2455101e0768ea08743187482b42f5874210ac09591fb095505ae3b984aa82a3101c362816b160e252c507815101da0b141788755118a32642ad8a6705aa26d40e38d250a0213fc17a8b0c8d8b05ac362894b098a12fc58084cf15f91b16583815102d62c3c4a586c5141d0546203881b05aa0542362c8690b1311cc57b414b82961a722abc7890e9216220a8c4070d46054433284478b464312203cabb080e05ac0a880a5088e299c5838b011296283c262886d052203b457e90a7085a32244198cf7106d111e0b584cf14ce252c5078afd031203b49ae440788be05ac0a88407091a2c1c55d894b14ce2c0450784c51d1e3a6a203c45f005a2c1c5338b0f0c821eb438e88e5141d08662e28218846b02646054219923a41f439d416b82d6086411a90b687a3101c2ab8f5b02323b8211ac151089608d211fcc0d062d08d611a866502d60b5c11f8150863709cc3774235843205ac85b815102d608641e882d7207e03dc07a862d0d46199430e8685091a111c18d80730d8a0c5c179932f0da21a6c26b82350b6e01bc07e85a08d8b05ac1628218863705441e880f702d6199416b861d0d460c6c34243d182d6054433282d70c3a1a8c342816900720c6e6718800843305ac0a882190ffa112431a866502a218740b582190ffa03dc3f987c1109a01cc16b903f01ea0c6c35186850b62051424d80b506760f4401581b11a3e05f486684d720fa1b1434e831904d2389c2eb46c596061a6c05886c517f6478a362c1a50ae640cc7f490371cfa3f343628ff6909b05440b582190cca0b5c30e86a307b21a1218dc66505ae18743518685109a0c6c039484da11a01ec26984d5015e211631a93548ffb199416b823f8c3a1a8c34283d902d108663fe815102d608fc33282d70c3a1a8c34285b7108a02d424d86f7111e054407b88d302d60bc43aa8219261a15f4016919c908b0b5c24d844d085e0d2401c8168847f18d40a8823f085a1ff424d80b5249a12dc2be802d191e1e0a400c2f103ad08fe3fe816b047e1d541fe84dd02fa01ca11fc66502d60b5c0a8861d0d461a1403f823f04760d2419582f1193215f415086ee8ffb05ac0a887fd0c6a200240ed0cd00e5200633282d70c3a1a8c34285b7100203d407b84cf09aa2074866844700e6328427d481d89aa423407e866505ae1a8c342861101ce0bc40398ce32239200633282d70d46133c26a8de48ffb05440b586a30cca0b5c30e8685211a0bc488e84d30d331354584452781d633721d2c47315d505ae55d83a5160e05ac34f81510c3a19945338a0f1602064c293835b136a071c37d871d0e7a318a293c615014a20dc5768af7098611b494b43a5957605ac0a8848d099e2c1c34f84d309aa362c5078ca306620e940e289b503960a1420382791ea90e96409890886630bdc7d2416b82d6010c4508899207e207416c87c9100105ae016816a863f0edc293416b960e05ac0a8831f161e02d432087b50ece0cc43378abb25922c02198c0b50e2610b442282d90892058a18fcb0f02d602d431a815102d62c1c19880f701ea03ac30e86650936)) (q (ReplayFast.packedGroup 6 0x437e31a90e6a16b4ac44ec501d8cc62a126d5c09d0126027c050912f0ddd11de6b48b75216a11dc5b448498126027c1458848841b01940308093013e36aa100c201041a437c054901ca1d718d405482f9029543a617c8a10a1cf0be408582c283ff44640ff47d796721f5c6f147738a0a1dca7e1cfc315c94396146859c8aaf155c8e0428d8b9a172c0574037806e0a32777c6330d3a153c0c18eee8537199468f829a85e71a8c1799360a1c72d0c2d58bc6881f103c27d50dd8b562c62780c5ab14ed2d7e7ae8f01022a375a4bccb5f12f1436e2e285b31099413631986650b6614148268e9c96eb2dd45db50d995560f6a86acbd50b4a2f2a3e1d2e30f8505be0b78150a01b0c8480647b18c2a1ec285fc63522fa0af2746ce8d232d2ac6331865f156142f610090df0d39423e6448395093541865db85ab166926f64de908e841f03f4107802a909b418403280fd109a00aa48dc193123528962f090828bb70ff42ed49c1944a132425d8976922f245c26484bf138142d65ba85ad258142c655285ad1341246653b84c71509245e48b84bb1231428e3198f84953b130454e50a195421304542509f8b62101284dd2932569246e0c4891a935326a42d68ade9dd713c477550998b5619c2847cb410b5e277a833c1f91af52a5630a8a949ee7131c59e4ee9898e48e26dcc26b1ee536366dc8121022e36326dccdb902323ba282ac4d1015d3e162828ceb0b1615425a7c9af169d005e22580169ad3419c4f341a19ad206846bd4e1d9c3a3e1408d8ed0802f005c2904b758b5a27624c4c8c707b5247e2d6891e92d72dd482a8a868a17423c5e543b58a16083e10783b488eb26244b58474a11f16ac5a350898b622fdc1048598a10b1a9432a47b98cce1ee2594c4c51651420e30a9212a10314e42cd50798cc2198c54b43b5876a2fda839ce131efe045478e50718cc62aa24dcc9b913b616bc59e50678b5a2f2a748c473090a2c72386c241049616cc9b444a38afa128a2c0c1a31e2d05be2b98eba828705b40b7870d02861602251c02d0945396627d80cb07de10726f6cf8f06e63e2a6b4ce59023604547484d679ace077c6b449ad935a11f44e34b8d804e0d2a0d0d3791b2d035e06b81a08a3f00fc1a440b5816a49dc5c6451d8a3e378c28e8deca0af38c482b8fe88343404c0d08e10841309bc10450618b36167403380fc9f3f3e7c8d68dd503ca3ed27cfcfd720ce3e7a7e2cdd51f920dcc7e24521807a0d2a28fc51f0a413f867dd83731f793f7e7ef8de706de378a7efc37706fa3f7a6f4cde91fc20dcc7f2505783ca401a80ec0ad12a5161e2c391c09d773aec80e4b8d890611c45c640d781ae383c1b78e0a81af0ddc06b501d9c2640741b99014a0ab07ec4e3504184d2175a81ec70303e940066e091d71b7d28965ac84bf12d125ce26184bd099625ca50bc473172524ae80084cb142d249e512892b0976249a512c4c9097e28925aac78b19811a4e3498b55097e258a81bc97f02562ea2819c42d1fba0c9c25b4957897e12f44ab502399ca2fec5854a378c4228da131c8270746098c9b4500f990e322261ac62508d630d2728d31f1ca2451a6a2c5ab020d2d7631e87778f5a1ebc3c587768bdb01940308d44888317b422048db884e236a4c9c06500c2092249fc4c9127d0dee337837a8c132d7495784bb1741180e30181490c121a72432cf3310c925e65d084bf12f126364c684c11325369e6d387aca003249425e892a9b4f184c4998da7143d2b0649984bf147924fe25d893e8d8f1b1c5604fdd885a4c6a7eac0ed053a07ac09249a5831626927d6c1891b393e9e13c89ce9f4b09248fc824a9f43126c80f498b838a07044c5495b9dba38c408d8f90925b0624496495592b625526cec945032625f256bcd9d0312481c56b47098c321c2234bc4770d2d3e6e33487b89f2f0b5497643338bbe0cca12ec3f504b9398e35484fa81bf112406f4d5986523e82635c02726392d8e02d8e62856f19dc33a824b056e0922082c4c123e50116022810491b7130463548878cc635623bbc61516c51d0e32e87768ad715ac44346d58982236a199c66b0e85094e060825284bb0ccc36a400384ba000a697d0e51a5d3e5633191049f0716b48ec4d9d9282064c4bc492d832624b250bc4bf142d30363008d9c8fb7495c92843bd8fb630341de4f738292154a7adc32b1e6b00f41a64ead9f220bfc8154c87867a126a5d1c6831a792d7e25c84c512e92d5e5d18b5694fb117c27d813c94f729ec25c8a7c96bb4abc5ae4b5796ae2d7a560cfad15812cae9a280db00e5287652184c314392c4e33d867d04852bae5c584c31649284e4828965990e23ca146c237051919b675684cb16550dee1bd866d099612fc589495b8972255a438c96510e2256a4a8c951124e131c49249518992132c509466d8cda0dec5758950887b03cc21e4f23899625fa790c47314653c662428bc09e0f12145db4f059e0a25a42628b609e0b1304264897c9943291423b8a2a98173e9c26e4b15a47e2c5425e8b54958f2b5c2608ac692b3256465048fb91f6302c5984ca19942258a4b2c87112c93c0e5a084c716d9256626484c712b13bbe1b084dc9dc31f6c6444ebd8b6a431275dd30f1c1e0de48084ead92ea12f44ac4b2b897e2caa752ca9d098629c22d4cb0d0b5226d2750cd7d1479) (q (ReplayFast.packedGroup 6 0x21a431e87ad0e3a210a434c61f1691210e9b18e88902700cc114881322961edc3a087ad0e521c7406a911f13fa297441ec0ed23cd207607990d2902724e448a892486130c2432042298b561bd411445df8a0a2c2a114c8130066177c2d5881d1086198c08382288bbf20f42ef48438996354449b483da486133c495481d924221bc4fc481381aa16ac01986f5124627ac265866314e618944ff45df8b5600cc2ef47818b56177a2f0c1f725fd177e3098b5d0bc2177c7304407832a292a144c981142e101c554419f833e177c2f582888e331aa404546d5889a26dc5f2460381e220f22f1c97312a906d60da8602874319941d045d9852a437a0dcc5090371157628285d8878f12e44ab425d8c160972199c66720b1064630a8afe8127024c73e416b897e05aa06ac0d50cca1a8c019819105ae0f1c2ae83330e32219c11d92f501aa00cc0c88755078e09a42ae833305020b5c2f186d50edb247426e471981aa24741e380330322157419982810eaa09a431c82d70d460bc42f186d520da2ee40be8181092e04f43c18539129a0a5495046d5923a423426a89088bc713648298be286671d542e28269006618e414385b7236a031c40e866507421d542e286a3099e44a41998497027a14e46a3455d81aa1d541e3891d0066064431c85752082157433285b307421a8c178891d10262ee48828181092e04f43c1455d81aa0f1c3aa82690066064414391b5018e207406a82f10066064416b83c719321d541348287018e032c33284cf268a059409c871325fa187469286390aea112c3e1927723390f1e06a86a305e200cc0eb819086670bc43518c6b225217ec74142f582d2036c997419181aa1d5417a83330dea06445228dfb12650cce3c781951d1217140e282910aba438a0c8c2f501aa064426783330dea184c4f8892b14e6178c3128e4713de221c49443338b5622c488242f581aa064417a924506660f1c2ef8f0720b90f1e539866315490cce8308dfb12fd0bd647a9104832b16ac50f419183220bd44dc86f5248626e40ca42f581aa064426782f513721bd217ac9b9125606564ca81c1066506460c889b9248a292c5528f95037e276a0c8c0d50322292c2678aa5052219b44ed8bc9167a25fc5c782f51751064606a8a4b0c720bc4267812d027e15d455289db206e06fc79c412d8b8a1db206ac033025a03540ca86f50b562d22096cbcd01ab06548a587ad0f16254406a878f032204b487a88d083231e3c5db90f5167903560ca80d5144a064487a89488323065406a8951025b245455040d5967a21a426180d50daa25448a587ad0eea1c740ca89bd05aa2a948a3810701d612140968ba90f020f1c0b18127192d04b68a587b50ece121477580eb11de23cc33385b310ce210c10982fd0c72423c1ba91af09e60b8417185b90322046c09687191c0921a64a88bb68dab2544310865d032a23ec5128a7510d21b544ac4a759b46351247dc95111f62da44258b8e92a303548a587ad0e521c740ca89bd0c72254430e92e90f1e29d48a48aa494eb1aa416a914701d64d140b1812727020b74404823b10ce181c43184a292a306544a88a250de925464a8878f14df2cf408384c716d1254606a8195137a16cc7248da704fe290c58a895094874234266905492b3245453740d5832a03544ac912f144b16ac4a44959a48a041c83084850c423a249ac897e91a324540e291c114e903560ca89bd01aa1874974878f0dea2cf430e92e91e46234206ac19512b20f7406a495992b225469188b689293245453b48d18c4219743c78a7290d324545354195832a296223fc61d25d108a68dc8a72832b18e466a8a4b04520654529430996aa1eb2114ca1f137a16cc333847f1496254451288671086290c09685b9148a21a4519412d8c3a199c2d98309062209fc16a8f7d025a08a42cd89491b8d04b60b2816901b603dc07e884d0b3223440964a438b66199c43388430b560b54121824b040e01fc5218df18b7246ba521d0f5107e187433386391be2146c28286371486184415082b1062537c66968df09487290c31b85050ab2154460a86bf071e234a23fc9bd1496452c3d6878b143e11fc30e92e9227f3304529447f8c4211fa6d3c80905ba0dd24a8c951143e490c6a24a25948a1a5c515495192a218749748a531b4e452a4a8c9511a8a287a23fc47f145526f689f9143229a26f437a433386662894539514d94b2450e89f9143137200cc8a587ad22931e2c9c25143a27e2654019914b0f5a1e2c879513f979a276c525803322961eb438e9133a62e2a92897c1070dea490a13ac275063144a616b83c8a24f06fc7d5512587de13ea891c5b9270d4486163901ea23f29dc50f8e5112b94476331865f15051c2621587089fe33fc42cc50c9815a432288ccb390fae373a88bc1d905854456351891d21d613721decee119120c9c1de511181ee05a2887c2d7222a01ca886d269001a0c2c048414984d605242ac41b9852606e2884c3650039441e97b917d05712076595881c874b121c1d251058d520bc448e84d51cf943f61788c9881170e5404543a18d460e8287ac4c3020d3a867508a2aa1e326542d78a1ea1db03cc89091db0c753efe7df8e1103d63ffa2c4c4870b111e760be80ae8b9301e403f85c9109911fe23f879ca1cf11b4861413b8cce04ea7ebc1e91fad) (ReplayFast.packedGroup 6 0x26d67c3837f1b7521d67ef8de8816f21d403080b69297127c26d48338396014466c47e981960f6a028d2d500a227723ddcc3b18b101ae0358ef5161d0296854914680d7283c53387bb160201ac57980f101491f860c987e88b5331f482042ef8982055e078847922a23a6a052c7e115ed01ae3dd8b01014a186417789b51066252c262818b01da4d748a38afd0e461c9421686eb24ba055c093806b15da239c2d4867090670bbc4da82910f762c044198b1124da1c7439e8ac5230e2aea562c2c51b4d20ce17789b5052218643dd8b010c62186c4198abb0d4e0b1488182d70ab62bdc5628b070d7a38dc2618b0d0f722bb2177ce3f0f762c040a88b1105de2aec419c193142a2bda177c15116222c1c16c86190ad21a9c162883315ee1af426182ef15d938fe14887bb160202944a584c5031603b40a88b07162202cc8538abb0ad220ca50ad38d04b51eee57b87bb15e6053c71f47bb941e03c414882990e461d5c38d87271df22c44352861b08ce412431490f708a6131c4a58afd15da19a41ad89b50f762aec3748b0d142a2c1a3ddc291263e4bfc09381f703f61eec5864ef9941e03c42678afd08a6119c57b4e3f957638fc0a88b109c7f283c14886310202156c16f8e770ff226d44a58e45161a38fc5834ef582a22c443108b07141e15ac533481d8ec21c74264881c845316ec2d282289d5306ec06a4e9581da062c9ae4e8584f23a12744c7ad037641ea1f6c03307d93a160df83bf84420efc98b4e2b84ae2b7a37ccfc50df20df41b78dce8c03183c30091169bfb09e44ea4ded89a6135419880ae98a718c416348ad8cba22b46294de39bda37026cecd9d1bfa38940f38de29bfb07c40f28fe29b3b400c6fe81e91fa5152613982ad054215224d3c9d70326262e4c58a01037e269a6c6cd9d03163eb456d49c38326213a459c9c3037e289a1f4c8b307d11f4e030806707b51f1e08b81191b8117be019862114e517862f785e10f8d118623084c1084e418c96987cf0fa61d843b3929d20a113e630c84f8992b071c1488c949b0b1bdc67448b18f5a1eac3ba90431161360e29b87be967303ec75447d7a52241d22aac5551672360c0ef87d708a236126c1cdcf08a2360a59ccb3903d6079477a449d823e46ac08c8e84842f4cb410b8d8d1c5612726c6c2171d2a35926c4c9c504f22b22197c32f1565155674484511df215546c447c19b1a1f02772cee51f3d3bbe7d38ace9ddb17143b94c7d815a31f25c6c01317193bae13386c89dc30dbc7004e898fae3eba73eceaf1b7a04447764e6d8c624212732c7cd20251f0e24587c28fcf18043f3408f87fa023a3ccc0330f310676023819c84af09e44ed419d833a095c35a4c7b85b231ea730d323261a1b2217dc6690fb109c613882fa9c93186c7244e4d9cda1842724c6650d3e0d6a21ec4c90879381631886a50ca530d63188c349b8f12bc26e4cb38c4e32ca6d3c2d721f935161cd903899cf14142c5908099bf1bfc9504cd199a2077264ec981193a293a668d291019d32760798b6c9933185c30c8a26992f185466f47d58faa1a3a646cbc318d713045bc4c358d4a43025f5c1c517d52f960e2921496bb323485790e696ab01f406642ef8d4e0bbc16a861b010616d464846bd8c52334435e4b29a586291258acadb09822b22585c279132926360e081c513192bfe0e090f895a3183c1498295136e113467b80f8958b499c37489b8958718c430d8c9d05712aa60128293217d29d639a82b294bb002484a810c947319ec341831c85df0b5c1778316944b2f0c2618b468fcf182c30787e6873f1854263839e944326dc67b4a1986760d0c57c49fd8b5a27f250ac1c705224aea4fec1c7210525ce5a982eb11ce2a8c0be8cec878f25cc1e345e3948a27d44fe8a32878f178c1e38b2893ff0ecc40f49fd8cc630d22a8cad10aa127e68e98a528bbf199c2ef49f18b6a08e40cf426b95ea09ac9a140a78cce029a4f7c07f222127b60ec918085774ca413582ba85f70bec205496d80ca25b24f5c71d0e5224da4acc08305b233744ac8164937b182c07e813911cd176e2ed859892fb020c16c85b10746209c66e8165040a081c60380db051644d41ed4551958612e4562438f8ab20e3c2a8495d86762be20e9c1d303f902e62da8e9905ae1a8c848808319ba01cc06d895d01720c624aed32f0d362d4a4acc0db25f902e64aa869d02fa09a405c90cd09660f6a4abc93919cd25562fe91ca92a328e4515494981b24a8249cc029239924de8a3928b270124ae42d933e924b072c06a4921876e3b8247dc933099228aa040c081069523d62e285051ddd23ce2e290a291a316b44ca48b1a37e448c8894887910e12e425f897c910f2e9426289768f1337c45a94229999a39943c4419f84522cf41148f23045200cc44388b111a218945398663033e27ca468c0331462067e076819e916300cc4b7862514e6198c49d4887845200cc203897f110e189431e87ad0e3a4d8c552488784522e3a144cb930c4a0a22437c7ad0f6e1c7439487411ca121a631c8b4d1c99210e32e907090271a8426a828d22761e5e2698a10845308a43cb88130dea27b49218a190cc63c9450a481384521e5c4ae822901aa2afc337822920c22c940c68c408f2f08a440988430dea00cc4f68a210cc6133c50a892b0f2d210e4ae84070066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x410c25c91bf113e16e44ca833b0686206c7be8cdd01b64cf222dca59070629142428a03070b1d8c4fa438383f20c2431c86670b6218747208cd522961eac821898f140503f64fd8789068603f2184c30911b62962184c383147a133c5258a530066291424283088707294c019865f1cf20e0c5228485097241721c1ca4b14a600cc30f8cfa83f3292c30e803303f2294c73c862314b2129c50187f30eaa26544fa85b903f62bfc2ab41f9867a11bc52580330dbe291441d89b10c761eac82185e3147a28cc21585b10cce0cf419d834303f21414511863703b23bb43b98a590b7246fa0fcca0f006626c431d87ab0ed61ecc3a78a330c7229441b3857306ae0e0c818845b070a0ffc610811103f11b7e52585e3147a00cc24286410f5a1dd451989330dbe27d24c7d18313e9178e2f185a30cd224cc30e88d11cf224844fa845f131e133c83f8e4e931f00cc6fd8a448bc724cc3118a590066133c2f184c51489188e52589bd148a28a4245898f18e21eb43c5920d227e263c94d8ac10c462a7628287889453263c94d8ac1085a31c43d6878b0c3a20ec19d833d136e292c9068cc10082294c2ef8a50931f0cf4237462394a2188c638929b0f562b04821842d067a283c52591cf05ba263a4dec933098a121494d48db806618845298cfb1495228625d936e894f228452284a7099e2b02253cf2111422914519861f126642943d68775099e28f421584a7025627d2450c933098a06346208a328d2b1a843518a451406121401986410f6a1d9c34a935312651a563508a4511421214019869491431a846508a2b148a00cc32088db14651a5651986a31406064c32087ad1076228451e83430d2a28a44de8b5294531e2c5298cc1149528363208e9f0f69273e01a80db02b203e24c7c033076e16c44738789191e18342ff85050d160b0c2dc8d2d0b39263601f8349091e23f240cc1a3103125ce16c808316020e8a3ccc2df0f31257e7a78db092af33343c98725052e17ac39b4953871a0d924a8c1c1131d23ce0e588f313b6292c163895291e7255c4a88aff11e626544af8d8f0f59257e31e8625139d23ce57f81cb050a257c5018b0b11e5257e4a887c912af00cc4a84953850a38ac8934951850a3f0c0e5805111e70b1c7d548938bd642ca40cc6a3050e2c0c97347f785e20c6236ccefb1b9604547ab46098d4620022aeceb91d8a07ac6b745518dde2f7c2a8855d1c6a07ac7e7455d83e207b46ec4551a012381c0f78fb8847f1a0c33d823f1471137e04c82691ad50ec650684da8757127c26f436b867a15f217dcd3f12ad0bae02a806a85970dfc035422f8db20492110c0d9113905067b081411bbd065e24f9144828331d408d917f1d7d04de62f8c5d0d0902e619e89588087010c850836b017209e417d8e5508ae2ca2021c197006632347828e090172084c84d81371652010c2ad81410a5a0a1424a82eb045e088416583b5076e0cfc0e5895f11ae06bc37742eb8ac2224a09bcb290ab6382405c8213026e23cc3fb822116ad04de704831f1652050405c8b1521423a1409b4221828202e47428b14832f08845948893032e02e2110cb29017219bc11081c705d61fec11742eba14202e40e386fb0e420eac1488e371c12050409b831f0aba15440fb8f82844338240a080b9158e1824175831f153a3a14110436b82822c5217dc0b9042626344eb84c111650bae5d984c116c905060a088931b462ca20a0cb290282224a110cbb509822d9a0a0cf0521360b5c3348141195a32320a0cc8d1c1202e40e385b121420a4409b81fb02820b745144141844209dc162814085972ef42608b6e845f2a042608a9e84430a4405c81c706d608820cbc1c70cde33343c987250df6428209bcb7309822f0205cc2fb017208bc4a88608817302e478289531c1242d404185b518f6020c2da82d7050209fc40d933f026e2bcc1d8819681733c144a986691c1242d416b83b713f602e41128819161a0fc44b98b0f05d62c4416549738bf217dc4b94b11840e33a2165c5b5076e3a041128083104e0b2c0394b0f8c1a17fc2868593184a0e8a586c08313f60edc33485b516a63df42ce860b0c1a17dc2ff820511ce2bcc612870c953b2a7453f42fba16a38244a982fb21352c060b381f71861254e4a98b0d18d62c02586cb0d16012546337895095fb19048258afc961b224c260866f0dea28aa580c95316022f0a583c5f716a5254637a89509603224c33786f514892bf63378518917b149c45e4a7ba28e1c6c393829105b20e8c0fb82d3024e206a4afc95f261200aa1bac03306e9254e4a990b493f704e421a88e692a73c147048e491e0a0b6458a90a112a613045e287851489254e16c8a2b0f0a2dea449cb6909822eda3fbc9fb14f51d660e582851f6d16a63fb85a90ddd160e4498ced12a5050e0a1858284a7094c3ac4af385960892530d1e1219d1f7666e80eb228e1c6c38e87270e7a1f74530478585be020c3c2873d0e3a1ca48a391ef27011e1662482771036209c09387849483185c64f44418eae11023a3c4b90e8e1d74962492b8c3234c2186c3cd09be0c3420c86f7068a30fc89a8caa80773e6401d892b19be073a28bc0f11482145a495c92b03952bb67f2900503ca38b255dc53904e634722aac5551f3d299e30a8c9893bb00545ff49b59bc626d41bc83711b79) (ReplayFast.packedGroup 6 0x47dc43248af8c3647c41ad8223117e131c457480b98f244c2395c90b142621ac41c913105221cac84b856924da202a509c86b107244c43968753142528de29c930c912321fc44884cf11011e7e218842d085e26fc3cf802a946b18e447949ff815a27fa516c63900661f241f94a17945a119c51a486d80223a4a0b9c2ed10d9044e0898a44813f0194033809f014205ca505c3252435035e06b806a90eb3a3473e47498e92090a37cc6f910ea077c0f08f9f1dc244624e6d179049526fe01485b30a1a26fa1ddc065077526fe10383ba93632c2451c49af852e0fca1ddc59b0776167a496d2f114d9248e015903f01f1062e522892d0316248a3e3caff13b51d163c187c70e891ae635c8a4493473fe480582ff1eed265e33890a70e4a0a4414e81bf134524a641181c11201238665c831c914b314462a868491334424035481b93ae062c2ea47738ee629e2407c38d14f11e5602a84711af11e06233846d16c11dce1fc8ab30ae21e523b8c1bf038a276a3a2cd9702423bc22f2c47d00d514de1a2834b0072203a294c1c50ac23442242c5612059011e0238528823b3e7c08e8a9c88e7141429b905f0b310b3e167895114610b3e0e282ce88c7118c03543bd9f3233d21dac6370ee50e9675d806a87074574120432f98a60402129c25302a10b3e0df89cc84a712049014041808211cc5c7404188e6094c243806b135e0cf402080330f022c8a129c63f0b4a197c0208033136229ca020c9af04a60b3c267845f006632240758041142e11cc54591e71461010622f82cf191203ac12984cf0cde00cc0208473065e0e0c2f28a36865f0cbc167842d1e6619a422f8487172a2bdc505881a859f0ed424283bd097a117c129866f074a11cc4528b2300820e0c5908621059e2c9a1dac593076912161da84850b270cf42c44485877a12f459e43bd877a094c723838308e62e021dec47316fd0ed65a689bf04a600cc1da84bb1c8e33ea1dacb510c4a0e0a197c473065e0ed425f8b82876b0ed46d18928876b0cbc4bf84bf17510cbe2c4845f077a2d3433783078dea03f2129c04308be00cc2428253191203ac5228f190bca3c1a129c639016a010c242847316fa12f419e8e908227451c55040498c6a1044350804909f502fe0898f9e8093135433280490bf61834004833d092200c42ba8745058e1fcc05f83b521ae226205fc04909221a842fd84d50cca183400480310aea1d1414f80bf04a6027c0a542538bf60b1c15087f30396206437740bf8d4202640a5829f0e89012659784110cca164c340832f0d061f4c26a833d06da139c018857511c20f7476d8ed51d9e01241f082c719e60c1c3aa8ec71da23acc3b880bf019a0a3205fc3c507a635ec76b80bf00be094a470c6810d06199416c8e4111e51dc620885930d061f4c34084d5067a199452e86a1099e1994734899705e2334496b459389aa1a843328b2f0b26101484f85b514ba23cc1788e688e8b3c747bf810f1d9d164e597867f0d4200c42ba81371976127608d8c1a8913164c2eb43599f3e44642aa84890ee21d141ac8dd082272a7424e88e10226360254ecd6d1ace07ac0f28eb491c31274470408f81422fec0474a6184d23baa52dc27913b1257e4af8ee2934b370c7b28ef29237246c4d28f5f03da3d9a4d2c1e303be3dd248dcf551ea6079c7ae4913923626944894a578e4a320a35cc6fb154107d613c8055032607d435c8c6293fb13fc4fe4a298c5e4b32507c65118a641922abc48d0c361a943dc8cab085a155c49049fb85b2029a40dc61d0c6e206a1dec33d077927be26480f30883071414e8b0508821c8a2f7c5a50bdd271e2d584c30f9526f63c581c51b0d26b6370921a881f123426a8d8b0d4a2b44207899781320bdc4098e6891b7064c50a4219826a08622fcc5f911b521963348a608f3f0b644f745c78c3a41fa049c6a90125012e284804a87e703f452b41358b8e04d21e1c86500850cb619683f307861e7a382c6ff0e0a073a4c7c65d009d17262d985c891cf366c4c248db8c0e3032458c36d1359024e04b80928bc303b4262925c85830b7c2f0412b82560b0416848a18ec235f241dcfe11b95206e56886108f1306841538e1c8ec73c4c37d46df9d96193c76c4695838a09e444d903c8c7b2d8402186028c772f6416f8ae48c47265c07889c6887f459c21f45e385aa029a2abc15b11cd129e99a835c88df3c6c4ef81bf149d119619d8a5a88b7132487643a1a20243421c2c2dd1be90d7e019863c81fb03f45158a3308ca0d7c3d68761070a010c44b4385949628cc07e8a2b08ca0d7c3d6876126e6287c01986250742296422d8a0f211619bc02083851d422a74528445b946603f4515846514960d7c3d6876126e6287c01990f7126602e44ca89f515fe2bf444f43a1946603f4515846506be1eb426788a11479065621488b081fb292c51980fd143e0654522846b06be1eb44fa8663192d0e165298383806633ea0cacf2103290c2650181f985be27d20cac195147a07e45018385099e29620fcc033149603f4203861d01aa072c0dd92e907d1065607e8a1f0cc212f40ca8a590c42101c61541958c3e42943d78a4b01fa287c309819518cd03f631c81f90612199c2d880fd0d2a0e846ab88f281fb0c240fc8a4b107629641c18a4508b60b5c01989f5229603f43d687ab147a)) (q (ReplayFast.packedGroup 6 0x104e2098bad0b4a4aa45d28b590d1a28f2209c2e508262eac5d28a97095a2d6456a82ef147912b651e8ef7067a1772254c66b1125104e34f857111e90f6651f8b85153241245ad40a3814601221b7c36f147a177437a8ba886df054451e8a97066a0a44019833d16b20dbc4bb92e511790dbe70b80f31d0d0cd60198a3d13aa1f245d4431f8132026c48442e585e22314162857105a318b45548e61220d09b6078915084bb17c40824233a54203ea118c23103ca07c47f442319fae401a111c7a919e9082e1b7806a841300cc49a41c99bd638942958e3482f70c7c2ba416b9bae3f2c1b98fc682ab0fbc3ce415381064d12073c561243d017e075897280bb269408b81211b31016e34183d90aca05a406d889c802b005402f87ad06be189402d805d10ae232441481c52385017e39480150c7221ac89883f280b303ec30e82e4802b005402f80e702a601643f787f10fbe1fb40bd903a80b3054c073872b00b205ac46a887f18521b94393815482d71cac446815311d212fc02d805f18524afc372405980b6017c02c882b102e2914414818d085605aa0bdc7790e6244c43f1415381ce00540a981c902f608243f784bb0fd5082625f84c91169072641584bf0fbd05ee0a980e7002a05ec3f184bf10b105ee485801500b6017c898880b0e5e03ac3ae8d9f084a12b407687ee82a7039c00a805b00be054c3bc84a90fde20ac42c80ed1015054e00a872b00b60164376873109da05ec89881530fbd05ee02d80590fc6054e0c4815282ab44c442c40e781ce243c0aa84cf154205ec0aa872b098a215c4238c290dce11b474d417b82aa00543f1415582aa039c48581c902f608244758cab01d616f2104c4cf148a202c26780ed148905ee0e4805b00b208242678a4502f62d82104c0e700b6016446182090e5e1bac62c88408413039c3ea41c981ce072461486e50e4e44c461486ed0f0e20a423693528393127c00a872b00b622443f2881722621cbc37585e081cf1cac073888c82f71eec898415d8c2a4262073c05b00ba039c0aa8c290dca1c9c168886a82ab00543fa40e781ce242c00a872b00b601640ae87e51102211c40b91310e5e1bac62c887b1956155c0758877099605520aec86b05be20e400a87f90fe9039e482872b01ce057402d805d10220b4440b415d81ce44c443540e78e5a1d4c4b24015802a242a05ec48b19ed005639582310029015e0788b60802b13ac0738015017a016c02e815d00ae3cbc02e805b1e86016c02e82851e7e0bfc446405781ce02f400a815d1c8605ec34d818307ea18b4332805709ba072419a807b1421072612e861b00b60174308829f1e8105ee00a80bd01ce057434d825d00ba016c7a5818307ea18b4332861b00ae13741dc817b0b3618443418b87145d05ee02d805d0a0a143447f8d4f1e8a14ac9918f3a82bb0fd434f862d0c3642f42ca86c90306371c69740e78da2005634f862d0cca02f430d805f00ba039c0e4801502ba05640bd86850446010c9a08a751a5e3c34761810f1ed500560e480bd01ce1a7c316861b00b6017c02e8f47217a1b3c697826d002a082440f82230b62010c044842d0e65082634d81c9817a039c34f862d00b6017c02e86c904663d1c2c590bd041216341058f3d0352072479b81df1e9908ce36480bd01ce1a7c332861b00be01740ae815902fa1a142c68ec31ed629d40878f0c81cf1a7c316861b00be016402e8e7116c642f407386c90e261634105833281cf18b402c805f00ba39c45b1861b0e2634ba05ec233017a016c02c805d01ce05f40c18b631cba479436484da81cf08cc05e841320de186c02f8059186e2d8c86680e70e26009430884dd00b2017c02e8e71015a0ff41fc8af511fe30440ee8e6e8b7b202c420423385b2186c119804309d61a7c11183c887970b7c5504233817a0b64275842d0c3618b434f80a70536390c3688fb0817b0b6430d8083017a13ac34f82330792029c1119033008508ce275869f017a16f404182d90c36016c02f805d07961ffc43380a7046649a47a347ff8086016c02e88030ffe229c42c8c3910551ffe02d805f0cc21ffc613480380b601744518855187220923ffc6150eba1ffc92f88208fff1de4398875d0c2a44c492f8850879713ac34f80bd0b7a020c02d805f10c2238c46c8831079644c4111872f10ce1d7461388ba8fab44c442044ed908e44c440b40bd817a1a7c275c05b00ba2234487886b05a20b7c46687310fa902f60ac808305b2186c4fd80bd0d0a08cc27583eb0832017c02e8f6b1fe6088c27688e889d713ac247880289d708cc27587ff1007010c11147ff991249a2275c05f00ba3dac7fa8223008613ac64488ab097a2352118c05f00ba1ffc72282d9017a47c4118823310063dac4028ff5024237ca402ce45017a0b6435288048463186c3528e45017a0d6c1188e431f6212cc9348fb0900b1234457423180b2017c40182d91c8a02f48f882311cd608ac73a805f00b207ac6ad48039c8a02f430d86a506b623da05ec05f00b2017433485bd017a30b44328c36817b16f437f86690106200c9948211001a02b405e48038b7a017c02e8f0919f91ffe41c8a13100622fc02d805f100a1ffc898880b0e5e03ac3ae8cab18c2201a45fc86b00b6017445f4a13907203c4405886a9007016c02e880310aa22fe0df91c290cb) (ReplayFast.packedGroup 6 0x5f441b80d51f3233d401b8c0a82df0074000875505e2247431a82d702f61a8c492906d03ae01dc069c2d7236a206443e807b1916153200ec00102f600743aa82f105ae1a8c81f81d7236a2f8c063910e803b187416b817b0d4619946ab876d01aa05f442d81648003007437986390aea0004069816f008e1eb438e87af02f61a1c1b6836f0c2606e404986e501fa42c474a85d50df506e60bd876d03021a8c01986390cca0b5475e80fb092e04f47958edd021e3e420b7c6f30145034e023801d0eaa17343d6891d02f61a1c000836d06de19840cf816f01a6072a0b7c19f03761c7430983c702a21ce420386fb1e0105460cf81bb0e3a184c39c840700a71bec552401d80a600740bd91148127275c35c4053803a0004351863505e21d540a580a30d46249416a8076803b0bc40bd868700020db41b786610c26007426a805324ce011c3d688870e71014e35180410066199416a86410f5a1c74029819f1d7a024c07e83dd24b5024e019800680a700740c086330d4606ec02080330c821eb438e869d0c721e340d08abb0a3a176200ec6330d461a7400e82d50126014c2e84093a19634fc4f8899280a718cc351869d0b9e05ec04984dc803b0004492817b067a0702000c0010ea9001e4bf80fd08b62da2000c001000e0b543518077003a24742eb401fa46a14da00ec01d000e172c029819f003e34fc584401f800e0b5400f40538b96001c2d9801d00a61a8c16a87d316121fda00ec0530d46001c16a80770002310c0a8817b0c72199405585d70f7e13540b78ebd092600720b7c19f137e33a2029c6a3000e0b54029807784d209d2029c3f1000e034c00382d51e2e007a003cc430c7200cc0038a8f016a072c7c8881b1f99007e17886a30631001e0008c43000e008400881d11a6a36aa003c0010d460d9426a8755123a00cc62181510c7219940038be300a6410413480c7124a16c486c816f1a860c3c684400780021a8c31a84d50eaa0bc40198c4302a21994492800722122aac18c85cd0d02010452e8782800f310c0e580010c6a1d542dc86390cca126430e84450aa10006621817b0c721a8c3328633000e09643aa86f304020004341801f1bda24940e5828d03720ebc27d8077018e126419d8a230a861bba00fc0010d06011c3d9874f0de6001c02082590066310c0a880210022018403381d1033e0f6c69a83ff09ee0e1c483900680031a8c12c82f1000234d418c40018002001c12c84d50066310c31c86a3124a043414684fb0932112c0d04001800e0964178803309a6310c0a886390d46007c01381cd1bda41f40cf8319051a13ec06389b5093235fc00090670236357a12cc00709a60bcc069c2f109aa024c05790cb13e23a62003cc4302a205ec31c86a305fa0bc43aa86f307d204fc12c8007129a06d424380d284b305ec62183e90de60bc417982fd02a2121c31c813f04d6034e24d803320563cac7a8930b1fee034c55082591bf61b8a1f4c91d02f61c52146c2f309aa2aaa0bdc28d09b2135c26786390d4619941f482d50066011c3aa87b30b7211dc2da8ebd0fe63a6409e84971a8e2c2407d817b18b624c442f882288ef0fa414686a3033e3e6449c8eff11fa18742f18fdc87d30a3449284cf0c7200cc02387ad0e3a11dc28b804124ce403c07581131bf6175414e83e9125d145e2678c87124111de2678033008e1eb438e86390a2e42c407e84770c3e1f1c37d45178086011c3d687610066184c39c87770cc617a4488843b14fd0a3616b905309b2135c1468b090c110a363518801051a4cdc16b9053124a072c26b86350eaa206482080c7218e06e40b48139007a4bf444e895c851b0b5c26c84d70da2145c35185b31d3225541468b030d39145e28b89248da3145c36885b312491b4635185170dda075c34d84cf225217dc2cc86d11f2e2492376c2811249145e16b84d909ae133c3518517076e16c43dc85cd0b7a253c05781d700f61fa2375c6331dd9147614789ae839314740e4466b8cd601aa1bfced31ae60dfc76a41ff83fe3c9a373c80d03e51b963308bf28d1b429c2f88bec8bb30be42ec8e828cd721d40d089b506fe0dc45f38d728c7f0ddc035461f8cde227c5b4845b12fd0706019804124ce4aa482e8693122e07041f445e187ba451a1afc71d0df63a5a083c0470f5a00cc3098739020e2a6a023c047006619041af861f0c7d011e019914b25ba0d7a00ac015008d011600a80448b7b0ff434d832088031004550424f8c0a093c913800c8b370d0c41f4595a36607722c6d0c90019157e3e680ab021910262048db48aaf134c2c14517960e3e6a276c5ad0e6d13ae711864f1c4907d60fa8ba8897f0b1417882d0895b4c5c54b41f5947a0dbc0fa8b5908fa071428b433188fa145a0facbb10d3e0dbc3328a3d03ea117c2468ba50ada071402a8331152e3a9c3b18977158a355c209cdfd15a9103e37d8a96866301542b6836d0abe0e1c4de874c83eb42dc56a8331174a2ec451e852d0ab60dbc0e281f513aa41e454b89c71d4e2cb47248976866328f40e28bb117060dbc23888df0d3e0db4651833100aa37546c284d5155635c21b7cbb106de2ebc0358413095a2d6496788df081d12b651e841317524b3c5d581c501e212b414e866f0e421d2c07344ad947a2ea40e286031705104e5d4869f08261aec5d584ad152d))) (q (q (ReplayFast.packedGroup 6 0x23ca09bcda1004204dc0bc8c04827b23e4687413783e207b46d08bf880a304f409b81f100a204dc010817983de330a09ec1370042301402881ed17f104de0bc813d00a20e4c010813682f305e409ec0510c3605fc2be8c1b19b2351c1b1813c82ff186c22f857d08ed05e61c98c1a827b01ac01086810c36187433f83771a160d141eb824b1866087445841379a3202e60f58cd8810f00840f481e71809019630d861d169d018650281ca80a300fc01086810c3a19fc0e58939039e0d341eb89cc8043014403080210c3600b460d40618042018433f80650f4a37fa032c0210c3a0d12030c021183a0084035861b0c3a018469d83770932351a030c61d004201ac30d838106f2126469c4051983a0086028801100ca00840308d151a690146104817900a22fe464d80b9097d014604382090c36187409b8051027a08cc0e28a1680a3021c104861b026e01440bf82f50467186c30e8b91167e2dac52684c720922a9a09ec6790c36187422f90ef027904de30d8179026e0b1c06a861d0cf208cc4d9817f061e25441808bea861f19e430e8a31144e0c066f7808b148908ce30e80c10ab607145a6817f180611bc07891e706bd05fe1ca8cdd196a305c0bf8115190105e6340861d1ac24cfa09bc179026d0826104861d01f60f745f442098c3a03ec30d8209092e04f465a811b18b508260438679011505fe340861d191e25220bccc09194a1a0433c861d0cfe0c0408d8179114a03641194137994a1a0433c867f18120c0408d87351149021e1048087006632ec0bf86810cf219fc39a849d026d082630e80870d0219e433f8033041203ec1ee8136841300cc65d86810c3a0824950817902fd08260198cbb021605fe1bf8c848173326c340861d02360f1c6258179021608ca043c209061e45741fd86810cf20cbc043831702fe0c02043c61b0c3a2de466a803122ba17ec1858181129a021c07d83e9017207bc5fa40b9882202e40f78bee8173186c078861d022e04542298c17092e02e42688b1b07b1021e30d861d16f233540788c47010e30f2187c61b0d0219e430e867f19760dfc642817902164a8407d8935026d082630d83fb0412014419a80af051624742498031081a0c3a104c45b04120cd630d826504fe0b1c19a42098c360fec340861d015e135c8aa8f9919ea4cfc0868209126a0dea26bc61b19b200c4249c36107fa48ba22dc32f07f7186c33c861d012e026c0658a7d08b60a041fd849300a2326c5fc84bf878e046c39a8c4a892700cc23bc6810cf219fc60d8cbb1a8e046c08a81370442321222dc0970c360b1c6528be102360c0439a88ec8823186c55381c513ed0cbe2fb85f50c3646d40d18287065e137c018440d8bee19fc6b143fb9a7e2c240e543e987d22fbc5fa8bf90806021a1f4c3c718ca326c0888403188d0f1e30e811b022a30f41de8c6886030c0463b437f822a306a1bdcbe9022a311a1afc99f037e27ca104c61b0c3a32141048c3c866b17d42fd9184865f186c419430f8c36174c6a68d488603302408a8ca485eb186c179c1c507e50bc65e485bb1799081610293350f450b9e67a816881df03bc5ae40e78cde039c0e291a4851b0cbc32c4275a5d62912137c6bf07f614142b1426b85be24da12ec2d90f0909668338de506fd080602387ad0e3a03f437d90b0820b1b3c2c5915a8183011c3d6871d018204140e880fd038a23944bd91b683a300cc0e6c911000d0706032806717ed04160e081050226011c3d6871d01fa2a142939146822727145168b68820b18e41f981c1008e1eb4394871d0182010c0e681bb020a07445ba8aa100be044a0e8c1c1244203ac66e817a820b011c3d6861312562a8439c85e9006604120e6c0470f5a1c7435c80470f5a1c74019825d052d07060e680c1008607440e09231080d070633181c083a32a8453b80330d2e2a920e6c0c116c2407402387ad1632325c5b441c1808e1eb4021927a8373225439c40c1899e03040bd82d920da13540e081cd0cfe17ec18f879705b241b40dc84d50d4218d434e8037029639a41379041242e04320e6c17b0cca030416c906d038206e426a863514ba134c0bd80c105b241b426784d5063e1a840008639015e355417b827325b1070626a86a1099e3b34269890883731354267831f102505ee0008a3482e3245c49387c90d25030602387ad018205c433780fd10d2247c2d6881d138905c60608047099e1eb430989c10e72198419a40c1808e1eb4060863907e6067c0dd835e8183030486b881300021a8426780470f6e1d043d687610c7205c416e812d082a1a8427d80a3093105c620a84fb08be05c4180827716a905c6564893f0d8e10ea060c041018104fe24c91208183133c95480470f5a18e430980c10f1e0dec39c40c1818216d40bd816f0145030631c86a10182126427d40c18b6a05ec0b786a1099e18d409f84d50066084c31c868709ee10442068415155615cc6aa82f70b064c2c81590411f2205c480380c11d5a0b9a0bdd0fb08221f4a0b7c4d30d423b342da84d5099e37b403e86af21b1034e25f80d3118a14e43aa40d3858a0bc415c92fb22f901de5d088a116c100de1fe869c803b0b5c17a80728003000416b817b0d4618d448e82f10eaa0074846880909aa01dc58480d3124900760b7801d00020bc448e82d702f61a8c81f81d71772) (ReplayFast.packedGroup 6 0xf7205fc0bf12da1a941ac807d09aa134c05782d106363552168c64f1bda43a41684359817e06d6248848d068902fe4b684d509a602fc04c8ded0d4a14b40458576817f02bc0648d708147135435284cf0a5a06d40358a2909ce028c22e80bf22fa362c19140bf848234b4035838d0c720d6407d80be86b310e41ac41b586da133c31684d509a609042c180990f9a14b43d086650d4a11dc57a800908fa171429c869b036a0b0a23ec6c9054a484223bc36d09a609043e68d2d0df1116e0b0854d0e26367c5c644238336486a209c86d135a2aac27d4411804219a4130405f8df6451c0dd805e881f133c010401b8036348a206c01b0e91101600d85e2865b006c19643fb803627ea1f6c01b0a9100ee00d803a87d3006c3eb43d9803639321e4c01b0fcd0f1e00d8a5c819f006c06742fb80360bea1d3c01b0bbd029e00d80a68537006c14d413b803604ea05dc01b01750e0600d904c86ff006c7ad437b80361c321bbc01b0a750dd600d83c886df006c3dc42638036098a1b1c01b20450abe00d82ae86bf006c7204009803600221adc01b0fe50cce00d8332866b006c62b433180364da2197c01b1a050cae00d8bdc849b006c126431180363092187c01b0a690c0600d8d2485eb006c20242e380361d6a098c01b02610ab600d82ac84fb006c360406f803601ba130c01b06b5095600d8bda84a3006c648424b80364be2119c01b1c4d087600d88c08437006c1884209803641fa0d8c01b036107d600d8d1e83cf006c67241a98036216a0cdc01b065505fe00d907482f3006c3424177803618420b3c6150955028e96780a282bb4a143bd41539bee3db408a8f0e826f006c02d8e4081d3006c97486a905aa16d40a9835b010620dc01e86ff039e3e9205cc01b25d1021e31886528043008404380b9118a156c09b86e9175a2ea40748a3c826f021c05c88c50ab62ea451e8a970bba383205ccad5147a2ea409b81930172071c2d68c63069e1cfa09bcba90172021c0e38ba5026e2d640788331053a01ac390874b0c62214c2ad8872826f021c24680b9038e084c17e86310202156c0e58413050a226c7da80c58e7a0c140908dc8817303145d28193026e02e209ec48300d504de5c18a15152d03164ea80c500d6006c5d480870d4a00844fd856d175a03a672b8a96818b02e406282df152d031600d80870d4a00844fd8ba90172021c31888530ab64b3c5d68bab038a08a205cc1f5010f2ea405c8086817b0d0405e40b9838a28f2043ca3d175e011c3d6871d081d01962d5865d0f62295c0ae4055803618dc2ef92f901d2059a028c52714f500be3188852804325dc51e80ed005e0dbc0108ad5031202cc54b402f805e2ebc4bb8a3d00a2139c380848700aa06248b590a50f5a1ed438e86dd1fa901560108ad4805f25dc0288065010e0084146855b005e062402a9000810f11c45c1402f8042021c0178471159500be0178a3d00aa27740108c191baa07145694087947a03b401780210f2a2b2a032c0fb147a03b401780551af211f45ac402f804200bc4bb818915a900be02a8051091a03ec51e802f1ac901460108ba515aa221c4bb818d00a22ebc6208b8280a32a5c0108ad512ee06340fa8a151705008651e802100a22ebc02387ad0e3a12b44ea40618c6e00cc6f88f84804301445d78001176200cc03080650042067c0dd8d75125901960308051175e00045d88033152220f44ba40218036008416a86a90f7201445d78001176218840198bad00823692030c05101fa2eba010cba500a22ebc0008bb109ce01842bf8021175101860288baf006600045d891af06ea0984030821309ce011c3da87670f5a1ca43108a3d152e25dc46e8b83110e0a448f392f105c611ac88d842309e2051c061819b05a501860288baf00022ec4030806513a624544ce406589ce01445d780470f6a1d9c3d6872900022ec401983ed12f22a444ba8b7f020e0a448f392f108d613cc0a3821b05a501864c88a2d1475014602880d309b50146649806b216e123416280fb00aa0e9c6b7402f81da03c44b040218cba2eb444385ee80370194030802f00a2006c010808718262ff46008251018a072c109851b17c20bf4793912d0e2e09f2043c61b0c3a07c40f28cf10afa0ef4626811f072a33ba010c021005e006c30d8c0519c2021c68c857d072a345c010861d023e0ef4627406580ca06a46744065805e006e032801b17f2079465f401b83d6006a032c021180a330c0f08ce080c300bc010861b0aea00c460d8d1903ca33c2017c0210c3600bc2ba80311a5a306c68c80b900421a0433f81a700c100be30d813d005e072c0328bf900d31dc41f94065826e04f40bb802f00ca01a20bbc0510c360db42be8d4280cb072c03285390171019603581cb0bee17d42a7839503d6019466b413d80d204dc29f813d183500be09b80210bee1a0430d867f005e306c29c857d1b420e545fc824b182e0bd447c8bcb0b320102017c069005e07ac6d08cca805f01a409b802f0a7204f66d080b8805f01a428d805100421a0433f8da1049623e401781eb19a500be01781eb19b500be12a81eb199e331c01782a5055633240bb8c6880d304dc28d8051004234646898c050a7e14e46858d1b00d230bc68282a50556341c639826102ee00bc09e40698042368434086790c3619fc034824b11c2)) (q (ReplayFast.packedGroup 6 0x25fc9b183f282df21bc53f410782de041c020803302aa03f455281b9a2961eb4394871d25e2017c754416f808200cc8a587ad0e3a055403e8a4b262e276a020c04102aa2f32083c63911e601040aa8bcd04b20b6402387ad0e521c740aa8a4b04d601f204bc15514dd01f60aa8aa480830304020827f0002199431c88f302e60b6403e86a1088e133c01086650d42098402387af0f560554309809718ce37b45388b3b14362c7c281810680fb05545db404184fe05545db80c10c720004479804102e6011c3d6866500661a8426781b9067a16d4862857d09a6133c03e816f09aa1a840578d5504d209cc2dc823d1d5613dc82b423d847a16a203ec09b00fa105475541b982aa184c3c7866d037109fe0bd827f0536010402387ad006605543098a4b154a06e445e878e8537011c3d687290e3a05542618a4b167a017c552427f82aa25fc0208033141a000412cc15515bd0946216842f0c1616cc1dd879e82ab05542d58306848716cc12184a7049108ae67480d483cf199c0f383a682ab05541158a771692245407e415582aa08ac0008abe82ab094412c822b01fa09fc0aa8b270c4a15aa13fc22b033e3a24023415582aa09fc2d980fd006608ac16c82f5164a2cd4312846b038a3ca213fc0330456011c3d6878b19822d1212cc03322961eac821822b230629da128c22b14ed08de1048042812f025c18f422b845603f40238e8f0f5908ae07e81c50066011c3d6822b0f164704557422b81fa011c3d68033045606ec6c7422b845608dc07e80330c7215f41638250810316d404083da8457199c0aa816b046e01ac07e80470f5a1ca438e80330b6a18e42be822b00be209c10d8aa109023e82128c1c51f8108ae0aa866702d6000411b8639093608ac49084da846f055411b80fd008e1eb41288527236d09460e280fc846f0cf4115c3dd01fa011c3d681c5236d07f619f833482e734fc1064171840e235a0b2c2d706dd055651680470f5a1c7457f89a10df603f20a1c6070791041e31287088173410c1604079806605c4083401d803a19d416b8079048645b40fe912b0d1101e600e82d700f2020c333825080f319d43338fa50dfe059200ec09105ae007400680b900f20fac05c82d70cea273460c816881730b5c11b870502c901e6334866724d219a4333833d0106442c8fb82e6803b19a400e830b028601e205bd0b70c9e0242046c22b0e32055440480b90456023484680b71bc209640b986a905ae0d84470855284b308ac0aa880901d20b5c3e18259099a0c8c99792a084b305546f0880904ab42340b940b787de105c0b9407983fa01e405b857a82ab03a405c815504a319a4886415584fe0a0484682d7041208ec0b2825102aa398a128c22b050209fc16b8209047605945218021024e08e464980e90172117c24580d516f22f547ec8b46845708ac12882c505ae08ac354825511c2128c0d4857d0ddd0956115823b09460d7a128c04d012208ec104422b85ae05940be822b0d520b5c1288b2b02ca433c9a2908d119e4d0426689b11612202415482ed05f60dea115c0e9068901467ca81bb00a106d630c87bc82d716d4104413780d615b40e285ab0a321e443a883ff05d60e1c22f8793078a1c943b78615068a0a740758c8918ce0082051c5330a7a05da02dc0491692131c5cf9049156d01260248491091a0d1402481b509221234352816b00b6311417b936100d615dc115405b8c5a01240b580990536123424890fb09a6135405184cf0cca1a9409b805b04aa00e48ab90e5069622148748ded1aaa16e413991070c9e16a212ac04900b605ac04c848d036a124487d84cf10260eba0b5c049091a06d424890fb09a6135426780af02d601ec02d83db064e148422d416b82d6012432784d3036a1244035848d0146307c0e580fb107624a422a416b8092123407d81b5092201ac05181cb188a096441189290ada05aa115c0fb063506d627b80498a5a0124065c325101d01263d0852d09aa18b433281b50d92032c39a8d8b021a00241518013004e14bc12a80490699089e4ed89951c1a2682065c1b50d921e8406590b70146133c33286a509f62fc477282171ab20fb20dac7a1054a0a9c06590b701460a142aa8eef0811032e05181ca817f47046668bce8147028c05f852d019624e40da83930a3d06d605f822701461e842968939036a1b241528b2f0aee33a428491e2844f032c26a80bf0a5a028c69f82270aee174420a8d84844f02fc2968393019506d63528772819735c405fc4f70cca028c35281a9099e18b424683e909220d1401f8b8d0b6a2622051c4cf0cca1a9405182270136032c063822b092206d413085b51bfe02fc17a8eab11e2123407d849100d615dc1688258836b06d4115431b87ba0962115c0a3044e032c6b842278146298411390b70515089e05184d30922123453082270022008c1a3835b0515089e53080af0d32457205fc22b044e0bd2051c62d017e0904051829b899e13542ab40a392da026c04b8099099e24241ac8417063614b405f82410132025c04d87a101460a6c31686650d4a0e04364848900120db21c0c2a706db104c10b429b8c5a1a941b6838108721a6c15285f9053510e631686650d9214bc29c800912990db6149829f025a08421acc31b1029028e18d80bf104e1054051431b817e13dc06642d1891a) (q (ReplayFast.packedGroup 6 0x3532096c00121a9044e000890c820b00045ce40fd80022992072c00115c903560008b46818300044c2409980022f5204bc001135502060008bc280fb0004574407980022f62030c001156901560008a8680a700045bc404b81e247aa023c00113cd01061788bc6803f10b40104007967a130c5db40018082007c0008047000e055431c8031179a2a940dc83f280830554023801f05b20004003863900622f3455283f315be2e6416f89eb0f5900ce2d9850d1efa081c1028198800305ec02382d9008216cc17a86390066126c01980010b12001c31c82c7117100ce06080470082000416c8849067a1e7c1a08639058e18d401985b3000e199c2ba804b081a34b410381cf116d012e8ae8a7520e5011e02580c100a60cf402381550002015412987b50ece2edc4bf935315bd014e02387ad0e3a014c07e4055803e012c02080c10c72000407e8007008e13543d6857502e61c74409809900a60cf4555806b06ca0b1c75d4053833e3b9c03e404b8096010400f85b30cce055402387ad1086014c2e38055248a054202ac041003e16cc33385c702aa001c31c833d00d615e4902836500aa2e3c0aa8357178d015601986392345014e0aa804b008203f400f85b30cce08dc029898112c6212c4b74053808e1eb43b0871d0066199c0aa805314fe1bec0dd819f02d60732029c155087a4d7c545404b8096011c3d6876101fa055403c8053127610f45454053808e01e43d6871d01fa05548a3935f193a014c4a0404b808e1eb438e803302aa001c07e804b00c22b7452f8acd0df606ec02a819e80c3011c0aa80fd00a621bc5524055800e18e419e806b0af20d941ab8fec80a700cc0aa8d511275012e07e81550511007e07e80470f5a1c740aa913313b5003e4f0827915c1001e02085050cce18e431b800f0c1e001c00f8001025a171435084cf05c6392c47985b300aa11ca00fc01f0096003c020801f05260a3c02387ad0e521c74282805300fa01842038297053206ec07580d5033e0b6412181f7250a0b4a030c021008e1eac82187af02aa184c633822b1682460c55e4053800e003c02086b7003e0a54149828f008e1eb438e80fd052e06ec0cf83fb09a2172414c80eb1ce5007e020800f000e14140e0805300c201ac333816b052a183c31b801f01060b644be82fb02d1018619f8337145d007e023801f000e0104333805302d6018403cc15516da2b24513816f12c50186019847b012d014e0aa8041001e0a4c003801f0b620a3c02387ad0e3a14143338639211223cc1db835f00f203f41008299116603cc2ea401f800e010419e85050382003c14982950c1e119403581350cce18e42be801f02d60b1c3e684f71d75007e31c833d0afa0104007828f008e1eb438e806100a5001e007829505260a3c02387ad0e3a01042828639003e07042d8800701264224479820f076e00040108053032a0d0c08940078082007c28281c1001e0a54149860f0c720154040800709361192003c03302aa18e423a80070c7215f4020866704c21aac02085b10066199c31c849b203e38c4150821b0461020628281c10c1e0cdc19f83a680ab010431c80c1067a01da029c15513be49b4527401f8096011c3d6871d02aa007c06a81bb00a603f200fc00f02aa011c3d6801f00aa210c0a882d9008216cc14787290e3a141433386390c262a94355873910ce0dd420380210df606ec12181f7059a240c214823c80ab003c00f80470f5a055402085b3052a0a4c14788f11d3a07dc0e88aa50cc6054439482d3024e2e1c463401f801e0a54149828f008e1eb439480410a0a199c0aa8639008649143ed8ea5045633a402585b305b2219c12186ab03ee436c1698127170d003e007801f009718e449288f2803f007c19e80c10082003c28286370cce05dc02387ab2086055419b815d0a0a33ac76f9291086e0394082401f8082003c0aa863911e615f400080611799003e02085050c6e199c0bb86390d6e003c09a804b0102010400f800f0cce05ac019863900aa15f409f409782aa001a02ac0c10cce05ac0aa86b70a0a18dc0bb8337067e025c010843700aa2f344bf8adf18de2a9202ac6b70a0a199c16c808300a9025e0b881fc810305545a68593001f025c007815501022d3204bc03302aa19bc04080c1012e3c0a007c00f0103010435b85050c6e199c0bb843114d209444df8311033d003e0aa801f0082141431b866702ee109402387ad0182020442185b3008e1eb439480330a0a199c0aa820920ba08b400785b9154a1e6456f422d841205540fb8407154a0a4497f8ade83a308b416c819e810303040aa876108762db200fc041003e011c28286370cce05dc21285b301020304021823d086a074425a8155108616cc3d590430f5a2f348df85b91efa21340a882d9170d07463d5904302aa074211ec7ab20861eb43ba8155004212941cd81d1982a05762dc91bf1799020628286370cce05dc02387ad02aa29a412880210fb619840a8401f80821adc28286370cce05dc31c8135003e012e19e832b0096166a03bc57d0431012e2be804a803f141431b866702ee109402387ad0eea055448881d105b2066c00f802100ee41a40ae401f8cce066c09a86b70a0a05c41db81fd01023c5c00f41d182aa0742083c71d0bc22a12020c04102aa2a9408381550066452c3d6871d0c72) (ReplayFast.packedGroup 6 0x18640308663033e41dc05b804707e64c5c03040b78102103c350806107e6035405b83fb0132034c8a3871b213a0532069c0810d4202dc1fd8099000214040cf840f085601841f982910226198c0758afb1bda0744018862b032102de040840f01aa12f403083f3033e05448f540378a8e00dc4a5406d816e15c485b814f0c9e01b41cb8f310fb216040e583130702007c1588fd08197372c77d81111d7102165a5822680db42dc32786a7089601b416b819480db42dc22580d30ae202dc327862f01960b54042806d0a620aec60f406d839608dc647806d0baa051a065d0b7088a034c2b880b70c9e053c353862f062e32b4158823f1d7a30fc06591810c1a16f41714195832a05a215dc0ab00121b5a158c2b10145034e0a780d3154502de05b80910cca15c415d86bf0b1a1f3215dc64f0d6618142b8862f0d5a082c358830d001a0a9489e855881c718bc3ec80d706ee05dc05184fd19d2038c327844d01b20b0c15d8ee4857f18fc7c342bb8ae203ac32782d90cfa156c8ae8267180e104c17581ff03162c1456b41ffa00236f41058dba81c718bc07182be81af0cec1a187d90b6a15c4317817923e217b4325864903fe113415d802b01ba3e641bb80a31fa23e8c06b42bb804a07d40bf821d074644da0ffc5b502f2192c3ec85ed0b3610c4307862f13d905b650281a71625038e33e862f0caa111433b8343046633a433e862f0caa0b6419d82d502e619dc109802b01c60ddc18780a30582050424685710ab618bc28d82bb05ea07fc0c581c502d907fe6db8f811eee3da41b981ff1bb616141e68f7885eb2b5c1758db6858315c433e862f0caa111422586770d0614141da8177056a1b5a154c3d709f50a66946802084d309a4808828986b2382a134c20b0c7e383a12ac7412505093e715898b13ae064c8e8828883a70cec19e8465145e08740ec933b03a60cb4127420f80d200b42be8fc083fb103c0a8887883af18d4517817683470bcc7ca406780ce00820d0d125066d05ae00f8021062244e20a9c5391fa104fe17a8315004104e619e829882671a1c030820501ca1f741f941298d5204cc2ba803102520b540b5820f080a04fc2e98d4a825300c40e88001002a05ec09441338002067c0e880150a520fca094c4ff008e491c1f94089802a01ee060806106a2041203ac4c70bca110a02ac4ff058227f200ac055002a0f7202ac0eb05ae4d143548055018e0c74162808d01d60b5c0b186a9268a015406381d7063a1824094835f00f601d404d817d211a0aa414f871301120cdc09c4089827616da02ac0eb05ae058c00a9345034202340be86a902660c440fe8325002602240b2800101320fcc64a80f100a904ce12a81528253199c8a08f09078204a409985850131068616b93450d520b140cac0910099054e1f382c5002a023435482d706320a1c075816302fa068c37e835f108a09a4132934502ea06846478499066e0c1c0ca85ff0b4218dc0a9419581d60b5c0b1817d0632068c19b830702ea0b0c306838f0b42054e09f83f302a603c40ca41a185ae058c647821682db0bac6e541479f76372c1b98fbc809b0c740bc80c7047608fa00ac01501d60fa49a2804d07ce023487040158d5203ac0a783df07b20bf427384f7034245f4647802714f20dc408d857d002a00b4712401582360aac075802d1c5e36b43c48deb01860f840a3816d002a1f121b8c57d05970b2c7c38f8f06ea36f2165c2cb06e60dc46e042cb9b760b2c7c541a181d60f6454986a907be13dc43a83e50342053c2be43e9829e05421f2c2cb06e220b21efc4fb1d16085a1ecc0eb10c610c424583c9a2fa085a1ddc69f23d2052c054854687730ce419d8418876f206c56b818b2492250a1d7c0eb00c247ac1f942f385e600021d0c0310ab60ebc1d0836d067a0e445d3852d0a810ebe2ad83a1172e0ebc2478361178d0ebe462852d17a62efc5708193142a2ab21d3c01f0899017602e89a51e5a045471943a18742156c01780308743156c0d28387829e0a321c0c3ef0a8d0df618f90890042009477f4379867e4d4a035c38700d50d4e1a9806a86ab0d54035437186e201aa1b9c37300d50dd61bc806a86db159c03543618ada01aa1acc37d00d50d5e238806a868f0d5c035433f88d201aa19bc49f09c90cd624f8436864b127c8664021896e008218fc3b700410c6e2578020862b0ee40104311899a0082185c4d900410c1e259802085f712c401042f588660082178c43500410bb63348020849f17f412742e78b6227fa169c6610e8d0b46260898e859b119c1d042c781f622b214dc29507b10a6624d8a18840f186410342978536000414c866f00c20a5c1f942c18cde491a14dc0d50996030214cc0530992030214bc33d00d615b47064289837e267a13fc0fb15ae208c758426b8c163fc212ccf770c9e3e22129ca451542275c7ca4243848638a41f28e2084870f841ef8e1e847b1994118423798421b5a118c17f19d108b629f8fd08457291458b8aa0841f16d417a413982720082104c7cf215900060008bca840f00044cb4205800218ea100c001144907f6000862283a300045e841cd800229520e0c00125a906ee00091a683730004558419f8002142a0cac00112d505ee0008d6882e3000455c416f8002239a0aec0011ca5055600089ba82a3000418a413f8002))))) (q (q (q (ReplayFast.packedGroup 6 0x2d60008687259e252a054c407149636bc50f40778002005456480a916c2012403b8a2a815302a43bf84e716a21e0486140a9820e28aa04cc0b31509023600a8d8880ef0f745bd8ad9150901b61059118803b00541ee8076802b00041628001002a42dc1ca88c4802b0004036801d01f642dc24a801505d635ba039c5a324ce339c375404d8c4e18a45cb401d8002007404682d70d4e0c5c18e8267050e031c039401d8002023416b86a7003a01340394097913a05a2046c0010d4e0b5c18b831d04ce323c09382dd011a024404c8287015208e411d809681534804000409980021a9c16b8317063a323c09382dd011a0a0406381cb012f05a40758b1700961b62046c08d143e02640368a2b149600045198427012e324c522806d008642dc22f85ab26e61d7c3b0876b0efe2964314845909e6043c1684099816a02ec000809705ca01b45158617012e026416b808d21e202da04cc001012e28cc85b845f00da026421382c5058e3ba405440b580da28ac5298001146642dc22f80971926109c2d3865f00da010c699409780da0d14046c0b9012e02d4525808d132902e60008097016a1ba416b806d14ce499c05bca330002324c03680430d4e0b1417286bd14b102d600086a7003a0982054c001192629140368a31144e03bc4974097812e292a04cc06d1455025e000806d012e324c5228a33145603bc499409786c2000403690b7092a005451988fb1456109c8288e3d0eca294c3a5856921e62652046c001216e0bac1b08b4b0396375c3278dca811335bc1b98ec881030db4528405780ae291203ec17f111d01b600088c500da42dc247857680f718f45c54079838a180a03bcd8d167101a6078826d045d019e46d8aa480c341245504053867a0bac6df40518546085a025c1c51549011e00086a5091a01240258d711e16011c02981a103020144030859b0c02018e651800080c300046cf89dd19d200046cf834301f203744ee848d0092053c6b883cd0d4a3c2c02981a10cee1a0c030810101c6328a030c00115e202a42ff862f0bb608441c140538002007c1868020808f000424680468097000424686a50096181c6cf86d513ba0aa460c82b680970004352848d1d7a011e4d683a70067000435280491ae2087c0d0403180c6019a016c6150ce21ef439d8731017100061f980470062018402982df005a067c000810503820d3c3e8868e80630fcc018804700c20fcc02982d9020a00cc16f89ea806718a416f8208806300cc0b8802d033e000430a82970ce21d0439280c100f2014c016819f006605c40da87271ca20182016c02d006605bc1f9803100c2012c12e8046809700cc016807d0266012c19e8001005a03f404b81c70b5a01a2032c4c300c901a61b087fa808f01e4019c04b016e0cf402381d10066011c02580b7067a15cc0d2803106ca199403482610d421b4c05a903080d3018405b83f3008e012c19e8573034a0d940298069005a05747c5406983fa0302023c1050c66012c05b833d008e00c40348077013101a605b866504c21a8416c80010c2a15fc2d28069010212e41d782d280d302dc332804b003e08f41314053805a0392023c297009602dc19e80010c2a011c10c812d03720fcc387909700c205448a3404780960dac05b403191e600b60298099008e02dc025835b00d2000419e802d006218cc35190bd039615f47d481cd1cae0182029c047016e012c19e80770061011e0748015008e026403d83f2808f00c4282808902e2012c029801f01d2005402383f3011a0a5c1be81bf02aa13e2046c0310a0a02240258053003e0bb4074908d039601a431b823302ee02f4107857d005a0a8c5af4089809603a400a83f308fe026403dc001038a4922029c0e9002a014c1f9808d00f5014e02380e901121aa406a816501320fcc03480e90d52005414e871b0e4e01841488053077d02261f9808901d1035606a84bd0b5e19840748015040e0fca089c01f0de20ec2088c135010503a617983f301d2067c03082011f2903a6025833d005a15f424d80b512b645fc3a24083803e0c7c1d84033868e0412018c031006602dc1ad806907e6074400084ff016e0d6c0bd80e8806701e401982970cba04a40e880310aea0fcc00084ff0096041404089c705e62f9484180d50132168c19e866706ca0d1c7e390150436017c68e8d9c8067197409481d1006204441f982d50002012c089808100c2271c72b80d50132020c01981388223000427f806902f60fcc074c5130f261c9437d806080bf02a485c4053870a4cc2028c1830341012e1f9806100a6012c0608663027e34da025c0610cc60144021804b00a6185c09f86710e4a1cc4074805f07e503a6028800100c2010c09f83f303823e52028c04b00a2014c03080e9052e044408240e980020fcc354801501d20b5c0b280470382018404c81fb077e1e6c052404b80a60354263813f07e6012c030405187e601440dd8053052e04fc520414785be197433887250e6224da028c13f00a6053403c80b7028e0fcc0308051029a01e41f98053028e04fc0348f94829b0fcc072868700a604fc0308205029a0354263804a829b01843ee8e77008d051e02184bb081d04fe082806100a619bc088d04907e5034e09f802105e200aa05bc0d5016e130c030819f03460fca05bc10501aa020420784bd07e6) (ReplayFast.packedGroup 6 0x45c7164035806a03a40028de70d62031c1de80fb23ea374c07781df0356380405e8150806b03a4002803502f638b406382ab075100d601a82bb03d2100c6e980fb01720b6406382a102aa1ac408c40b993ae02e410342bb84ca49fc0ee40018776000200ac015076d038e071800081af035c000425984b200020ffc1ff00010ade4e18000849f0054127427f802a09fa024c04900010ac6530800082e700540b9400f802a003a02dc05b0001021e0438000855300544d34297870e0002146c4a900010a2e2758000850f00548644285802a3502140ca290001062e00a818a84e300544894267931a0002131c01518a5093600a8e2a848b00541ae4241802a1d6211fc01518f908ee7248000847300547774237802a4572117c01504e1089e61a8000843b3814000421b95860002106c0150419086600a89a88423005456b420f9c760002103c0151315081642e80008203040400042019c8a0002068c01501a107f63d0800083f7214c00041f5802a4c420f8cb2f000107a6967800083cf47a400041e5a3e200020f1c6cd000107462968000839b1aec00041c7802a42ea0e0c6c9000106ee00a90fe83731b2c00041b7802a0b6a0dac491000106b632880008357192c00041a58d3e00020d1c6a50001067e3238000832b191400041918c6200020c6c62f000105ee247800082e30054564416f802a2afa0b5c015128905a600a8ade82cb0054145415f802a28020aec01515c5056600a8ae082ab15c40004151802a0a120a7c64f0001053632b800082931954000413f802a2b6a09cc01515cd04d63268000822b123400040fd802a298a01ac001018e100c6e986b11c0207b471786470ae204b407e80010ae234b4120803524fe47d42ca40fd880634b4120824b212a09140af80fa800b03a4005800501fa045400a80c718a6037c098411581de3e740f48fca81fb03f4063813505563c5408a8f70826b000400a8005001603a40638631054204e406f819b049a0e64849864d1afe0984142411980020054132835d050a35040ec8631007a037c0cd892303ce09347cc9093105e3e92002c00101fa03a4063864f0ae2001409a82ab0232002c09cc0df0601046680281191e2904d600080c70c9e04d2002c0fd01d207840008015027e05cc063864f000a04e209fc015050a072c7d940058002031c323864f00160012089c8671371001608989391aa6001209cc3bd02273f240908f5881fb079407480fd022600040638403183206b449c8d3f001607c47f386470009044e07e81eb1f3a0004063848f022504d67f281211ec504ce0d8859481fb000407e80c703e207ac7e58f9d0c9e044e7e482ab02323bf207ec0e90002031c00581f108063f9c323864b183204c40d580fd19fd03a600081130dbe03a46bb412d802a38ac0e28b0b131504a600a8d8c80ff0b64130816902f201fc671411390ea3b6c06382ab1d8207a46bb402f805e0002088c0010ab6214c1b0410980ee25a2083c07712c5041600a8ace81fb0dfc82d81ca81df03bc8c58fe681df078c8bd40e98242047c757406b8bca01aa072cd710001035690d83a6818f383c1758001002a383c7bd81210236282480d8ecb091e036467a87351f7a45740f58ffc818339b400040bd84c23cd205cc1931b7902d600083390ee502a616c8168814f000400a808f141e000400f8031011e02a416c80f70cf602d450c8cf711a633a45058419014e22641d8862f0ffa36e205ac0010c6219ec00f82ed046202e2047c001011e19ec32180b48173348405340b5803e02a416c82ed01ee00c411880a703ea286467b8af911a6282c2bb850702260522053c01500be0b22047c001003e02a416c82ed01ea03dc01880a704c2023c67b8339053205643188015191e007c01882ed026207d40d8824115a2457c161408f8002007c01882ed0aee492c317821d07621954150808e8153005400082d905da007c352848d1c8a0a34130816b02b235c40458e59046a15dc90d862f12720dea03ec01500021234146855b133201f496789e31116277a03ec01513a2007c176835705d63844629807d08de3752041c015039611bc7f5828519890206231889680a7014c52c80010176062434f8049148a131404086bb140e020c17590008107000434f86bb0ab6020c20382191cf1020e000869f0d7601245228083083209d46588caf109d020e000869f0d760124522821914a6292c32f8615109d02060008081091e0cf42038001009229140c48a33149611b430a8cb7110502060008049148a06245038a3314a202040008365068e02e2029c0151406000451980b50106123405483570312014a041ca33002a29142628687016a02a419f80bb031a0de43bf877d0eea410c83185b9017a27e42d880c10b3a16642bb81b71a5a18342ff8ce9233e020c63e891a81830e6c81c831e817b16e452284c50d0e197405e8e791106185452540bd8212351408840bb802a280a05cc2591f1502de00a8308816b000420380a9016a123436a839d0dee02dc41f40b5802a101c05a40b78002004c054803d016e12341e440b7802a02d69218a45083209d40c58a07195e13d2054c001091e0cf4054844d136e0ce405b80b500622b4407c81e701b60a6205bc33d080e19745258a1f14a2132c2b08a948153005419e801f016a280c02681f90151)) (q (ReplayFast.packedGroup 6 0x4602c801d0022012424a401180b2112c008802722fa1b5a008c059003a19942228011018208cc0c8823d03c6004c01581d7145e0d2407185330029004e00e8059018211140c8823d0896078c2ad8013007245f400b80cb015201cc042401180b200440118205069500760448087003a024402c81b5191e043411b809503960bac6e5812d1bf1025607582270e220f72048c08701d61b5a044c01d00b206d41138b8c810f016400e808702e602240da8c20811301640da821d0aee089c4b38eb9043a01640da8d6f0aba078411f8237028214fc04a8089018d021e00e808702a201640da81cb05d6372c10381c5161637e2043c059036a05441268c211d89007602c808702f60072043c0e90122033c0c880c9010e182c00480ab1e62028a064c143010f021c048819105d636dc108818b038a08c46e5401d810e007205cc23f0171005e02c80170dad021e0e38091019e032406e80e902163cc407781190a66021c33e8a748217064409780ab0216028c101855f0ab1028e02c84950122064415a832b074a1114051412f812203bc08c85330a8a0e9208cc191001103be0c880ee81d3071c0c882bd052a016444e86d681bb03240e380cf032201640aa80dd191e0af41c5828281bb01640e3817b019e0554043867d03224a8406e82950579032602c80e902320e440678091038e0fc40c880591a52108420c850501920dbc14d889d1ce5046608c80ce81d3033c07481198cfa0b6404381510396054a074c1c70322441c07480cf0122071c0c880590a72152c2a183a5053605ec95040e982fa071c04880e903220ae4077c203001103a606781db15460ff441a40dd8cfa25242b740cf819e01640bd8395010e19f406e82210566007206ec059019e0e54043867d02f6037406f840b003a357411740dd8dae01640678091032205ec97e80dd065d033e02c84950322252c02f82ed003e033c0e3910681370da404d80ab04dd035e0c98cf90c0601a43b481eb04a903062bb81e2815b2d2c3e3405981ae01640c681b902aa05240a880ee80b301640c8814d071a02b40c881490ce603040fe805f02dd02b60c880e903fa02ac05681490ce60a1c1e3821a81d302b40c881490cf6030406b81510232207c173839b01d104660fe82870322052433d814d01ae06641fb818504060cca06bc0d707fa064402c814d071a035c0fe82870322052406b823f015a19f4339867b018204640c28203081a0cc42cc839b076603a206bc0c1032204640fe8321220d02e611b84e280b3030406b823f075a031c05c87cd00b1046608c812f046e08fc250412f823204bc0c881490cfa19ec0b6412f832205340608d2d02ea055406b4119832203040a4814d023219ec33e8e7b025e34b40aa853f01ae08dc11f809504d104be73d8249048e08dc11f8265012a34ac8b180c702aa016208bd0830f9613fc52840ef8346035a074c1fd1a0207f408c80d7025e03a4077901907ea077c271811703023c7a074c1fd023203a40ac80d7025e031c0b281df83fa329c7bc805f07ea05be19081df09c5059609781fd023213bc5228bc5171604fc5df8619009a113c17f85230e860a4455041599ff60fd42718f6f0302045c78840e983fa03a468080c6825f05540dc40e9823203a42778f7681d304fc0fe81c71345035e06b812f018e03a444c412f823204bc57783a10aee405431f8e1281af04640fe80d71bba031a06bc18d029219f40dc809100b208b449c803f0692035c0e541198232056206bc0d712cd05667ed8da11f7d046608c81b902aa08fc1d680c7017302e4732411983fa2a8c02f80ef02ca40840f48fef023204e40b7901702b216145eb411983fa2a8c02f816501de40840f48fef1ffe046413c816f202e07fc2c289e5032205245898d1d1fb507fe0f4815882df07f41fa900c82b316742d0867b0bfe052208cc1fd1546017c0b280ef2042252c6938159027e02ec08c85bb02ba07fc0b789c702d107fe18f85b10b3a07a66968fda83bf060410d419983fa34b451b8273032206cc0cc867b029104662ad8191029903be02f8ca881d302e44a98289202502e610583731c2102860148025066a0c6c1ed406d814201b41ac820b1c29028670c90250c7e40a2036ce1b06e6409a02cc3590416382a029c033083100f65ba8252806b156c0ff835906e6096200cc053126500560a88fd0800b00640368f9e8007001406380e9057604640f480ef006a098c0d684490d6204c411980f9002a360c18780dd054600f42978059118e02841ce829f0a36006411b8be301620bac7168e211bce364c70c824308a2000a00ccaed223218fc00c40a188ca089414280b8802b031c07480050d6207a415d826301de00d408c81ad089203e4119803d057e0cec050801481f30a8405140a18a621f340508a22802b0aec08c80c701d20014358826303d203bc01a82bf06761124119803d035a077c9b5860d0a0a0b0407c80e300290b0607a8c6d12461a0c3e942bf8846282c30682a126d50aee0748005184507a6063800504c603bc01a81190aee06b20efcdbd057e3e3208cc0ef01d200148cd40ef800a03940748115184502f64ed8261167902e6576855522320b3c31f8dd2806b001406381ab026a00d41b08bb7027a0bac71640359c5e40d431f8a93205d001600280e9006a45fc6c98dbd02f6) (q (ReplayFast.packedGroup 6 0x1fc2b08b8f00ce2eda03fc29702e60224094801902f601fc7c88b8f08da2eda044c17b067a0944510407f852e0cf403f90611dee2a8203fc1c50cba064c4e3871f14ed009e003851b0b7205cc013802b0b66026c1b682eb00fe28cc5c781c51bad01fe1b683471c4900ae2dd836d0a3601fc5cd40278a3624e41b38ce9034e0bac0e44007810e1974003836d015a0904585802b004d001e14b833d02f626e40448a4b13b62edc00386192455022605681cb1372146c2b0811704823f34575846d14b5021e28d808706da041403fc34706ae0bac1b2807e810f16ec28d85b9032207ec0dd815d017604fc04481ad0cf6021c19e810502d211b42b081c51f9a09ac1184087832207ec043408982f6021e08281710086412407e40858ac2271a041c93d04022a82026c04d0d15004607c801080ff0a2c00840738f12004202ec2ad002101461558010807f06ac008403d833e004201cc195002100de0a78010805304d4008402595a204ea00dc0010cba020a00aca85038a1c7a004c4b9097a2cda002cb7b0003005400082170022001400a81d10cca06441538181038214bc0044005800a00a40028001004a005410b8c8f0146006c08e40298002009400a8217191e028c454801b9f3245f2002c011000a0a9c00a8001042d00160088025000a006c7418001002a014200dc011004a19940c88295055e0b0a002c1c1004a19940c8860b0c1a17641618c0f00fe0f1c2c880208003005400281a5050201240008043003600f4014899514a2292c36280ba8053006c02480010086005401e80ad01d646dc39e8029043242c40c9800f060900a67ca84f9154a179c146401b800203ec00d81a507f5006e0008015000a069414086650322006c97e40059846000606f8039002a00940d28665032204c401f807f0002219c0a88ee4800300fc0c88049005200540d280050502000417b803901ea43ac192807f0cca04c401b82450ac900de01280151dc9001601f801503a206443328131007203d407b80490aee0014119833b14322e8c49140058022005401280490cca064420c842314160a7c0028237006d00fe00a81910cca04c401c80f501ee00a40758025009200c401f8e8322fa0a3c1498ad1145e28641dc878f000609d420083d1038a198c00390a6807f004400a803103a206443328131007203d407b802901d600942ad8049034a0b7414f82a702ee066c1b184fd00c60cf414c878f024e08ac1e88ee504ee00fc58b804a807f02ec941873d0f16144452540398dc227740148025002a07440d28665032239fc14a8431049603647cc850f039a3b944d680e302a100a600a80eb004a07442ad8049034a19940c8857f00521cd401c801f136e00c4098803f016a0ce41c98ad10d86075c00182c3027613f428680f501b6034c1fa85910b2e163c8748179016206dc10983d100ba0f8c00c8b05037a08444af81e104be170c35a8db2807f15dc549906a8073037c0088191005200dc14f8735002a0094024866502ee354c2a3823f1dc900a600a802503a2027417c85d903822b442e28576804b004400a81d10cca064415281c1146e06c406f80110cca064400a81d1054a070451b81b100721c4c29c81a504e6052c0d981af0052009401f83350636167c3418162807f00443328191002a074415281c1146e06c401c87130a720694139814b036606bc0f383a702c61a0c2cf816107a6065a01cc011002a074415281c1146e27741558216802b00440a7803f012600e400a91f501be3cd4039895902a21bba00ac011029e00fc04980150072299c22f81a50cca064404a8037046e05f4377816126a20a84039819b084a182c19a834d004a416c1e99089010e499c9198088807303ec01c407f802206441538181006d00560088049012600fc0a7801500fe01cc4448129002a0ac4122815101260694332826105b20c8c04b407f82a2069433280df00fe00e61ee80851d6635940f78ea2802b00440a7803f0126012424a83910cca064437782a5054201cc0f381c1033609cc17d831b0616005410680af019a2d5401c834c802b004401f814f0dde0a940e082730092024c24a807301be19940c882a10336079c1c88015269a058c05786831cce4d441a64093802200fc0a78049034a1994222844b00e6024a04ac0110092069433282a501271bbc0a8807f012500fe3328191007e1114118403f839600fc02481a50cca12541c88095015216d40e781a9014102a604a832904cd028e158824502c1025601f8665032205fc0e7401581f6005413889011cbd024e09488888123064c52240898092010c0b8911d056d021e0248043148a2d840499047247502160248128806f01240d2803680e7004433282a507da0702007c279005627a402489d9034a0a4417789c500e605ec0e6833d03a2003c12680ad1372156c073895680e7004413c804913b2064c11c846d05d636fc0a781cb049a02b41b08dd680b318a416f829111960822015c24d11ca1c6c821825b0471009e13c89a08047005c00ec189009201dc264801d103a071439e860301a20c0a00ec1890092132452c89f526421cf495c8a32802f01245258bcd15b22a9200ac0fb04260f7400a815104f2072c0568eb6802b0f7405d81bf053a1c8c3ab8171020a43dc0b540138f1e0fec4dc4011803a078c008839500b1) (ReplayFast.packedGroup 6 0x17a42f5904e80130424001c0010006002c0c8801102f6022c0d640038016004419e817b0032004c00f8339003a03ac0c880f701ea0734001801b0786009401384b900420024550842b0055009e07b80f5001606b4176808f053204c40998151191e3b9200dc6190016004419e817b0032004c00e801b01d606440d6855b039a1c3c27c802718fe023c1274027a14e17c40104003802205ec00c801d003603ac0058191035a007c1c9800301ee03d419e81cd148a101c05d8193004e00a200dc661014e006a013ca45067a05ec00581cd03220f0c5238a1d09d2009400385d31f25007e00c801d01d6004419e800b039a1094303801f0cc2009c0108a45097200a64fa8a450052185439c87cf14b22944003804c8053293c0af88db146100860148021154100a625c91eb0cc2012c27c40278016168c0894021a28e425c14886190cc241846338b1d166617cc598401d802205ec19e844d068210c410b8c8f021a1c449a54019802205ec00c8011032205ec4368ad10682421c00e81c705850076008800b13ba073402f81dc802300740c88039003a004401b8021004e00bc0058837043e06841c04027806e009c008844d003a0eac010800b02a21e9c99d802901ea15940a8803700a600dc4db81910016018c0e9809d034234f2014c029135900be4a583ef066e02740234027804e00443038037003a002c4a583ef066e00cc04e8047005306dc1ea8178804f004401b801d0862002c4a583ef066e060c8be8033013a456c50c81d900c5008600e80110e2600dc005844d136e00a44e780db23fe38e4192817907aa087a00ec0110322002c176801f07de007401b83a722fe03ac098802700620084785815b139e023c0f2827d07aa107411a802f03ea01bc1e887c1042a0ba416f807c805f007c01b82ed074e0644098917f005e0f42018c037064e0f3406a402f806e0e9c785808f040d00760c881011bba00460c8800b0062007c00e8011035a00bc225866b191e060493c8020805f007c0174011802200745e28a45154200c400f82ed032200dc1d380eb02622a4c00180350186071c8bf806d05be0b8408282eb06ae0f446ca8e23037a070c1a98355008900e6080894a806300744a5402b8c32002c08282df1cee272c3ee82d907f62c745c484bd0b4e051a008c4e71296139c0158011006e007c01782cb0062139c09440318022139c2258aa30062138438880e102c100c6008802b006e139c00f802f08960084647866a805f0fe435f83b08057139c6ee401189ce0044015801f004d004609e802b002202ac359800b032206b4273801f074e03ac09887351526000c01a83f500423c2c04782a907a10046359802b001606440d684e7003e00c41d389b70642017c1d8917f064e28bc161801100b900ae273894a8053036c0ad8efe804f0fbc2a0841b07610076005811509f500664a583a6801706940d180b90ce600fc0d281a3007200a44a5801f074e08c48bf84090e8a07b41e84007800e00640058007015a072c0a8801d005604847aa80070016007401580270432047c2ad824d11162c2a015c0ad039605442ad8dc9049a00ac0ea838d00cd00ae0f99045090a1c0c4ca89b9236e03c419e89c4804f002c00380ad0396054400e855b023e04847aa80ad049a33343c98725053a008e58580ba803b002c003803702a2072c0568f9f00a20f4200cc03f006e146c031400b800e008c175800b0b66199c01f855b003227d407e8a8d003a00ac3f08082803b03f44fa804b154a051407691b7053a1dfc39090e70e962a84666801d067a3c0200cc00b0032009c0b48b8f05be1fe44bf88db04022eda013c0070ab613fc0e280268047002c01189f5003302ec5258a3311b62914100801907ba00744994023800e008c01781c502d100be07e855b0dce14940b480278a2a1bea011c00b0b66084c3338007007e156c2dd85bf004603c40768027005e00ae54288671279009e01180ed001616cc3338007007e0714013886712fd009e0788b688047084c2dd85bf0b82008c0e281bd00960b7c05980a5030e063c47786b48047002c2d98687013e084c3338007007e00f401b855b0b7616fc017829d0e421c8c38e87070dba1cf40f981d50046219c49e8a8d0312048c181812502060b741ab8ad10585008e2df85bb000e156c109802f150a16fc2dd80070ab6084c017800b00460514100804302ae020a011c0070ab616fc2dd8213005e2a9414e871d0e7a1c843a5800b000e156c666866f004e00ac0118082805704a41e583028017001c2ad85bb0b7e146c343865d14a6057402081c500aa002c0178aae8017001c01585bb0cba156c529815d0d0e146c020805513ca071401f800b00f60a74390874b017e19bc3c7833d04c22dcc4c1815700463d2203dc5bb14a60574343851b0082071408d871f155d015634a8dcd02360152033cdc50a56373a017c45725e61c7c373827b030e0672003c02f000e019c1b682eb00f6308c6bd407b85d603ac1ee834519ba02b46eb4067805e001c4b3402f805e001c0438b690322292c0fd804302ae2eda017c02f000e019c52281c500f5019e04380070086019c515819308f207e46594067810e001c02181c5004f064c38f81571509001e04385bb0a361a1c32e85b9052e001c013833d00ce27e40208f49010a2d12033c2971efa)))) (q (q (ReplayFast.packedGroup 5 0x43744ab4021803e000c11d83fb1512158472b8b76803b0044078801c803f00fc002401d80221584445401b80062da45e6804905de2eda008ca4b003600740088151039602ec5858005006e02b452c8fb5009211e4522401b803a00440a881cb01762c2c002803f006e02b47da801b05024b8200dc003000a0044056865d11a200fc2ad8577022e022c02140118006006c002803f1456007c2dc800714a200844fa801111f612ec2084011800616d45158005007e02ec2ad8a4914a6199c4a38c1504c207dc1cd831f002224ca010c0031456001405d865d0ab6101c50f84c71492294c2d9802d13e9007e00d8687000a00fc01b801f00420a040018a2b000a156c0118a450d221f3c3c587611982294c1008a3311f60202011c0031456118451940218006006c4fa8a2b01761974002855b0aee2944313839f1b22287c0f88090803b000c515401582aa0012008c4290255003e0018b7a800b000c0c88015001e03ac1ee800519ba000c0fd8344800b000c0078005002203c400e8170802b000c007801101e205c402b8193000a2da4001801502e100160018011001e03c4002401f816e2962008c01b016e000c00780010022010c5228a59145611e45198389021e32f2008c011146600044ca8a5901764a043148da88023006c0088a328037000452c4011800628ac31490ad08ce003c3e7876100224dcc50f401180061f3c0d183dd0ec235f4208400f80060044007800114b228ac05d865d13ea006c17585e5003e06240c98933148a068c1008a331cf2013c26384bb0822287a00fc6db2641006e0008a59017606440fd8a4511b628ca008c00f0046000c0a880111d8e088c0568fb68023003c00080110006010c4ca8a590176292c522865d02cd004600781910222292a007c003001e05c40828467084e05a40018171038a10fa007c003001e010c00f801b00c22e2a007c01f002206440fd85e50042003c4d08a8d037e109c21f400fa28e003c20f40218006007c0c881fb0bca0bac01381a30022008410080fb127a0b7c012836100e5009e264818900d100961008ad912fd008600f80110042009416f8ad90fba01644b84025803e1794008865d155e00942d28aa4804b002c38584bb082224f2010c0030bca008407f8919001500868a387230eae01d402c8b24803f000c0088b510c522a1416f91470e36410c856401d811a27140df84571509006e00882ef0006064c04c401986c21102008c00300022dec00880010032068c00d842708ce016c00e8ab708a6412417684c904c2261a00ec9e9037e10fa00dc001173d00665cf80030086119c06b8bc48023000409c400b8d1a) (ReplayFast.packedGroup 4 0x25fa00bc01f0006005c0028037002213ec1ff8109000a156c4de874d00370bac03540178006010c0018109000600441ee8018801300440b480050006007c0e281710ab627bc0b580fd1cae1fec0ae83fb0431001e0048169000600440048001002e010c0038b69177611e406b8b92800f00940038479176d001e0018007008609b43e78d0d05be2a9200bc01700220074004897f0002146c16c82010ba6010401380230035009e00f807104c1008e00f801300463dcc012c00316d1008e30c81471549005e0018145000a00dc03b8009002e2edc23c827e802f000c0048011028a01dc0798016804317941758026803b002400e800117990076010801d0012004412680f1000a05440e58011015a0a74107871d018900860048168803b004400e80031cb6004200ec00302e2001c31390ab150900360018b188013000c00e81710042001c0088627038a42ac004800d0b5629aa006c003003a05c401080070022189c0e290ab0ac2002432e87cb00062462004c01f000600740b88021000e189c0088561038a42ac011800904c20fec54182290b0e0b741cd800c8047000c00e81710042001c0088627038a42ac32e80030ac205c402a899a80430074008800900460084000800313920f3c5444023802200740018b7b000607142b080490086)) (q (ReplayFast.packedGroup 3 0x3405681cb02a217947da4019800a00dc0068017001212ec26382ed167a00d45c7802d04f2118c17581511c05003e00280370ab6003400889bd0e9a003c008800d01e20062007c03301ca0ffc00d400d8002003c0128011002e007c0028037002e039400881c50ab60024175869500420b6401881370cb600b4006401f838a1974002855b0066000c5f284ed00ca003401080270cce00b2009c01f002500d600f80bc8007000c5b040338006010a018c01f000600ea017c00310e100b600f82608057000c0b84029800603ea013c00316e5008e0018b708043000c4e2401d80062a0200bc003002e041c00480110042) (q (ReplayFast.packedGroup 2 0x43148003036a001c0f88217005e040c1664003800e00040198b97000600245d98003006601e400840098022055c00440038056000c46d801c8003001c0008bd2800b003400880f1001e0064000800d002e00240088bcd0036095c002401b803e006c59e401f84ba2a9200dc3c500262902002c005006e) (ReplayFast.packedGroup 1 0x5002a001c0118007172e0014001800708ce0044078800103e2004c00584c71685000600280290022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30689 : (runProg 6 (evenMask 217) (s30689,get4 s30689 0) p30689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h93 h98 h107 h110 h111 h114 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4208,(R Z7695 u28 28),(R u1 Z3 1)⟩,⟨Z1047,(R (R Z5346 u90 90) u114 114),Z1047,Z1047⟩,⟨Z2041,(R Z5982 u68 68),Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R Z6834 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z292,Z4443,Z292,Z292⟩,⟨Z1222,(R Z5546 u93 93),Z1222,Z1222⟩,⟨Z2259,Z6218,Z2259,Z2259⟩,⟨(R u126 Z3206 126),(R Z7038 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4704,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5690 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6488,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,Z7213,Z3505,Z3505⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5046 u114 114),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1838,(R Z5792 u107 107),Z1838,Z1838⟩,⟨Z2723,(R (R Z6749 u68 68) u80 80),Z2723,Z2723⟩,⟨Z3760,(R (R Z7452 u28 28) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4271 u90 90),(R Z7765 u28 28),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R Z5372 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2081 u120 120),Z6030,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3019 57),(R Z6864 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4508,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1369 91),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2304,(R Z6304 u80 80),Z2304,Z2304⟩,⟨(R u126 Z3293 126),Z7064,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4938 u90 90) u93 93),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1672 1),(R Z5720 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z6544 u28 28),Z2623,Z2623⟩,⟨Z3568,Z7261,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,(R Z5817 u114 114),Z1879,Z1879⟩,⟨Z2771,(R Z6768 u68 68),Z2771,Z2771⟩,⟨Z3830,Z7499,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R Z4311 u90 90),Z88,Z88⟩,⟨Z1123,(R (R Z5397 u90 90) u114 114),Z1123,Z1123⟩,⟨(R Z2161 u34 34),Z6104,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6889,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4582,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1392 91),(R Z5608 u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u62 Z2360 62),Z6352,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z7102,Z3373,Z3373⟩⟩,⟨⟨(R Z650 u93 93),(R Z4985 u114 114),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u98 Z1753 98),(R Z5742 u114 114),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2651,Z6672,Z2651,Z2651⟩,⟨Z3619,(R Z7333 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u20 Z877 20),Z5269,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1922,(R (R Z5847 u56 56) u120 120),Z1922,Z1922⟩,⟨Z2843,(R (R Z6791 u68 68) u80 80),Z2843,Z2843⟩,⟨Z3875,(R Z7529 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4399 u93 93) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5517 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z6168,Z2243,Z2243⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6923,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4650 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1568,(R (R Z5644 u56 56) u120 120),Z1568,Z1568⟩,⟨(R u111 Z2451 111),Z6406,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3446,(R Z7188 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5013,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1797,(R (R Z5771 u56 56) u120 120),Z1797,Z1797⟩,⟨(R u20 Z2670 20),(R Z6731 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3708,(R (R Z7413 u28 28) u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5304 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1984 7),Z5918,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z6809 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4066 u93 93),Z7614,(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4230 u114 114),Z7732,(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),(R Z5355 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2055 u56 56),(R (R Z5990 u28 28) u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2960 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z296,Z4452,Z296,Z296⟩,⟨(R Z1232 u120 120),(R Z5550 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2263,(R Z6236 u80 80),Z2263,Z2263⟩,⟨Z3229,(R Z7043 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4722 u56 56) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1634,(R Z5696 u114 114),Z1634,Z1634⟩,⟨(R u121 Z2548 121),Z6500,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z7223,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5194 u90 90) u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u98 Z1845 98),(R Z5798 u107 107),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2741,(R Z6753 u68 68),Z2741,Z2741⟩,⟨Z3775,(R Z7470 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4279 u90 90) u107 107),Z7787,(R u65 Z33 65)⟩,⟨Z1105,(R Z5378 u90 90),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6048,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),(R Z6869 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4524,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1374 91),(R (R Z5576 u93 93) u114 114),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2319 u47 47),(R Z6316 u80 80),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u126 Z3306 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z606,(R (R Z4943 u90 90) u107 107),Z606,Z606⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5725,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2630,(R Z6568 u28 28),Z2630,Z2630⟩,⟨Z3591,Z7285,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5244 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R (R (R Z5825 u56 56) u114 114) u120 120),Z1894,Z1894⟩,⟨(R u62 Z2781 62),(R Z6774 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,Z7510,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,(R (R Z5404 u90 90) u114 114),Z1127,Z1127⟩,⟨(R u98 Z2171 98),(R Z6112 u80 80),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3114,Z6894,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4599 u107 107) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,(R (R Z5614 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z6366,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3382,(R Z7130 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z654,Z4994,Z654,Z654⟩,⟨(R (R u98 Z1761 98) u114 114),(R (R Z5751 u56 56) u120 120),(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,⟨Z2657,Z6710,Z2657,Z2657⟩,⟨Z3645,Z7341,Z3645,Z3645⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5276,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R (R (R Z5857 u56 56) u114 114) u120 120),Z1928,Z1928⟩,⟨Z2864,(R Z6795 u68 68),Z2864,Z2864⟩,⟨Z3879,Z7557,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z247,(R Z4408 u93 93),Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5530 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2247,Z6178,Z2247,Z2247⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6948,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4663 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1578 u27 27),Z5652,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2465,Z6424,Z2465,Z2465⟩,⟨Z3454,(R Z7193 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5018 u56 56) u120 120),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1816 u107 107),(R (R (R Z5776 u56 56) u114 114) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2680,(R Z6735 u68 68),Z2680,Z2680⟩,⟨Z3715,(R (R Z7424 u28 28) u80 80),Z3715,Z3715⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z5311 u56 56) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1996 7),(R Z5958 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),(R Z6814 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4082,Z7628,Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4259 u90 90) u93 93),(R Z7749 u28 28),(R u65 Z20 65)⟩,⟨(R Z1075 u93 93),(R Z5361 u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2067,(R Z6008 u68 68),Z2067,Z2067⟩,⟨(R u121 Z2964 121),(R (R Z6844 u28 28) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4467,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R (R Z5560 u93 93) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,Z6252,Z2285,Z2285⟩,⟨(R (R Z3235 u47 47) u64 64),Z7051,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4921 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1650,(R (R Z5706 u56 56) u120 120),Z1650,Z1650⟩,⟨(R Z2581 u34 34),Z6512,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3533,(R Z7238 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u12 Z776 12),(R Z5200 u90 90),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u98 Z1855 98),(R (R Z5805 u107 107) u114 114),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2757,(R Z6758 u68 68),Z2757,Z2757⟩,⟨Z3782,(R Z7484 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4291 u90 90) u114 114),Z7828,(R u1 Z40 1)⟩,⟨Z1109,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1109,Z1109⟩,⟨(R u121 Z2119 121),Z6068,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6879 u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z334,(R (R Z4544 u56 56) u120 120),Z334,Z334⟩,⟨(R u91 Z1378 91),(R Z5582 u93 93),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2334 111),(R Z6331 u80 80),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3322,(R Z7078 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z621,(R Z4948 u90 90),Z621,Z621⟩,⟨(R u65 Z1701 65),(R Z5732 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z6596,Z2642,Z2642⟩,⟨Z3596,(R (R Z7297 u28 28) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z851 65),Z5250,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,(R (R Z5836 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u126 Z2806 126),(R (R Z6780 u68 68) u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3861,Z7516,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4379 u93 93),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u7 Z1135 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,(R Z6130 u28 28),Z2198,Z2198⟩,⟨Z3118,Z6900,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z392 1),(R Z4614 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u30 30),Z5625,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 Z2431 111),Z6380,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3388,Z7143,Z3388,Z3388⟩⟩,⟨⟨(R Z675 u30 30),Z5002,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1765,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1765,Z1765⟩,⟨Z2661,(R (R Z6716 u68 68) u80 80),Z2661,Z2661⟩,⟨Z3658,Z7393,Z3658,Z3658⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5284 u107 107),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u98 Z1956 98),(R (R Z5866 u56 56) u120 120),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2869,(R Z6800 u68 68),Z2869,Z2869⟩,⟨Z3883,(R Z7578 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z270,(R Z4420 u93 93),Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R Z5536 u93 93) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2251 12),Z6188,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6976,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R Z4682 u56 56) u114 114) u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1586 91),(R Z5666 u114 114),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6442,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3470,(R Z7200 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1824,(R (R Z5780 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2700,(R Z6739 u68 68),Z2700,Z2700⟩,⟨Z3725,(R Z7439 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z5332 u90 90) u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2013 71),(R Z5964 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R (R Z6819 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4095,(R Z7650 u28 28),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4264 u90 90),(R Z7758 u28 28),(R u65 Z25 65)⟩,⟨Z1082,(R Z5366 u90 90),Z1082,Z1082⟩,⟨(R Z2077 u120 120),(R Z6016 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6851 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4492 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5564 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6292,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u111 Z3256 111),Z7059,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u12 Z555 12),Z4929,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1656 u80 80),(R (R Z5714 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2586 u34 34),Z6526,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3550,(R Z7252 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R Z5207 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1869 u68 68),(R Z5810 u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2766,(R Z6763 u68 68),Z2766,Z2766⟩,⟨Z3806,Z7494,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1115,(R Z5390 u90 90),Z1115,Z1115⟩,⟨Z2136,Z6084,Z2136,Z2136⟩,⟨Z3071,Z6885,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R Z4566 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1388 91),(R Z5586 u93 93),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u62 Z2351 62),(R Z6336 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,(R Z7085 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z632,(R Z4968 u93 93),Z632,Z632⟩,⟨(R u98 Z1740 98),(R Z5738 u114 114),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2646,Z6638,Z2646,Z2646⟩,⟨Z3611,Z7318,Z3611,Z3611⟩⟩,⟨⟨Z859,(R (R Z5265 u56 56) u120 120),Z859,Z859⟩,⟨Z1914,(R Z5841 u114 114),Z1914,Z1914⟩,⟨Z2825,(R (R Z6784 u68 68) u80 80),Z2825,Z2825⟩,⟨Z3866,Z7521,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4391 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2212 u47 47),Z6152,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3123,Z6906,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z415 65),(R Z4627 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),Z5634,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u111 Z2443 111),Z6394,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3433,Z7163,Z3433,Z3433⟩⟩,⟨⟨Z683,(R Z5006 u114 114),Z683,Z683⟩,⟨Z1787,(R (R Z5765 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2665,(R Z6720 u68 68),Z2665,Z2665⟩,⟨Z3689,(R Z7406 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z5295 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u98 Z1969 98),(R (R Z5872 u56 56) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2875 u120 120),(R Z6805 u68 68),(R Z2875 u120 120),(R Z2875 u120 120)⟩,⟨Z4054,Z7586,Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z287,Z4430,Z287,Z287⟩,⟨(R u20 Z1193 20),(R Z5541 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u12 Z2255 12),(R Z6196 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3200 126),Z7016,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4688 u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1598 91),(R Z5678 u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u111 Z2488 111),Z6460,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3475,Z7204,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z742 71),(R Z5036 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,(R (R Z5786 u56 56) u120 120),Z1828,Z1828⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6744 u68 68),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3741,(R (R Z7447 u28 28) u80 80),Z3741,Z3741⟩⟩,⟨⟨Z1025,(R (R Z5339 u90 90) u93 93),Z1025,Z1025⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5974 u68 68),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2952 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4114,(R Z7690 u28 28),Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4215,Z7716,(R u1 Z12 1)⟩,⟨Z1049,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1049,Z1049⟩,⟨Z2052,(R Z5984 u68 68),Z2052,Z2052⟩,⟨(R u121 Z2957 121),(R Z6835 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z293,(R Z4446 u114 114),Z293,Z293⟩,⟨(R Z1229 u84 84),(R Z5547 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2260 12),Z6220,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3208 126),Z7039,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,Z4708,Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6492,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3509,Z7216,Z3509,Z3509⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5051 u56 56) u120 120),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1839 u34 34),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2732,(R Z6750 u68 68),Z2732,Z2732⟩,⟨Z3762,(R Z7457 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4274 u90 90),(R Z7768 u28 28),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R (R Z5373 u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2082 u120 120),Z6032,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6865 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4515,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1370 91),(R (R Z5573 u93 93) u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2313,(R Z6308 u80 80),Z2313,Z2313⟩,⟨(R u126 Z3294 126),(R Z7068 u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z4939 u90 90),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R u1 Z1674 1),(R Z5721 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2625,(R Z6548 u28 28),Z2625,Z2625⟩,⟨Z3569,Z7273,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z828 1),(R Z5233 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1885,Z5819,Z1885,Z1885⟩,⟨Z2772,(R (R Z6769 u28 28) u68 68),Z2772,Z2772⟩,⟨Z3833,Z7500,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4312 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,(R Z5398 u90 90),Z1124,Z1124⟩,⟨(R Z2162 u34 34),Z6107,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3102,Z6890,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z343 7),Z4587,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1393 91),Z5609,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u62 Z2362 62),Z6358,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),Z4987,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u98 Z1756 98),(R (R Z5744 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2652,Z6682,Z2652,Z2652⟩,⟨Z3620,Z7334,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z878 20),(R Z5271 u114 114),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1923,(R (R Z5850 u56 56) u120 120),Z1923,Z1923⟩,⟨(R Z2848 u56 56),(R (R Z6792 u68 68) u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3876,Z7547,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4400 u93 93) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,Z6172,Z2244,Z2244⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6926,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4651 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1569,(R (R Z5647 u56 56) u120 120),Z1569,Z1569⟩,⟨(R u111 (R Z2452 u107 107) 111),Z6408,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3447,(R Z7189 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5015 u114 114),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1813 u107 107),Z5772,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2674,(R Z6732 u68 68),Z2674,Z2674⟩,⟨Z3710,(R Z7418 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z974 20),Z5306,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1987 7),Z5930,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z6811 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4067 u93 93),Z7616,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4243 u56 56) u120 120),(R Z7734 u28 28),(R u1 Z17 1)⟩,⟨Z1072,(R Z5356 u90 90),Z1072,Z1072⟩,⟨Z2057,(R (R Z5992 u28 28) u68 68),Z2057,Z2057⟩,⟨(R u121 Z2961 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z297,(R (R Z4458 u56 56) u120 120),Z297,Z297⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5553 u93 93) u107 107) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2279,Z6240,Z2279,Z2279⟩,⟨(R (R Z3232 u47 47) u64 64),Z7046,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4723 u56 56) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1637,(R (R Z5699 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u121 Z2550 121),Z6506,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3522,Z7227,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z771 12),(R Z5195 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u98 Z1846 98),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2744,(R (R Z6754 u28 28) u68 68),Z2744,Z2744⟩,⟨Z3776,(R Z7472 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4283 u90 90),Z7792,(R u65 Z34 65)⟩,⟨Z1106,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1106,Z1106⟩,⟨(R u57 Z2095 57),Z6052,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z6870 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4527,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1375 91),(R Z5577 u93 93),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2320,(R Z6324 u80 80),Z2320,Z2320⟩,⟨(R Z3315 u120 120),(R Z7073 u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z609,(R Z4944 u90 90),Z609,Z609⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5726 u114 114),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2632,Z6576,Z2632,Z2632⟩,⟨Z3593,Z7288,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z845 65),Z5245,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,(R (R Z5829 u56 56) u120 120),Z1895,Z1895⟩,⟨(R u62 Z2789 62),(R Z6775 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3858,(R Z7512 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4374 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z1128,Z1128⟩,⟨(R u98 Z2177 98),Z6114,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3115,Z6895,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1464,(R Z5617 u107 107),Z1464,Z1464⟩,⟨(R u62 Z2368 62),Z6374,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3384,(R Z7132 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z657,(R (R Z4999 u56 56) u120 120),Z657,Z657⟩,⟨(R (R u98 Z1762 98) u114 114),(R Z5754 u107 107),(R (R u98 Z1762 98) u114 114),(R (R u98 Z1762 98) u114 114)⟩,⟨Z2658,Z6712,Z2658,Z2658⟩,⟨Z3651,Z7342,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5278 u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1949 u34 34),(R (R (R Z5860 u56 56) u114 114) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2865,(R (R Z6796 u28 28) u68 68),Z2865,Z2865⟩,⟨Z3880,Z7559,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4411 u56 56) u93 93) u120 120),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5532 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,Z6180,Z2248,Z2248⟩,⟨(R u62 Z3181 62),Z6953,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z440,Z4671,Z440,Z440⟩,⟨(R Z1579 u27 27),(R Z5654 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2467,Z6428,Z2467,Z2467⟩,⟨Z3456,(R Z7195 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z705,Z5019,Z705,Z705⟩,⟨(R Z1817 u107 107),(R Z5777 u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u20 Z2681 20),(R Z6736 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3716,(R Z7428 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z5327 u90 90) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2007 71),(R Z5959 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2944 57),(R Z6816 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4083,Z7632,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4260 u90 90) u93 93),(R Z7750 u28 28),(R u65 Z21 65)⟩,⟨Z1076,(R Z5363 u90 90),Z1076,Z1076⟩,⟨Z2069,(R Z6010 u68 68),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6846 u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4478 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5561 u93 93),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2289 u107 107),(R Z6256 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3237 u47 47),Z7055,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u12 Z550 12),Z4924,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1653 u80 80),Z5709,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2582,Z6514,Z2582,Z2582⟩,⟨Z3534,Z7241,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z777 12),(R Z5201 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u98 Z1856 98),(R (R Z5806 u107 107) u114 114),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2758,(R Z6759 u68 68),Z2758,Z2758⟩,⟨Z3783,(R Z7485 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4294 u90 90),Z7838,(R u1 Z41 1)⟩,⟨Z1112,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1112,Z1112⟩,⟨(R u121 Z2126 121),Z6074,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),(R Z6880 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4546,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1379 91),(R Z5583 u93 93),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2336 111),(R Z6332 u80 80),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3325,(R Z7080 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z623,(R (R (R Z4949 u56 56) u90 90) u120 120),Z623,Z623⟩,⟨(R u65 Z1703 65),Z5733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z6600,Z2643,Z2643⟩,⟨Z3606,(R Z7298 u80 80),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z853 65),Z5251,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1900,(R Z5838 u114 114),Z1900,Z1900⟩,⟨(R u126 Z2807 126),(R (R Z6781 u68 68) u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3862,Z7517,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4382 u93 93),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1137 7),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,(R Z6131 u28 28),Z2204,Z2204⟩,⟨Z3119,Z6903,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z398 1),(R Z4618 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),(R Z5626 u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2435 111),Z6382,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3390,Z7153,Z3390,Z3390⟩⟩,⟨⟨(R Z676 u30 30),(R Z5003 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1767,(R Z5759 u107 107),Z1767,Z1767⟩,⟨Z2662,(R Z6717 u68 68),Z2662,Z2662⟩,⟨Z3663,(R Z7398 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5286 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u98 Z1957 98),(R (R Z5867 u56 56) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2872 u120 120),(R Z6801 u68 68),(R Z2872 u120 120),(R Z2872 u120 120)⟩,⟨Z3885,Z7581,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z271,Z4422,Z271,Z271⟩,⟨(R u71 Z1174 71),(R Z5537 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2252 12),Z6190,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3195 126),Z6978,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z459,(R (R (R Z4683 u56 56) u114 114) u120 120),Z459,Z459⟩,⟨Z1588,(R (R Z5669 u56 56) u120 120),Z1588,Z1588⟩,⟨(R (R Z2477 u47 47) u64 64),Z6448,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3471,(R Z7201 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),Z5029,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,(R (R Z5783 u56 56) u120 120),Z1825,Z1825⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6741 u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3733,(R Z7440 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5334 u90 90) u93 93) u114 114),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u71 Z2016 71),(R Z5968 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2948 57),(R Z6823 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4098 u114 114),Z7673,(R Z4098 u114 114),(R Z4098 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4266 u90 90),(R Z7759 u28 28),(R u65 Z26 65)⟩,⟨Z1083,(R (R Z5367 u90 90) u114 114),Z1083,Z1083⟩,⟨Z2078,(R Z6022 u68 68),Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6852 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4494,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1312 u28 28),(R Z5565 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6294 u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u111 Z3257 111),Z7061,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u12 Z557 12),Z4930,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1657 u80 80),Z5715,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2613,Z6530,Z2613,Z2613⟩,⟨Z3563,(R Z7253 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),(R Z5225 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1871,Z1871⟩,⟨Z2767,(R (R Z6764 u68 68) u80 80),Z2767,Z2767⟩,⟨Z3809,Z7495,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R (R Z5391 u90 90) u114 114),Z1118,Z1118⟩,⟨(R Z2157 u34 34),Z6100,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z3092 u64 64),(R Z6886 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4567 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1389 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u62 Z2354 62),(R Z6342 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,Z7090,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4973 u93 93) u114 114),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u98 Z1743 98),(R Z5739 u114 114),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2647,Z6646,Z2647,Z2647⟩,⟨Z3613,Z7320,Z3613,Z3613⟩⟩,⟨⟨Z864,Z5266,Z864,Z864⟩,⟨Z1919,(R Z5842 u114 114),Z1919,Z1919⟩,⟨Z2836,(R (R Z6786 u68 68) u80 80),Z2836,Z2836⟩,⟨Z3868,(R Z7524 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5509 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,Z6154,Z2213,Z2213⟩,⟨Z3124,Z6915,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z418 65),Z4636,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5635 u56 56) u120 120),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z6398,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3434,Z7165,Z3434,Z3434⟩⟩,⟨⟨Z684,Z5007,Z684,Z684⟩,⟨Z1788,Z5766,Z1788,Z1788⟩,⟨Z2666,(R Z6725 u68 68),Z2666,Z2666⟩,⟨Z3690,(R Z7407 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1974 u110 110),Z5878,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2876 u120 120),(R Z6806 u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z4056,(R Z7593 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z288,Z4431,Z288,Z288⟩,⟨(R u20 Z1199 20),(R Z5543 u93 93),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2256,Z6200,Z2256,Z2256⟩,⟨(R u126 Z3201 126),Z7026,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4690 u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1603 u93 93),(R Z5679 u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6468,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3500,(R Z7205 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),Z5038,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,(R (R Z5787 u56 56) u120 120),Z1835,Z1835⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6746 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3756,(R (R Z7448 u28 28) u80 80),Z3756,Z3756⟩⟩,⟨⟨Z1032,(R Z5340 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z5976 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),(R Z6830 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4190 u90 90),(R Z7691 u28 28),(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4219 u107 107),Z7723,(R u1 Z13 1)⟩,⟨Z1053,(R Z5352 u90 90),Z1053,Z1053⟩,⟨(R Z2053 u56 56),(R Z5986 u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2958 121),(R Z6837 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z294,(R Z4448 u114 114),Z294,Z294⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5548 u56 56) u93 93) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u12 Z2261 12),Z6226,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7040,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4711 u56 56) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5693 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R Z6494 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3510,(R Z7217 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5054 u56 56) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1842 u34 34),(R Z5794 u107 107),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2735,(R Z6751 u68 68),Z2735,Z2735⟩,⟨Z3763,(R Z7459 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4275 u90 90),Z7777,(R u65 Z31 65)⟩,⟨Z1103,(R Z5374 u90 90),Z1103,Z1103⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z6867 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4520 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1372 91),(R (R (R (R Z5574 u56 56) u93 93) u114 114) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2316 u47 47),(R (R Z6310 u28 28) u80 80),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u126 Z3302 126),(R Z7069 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4941 u90 90),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2626,(R Z6552 u28 28),Z2626,Z2626⟩,⟨Z3570,Z7274,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z830 1),Z5240,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1888,(R (R Z5820 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u62 Z2777 62),(R Z6770 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3837,Z7501,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4370 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1125,Z1125⟩,⟨(R u98 Z2164 98),Z6108,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3104,(R Z6891 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z344 7),(R Z4594 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1427 91),Z5610,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2364 62),Z6359,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3378,(R Z7118 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z652,(R (R Z4988 u56 56) u120 120),Z652,Z652⟩,⟨(R (R u98 Z1759 98) u114 114),(R (R Z5747 u56 56) u120 120),(R (R u98 Z1759 98) u114 114),(R (R u98 Z1759 98) u114 114)⟩,⟨Z2655,Z6688,Z2655,Z2655⟩,⟨Z3642,Z7336,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5274 u56 56) u120 120),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1924,(R (R Z5851 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2862,(R Z6793 u68 68),Z2862,Z2862⟩,⟨Z3877,Z7548,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4404 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5519 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,(R Z6174 u80 80),Z2245,Z2245⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6936 u28 28) u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4654,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1574 u27 27),(R (R Z5650 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u111 (R Z2453 u107 107) 111),(R Z6412 u28 28),(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3451,(R Z7191 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5016,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1814,(R Z5774 u114 114),Z1814,Z1814⟩,⟨(R u20 Z2675 20),(R (R Z6733 u68 68) u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3712,(R Z7419 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5307 u56 56) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1990 7),(R Z5956 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R Z6812 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4071,Z7623,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4244 u56 56) u120 120),(R Z7737 u28 28),(R u1 Z18 1)⟩,⟨(R Z1073 u93 93),(R Z5358 u90 90),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2058,(R Z5996 u68 68),Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z298,(R (R Z4459 u56 56) u120 120),Z298,Z298⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2280,Z6244,Z2280,Z2280⟩,⟨(R Z3233 u64 64),Z7048,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4724 u56 56) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1641,(R (R Z5702 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u121 Z2551 121),Z6508,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,Z7232,Z3524,Z3524⟩⟩,⟨⟨Z774,(R Z5198 u90 90),Z774,Z774⟩,⟨(R u98 Z1847 98),(R Z5800 u107 107),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2749,(R Z6755 u68 68),Z2749,Z2749⟩,⟨Z3778,(R Z7479 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4286 u90 90),Z7823,(R u1 Z36 1)⟩,⟨Z1107,(R Z5380 u90 90),Z1107,Z1107⟩,⟨(R u121 Z2115 121),Z6056,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),(R Z6874 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4528,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1376 91),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2321 u47 47),(R Z6328 u80 80),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3319,(R Z7075 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z615,(R Z4945 u90 90),Z615,Z615⟩,⟨(R u65 Z1698 65),(R (R Z5729 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,Z6580,Z2633,Z2633⟩,⟨Z3594,Z7289,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R (R Z5832 u56 56) u120 120),Z1897,Z1897⟩,⟨(R u62 Z2790 62),(R Z6777 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,Z7513,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4376 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5406 u90 90) u114 114),Z1129,Z1129⟩,⟨(R Z2185 u110 110),Z6118,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3116,Z6896,Z3116,Z3116⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R (R Z4611 u56 56) u107 107) u120 120),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1469 u30 30),(R (R Z5619 u107 107) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2429 111),Z6376,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3385,(R Z7133 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z663,Z5000,Z663,Z663⟩,⟨(R (R u98 Z1763 98) u114 114),(R (R Z5755 u107 107) u114 114),(R (R u98 Z1763 98) u114 114),(R (R u98 Z1763 98) u114 114)⟩,⟨Z2659,(R Z6713 u68 68),Z2659,Z2659⟩,⟨Z3653,Z7347,Z3653,Z3653⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5279 u107 107) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u98 Z1951 98),(R (R (R Z5861 u56 56) u114 114) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2866,(R Z6797 u68 68),Z2866,Z2866⟩,⟨Z3881,Z7562,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z268,(R (R (R Z4412 u56 56) u93 93) u120 120),Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5534 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2249 12),Z6182,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u62 Z3182 62),Z6955,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4676 u114 114),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1584 91),(R (R Z5660 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2469,Z6432,Z2469,Z2469⟩,⟨Z3458,(R Z7197 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),Z5020,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z5778 u114 114),Z1818,Z1818⟩,⟨(R u20 Z2682 20),(R Z6737 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3718,(R Z7433 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u20 Z983 20),(R (R Z5329 u90 90) u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2010 71),(R Z5960 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R Z6817 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4087 u107 107),Z7639,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4262 u90 90),(R Z7752 u28 28),(R u65 Z22 65)⟩,⟨Z1077,(R (R Z5364 u90 90) u107 107),Z1077,Z1077⟩,⟨Z2071,(R Z6012 u68 68),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6849 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4480 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5562 u93 93),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6268,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u111 Z3245 111),Z7057,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u12 Z551 12),Z4925,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1654,(R Z5711 u114 114),Z1654,Z1654⟩,⟨(R Z2584 u34 34),Z6516,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3545,Z7243,Z3545,Z3545⟩⟩,⟨⟨Z782,(R (R (R Z5205 u56 56) u90 90) u120 120),Z782,Z782⟩,⟨(R u98 Z1858 98),(R Z5807 u107 107),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2761,(R Z6760 u68 68),Z2761,Z2761⟩,⟨Z3801,Z7490,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4296 u90 90),Z7844,(R u65 Z66 65)⟩,⟨Z1113,(R (R Z5388 u90 90) u107 107),Z1113,Z1113⟩,⟨(R u121 Z2128 121),Z6076,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6883 u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4559,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1381 91),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2339,(R Z6334 u80 80),Z2339,Z2339⟩,⟨Z3326,Z7082,Z3326,Z3326⟩⟩,⟨⟨Z625,(R Z4950 u90 90),Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R Z5735 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,Z6632,Z2644,Z2644⟩,⟨Z3608,Z7309,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5255 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,(R Z5839 u114 114),Z1903,Z1903⟩,⟨(R u126 Z2818 126),(R (R Z6782 u68 68) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3863,Z7518,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4383 u93 93),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1139 7),(R Z5413 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2209,(R Z6132 u28 28),Z2209,Z2209⟩,⟨Z3120,Z6904,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z401 1),Z4623,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u126 Z1541 126),(R (R Z5629 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u111 Z2437 111),Z6384,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3425,Z7156,Z3425,Z3425⟩⟩,⟨⟨(R Z677 u30 30),Z5004,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1770,(R Z5762 u114 114),Z1770,Z1770⟩,⟨Z2663,(R Z6718 u68 68),Z2663,Z2663⟩,⟨Z3670,(R Z7400 u80 80),Z3670,Z3670⟩⟩,⟨⟨Z917,(R (R Z5289 u56 56) u120 120),Z917,Z917⟩,⟨(R u98 Z1962 98),(R (R Z5869 u56 56) u120 120),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2873 u120 120),(R Z6802 u68 68),(R Z2873 u120 120),(R Z2873 u120 120)⟩,⟨Z3886,Z7582,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z284,Z4426,Z284,Z284⟩,⟨(R u71 Z1175 71),(R Z5538 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2253,Z6192,Z2253,Z2253⟩,⟨(R u126 Z3197 126),Z6986,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z473,(R (R (R Z4684 u56 56) u114 114) u120 120),Z473,Z473⟩,⟨Z1589,(R Z5673 u107 107),Z1589,Z1589⟩,⟨(R Z2480 u64 64),Z6452,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3472,Z7202,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R Z5030 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1826,Z5784,Z1826,Z1826⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6742 u68 68),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3735,(R Z7442 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5970 u68 68) u80 80),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2949 121),(R Z6825 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4111 u56 56) u120 120),Z7674,(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4268 u90 90),(R Z7761 u28 28),(R u65 Z27 65)⟩,⟨Z1088,(R Z5368 u90 90),Z1088,Z1088⟩,⟨(R Z2079 u120 120),(R Z6024 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6854 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4502 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5566 u93 93) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2294 u76 76),(R Z6296 u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3259,Z7062,Z3259,Z3259⟩⟩,⟨⟨(R u12 Z559 12),(R Z4931 u114 114),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1658 u80 80),(R Z5718 u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2619,Z6532,Z2619,Z2619⟩,⟨Z3564,(R Z7255 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),(R Z5227 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1873,Z1873⟩,⟨Z2769,(R Z6765 u68 68),Z2769,Z2769⟩,⟨Z3823,Z7496,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4306 u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1119,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1119,Z1119⟩,⟨Z2159,Z6102,Z2159,Z2159⟩,⟨(R (R Z3093 u28 28) u64 64),Z6887,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4570,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1390 91),(R Z5602 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u62 Z2356 62),(R Z6348 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,Z7096,Z3341,Z3341⟩⟩,⟨⟨Z647,(R (R (R Z4976 u56 56) u93 93) u120 120),Z647,Z647⟩,⟨(R u98 Z1749 98),(R (R (R Z5740 u56 56) u114 114) u120 120),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2648,Z6652,Z2648,Z2648⟩,⟨Z3615,Z7326,Z3615,Z3615⟩⟩,⟨⟨(R u20 Z866 20),Z5267,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1920,Z5843,Z1920,Z1920⟩,⟨Z2839,(R (R Z6788 u68 68) u80 80),Z2839,Z2839⟩,⟨Z3873,(R Z7526 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4396 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5510 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2214 u47 47),Z6162,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6920,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4637 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R Z5638 u114 114),Z1553,Z1553⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6400,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3437,Z7168,Z3437,Z3437⟩⟩,⟨⟨Z686,(R (R Z5009 u56 56) u120 120),Z686,Z686⟩,⟨Z1790,(R Z5768 u114 114),Z1790,Z1790⟩,⟨Z2668,(R Z6727 u68 68),Z2668,Z2668⟩,⟨Z3696,(R Z7409 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R Z966 u84 84),(R Z5301 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z5898,Z1977,Z1977⟩,⟨Z2877,(R Z6807 u68 68),Z2877,Z2877⟩,⟨(R Z4058 u90 90),(R Z7595 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨Z289,(R Z4434 u107 107),Z289,Z289⟩,⟨(R Z1206 u56 56),(R Z5544 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u12 Z2257 12),Z6208,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3203 126),Z7032,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4692 u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1606,(R (R Z5684 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2507,Z6472,Z2507,Z2507⟩,⟨Z3501,Z7210,Z3501,Z3501⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5039 u56 56) u120 120),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1836,(R Z5789 u107 107),Z1836,Z1836⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6747 u68 68),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3758,(R (R Z7449 u28 28) u80 80),Z3758,Z3758⟩⟩,⟨⟨Z1044,(R Z5341 u90 90),Z1044,Z1044⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5978 u68 68),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2954 121),(R Z6832 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4198 u93 93),(R Z7692 u28 28),(R Z4198 u93 93),(R Z4198 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4223,Z7728,(R u1 Z15 1)⟩,⟨Z1056,(R (R Z5354 u90 90) u107 107),Z1056,Z1056⟩,⟨(R Z2054 u56 56),(R Z5988 u68 68),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2959 121),(R Z6838 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z295,Z4450,Z295,Z295⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5549 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u12 Z2262 12),Z6232,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3211,Z7042,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4712 u56 56) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1633,(R (R (R Z5695 u56 56) u114 114) u120 120),Z1633,Z1633⟩,⟨(R u121 Z2547 121),Z6498,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3512,Z7222,Z3512,Z3512⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5055 u56 56) u120 120),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1844 u34 34),(R Z5795 u107 107),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2740,(R Z6752 u68 68),Z2740,Z2740⟩,⟨Z3764,(R Z7469 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4278 u90 90) u107 107),Z7778,(R u65 Z32 65)⟩,⟨Z1104,(R (R Z5376 u90 90) u114 114),Z1104,Z1104⟩,⟨(R u57 Z2086 57),(R Z6044 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),(R Z6868 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4523,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1373 91),(R (R Z5575 u93 93) u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2318 u47 47),(R (R Z6312 u28 28) u80 80),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u126 Z3303 126),(R Z7071 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R Z4942 u90 90),Z599,Z599⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5724 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2629,(R Z6555 u28 28),Z2629,Z2629⟩,⟨Z3589,Z7283,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z840 65),(R Z5241 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5821,Z1893,Z1893⟩,⟨(R u62 Z2780 62),(R Z6772 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3841,Z7508,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R Z5402 u90 90),Z1126,Z1126⟩,⟨Z2166,(R Z6110 u80 80),Z2166,Z2166⟩,⟨Z3106,Z6892,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4598 u107 107) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5611 u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2365 62),(R Z6362 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3380,Z7126,Z3380,Z3380⟩⟩,⟨⟨Z653,(R Z4993 u107 107),Z653,Z653⟩,⟨(R u98 Z1760 98),(R (R Z5750 u56 56) u120 120),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2656,Z6694,Z2656,Z2656⟩,⟨Z3644,Z7337,Z3644,Z3644⟩⟩,⟨⟨Z882,Z5275,Z882,Z882⟩,⟨Z1927,(R (R (R Z5854 u56 56) u114 114) u120 120),Z1927,Z1927⟩,⟨Z2863,(R Z6794 u68 68),Z2863,Z2863⟩,⟨Z3878,Z7550,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4405 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2246 12),(R Z6176 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6937 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4662 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1577,(R (R Z5651 u56 56) u120 120),Z1577,Z1577⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3452,(R (R Z7192 u28 28) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z703 u110 110),Z5017,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1815 u107 107),(R Z5775 u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2676 20),(R Z6734 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3713,(R Z7421 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u20 Z977 20),(R (R Z5310 u56 56) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1993 7),(R Z5957 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),(R Z6813 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4073,Z7625,Z4073,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4258 u90 90) u93 93),(R Z7739 u28 28),(R u65 Z19 65)⟩,⟨(R Z1074 u93 93),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2061,(R Z6004 u68 68),Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R (R Z6843 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4462,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R Z5559 u93 93),Z1235,Z1235⟩,⟨Z2282,Z6248,Z2282,Z2282⟩,⟨(R (R Z3234 u47 47) u64 64),Z7049,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4727 u56 56) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1643,(R (R Z5705 u56 56) u120 120),Z1643,Z1643⟩,⟨(R Z2556 u114 114),Z6510,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3531,Z7237,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5199 u90 90) u107 107),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1852,(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),Z1852,Z1852⟩,⟨Z2751,(R Z6757 u68 68),Z2751,Z2751⟩,⟨Z3780,(R Z7481 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4290 u90 90) u114 114),Z7825,(R u1 Z38 1)⟩,⟨Z1108,(R Z5381 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6058,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),(R Z6876 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4543 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1377 91),(R (R (R Z5581 u56 56) u93 93) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2332 111),(R Z6329 u80 80),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3320,(R Z7077 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z620,(R (R Z4946 u90 90) u114 114),Z620,Z620⟩,⟨(R u65 Z1700 65),Z5730,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z6584,Z2640,Z2640⟩,⟨Z3595,(R Z7295 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z849 65),(R Z5249 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,(R (R Z5835 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u62 Z2792 62),(R (R Z6779 u68 68) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3860,Z7515,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4378 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5407 u90 90) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2191,Z6126,Z2191,Z2191⟩,⟨Z3117,Z6899,Z3117,Z3117⟩⟩,⟨⟨Z387,(R (R (R Z4612 u56 56) u107 107) u120 120),Z387,Z387⟩,⟨(R Z1470 u30 30),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2430 111),Z6378,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3386,(R Z7135 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z667,Z5001,Z667,Z667⟩,⟨(R (R u98 Z1764 98) u114 114),(R Z5757 u107 107),(R (R u98 Z1764 98) u114 114),(R (R u98 Z1764 98) u114 114)⟩,⟨Z2660,(R Z6714 u68 68),Z2660,Z2660⟩,⟨Z3656,(R Z7360 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1954,(R (R Z5863 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2868,(R Z6799 u68 68),Z2868,Z2868⟩,⟨Z3882,Z7566,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z269,(R Z4414 u93 93),Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z5535 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,Z6184,Z2250,Z2250⟩,⟨(R u62 Z3191 62),Z6965,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z4681 u56 56) u114 114) u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1585 91),Z5665,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2472,Z6434,Z2472,Z2472⟩,⟨Z3469,(R Z7198 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5023 u107 107) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,Z5779,Z1823,Z1823⟩,⟨(R u20 Z2686 20),(R (R Z6738 u28 28) u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3722,(R (R Z7434 u28 28) u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u20 Z986 20),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5962 u68 68),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2946 57),(R Z6818 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4091,(R Z7648 u28 28),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4263 u90 90),(R Z7755 u28 28),(R u65 Z23 65)⟩,⟨Z1079,(R Z5365 u90 90),Z1079,Z1079⟩,⟨Z2074,(R Z6014 u68 68),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6850 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4486,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5563 u56 56) u93 93) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6272,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u111 Z3254 111),(R Z7058 u28 28),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u12 Z553 12),Z4927,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1655 u80 80),Z5712,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2585 u34 34),Z6518,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3547,Z7244,Z3547,Z3547⟩⟩,⟨⟨Z811,(R Z5206 u90 90),Z811,Z811⟩,⟨Z1861,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1861,Z1861⟩,⟨Z2764,(R Z6762 u68 68),Z2764,Z2764⟩,⟨Z3805,(R Z7491 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7851,(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5389 u90 90) u107 107),Z1114,Z1114⟩,⟨(R Z2131 u107 107),Z6080,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6884,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1384 91),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2346 u110 110),(R Z6335 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3328,Z7084,Z3328,Z3328⟩⟩,⟨⟨Z629,(R Z4951 u90 90),Z629,Z629⟩,⟨(R u98 Z1739 98),Z5737,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2645,Z6636,Z2645,Z2645⟩,⟨Z3610,Z7314,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),Z5256,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,(R (R (R Z5840 u56 56) u114 114) u120 120),Z1905,Z1905⟩,⟨(R (R Z2821 u114 114) u120 120),(R (R (R Z6783 u28 28) u68 68) u80 80),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3864,Z7520,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4387 u93 93) u107 107),Z194,Z194⟩,⟨(R u7 Z1141 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2210 u47 47),Z6144,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3121,Z6905,Z3121,Z3121⟩⟩,⟨⟨(R u1 Z402 1),Z4624,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1542 126),(R Z5632 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u111 Z2441 111),Z6386,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3427,Z7161,Z3427,Z3427⟩⟩,⟨⟨(R Z678 u30 30),Z5005,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1773,Z5764,Z1773,Z1773⟩,⟨Z2664,(R Z6719 u68 68),Z2664,Z2664⟩,⟨Z3677,(R (R Z7401 u28 28) u80 80),Z3677,Z3677⟩⟩,⟨⟨(R Z943 u27 27),(R Z5292 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u98 Z1963 98),(R (R Z5870 u56 56) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2874 u120 120),(R Z6804 u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z3939 u107 107),Z7584,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z286,Z4427,Z286,Z286⟩,⟨Z1182,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1182,Z1182⟩,⟨Z2254,(R Z6194 u28 28),Z2254,Z2254⟩,⟨(R u126 Z3199 126),Z6988,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z484,(R Z4686 u114 114),Z484,Z484⟩,⟨(R u91 Z1597 91),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u111 Z2485 111),(R Z6456 u28 28),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3473,Z7203,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5033 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,Z5785,Z1827,Z1827⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6743 u68 68),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3739,(R (R Z7446 u28 28) u80 80),Z3739,Z3739⟩⟩,⟨⟨Z1023,(R (R Z5338 u90 90) u93 93),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R (R Z5972 u68 68) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R Z6828 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4113,Z7683,Z4113,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4270 u90 90),(R Z7764 u28 28),(R u65 Z28 65)⟩,⟨Z1095,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1095,Z1095⟩,⟨(R Z2080 u120 120),(R Z6028 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3018,(R Z6863 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),Z4506,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1368 91),(R Z5567 u93 93),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2295,(R Z6300 u80 80),Z2295,Z2295⟩,⟨(R u126 Z3291 126),Z7063,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4934 u56 56) u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1659,(R (R Z5719 u107 107) u114 114),Z1659,Z1659⟩,⟨Z2620,(R Z6536 u28 28),Z2620,Z2620⟩,⟨Z3566,(R Z7256 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5229 u93 93) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1876,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1876,Z1876⟩,⟨Z2770,(R Z6766 u68 68),Z2770,Z2770⟩,⟨Z3824,Z7497,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4310 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1121,(R Z5395 u90 90),Z1121,Z1121⟩,⟨(R Z2160 u34 34),Z6103,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6888,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4579 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1391 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u62 Z2358 62),Z6350,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z649 u93 93),Z4983,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u98 Z1751 98),(R Z5741 u114 114),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2649,Z6656,Z2649,Z2649⟩,⟨Z3616,Z7332,Z3616,Z3616⟩⟩,⟨⟨(R u20 Z875 20),(R Z5268 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1921,(R (R Z5844 u56 56) u120 120),Z1921,Z1921⟩,⟨Z2842,(R (R Z6789 u68 68) u80 80),Z2842,Z2842⟩,⟨Z3874,(R Z7527 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4398 u93 93) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5515 u93 93) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z6164,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4640 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1557,Z1557⟩,⟨(R u111 (R Z2450 u107 107) 111),Z6404,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3443,Z7184,Z3443,Z3443⟩⟩,⟨⟨Z695,Z5010,Z695,Z695⟩,⟨Z1791,Z5770,Z1791,Z1791⟩,⟨Z2669,(R Z6729 u68 68),Z2669,Z2669⟩,⟨Z3707,(R Z7412 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z971 20),(R Z5302 u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1981 7),Z5902,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4059 u90 90),Z7613,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z290,Z4439,Z290,Z290⟩,⟨Z1210,(R (R Z5545 u93 93) u114 114),Z1210,Z1210⟩,⟨(R u12 Z2258 12),Z6212,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3204 126),Z7037,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4699 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1614,(R Z5687 u114 114),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6476,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,Z7211,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5044 u56 56) u114 114) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,(R (R Z5790 u107 107) u114 114),Z1837,Z1837⟩,⟨Z2719,(R Z6748 u68 68),Z2719,Z2719⟩,⟨Z3759,(R (R Z7451 u28 28) u80 80),Z3759,Z3759⟩⟩,⟨⟨Z1046,(R (R Z5343 u90 90) u107 107),Z1046,Z1046⟩,⟨Z2030,(R Z5980 u68 68),Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z6833 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4199 u93 93),(R Z7693 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30689 ok30689)
