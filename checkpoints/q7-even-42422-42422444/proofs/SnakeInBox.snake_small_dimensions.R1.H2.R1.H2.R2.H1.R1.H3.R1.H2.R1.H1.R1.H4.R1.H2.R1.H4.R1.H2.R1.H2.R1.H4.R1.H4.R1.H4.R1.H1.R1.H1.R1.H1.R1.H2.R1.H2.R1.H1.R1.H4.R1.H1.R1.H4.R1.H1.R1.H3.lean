import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s21484 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1130496974353940492) (lf 90117) (lf 90117)) (lf 303113) (lf 123709085524113) (lf 3375413)) (node (node (lf 1663115) (lf 1103478676869480486) (lf 1663115) (lf 1663115)) (lf 3691421747) (lf 14832738461) (lf 3416479)) (node (node (lf 12013756563) (lf 693629111553441800) (lf 12013756563) (lf 12013756563)) (lf 12819341497) (lf 15906676909) (lf 1117009266290098204)) (node (node (lf 990878240020267148) (lf 6051225692985136201750) (lf 990878240020267148) (lf 990878240020267148)) (lf 936859236700815496) (lf 1941725) (lf 126456320311354))) (node (node (node (lf 1138823) (lf 1130507970007253012) (lf 1138823) (lf 1138823)) (lf 837764100167843978) (lf 12544308436063486623764) (lf 3309887)) (node (node (lf 7527046286980976582794) (lf 1130525563669954602) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 101717107957927) (lf 1585320401457250336) (lf 981879282806915079)) (node (node (lf 1252030385236402182) (lf 666609712812425228) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 13356277955) (lf 811091) (lf 1117009267363840044)) (node (node (lf 10671579287) (lf 104465953177632) (lf 10671579287) (lf 10671579287)) (lf 981896882577490058) (lf 3260675) (lf 136354878554188))) (node (node (node (lf 2483134469) (lf 1130494776270176282) (lf 2483134469) (lf 2483134469)) (lf 130304007577765) (lf 122059885166742) (lf 3244369)) (node (node (lf 1695879) (lf 1130512370872401982) (lf 1695879) (lf 1695879)) (lf 2039993) (lf 130307497435301) (lf 981886982677020730)) (node (node (lf 12349243528) (lf 6051225687487578062860) (lf 12349243528) (lf 12349243528)) (lf 125907840311491) (lf 1859795) (lf 16644882484)) (node (lf 12013838499) (lf 121510062301325) (lf 3326221) (lf 16644866154))) (node (node (node (lf 1122439) (lf 138001460477984) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 122610245066907) (lf 3359083)) (node (node (lf 11879456909) (lf 16846274648) (lf 11879456909) (lf 11879456909)) (lf 12685107357) (lf 9076870067985174806694) (lf 16644882443)) (node (node (lf 120409073868947) (lf 909828289194442764) (lf 120409073868947) (lf 120409073868947)) (lf 1630279) (lf 1153058410315284664) (lf 136354878373942)) (node (lf 3691372583) (lf 16040730831) (lf 3440925) (lf 1103478674856214536)))) (node (node (node (node (lf 155659) (lf 1130511268005314572) (lf 155659) (lf 155659)) (lf 32438747488291) (lf 6107603027) (lf 3506485)) (node (node (lf 80999653353768227677749252) (lf 1130512369261789222) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12282388643) (lf 15101321435) (lf 3539325)) (node (node (lf 46732801187861) (lf 693629115311538184) (lf 46732801187861) (lf 46732801187861)) (lf 12685090993) (lf 16040902830) (lf 136349911695388)) (node (node (lf 990895282651824268) (lf 1071971070590451734) (lf 990895282651824268) (lf 990895282651824268)) (lf 50033081294923) (lf 7986733119) (lf 981901280421822548))) (node (node (node (lf 1204363) (lf 137998775877654) (lf 1204363) (lf 1204363)) (lf 26941055131661) (lf 1098999269653364932) (lf 3227973)) (node (node (lf 647215) (lf 1130514568956166192) (lf 647215) (lf 647215)) (lf 101717107859607) (lf 140752589668572) (lf 16644137012)) (node (node (lf 12282224791) (lf 6493920523659648335884) (lf 12282224791) (lf 12282224791)) (lf 13624729795) (lf 2023669) (lf 136354878292012)) (node (node (lf 14966579351) (lf 909828291207708714) (lf 14966579351) (lf 14966579351)) (lf 44535388921869) (lf 3416479) (lf 136354744402004))) (node (node (node (lf 11074084997) (lf 138001058578458) (lf 11074084997) (lf 11074084997)) (lf 8707655931444491223180) (lf 1108007568218308758) (lf 3227993)) (node (node (lf 7600842271574581133446) (lf 138004682752062) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1414164371814629402) (lf 9003074083391570215076) (lf 16644636807)) (node (node (lf 50031738740763) (lf 7305604284502109274124) (lf 50031738740763) (lf 50031738740763)) (lf 112713432342661) (lf 958549) (lf 837769593363054646)) (node (lf 15235080355) (lf 8707854107422429315212) (lf 3260687) (lf 138001997799494))) (node (node (node (lf 1122313) (lf 138003608223776) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 9224371956933029609626) (lf 3285391)) (node (node (lf 14027202705) (lf 630578716770140168) (lf 14027202705) (lf 14027202705)) (lf 1564735) (lf 1630362445917470794) (lf 1026915283509805084)) (node (node (lf 8043618171440365453450) (lf 7231817312605183361044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1468216364241534982) (lf 2056379) (lf 136352865140794)) (node (lf 1035923583015338118) (lf 14966972615) (lf 3211553) (lf 1130514566271811592)))) (node (node (node (node (lf 548883) (lf 1130525561656688652) (lf 548883) (lf 548883)) (lf 90068884532267569981440010) (lf 14295916691) (lf 3359035)) (node (node (lf 112710479126669) (lf 138004682555430) (lf 112710479126669) (lf 112710479126669)) (lf 837769598262853778) (lf 15101321375) (lf 3441023)) (node (node (lf 10537312389) (lf 1071946880394756104) (lf 10537312389) (lf 10537312389)) (lf 140750240579760) (lf 663601) (lf 1116992774689177644)) (node (node (lf 4228128799) (lf 882790193923620890) (lf 4228128799) (lf 4228128799)) (lf 58829979607107) (lf 25636356158) (lf 16644866248))) (node (node (node (lf 1597587) (lf 1130500273559961622) (lf 1597587) (lf 1597587)) (lf 11068532859376786292748) (lf 1098999269653250196) (lf 3227975)) (node (node (lf 1302673) (lf 134706147754032) (lf 1302673) (lf 1302673)) (lf 7010591510958326464662) (lf 1859683) (lf 981884783653765174)) (node (node (lf 10134659209) (lf 7305577262904345001996) (lf 10134659209) (lf 10134659209)) (lf 15235375299) (lf 2007219) (lf 136351924568116)) (node (lf 10625756950164884652048) (lf 12249124497688531386380) (lf 3178761) (lf 1117015867520712794))) (node (node (node (lf 13221601413) (lf 1130517866014703642) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 1794139) (lf 3440987)) (node (node (lf 3288473613) (lf 1130517868967493702) (lf 3288473613) (lf 3288473613)) (lf 105015911211163) (lf 135805726941351) (lf 136353133158476)) (node (node (lf 85232590957989897477251082) (lf 101164465258508) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 125908377247941) (lf 2007253) (lf 1117004869988352054)) (node (lf 1351717) (lf 5436465223) (lf 3211543) (lf 1130485978969063432))) (node (node (node (lf 900799099506311300) (lf 1103478676735262756) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040583343) (lf 14832853205) (lf 3359091)) (node (node (lf 1812127763) (lf 666607513789169672) (lf 1812127763) (lf 1812127763)) (lf 11732412989545260630046) (lf 1941613) (lf 6863008536317934354460)) (node (node (lf 18143888236557) (lf 101165002129428) (lf 18143888236557) (lf 18143888236557)) (lf 15503777987) (lf 2056413) (lf 1117004870256787514)) (node (lf 3288653861) (lf 6510223437) (lf 3260711) (lf 138004682309640)))) (node (node (node (node (lf 1138821) (lf 1130494775867523092) (lf 1138821) (lf 1138821)) (lf 102816082649251) (lf 14698569923) (lf 3506491)) (node (node (lf 112711552966797) (lf 1130511270018580522) (lf 112711552966797) (lf 112711552966797)) (lf 1387172460461588500) (lf 1843297) (lf 85771235524636)) (node (node (lf 1237015) (lf 909828288926007304) (lf 1237015) (lf 1237015)) (lf 4765294659) (lf 958515) (lf 7822338316140471222316)) (node (node (lf 6375596059) (lf 6125057707475405668378) (lf 6375596059) (lf 6375596059)) (lf 120410416439491) (lf 3195139) (lf 1117009269511323724))) (node (node (node (lf 872488965) (lf 1130517865746268182) (lf 872488965) (lf 872488965)) (lf 130304007577771) (lf 16577716423) (lf 3260747)) (node (node (lf 1433739) (lf 138002266783818) (lf 1433739) (lf 1433739)) (lf 9076653869361651826838) (lf 15504007363) (lf 136351656099851)) (node (node (lf 101165137297544) (lf 8191020978444014092300) (lf 101165137297544) (lf 101165137297544)) (lf 1459208065340948484) (lf 2023603) (lf 136353669611572)) (node (lf 2885984291) (lf 114912724082829) (lf 3178765) (lf 136354744500320))) (node (node (node (lf 73735) (lf 137999849668640) (lf 73735) (lf 73735)) (lf 3154468903) (lf 1558297154224209946) (lf 3277151)) (node (node (lf 5435957257) (lf 1130525565817438282) (lf 5435957257) (lf 5435957257)) (lf 9224227824150619963546) (lf 1108016365720846502) (lf 136354072715354)) (node (node (lf 102814874558611) (lf 936825693675978764) (lf 102814874558611) (lf 102814874558611)) (lf 7822338331541218279556) (lf 2023655) (lf 1035951071812124726)) (node (lf 94569074278532) (lf 6375989319) (lf 3326231) (lf 1130493675550572552))) (node (node (node (lf 614411) (lf 1130514568150859812) (lf 614411) (lf 614411)) (lf 11879702701) (lf 15101305037) (lf 3187075)) (node (node (lf 10403094675) (lf 6124994647185017716744) (lf 10403094675) (lf 10403094675)) (lf 12819292335) (lf 893005) (lf 8043618171436002656284)) (node (node (lf 1279038238836817932) (lf 81369766297620) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 110514274869385) (lf 2105533) (lf 981886980462428218)) (node (lf 401447) (lf 123709085573321) (lf 3260715) (lf 1130488178260787212))))) (node (node (node (node (node (lf 155653) (lf 1130500272888872972) (lf 155653) (lf 155653)) (lf 401417) (lf 941365585509941392) (lf 3391797)) (node (node (lf 1155085) (lf 1130500274633703462) (lf 1155085) (lf 1155085)) (lf 3959857203) (lf 1826911) (lf 3441021)) (node (node (lf 14161240211) (lf 828747002958528520) (lf 14161240211) (lf 14161240211)) (lf 12819341489) (lf 15906480301) (lf 1117012564825030684)) (node (node (lf 990895282651873428) (lf 7010456384819777716246) (lf 990895282651873428) (lf 990895282651873428)) (lf 110514207752328) (lf 1941693) (lf 136354878406714))) (node (node (node (lf 1204359) (lf 1130514567077117972) (lf 1204359) (lf 1204359)) (lf 837765199679471754) (lf 12544308434414017740820) (lf 3350935)) (node (node (lf 7527046286980775231620) (lf 138004682588202) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 101717107957911) (lf 123710025212113) (lf 981879286095626284)) (node (node (lf 10256632915856606773254) (lf 6051198665889813790732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 13624713411) (lf 811059) (lf 981879283881033772)) (node (node (lf 12819095707) (lf 1071947981785448484) (lf 12819095707) (lf 12819095707)) (lf 981897982089117834) (lf 3285391) (lf 136353132920908))) (node (node (node (lf 4630814725) (lf 765696606900404250) (lf 4630814725) (lf 4630814725)) (lf 130304007577741) (lf 135254830104726) (lf 3424597)) (node (node (lf 1433759) (lf 1130514569895690302) (lf 1433759) (lf 1433759)) (lf 1531963) (lf 1099008066820260036) (lf 102263910383674)) (node (node (lf 1269787) (lf 828747003226963980) (lf 1269787) (lf 1269787)) (lf 125908377182403) (lf 1859763) (lf 16643866676)) (node (lf 15235063971) (lf 130306155323533) (lf 3162383) (lf 16644882538))) (node (node (node (lf 1237127) (lf 138001997414432) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 122610245001371) (lf 3391851)) (node (node (lf 14026940557) (lf 138004683014238) (lf 14026940557) (lf 14026940557)) (lf 1548461) (lf 59930565173291) (lf 16644882571)) (node (node (lf 6862900449933387776138) (lf 6051225691885624573972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1468216364241534982) (lf 136905708437688) (lf 136351656525878)) (node (lf 10846928735012479320070) (lf 13893198023) (lf 3490077) (lf 1130500272620437512)))) (node (node (node (node (lf 286731) (lf 1130512367516958732) (lf 286731) (lf 286731)) (lf 58827831894059) (lf 1745107) (lf 3522869)) (node (node (lf 81000833945388945089052676) (lf 1130514568285077542) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12282388627) (lf 123710025195727) (lf 3359103)) (node (node (lf 10537312403) (lf 747672307484590088) (lf 10537312403) (lf 10537312403)) (lf 17248493745) (lf 16040706222) (lf 918828887084269612)) (node (node (lf 1302559) (lf 738675003700281370) (lf 1302559) (lf 1302559)) (lf 58829174317131) (lf 25636552798) (lf 136353670561876))) (node (node (node (lf 1335435) (lf 1130493676490096662) (lf 1335435) (lf 1335435)) (lf 24741897609229) (lf 1098999269653364884) (lf 3342661)) (node (node (lf 81605370723245044590002182) (lf 1130517867491098672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 100617327796375) (lf 1153045214564942032) (lf 837769590141796359)) (node (node (lf 1302679) (lf 828743704692031500) (lf 1302679) (lf 1302679)) (lf 14161600707) (lf 2056437) (lf 136350985437228)) (node (node (lf 14966841503) (lf 1071971073274806334) (lf 14966841503) (lf 14966841503)) (lf 42336231399437) (lf 3449251) (lf 136354878619732))) (node (node (node (lf 13221568645) (lf 1130507970409906202) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488486540) (lf 189122443157588) (lf 3277145)) (node (node (lf 1187857) (lf 1130512371275055172) (lf 1187857) (lf 1187857)) (lf 1414162721943142426) (lf 1099008066820014244) (lf 16644636811)) (node (node (lf 50031738707987) (lf 7674539165976971395084) (lf 50031738707987) (lf 50031738707987)) (lf 125908377215173) (lf 958517) (lf 1116994974383554614)) (node (lf 12013887651) (lf 8707854109071898083468) (lf 3293455) (lf 138002668888144))) (node (node (node (lf 1188959098322862084) (lf 16846274592) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040452267) (lf 9224362949183415074970) (lf 3408241)) (node (node (lf 1204243) (lf 6124949611188743929864) (lf 1204243) (lf 1204243)) (lf 34638576148527) (lf 1630362445917470762) (lf 1116987276057215004)) (node (node (lf 8043618172539877081226) (lf 7674539170375017906196) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 13490512067) (lf 25502318700) (lf 8043699252721969889338)) (node (lf 1035927981061849222) (lf 16040714439) (lf 3244321) (lf 1103496267042521096)))) (node (node (node (node (lf 548899) (lf 138004682342412) (lf 548899) (lf 548899)) (lf 96218878664867) (lf 1794259) (lf 3391803)) (node (node (lf 95118293049477) (lf 1130500274902138922) (lf 95118293049477) (lf 95118293049477)) (lf 1387172460461703204) (lf 14967070927) (lf 3473791)) (node (node (lf 14295474325) (lf 1071947979906400264) (lf 14295474325) (lf 14295474325)) (lf 140750240546992) (lf 202317387923504) (lf 8043618180232095678508)) (node (node (lf 6375612447) (lf 891797393312579610) (lf 6375612447) (lf 6375612447)) (lf 99739700883462732043010058) (lf 2105593) (lf 16644882632))) (node (node (node (lf 1597603) (lf 1130507970141470742) (lf 1597603) (lf 1597603)) (lf 11068532859376786243596) (lf 14967005383) (lf 3260743)) (node (node (lf 1433745) (lf 138004682637360) (lf 1433745) (lf 1433745)) (lf 9076653869361651925158) (lf 15504023779) (lf 100064887128118)) (node (node (lf 12416376981) (lf 7453151215494289850380) (lf 12416376981) (lf 12416376981)) (lf 8338874188302428700867) (lf 2056439) (lf 16644636724)) (node (lf 1297089471455674384) (lf 12249124497688531337228) (lf 3227913) (lf 136354744451162))) (node (node (node (lf 11074183301) (lf 1130525562596212762) (lf 11074183301) (lf 11074183301)) (lf 3288719403) (lf 52232909840411) (lf 3473755)) (node (node (lf 5435957261) (lf 1130525565549002822) (lf 5435957261) (lf 5435957261)) (lf 102816351084699) (lf 131407143297191) (lf 136353133191244)) (node (node (lf 85232590957989897410068490) (lf 855760899175350284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 117111747289221) (lf 974903) (lf 1117009268034928694)) (node (lf 3557138469) (lf 6376005711) (lf 3227927) (lf 1130488177992351752))) (node (node (node (lf 106507) (lf 1130500274499485732) (lf 106507) (lf 106507)) (lf 1450033) (lf 14832853197) (lf 3424627)) (node (node (lf 3422773267) (lf 6124985639985762959368) (lf 3422773267) (lf 3422773267)) (lf 12819325111) (lf 893035) (lf 1035927980322766876)) (node (node (lf 15944730714125) (lf 855765297221861396) (lf 15944730714125) (lf 15944730714125)) (lf 15503843527) (lf 2056381) (lf 1117009268303364154)) (node (lf 2617548809) (lf 12396644407632502292496) (lf 3309863) (lf 1103463281961631756)))) (node (node (node (node (lf 1204357) (lf 1130496974890811412) (lf 1204357) (lf 1204357)) (lf 6862972516324592599178) (lf 14698569875) (lf 3522875)) (node (node (lf 6346382602072256233604) (lf 1130512369530224682) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1499191) (lf 53332690018337) (lf 125354795687964)) (node (node (lf 10256632915856606773254) (lf 909801897425715208) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 5033730115) (lf 974947) (lf 918828889097732140)) (node (node (lf 4228112407) (lf 855785094605422618) (lf 4228112407) (lf 4228112407)) (lf 8043708269824413548682) (lf 3219847) (lf 1117012568046256204))) (node (node (node (lf 1409359877) (lf 1130525562327777302) (lf 1409359877) (lf 1409359877)) (lf 95119232770189) (lf 14966907031) (lf 3391821)) (node (node (lf 1695883) (lf 138002669437008) (lf 1695883) (lf 1695883)) (lf 9076653868811560468630) (lf 15504007331) (lf 136351656796214)) (node (node (lf 10067542152) (lf 1071938084570038284) (lf 10067542152) (lf 10067542152)) (lf 117111478853827) (lf 2056419) (lf 136354072313908)) (node (lf 2886000675) (lf 112713566560397) (lf 3195149) (lf 136354878718048))) (node (node (node (lf 188423) (lf 138000118136864) (lf 188423) (lf 188423)) (lf 4228243499) (lf 1558295504352788506) (lf 3318163)) (node (node (lf 3288604689) (lf 138004682850378) (lf 3288604689) (lf 3288604689)) (lf 9224218816401005428890) (lf 1071983720075411622) (lf 16644866183)) (node (node (lf 120407060603027) (lf 76971719786508) (lf 120407060603027) (lf 120407060603027)) (lf 8412634141899923931268) (lf 16577781943) (lf 1117015865104793654)) (node (lf 125355869642914) (lf 14027448523) (lf 3195163) (lf 1103473177297993736))) (node (node (node (lf 1155211) (lf 1130525563267301412) (lf 1155211) (lf 1155211)) (lf 11879686289) (lf 15101304989) (lf 3219847)) (node (node (lf 12013707411) (lf 7010438362724686807048) (lf 12013707411) (lf 12013707411)) (lf 12819292319) (lf 892973) (lf 1116994972638724124)) (node (node (lf 86322065875085) (lf 6494001592850987663380) (lf 86322065875085) (lf 86322065875085)) (lf 114912455614601) (lf 2007277) (lf 1117012566838296634)) (node (lf 319497) (lf 123709085556937) (lf 3440941) (lf 137998104789004))))) (node (node (node (node (node (lf 286725) (lf 138001058463756) (lf 286725) (lf 286725)) (lf 1400875) (lf 1008921229322190992) (lf 3424565)) (node (node (lf 24740152582149) (lf 138001058676774) (lf 24740152582149) (lf 24740152582149)) (lf 3959873587) (lf 6510338139) (lf 3473789)) (node (node (lf 7748434236364146507923) (lf 7010456377123196321800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819308721) (lf 130307430383788) (lf 136354743943196)) (node (node (lf 990895282651873420) (lf 693636811892932630) (lf 990895282651873420) (lf 990895282651873420)) (lf 114362699792520) (lf 1810621) (lf 136351924961338))) (node (node (node (lf 1335431) (lf 138004682407956) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 117112149942421) (lf 3547567)) (node (node (lf 647185) (lf 1130507971886301232) (lf 647185) (lf 647185)) (lf 105015777091751) (lf 141302345490641) (lf 136350985707564)) (node (node (lf 12282159251) (lf 6124985642184786214924) (lf 12282159251) (lf 12282159251)) (lf 14161584323) (lf 679987) (lf 1117012565898772524)) (node (node (lf 14966579355) (lf 1071953479343669284) (lf 14966579355) (lf 14966579355)) (lf 1679437) (lf 3318163) (lf 1117012568583127124))) (node (node (node (lf 9463472261) (lf 1130496975293464602) (lf 9463472261) (lf 9463472261)) (lf 6936768500368374268044) (lf 135254024700054) (lf 3490133)) (node (node (lf 1695903) (lf 1130517868430622782) (lf 1695903) (lf 1695903)) (lf 34638576050203) (lf 1099008066820260004) (lf 136351925231674)) (node (node (lf 50029725442067) (lf 7010456379322219577356) (lf 50029725442067) (lf 50029725442067)) (lf 117111747322053) (lf 1728691) (lf 8043618185729653817398)) (node (lf 11476983971) (lf 8707854109071898132676) (lf 3211535) (lf 138000521404464))) (node (node (node (lf 1368199) (lf 138002265882656) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 9224371956933029675210) (lf 3457387)) (node (node (lf 11879456905) (lf 5460866824533992112136) (lf 11879456905) (lf 11879456905)) (lf 1548445) (lf 59930564976683) (lf 16644137066)) (node (node (lf 8043492070650799079562) (lf 828747003763834900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1468216364241534982) (lf 140754200461496) (lf 981894682412531770)) (node (lf 127005875298467) (lf 14966972619) (lf 3522845) (lf 138001058430984)))) (node (node (node (node (lf 548875) (lf 1130514566540247052) (lf 548875) (lf 548875)) (lf 90067113590792198824411146) (lf 14698586323) (lf 3408183)) (node (node (lf 81000834017446539126980612) (lf 1130517866820010022) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12550824099) (lf 123710025195679) (lf 3383707)) (node (node (lf 14295408787) (lf 792708304429383688) (lf 14295408787) (lf 14295408787)) (lf 104466222612656) (lf 131407076245678) (lf 94565113954348)) (node (node (lf 2214846491) (lf 101165404782618) (lf 2214846491) (lf 2214846491)) (lf 58829979623499) (lf 25636552766) (lf 136354073215066))) (node (node (node (lf 1597579) (lf 1130494776001740822) (lf 1597579) (lf 1597579)) (lf 26941055082509) (lf 1098995421161226388) (lf 3162439)) (node (node (lf 1187979) (lf 1130525564072607792) (lf 1187979) (lf 1187979)) (lf 105015642742935) (lf 140752589668560) (lf 837769595577647158)) (node (node (lf 1499287) (lf 7010429357724455305228) (lf 1499287) (lf 1499287)) (lf 15235342531) (lf 2007267) (lf 100062672109620)) (node (node (lf 999903581552459926) (lf 1071978771064275024) (lf 999903581552459926) (lf 999903581552459926)) (lf 44535388872717) (lf 3482023) (lf 136353669791828))) (node (node (node (lf 10000375941) (lf 1130512368456482842) (lf 10000375941) (lf 10000375941)) (lf 8707709974640019669132) (lf 23086235737) (lf 3359067)) (node (node (lf 1140957193) (lf 138004682801220) (lf 1140957193) (lf 1140957193)) (lf 103916399648923) (lf 131407143526567) (lf 981896878281670732)) (node (node (lf 85231410240267290920763402) (lf 693631314334793740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 117111478853765) (lf 2040053) (lf 1008916279908368438)) (node (lf 15235113123) (lf 1695823) (lf 3326223) (lf 16846274677))) (node (node (node (lf 13490004101) (lf 1130494776941264932) (lf 13490004101) (lf 13490004101)) (lf 12819226791) (lf 9224371956382669815962) (lf 3457393)) (node (node (lf 1543675923) (lf 6493884492663606050824) (lf 1543675923) (lf 1543675923)) (lf 4228341815) (lf 1630362445917274154) (lf 125354794975260)) (node (node (lf 1286173) (lf 693635712381304852) (lf 1286173) (lf 1286173)) (lf 13893181639) (lf 2105595) (lf 1035940076964118586)) (node (lf 1035927981531652230) (lf 16040845519) (lf 3277089) (lf 1130517864806744072)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130485979774369812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 102816082665643) (lf 1728707) (lf 3440955)) (node (node (lf 112710479093893) (lf 138001058709546) (lf 112710479093893) (lf 112710479093893)) (lf 1387172460461703188) (lf 14967070879) (lf 3506559)) (node (node (lf 14295408773) (lf 6494019600652427411464) (lf 14295408773) (lf 14295408773)) (lf 140750106329264) (lf 974965) (lf 1116994973712465964)) (node (node (lf 2080595991) (lf 936833390257373210) (lf 2080595991) (lf 2080595991)) (lf 120410416455883) (lf 2105569) (lf 16644636778))) (node (node (node (lf 7158066364012550996100) (lf 1130512368188047382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 97318390292645) (lf 14967005335) (lf 3342663)) (node (node (lf 1695889) (lf 138001461477438) (lf 1695889) (lf 1695889)) (lf 9076653869361651925142) (lf 15369789635) (lf 136351656099847)) (node (node (lf 12416376969) (lf 7674512144379207122956) (lf 12416376969) (lf 12416376969)) (lf 1613893) (lf 2023651) (lf 112157300195380)) (node (lf 1297089471455658000) (lf 114912724082885) (lf 3260681) (lf 136354878668890))) (node (node (node (lf 13221666949) (lf 138004682457114) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 1558297154224275530) (lf 3490139)) (node (node (lf 2214731785) (lf 138004682817606) (lf 2214731785) (lf 2214731785)) (lf 9224227824150620029098) (lf 135805189808295) (lf 136353670062164)) (node (node (lf 102815008792731) (lf 882782497342226444) (lf 102815008792731) (lf 102815008792731)) (lf 125907840311429) (lf 2040055) (lf 1035947773277192246)) (node (lf 125905692565667) (lf 5302214727) (lf 3277079) (lf 137997836353544))) (node (node (node (lf 221195) (lf 1130507971080994852) (lf 221195) (lf 221195)) (lf 401453) (lf 14832853149) (lf 3252619)) (node (node (lf 5570256915) (lf 6493920521460625080328) (lf 5570256915) (lf 5570256915)) (lf 12819325103) (lf 7315742797) (lf 1116992773615435804)) (node (node (lf 18143888187405) (lf 882786895388737556) (lf 18143888187405) (lf 18143888187405)) (lf 8486430125394151096454) (lf 2105581) (lf 8265123232001670463546)) (node (lf 319525) (lf 114912858317001) (lf 3195179) (lf 1130484879725854732)))) (node (node (node (node (lf 1335429) (lf 1130500273425743892) (lf 1335429) (lf 1335429)) (lf 783720904639398026) (lf 1744981) (lf 3244351)) (node (node (lf 7526974222789667537028) (lf 1130514568553513002) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 34638307581975) (lf 53332689952801) (lf 85771235967004)) (node (node (lf 1252017190627065862) (lf 5534689831825006821388) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 6644342851) (lf 974931) (lf 1117004869317263404)) (node (node (lf 6375596055) (lf 101165405241370) (lf 6375596055) (lf 6375596055)) (lf 927853687049044106) (lf 3227907) (lf 1117015866581188684))) (node (node (node (lf 2483101701) (lf 138004682424342) (lf 2483101701) (lf 2483101701)) (lf 103915728511141) (lf 16577716375) (lf 3457357)) (node (node (lf 1302663) (lf 138003608961118) (lf 1302663) (lf 1302663)) (lf 1515703) (lf 1035953273856082082) (lf 918836587893719098)) (node (node (lf 12349259924) (lf 5682272791614206427148) (lf 12349259924) (lf 12349259924)) (lf 125907571876035) (lf 2056403) (lf 136354475016244)) (node (lf 11208532131) (lf 130306155323589) (lf 3244301) (lf 136354475098208))) (node (node (node (lf 319495) (lf 138000520839200) (lf 319495) (lf 319495)) (lf 4228243495) (lf 122610379350171) (lf 3408225)) (node (node (lf 5436088337) (lf 1130525566220091472) (lf 5436088337) (lf 5436088337)) (lf 1548475) (lf 1108012517094375590) (lf 16644866187)) (node (node (lf 120409073885339) (lf 6494001588452941152268) (lf 120409073885339) (lf 120409073885339)) (lf 8412670170696942895236) (lf 2023607) (lf 125356540248118)) (node (lf 125355399856260) (lf 14027448519) (lf 3244315) (lf 1130494775062216712))) (node (node (node (lf 1269899) (lf 138004682539044) (lf 1269899) (lf 1269899)) (lf 97318457409680) (lf 14832804045) (lf 3375485)) (node (node (lf 10403111059) (lf 7305586267904576503816) (lf 10403111059) (lf 10403111059)) (lf 105015911309471) (lf 7315497005) (lf 136352864895004)) (node (node (lf 121506572181645) (lf 101165002588180) (lf 121506572181645) (lf 121506572181645)) (lf 114912455598217) (lf 2007261) (lf 1117015865373229114)) (node (lf 3288637449) (lf 114912724066449) (lf 3457325) (lf 1130493675819008012))))) (node (node (node (node (node (lf 548869) (lf 1130507969470382092) (lf 548869) (lf 548869)) (lf 58827831877675) (lf 1008921229322158224) (lf 3473717)) (node (node (lf 42334217805837) (lf 1130507971215212582) (lf 42334217805837) (lf 42334217805837)) (lf 12550856883) (lf 12913153249393756454942) (lf 3506557)) (node (node (lf 1220629) (lf 7305604282303086018568) (lf 1220629) (lf 1220629)) (lf 17248542897) (lf 16040902862) (lf 136354878160924)) (node (node (lf 8117414155484147122316) (lf 7010510428015306260502) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1663051) (lf 9445858999802391134396) (lf 136353133690956))) (node (node (node (lf 1597575) (lf 1130488178931875862) (lf 1597575) (lf 1597575)) (lf 26941055131685) (lf 121510330671253) (lf 3178821)) (node (node (lf 647199) (lf 1130512369932877872) (lf 647199) (lf 647199)) (lf 105015777091735) (lf 123709958095056) (lf 16644104244)) (node (node (lf 1237139) (lf 6272559594774731063308) (lf 1237139) (lf 1237139)) (lf 15235326147) (lf 13651122103079349665842) (lf 136354744074284)) (node (node (lf 12819095703) (lf 1071971071664193574) (lf 12819095703) (lf 12819095703)) (lf 44535388921925) (lf 3350935) (lf 1117015867118059604))) (node (node (node (lf 10000343173) (lf 1130500273828397082) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488486564) (lf 135254830006422) (lf 3539285)) (node (node (lf 1695919) (lf 1130525565012131902) (lf 1695919) (lf 1695919)) (lf 1414164371814629418) (lf 1099004218327990436) (lf 123158724870155)) (node (node (lf 50031738724379) (lf 7231817308207136849932) (lf 50031738724379) (lf 50031738724379)) (lf 125907840344261) (lf 9224480056518695862450) (lf 1035930181090885686)) (node (lf 12013854883) (lf 8707854109071898132620) (lf 3244303) (lf 138001460928574))) (node (node (node (lf 1630343) (lf 138002668584992) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 9224371956933029675162) (lf 3539307)) (node (node (lf 14026940553) (lf 5682227753418909384712) (lf 14026940553) (lf 14026940553)) (lf 12684992669) (lf 58830516477995) (lf 8043555121041219354652)) (node (node (lf 8043618172539944263818) (lf 7010456383720266088468) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 179225630400518) (lf 2056411) (lf 126457260490810)) (node (lf 819750800901554310) (lf 16040714443) (lf 3178785) (lf 1130507969201946632)))) (node (node (node (node (lf 286739) (lf 1130517865075179532) (lf 286739) (lf 286739)) (lf 90068884532267570048622602) (lf 14295916739) (lf 3424567)) (node (node (lf 95118293082253) (lf 1130525563401519142) (lf 95118293082253) (lf 95118293082253)) (lf 12550824083) (lf 15101321423) (lf 3408255)) (node (node (lf 117108525670547) (lf 738665111585325064) (lf 117108525670547) (lf 117108525670547)) (lf 140750240579768) (lf 131407076245678) (lf 136350984994860)) (node (node (lf 2214846487) (lf 855768595756744730) (lf 2214846487) (lf 2214846487)) (lf 58829979639883) (lf 210014640521278) (lf 136354475868256))) (node (node (node (lf 1335443) (lf 1130496975025029142) (lf 1335443) (lf 1335443)) (lf 11068532859376786292772) (lf 9003002017000365523092) (lf 3211591)) (node (node (lf 1187975) (lf 130853695823920) (lf 1187975) (lf 1187975)) (lf 135801968320663) (lf 140752589652176) (lf 918834388870463542)) (node (node (lf 12282159251) (lf 7231790286609372577804) (lf 12282159251) (lf 12282159251)) (lf 14161633475) (lf 2007251) (lf 136351656099892)) (node (lf 1297054836638056464) (lf 59928551661581) (lf 3383707) (lf 1008926170412744794))) (node (node (node (lf 11074117765) (lf 1130514567479771162) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 189122443157588) (lf 3391835)) (node (node (lf 2214731789) (lf 1130514570432561222) (lf 2214731789) (lf 2214731789)) (lf 105015911276715) (lf 127008828350631) (lf 112159515033676)) (node (node (lf 85232590831888008332066826) (lf 738667307118886924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 125907571875973) (lf 2007269) (lf 136352865108022)) (node (lf 8338730055520019054755) (lf 5436465227) (lf 3162391) (lf 1130480481410842632))) (node (node (node (lf 13490069641) (lf 1130496975964553252) (lf 13490069641) (lf 13490069641)) (lf 16040452263) (lf 15101305051) (lf 3482023)) (node (node (lf 1812111379) (lf 5682263782215928414216) (lf 1812111379) (lf 1812111379)) (lf 4228341807) (lf 13355929156955920744490) (lf 136349911253020)) (node (node (lf 18143888236565) (lf 738671705165398036) (lf 18143888236565) (lf 18143888236565)) (lf 15503794375) (lf 2056429) (lf 918836585679126586)) (node (lf 8486322024707295297670) (lf 1712209) (lf 3227943) (lf 1130525561388253192)))) (node (node (node (node (lf 1106053) (lf 1130493676355878932) (lf 1106053) (lf 1106053)) (lf 102815948431523) (lf 1728659) (lf 3473723)) (node (node (lf 112711552835717) (lf 1130507971483648042) (lf 112711552835717) (lf 112711552835717)) (lf 11363716796102272647188) (lf 1008928926708908190) (lf 774704907143184412)) (node (node (lf 954848892909928580) (lf 1071953477464621064) (lf 954848892909928580) (lf 954848892909928580)) (lf 1597507) (lf 958563) (lf 136352865026092)) (node (node (lf 4228112411) (lf 84668301180954) (lf 4228112411) (lf 4228112411)) (lf 120410282221763) (lf 3187075) (lf 954875278302806092))) (node (node (node (lf 1089541) (lf 1130514567211335702) (lf 1089541) (lf 1089541)) (lf 97318390292621) (lf 14161600663) (lf 3195211)) (node (node (lf 1302667) (lf 138001998348358) (lf 1302667) (lf 1302667)) (lf 9076626847213796245654) (lf 15369789603) (lf 136351656763446)) (node (node (lf 12416360585) (lf 666609716570521612) (lf 12416360585) (lf 12416360585)) (lf 46734412128261) (lf 2023635) (lf 136353132675124)) (node (lf 1335331) (lf 121510062301387) (lf 3326217) (lf 136354072445018))) (node (node (node (lf 13221798021) (lf 137999715434528) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 1558297154224275482) (lf 3539291)) (node (node (lf 3288473609) (lf 1130517869235929162) (lf 3288473609) (lf 3288473609)) (lf 9224227824150620029082) (lf 1108016365720846534) (lf 1008926172627337306)) (node (node (lf 120407194837147) (lf 891789696731185164) (lf 120407194837147) (lf 120407194837147)) (lf 125908377182341) (lf 16712130743) (lf 1117012566569861174)) (node (lf 125905692565637) (lf 6375989323) (lf 3293463) (lf 1103472077786349576))) (node (node (node (lf 352267) (lf 1130512369127571492) (lf 352267) (lf 352267)) (lf 3288702993) (lf 15101305045) (lf 3449251)) (node (node (lf 10134659219) (lf 5682272789415183171592) (lf 10134659219) (lf 10134659219)) (lf 12819325087) (lf 7315742765) (lf 900822190524940316)) (node (node (lf 1279039888305635348) (lf 936830091722489876) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 114912455614661) (lf 2105565) (lf 1035947773545627706)) (node (lf 3288653833) (lf 123709085573325) (lf 3244331) (lf 1130485979237498892)))) (node (node (node (node (lf 1597573) (lf 134702523645972) (lf 1597573) (lf 1597573)) (lf 837765199746654346) (lf 48933972254741) (lf 3277119)) (node (node (lf 7527046280383705464964) (lf 1130517867088445482) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11437512784544503578646) (lf 53332287299617) (lf 136349911965724)) (node (node (lf 1252030384766599174) (lf 5682263784414951669772) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 5033746499) (lf 974899) (lf 954857686116761644)) (node (node (lf 6375858207) (lf 792724797103849504) (lf 6375858207) (lf 6375858207)) (lf 981897982156300426) (lf 3252619) (lf 136354744336460))) (node (node (node (lf 4630585349) (lf 137999044313114) (lf 4630585349) (lf 4630585349)) (lf 97318390243469) (lf 135254830104774) (lf 3178833)) (node (node (lf 1433735) (lf 16846274744) (lf 1433735) (lf 1433735)) (lf 16711622839) (lf 125909316706469) (lf 981886982408585274)) (node (node (lf 12349259912) (lf 693631310576697356) (lf 12349259912) (lf 12349259912)) (lf 117111747289283) (lf 2056371) (lf 16644866100)) (node (lf 11476967587) (lf 114912724033677) (lf 3260685) (lf 16644882660))) (node (node (node (lf 581639) (lf 16845832224) (lf 581639) (lf 581639)) (lf 11879702699) (lf 122610245066955) (lf 3514795)) (node (node (lf 9731940489) (lf 138004682899536) (lf 9731940489) (lf 9731940489)) (lf 12685107373) (lf 1108016365720617126) (lf 16644882567)) (node (node (lf 120409073901723) (lf 855785093665898508) (lf 120409073901723) (lf 120409073901723)) (lf 8412670172895966150788) (lf 140754200477940) (lf 136354744156214)) (node (lf 125355869642884) (lf 14966989007) (lf 3277083) (lf 1130496974085505032))) (node (node (node (lf 1400971) (lf 1130496976098770982) (lf 1400971) (lf 1400971)) (lf 1466419) (lf 14832803997) (lf 3391869)) (node (node (lf 14161207443) (lf 675614716802023432) (lf 14161207443) (lf 14161207443)) (lf 860289795624386718) (lf 15906676941) (lf 1117004868243521564)) (node (node (lf 846763051944411276) (lf 7674755343157132083220) (lf 846763051944411276) (lf 846763051944411276)) (lf 936859236700815496) (lf 2007229) (lf 136354744188986)) (node (lf 401445) (lf 123709085556881) (lf 3522861) (lf 1130494775330652172))))))
set_option maxRecDepth 524288 in
private def p21484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x209c0c6882894e7159c44e89ed113529c62b3839f07720e9401c808a94df046c4174a6d8bd616ce33a85b294d7016c08e4a6980b618e20e4c29303920b22533c68d0c21299606282fe8773159c04089ed073e202c1dc88d0937f063c0ca883e8ce319ec2dd45278a4e15ac4df867094c716bc2c74a61809e026a52fc18d02e202ac0458a5d8b8619e42dc4a5b80f6011404d4a178ae615c409881828b9b0f6c50b45a78c6a02ac2d385cc8b3f167c52cc5c70155295e33a863094ab017402f8888942f01ec2b38a1694a30c7c1b44a4d805e088a524c8a913da229a2d1c07d0b4528ee4f688d2946b02041ed80c8941f19d42e948e18ba619d42e346398156171c2cf85d3024517ce0ca81991075177e03a80771089166e2cd85b08b2f09b403282a503cd06c62b9856d0629053e2b9856f0ad2053c524807b0362165c1368a35048e0714111431b837201dc1df83b9119a236c021831b0029165e0d8887d03ea22420d8ca49029e08ec11f88a3116601dc12981b1031606ac0d381a311c620f442a886b1452016c06d8a3a836306c40b68a2d10aa29240a7823f1166165c44881f70fe222fc09b886b02de20922cbc06504da06f450781e6844f065408d41b190d629240a7823f1166159c31c80db149a031c136889100ba089c14d88bf054e20f447085f30236173c2cb85e70362126424d85de844f2934136889114a21fc402e8a49029e08fc45980db0c72089c09a81af107a179c2f98a538b2e173c08e4a519492053c526826d112208fc527c1f711652936524814f047e15cc2b6856905fe0af418a4a4b8cf6176a524c14f146a291e2b9856f0ad2092c127807f04d2290a522c24f148706fc11149d3874a159c4f683bb0772235446688df00be0f4418c8a3f11c60f9424b849913a5290633c862c947f0f4402f8199147b02ac2e3859f146318c41b1414f829e22fa50cc5730ada2862516c5690ace285603e81668dcf28b40b8807b1025089e2b9856d0ad207c617f82630629053e0a783051165053e37388a3029e089c43e8229102607c44358a150fe2016406d863904a601dc51881ab034e068c471883d10aa28a451dc0f1147302ac2e38a378b3e174c08e4a318ad20bfc1528a2f83ee224250ac04f00f615cc2b880df03b2026c017813703061a8e0d18a1283e302cc05c86e71146053c13188b3044e21f41148813009e026c13688910186013c0ec802f142607c40fb81370fe11a862ea86690be107c62b985710305077e2e786790b61053e45f83051166053c50a856903b621f40f8889103be0a9417f414f9462053a0efca1504da098c44888b303e2076c43e414f8ace1a8c35081df0dce228c29e8533016206ac0d381a311c620f442a80f1029e28ba51ac305117d1b9e2b4807f0dcd28ce06e88de942f0ee41cf45f381d603c450b45a58b4a17ca518c5670a7a14cc0d581a70346238c42a8453145f236c391c9ed08911c4e34086628b4715a42b385a28dcf09a410f41df8c7221aa0edc1db003a077a31cc18b0ad2159c0c6818f10aa20f403e85a28bbf125c47145a381fa05aa2cdc6790b85053e42a886b145a28a403a85730ae215a42b384530e461c4c10586e7029e06140c185db0bbe013404f859b0b460e942e28639072602ac18d80dd119a0efc46f4a2d82da05bc0b88825102628ae026809a9453159c1ec83d7144f23544f688da944b0bfc511c1ab034e111a510c66d10f9111e29e8446943f15a450ec0b101660bfa50dc06504da19b60de81e68b5b16b43364a1981ca0c5250ac56d0a6614ac50a855f0e2d273602589cc942f284c42a468b8b1a16be34585af0cfb19f42b54a158ade15b42b3853b0a6614ac261855f068e0cf439587250d4a1c741d0838d11b5284e2b48567142301f40b54a0f854a22fa506c53d0a661112505c55d057a04b414482b4940315441a2847d085107265008610838f071c0e4854694130b9424089fa8cbb04b415b409181220f2a301c6810c0512862b584a10cba19fa503c1c3006916a632785a90d1e28162a9858e8cbb1a0432e4a038aa2102c23f811308552806346860093bb0a54302c56b13ba18124edc5930ce715344ed464d8ce6149a321c6770c85186632a865f0c31183e346864c8b5716ac307829e93ff15a416b82d9051a08722f0c5e113fb19dc30249fb812206124fcc2e50b0d086e134821a93ef099c10e49f588fa13fc1a883c493e7006c018835893e307040df89ea93df0b5c4f5807f037e09a410e49d1865227424f6c08107c60ca41d142db8ad20b7c16d49eb8ad20b6a4f4c0b1016a125a4f3c2e30b0d2796033855906e9278e31989e18cd217524efc0bb018200d24eec6770d05070e0e081c30a8d276e2aa855e93b314d42a084428acb164c2b249d788f20f2a4eac06101ca01c24e9c36307e618b433c863e93a302041f1839a888f14cc2214441888e14dc22049cf8ada15c425744a5894a128c2c347ef8fd2114c3f749c981020c8c4e449cd80c2039c1be8070939701841ee837b06e927261da83db0735271e24082e70b0d2716240858693870e3427a8455138315ac32689bf8d1a19f24dec4f5071a13b24ddc22f137315ac2fe866f0d0926de23c858688b70e3422d49b587f2100406449b38d1a1a2a4d8c5410a6e137426b826f03cd10462078411006926be0e2826703dd) (ReplayFast.packedGroup 6 0x111c0d3823b1477224412e88c88477216422381a70476030c05b8569112221ac46488e31476228c11181bf03e621f251dc66d10aa01d40c58059145202ac2e2867b0bea176c06280b1016e159c16281bb041a0894373814d02a20044001845311b627b41cf88d5074a297c40985cd147e237a511ca3b11b121ee0df81f310f521ce0f9887290b303544354447888e08ee11d81a9153508ee11d8859144619b441f81f303ee0a7412e818b00b2217456e81bb058a0bc430e86750bde078a511c23b10c208ec42c81f710be0c1442e487583760b14436c2250419216642c823b944608ea40cc50b029d1cb6078811c8c9f089451545bf952a211a11dc0d50cda062c02c864f047607dc2df884b114a03c455b8ab30b9e05b40b88679100e16c40358a61007a21d22dfc23b0c9e19b406280c30b7e142c42a45bf831609740f980c5018601642b9856d156e174c33a861d06220bc428582c50e4508ee327866d0316030c02c8841110e03c455b85bf1566174c3ff816d02de19d440c861d145608ec43f825b058a0bc2327c66d0316030c02c872d1082221c03a80f10b7e1ffc571816d02de20645158225047621fc12d82c515ca298443681b90c9e0832572c5730ada0c42540c0c50186142a11dcac504762a02571c5bf0ffe19b4420818b018602dc02c856914a60b1443f8223158a06fc540ca7d110516fe336884100ea03540c580c3016e01642b48171035e294c2f682c50cd221fc2df821f044a00e40444a5381e201d4540472d8cda03540c58059053a212c0788a5302da1cb2529c29d0232294c01c803d100e21d453081f715a5294e336884b01e203540c5805900d6294c2d84ad9877e0272540c14d146f28dc2ee47239146088443e466d95c606942d180c501862af4572872315b219b2391c5670a6614f403b80790e462272336c1a50b4619b455e80c5018614cc29e8a8111451f1e12d8253114919b60d281a30b46062c06280c300b214cc29e8ad70cda02ac12d8a81119119b633687c70316016457385c695af03140618ad695cf19d42e9812095cb069406280c30a16238a56fc0c501860f5446988e315a3134c287466d8cda069414d8ad1111e2b7c100887a8cdb19b4571cad1018a030c285889095c3016401f806a8cdb0314061866d15b3142c514466d840219b256bc0d515b119b633686310cea171c14d81a30316016456f8ae110ea215c03b825b01aa02aa336c29b018602f456b82010cda031405b80590ace21e44f683a310ee0c5c1b14ae1957a21bc56fc0c3017a19b256bc29b15ad288614d80c3017a288256bc0c3017a01640f381ed037a294456a820110f92b56269820110ed2b463e38ad515ae030c02c81f703e621cc56886690baa062c56dc05902412b560f98adb018a030c56a8adf0a1621f256fc221018a030c28588a295bb216c110885695b702c406180d5019a215c55487fa95ab2b5c06280c300b22b4433485d50bda2b5456cc50b10d52b560c580b700b2159c2b4811b035e03ac56a4ad78346031406187c7053a142c46447c781861f1a56ac16d02d1208641080ed02392b4e452829d10612b4612c81bb0be317c40f14acf9452238a566c56904c62a3a521ca0f0bb921ce2b48873112601fc5214acb95962152110c1bf04412b2e16288a28c5319d43144ac9837e092a563c6230c692b1603d8569046e087a561c2650a15297652e80aa958306fc0ec4abf91260b144524abd80fe29e2110c56900fe08d41104597837a165a55dc53b0a662a4a55cc2c50299207602c80cd1571205e01c803b102e1fd4530881c9573022403585b30b792ade078811a955f01943084a798ad22aba09cc5a30a7e14cc09c8a7905692a06540850e956b1a3c309c6810c252ace02c80d5031e06bc08d8ab1941e17aa424c6230b810a7e14f82bd1091298603d80e1047e2982557c1c504ce088a556c84103ee211a555c49707d211123e3c5a30f8d2aa611f827c954709840f3472d835e28dc2f5429f853e1cb41768aa2954f14cc29e843e8b3702ac2cd806a95470a7c17485730ada2a8c1874aa5803601140c4816895470b043b14aa184ca2a2254dc0c30f8f0314285883c8e5b15a414f82e90e5a0b043c2472d8ae615b4187461184c219b214fc29f0a5614cc2b685690abe1e1214fc6110e5a0a7a0e4c54b0506074c0e4472d8e5a1d76138814e8e5b14cc2b4853d14fe0bfc0d58442853f0a7c54d87628c230a7c39687c7053e14ac29d856f05060b24308868d0c020a4c0e884c50eb9193e51b85f682cf01f42b3856902d6059c2b98571005e006c07c81d9047e0622306c6810c9d0a7e14f8aa30c190a7e1428553053e04645508a050d1e2a8e340861315192a86299853d0906110a2e5c5cb01552a7e42585a310652a7615e830e953714ac299856d0ac12a662a5828305292a5e14182c8952b0c144244a9389b213741f5850a95230a0c1494a8f83460bfa2d1c1a10b4505ee03e85670ad200e401d8807104203e40bd8168951b0a1417682c8951709c4544c3e10a151fbe3f787d2950f0fb42854a7794ee09cc0d84a8587c20322541c25304aa21fa540c4d3089129fe2b481a7054e0bfa53ec1fd10d9296e06f8a5a94f709c42854a7981f21a8a515c0b1016e28aa53ac54b14e929de0a782710ad2288c15e82fe94eb0a0c0e449bf937e)) (q (ReplayFast.packedGroup 6 0x159c2b7876f01020f9c1cf83a3062e0c8c1e58083144e0944138885f0cd9289e229876f10df0f9c285476f918609c43b741b183620f844368a7b112d06c603181ad0ae2159c2b7886f01020f9c1cf8a210746225c191827114fe0f2c06480e1036121be44e88c304d21dbe53f88b88c9f114c2b482c510de193c03f8a7904d6088c0df876f144315a403f826b044600cc2b383e707451dbe3b7888a90df0b141ec845300ea01642b3881b07de0f84436889d10b608ec040839f01aa00e41d28a5f04a2142a436c3e110c709ac285481b88a606b42b885670ade15a440a808107ce0e7c1d18033062e0c8c1e580831036217c11d826b0445217e03a885781b228fa40dc56904a2095c064822301c2224a40ac569113a01fc53c826b1003088c44581bf0edf07cc43c476b9026173446f466d918e2314403845315b908ee4508801113e114c2e6889c83730c1442f41ad95ae08ec33680c5018606b40dc884d15a22bf218dc2c502a506e60c5881b035606a454081b90ede215a0dcca81103606a40d581b9035a19b411d8abd0bbe062c02c85670ad2218c40a883d119203c4162877902a6177443588090cea05c41e7838b0b3a174c4098ab711be1dac18d8a20902b218c54080c3018a08ec0d6881b03560e240dc866d157a177c0c580b100b202ac2e2867b0bb617d440a48639502215e11d882b957a228a40dc23b10362a0406180c5035a053c1c4481b950208ec0d6882b037219b455e85df03160164055814f0b8a19ec2fa85db0bbe062c40d815111460b14464481b831602c4451881590d6232437382c5044a054c007820c841f20ec2298836837306b411d818b018a030c40d81ab035206e42fb820f15a21dbe46482c5107a0164529420f835206ac0d6866d04762af42ef818b00b220d410780f1146d17de55e889b15a2228a1c4c38904b6230456888c887132af444b889b15a22bda107c835113623040788ab8837306e4540886b04762af40d688a315d219b42ef80b100b205c40548145028e15a440486e710260f3c1c78389044a08fc46f876f041e21f418d85f70a1f19d42ce41b9903606ac11d8abd0a1e06e43fbcaf7119106e640d850f0cda08ec55e85df0316016405585c50b8e19ec33a85f50ba621ac0a2814702da06a4574866d04762af42ef818b02de05c440888150fee29840dc450f82da06b4574823b018a030c2878ad110c605c44058a6115a920ae06280c30ace142c51488d315be2baa40dc1ad1502205e47184531013159c51347fd8ace230446389ed08a6230a327ca7308a622820d6c1ad035606b40d38af4835b06b454088c8835b06b45408afc835b19b411d8abd0bbe2bbc0c5805915022bdc05585c30cf2179c0d6864f15f6216a327c1ad0cda08ec55e85df15de062c02c8a8115ee02ac2e2867b0bea176c57480b101860b140a6800f041a089413e461f874a0e7a0d6c1ad0cda08ec55e85df15de062c02c8a8115ee02ac2e2867b0bb6187c162815300222c0230fc16d0cda08ec55e85df15de062c02c8a8115ee02ac2e186790b622ba442d817110022984437803d00d506b60b6866d04762af42ef8aef031601645408af701561724334861f0b8a19ec2fa8ae904e6051c56c8809035a001401e881710de1ff4327820c835b08ec55e866d0bbe2a0457b8aef0316016405585c50cf617d40a385c70cea1724334861f15b220240a2816d0ba606b40d4881b10560474414482b82de204440a481b8cda08ec55e85df031620440dcc82f0fee20ac51581b910d9204602c811c901305c442d8857037208ac10641ad95022bbc336823b157a177c0c5805915ee02ac40d8147028a05b42e2867b0bea166417480c5017a02dc2b8852b0ace15bc29e81ad15e605bc0b8882501ee20244088af908520cfc1d18035078e06dc5158015044a0c7c106889c95f303dc08b4811818a02c405b8567073e027440684531021202611d8abd15022bdc577866d0bbe062c02a804d06322022579ca8110d52b6611d8abd15ee062c06180bd037a2bfa40dc66d04762af42ef8aef031601645408af70156170c33c85e715e62bf4582889d10b62be457d831f0b8619e43138ae904762af405880b702da05bc530881b10de013401e8ad9013a22641d28338960b2a0457e866d04762af42ef8aef0316016457b80ab0b8a19ec2fa82c5160e08341128b04960f2a0457e82c50cda08ec55e85df15de062c02c8af701561724334861f018602f40db8abd15ee2bfe57f81e6960b2ba4581c0b1018609f2580c66d04762af42ef8aef031601645408af714790c6602c80ab0b8e19d4318831906c92bfe14d82f095fb19b442a4ad9816202dc56c4afb831606ba57cc23b157a216c3368845031620040b881ae95ef096c4514af3950208ec55e80c5016e159c1d188a315de19b411d8abd0bbe062c02c825b15e602aa57ac3610a6614f42244af38b8e19d4318831715e301641b24aef95020d8411d8abd0cda062c02c83d907a22b9c42a88a3029e238c46f85cd119206a440982c510d620f40b88a5295db0e8c44e46f782e21bda108c25b058a0044009815307220842575c9ed11b12ba606280c30a16053c5724ae791aa0f5446d4ae38b8602aa56ec5cd11852a6e3e38257112d08ee06280c30a1608ea54ac2c50ee9111e2b383d707b2230c4f688c08477) (q (ReplayFast.packedGroup 6 0x52c1e684970932193c46c88cf087620dc078811d0b9e19e42f381b310c928de1378ad091b30524437814b0c9e159c0d683cd092e12641628197071e236443e8a318e5a173c33c886b0bce06ca46cc569079a0ba429f8533144e2b0c57388d9112210ec14e82bb0e91289e1748ae48c9f0d841ea83d115ce235c3278a888297052c437825b00ea065c02c80ab0b8e19d42e9814911921cb443e8a268e5b016439688d8945709842854a27829221bc12d8075032e016405585c70cea174c0fd883091b3235421d883c8b9b065c03a85cc91930fa41f688d4917b02d4063827c829705240a588bd11b60fb443e414b919222f40a546638cc61a04347858a9193052445e861f11b522f6437825b00ea065c02c80ab0b8e19d431885c50cf617d42ed821115e122661ef83ed11bd21be0a485670ad2226404083e5074600cc45e82e90ae615b4451886f04ca0c4245eca791442088c12f882a90630164444843b0e5a20b2090c05915a6048441848a98ae2159c2b683e9092e032407484ae9133052443d82e90a7e14cc2b488a311b601fc53c889111322b9c1c7843b057620f4078829d10d61d240a38ab29133228c03f8a7911220ba451d819700ea016405585c70cea18c41b288d50876173441e488f914601fc53c889103e61c8a43dc3ed10f621f6137850a90f70fb430f88631001215e12b825d1105187e1f68ac28b9b03c42cfc29d14d108ee12f8ac482930524471823b0292167c43d85bb033201d442b82610b9a215c130861e90af21f412d888f0c3f28a412d80590156171c33a86310b8619e431f85b90ace27b446a88b310ae02042b3876b11be08a41ed861f1035223e0d6885f1452016405585c70cea18c42e186790c7e159c4f688d510ae237a43dc1490b3e21ec0408567018e0e8c18b825113da28a40cc807500b2223c43e80aa911f171c33a8631145201641b188d490f7052443d85ba90bf02042b3885e90f705242cf823b033201d443d887d819a03643b5487b84b628a402c80ab0b86171c33c86750c7e18c4415856713da23540408a29035a215c46f885f87b603a443d83a290af01640408567090a0d8c1f98317074a0e82401c2ff055a1122313c88703ee229211dc149047616ee0a788c88477167c04081491452066403a80590ace08ec0638251073e0e8c1d28317064616ec55e82611132224c01f80d70156170c33c8627067116ee11d85bb04be215a2e6c0d701b2200c2e688aa90af0524415ca4f112116ee0a488a28477167c0a4823b105616ea11dc081035a15a406580d7019a036411d8223004a03241ed88ab158a203a2ddc14905d228ec2cf8a29033201d402c80ab0b8619e42dc85ba903700e404645bb810201d40d685670ad2228c10f8223044a00cc0df83a110fa0e944e9803d011a204a2cfc14908a6236a104c1f711720c144544149829208242cf886e841305242cf8a89029208242cfc26504de111e45681f7111d0826104850a878b0f3c1b2c05914a108260a488d911ba02ec1f588d3078a231c10488a106ca16ec2f943658ad206b417f814911b20c7c1e7805906ca0a6c46c83cf01b201d402c86310c6619d433485c70baa02ac12c888f055a2adc10743c582920fac469831f01760f3c06c807500b2065c10488a104b628f2104c56914f208220a4c447029209bc1328251018e02e4229819900ea159c32789ed0b9a0e8c18b8803078a01641ec859f1035200e06b80cd1005206e02c8a309003224c3b7c1f710fd193e13782650295111e0a4826f04ca094406380b908a6159c0a589ed07460c5c223888d03ee22aa223c85f078b22240d8c1f7114d052e45481f711150526285814908a614cc29e83eb07ce1dbc2244149951221bc0a5825b0c9e114c0cc814900ea016410788d701e203641e980ab0b8617142e386790cf619d431f85db0bea18c42f7814d036220044678ad111160a740dd81e28363235c1e980d9017602d41f588cf088e0f14106414b88a6159c0a581b101020f9c01383a28c9f2a2403181490362096c4378453033201d402c88d701b20f4c05585c70cea18c43278801119e2b440fd888a90030f4c336c05906cd193e03a845311ae03640cc805907a602ac2e386750c62171433d85f50bb6170c33c863f017602d41f588cf088e08341e2814d0b3b00441b1444780b2004c1b243c582da15c42b78225088e026c05080510789111e46b83d3101a021c24283f28363114c0a58a21103629ca0a5c569113a01fc53c88008293051c0a581b10292111c138859d118d111e41d81ad0ad2167446382ff05362acc4344149828e052403a80590c9e215c1f788bd04a20994138826b0cda225c22388a5019a00e41148a5d011121ee01380c890af193c03a85710ace15bc43d808107ce0e7c1d1831706460f2c04188bd04a209c433688570ff922f6437887b8c9e114c0d8814b028e06b42b4820f118609c417f829b15662192327c4530ace15a4162864f004a008401380bf0182088c57641b18362167446382710b7729fc45e459d8ad20b14450807f14f209ac104c22310f6223a0d8c0630c9e06c43fe8271144d06c6031864f08a6052c0a3814900ea01642b383d9036228ac1f783e1151619b446180cd007202041cf83a3074a0c5c04585bd0b7619d433d859d0b8a005410480aa9457114c031864f0ae2) (ReplayFast.packedGroup 6 0x9c1b1836500220c6a3b2c7650b76120c40a476585de1b3651580128c6f0ea436642ef85de0c1431b814f0def0fac45b463f956206ca31bc2ef029e14f41778013035a09842b482ff055a14cc1b085b987da1122177c5b905de065c1c983e911810bbe17785bb00262af417787f700ea0164055880b0b730bbc2dc8635832e16ea2dcc013157a0bbc3fb85b886cb171c33a8631157a0d9444e45b980ea016405585c70cea18c41b342ef80262af40a2807500b2159c2b483ed07ce0fac1c982ef11821f2444d88d3119e1396162825b073f1de405584e509ce16242e2867b0bb618fc0a94393832e0664463420b87de15c42b6849d0956082a177c3e707da004c55e807500b20bbc0a880ab10c2096c42d42ef87de004c55e814500ea01642b8856d09560544055820b093a231c12d88a08417159c2b487750f5e082c177889682a3171c33a86310b8a19ec2ed83c515e226fc461401382a2004c1e682108027004c0a8821184c620620c6c50b0b75004e009814f02a1004e0a8830507c222ec0a883ed031a0fac1828013116d06360cc818d10d1004e0a88305110a05441f3830500ea004c12c88b9063e0f14182814500ea18bc33d863707260ea444a823b1009004e0d682630ad20bfc14d80590156171c33a86310bde2bc400981e282a3054437b85b902a223141f085ba82a316e40d68567032e05441e68211092e2b0c24c8a310ace0f340d68497028a050c2b4836115ce237c040839f10be0fec12f8acb0ec9084656783cd158505460cb85b900ea01640a88899158628ec05585c70cea18c42e980590ffe1cb20a8c635158622442dc8635158628ec5278361032e01d402c80ab0b8a19ec31b85f50bb605142b3856911be223c40480e9058a06ec10883930d82054410683a5010e05b411280a11025293e29d853309c205142b38569111e289e16287768c6b16e431a8a3b144d28fe46a83dd11bd289e0cb807500b202ac2e2867b0bb605142b3856911c61f3446f888f07b6236c1628a238ef2054c27284e70b1218fe07a80f30a4d18d60cb85b900ea01641f383e107d6235c44688d1063e097451e45b98c6a16e431f86f68c6b18d41e683d1079e2b0c40446358b720fbc0d685710ace15b431a89d7895e125a43bc07f04be0322424c081073d206e02c87fe8c6b065c2dc807500b20fa41f683e5147602ac2e386750c6218d44448365111518d603a819700b202ac2e2867b0c6e17d42ed83ed07d20f940a28635119e212440d83928c6b01d40cb80590156171c33a86310b8a19ec2ed8145111e0b142cec59d02a516e631a85b9119621dc37b48cb8ace0f4c1e78a2290ef16e45618a3b00ea065c02c80ab0b8a19ec2ed85c30cf216c40cb814500ea016444782c502a6000c035487581c203222dcc6350b7223041f585ba8b7318d402c81450b720f3403a8197147602ac405c5c50cf617d42ed819700ea202444782110b8a19ec31b85db032e0f3405a80bb028a01d4404888f07260b141d283a707520544466881302da014404e45b9832e0f3406380bb00ea15a41f383eb119e222412e80ab0b86171433c867b0b72176c2fa863710920e4c0038211113608ec10f880b044a0232424c25d016a02ec03a83a5074e0ea4465880b0476014444d8875013d206e0cb80750422226c0f9822110ed18d603a805907a218d45618a3b1092231c0cc881a909318d45618a3b07a201d402c8197103702ac2e386750c621ffa40ac3ef0ada15c425581450ace15a4471886b111e127454a47ff86c60c5c18f864f11b518d631a88c7110e06642dd83d1028a01d402c83e711860c7c1e2862f0c6219ec33a86370b8e0e4c05583a904b2201c11d88968c6b0f4403a8059032e18d451d80ab0b8e19d431885c30cf216c41e8814980b2052231ac3e7032e031c05d83d100ea01642b489d30156096c12e881510fe0c7c11d821f06c61ffc11286350752212440d49d380b217142e3867b0cea176c3188363137f065c0a2807500220c7c0a982c5102923660d6853f0a6615a413182ff060a19723b5ca7b0b750526035800706c505160a481450ed621f42dd476b8ed605240a285bb10df142c138862690cb050c2b4818d137e2184418c2ad05fd1dae0a481450def2b0c2dd464f8ace0e8e04083a2829305140a4863f87da16ea2ccc1f71119052e05585c70cea18c45284145828a035406b885d029616622e7c06504c203222cccac310d50ee6407823b113d06c6451823b1025052e0a280d9113205220a2c149035a159c0a583e5092e05140d88027144d08a643e88088363159c0a483e513da22241148ac3036108a61c38808828b05140a4814b10de0b1412d83d104520f9417485730ada2b0c18842298102159c0a483e5035a125c1cf8075028615cc2b8856913a61dac46f83fb10d6061437b41458ace05240d6814b07ca125c24c808107460c8c18b839f074a27b4437825b032e01d402c80ab0b86171c33c86750b7218fc31885d315e2232c01f81451062009c45383f3077208a404640278102159c1d18323004e0e7c2b7826110be032407089d6828b052c040856702920f941d1832313da06b424b839f074a0c5c437825b00ea065c02c80ab0b8619e431f85c70cea18c457888cb007e171433d85990b7212640dd8015028a0fcc538414b832e05240d680590ace)))) (q (q (ReplayFast.packedGroup 6 0x5ac01180f9031a003c425817b00b20f341f383eb1186230418f815081eb099407a850a823b15c42b3856f00fa01ec04087f9078e18dc42740f59542003c299853d07da0fac07a811d033f067c42840f5801e0fb407983eb079a030405d8aa1041209940d680590ace15a407a884d00ee096c2d1816b015620d407585c70cea174c08d81b9053a222208ec00f07da0fac1f385330a7a0474427819f8b46112208ec19f157a003c1f680f3079a02ec5508209035a01642b3856904a6168c0b580eb078a009c319825b0cd220bc2ea811c84a7067c55e800f07da03cc1e68aa10412211412d8026833f003c1f680f307ce0f3405d8aa1041209940d685670ad2094c4458145109e097403b819e84a7003c1f680f3079a02ec13281ad0ace15a4129816b005e088c177825b0633097443f42ef863e01e4550820900b228f2129c00f07da03cc1e68aa10412210412e8026845301f4516816b004603e40c6c18d0191082606a80d910cd06e600781ad00b2159c2b4884d0b4605ac41a802f01d6046c14d8aa2833f168c0b5883701d6167a0c6c0e10311054618c806a81eb003c0d685670ad2213407a889a828b003c0d685670ad2213c44e80f5949a05aa079c19b033e20ec2d18852804f016403c85a70789003e00780d501ae2174013800f01aa06e2013c02710b2003a013c02707c22b0c00780cd81ae035442e4027801e036406680d7019605140d685670ad222ac462880f07720994162807b0d7e0324009c3ed07d62a9a007c013029e004c00783cd14f5003e009814f002609c400781ad0ad20bfc01380f504a603cc544829b00ea2234156883901e2065453440f5804e003c0098a8b113e01fc53c85988027004c57240f383ee009e00988b3004e0ba4007801311560f843b54027802622cc009800f11560f8443e800f002622ac1f088a5032e1f140a2807500b2159c2b48857110602ac2e285c70cf619d42ed85d301ea229c013886301e6224c55f8a23115903d600988a5032e003c455886d01ea224a007c013028a159c29f85330ad2003c1e683d1079e232c404822914f6009c0a889ed0876230c445818d10f505461e88150831b0aec41b8121858a0a743a240278ace2922007c027029e009c0c68abd0fee01d402c81210b76065c05585c50cf617d42ed8143001d06360138a2f0241003e4518acb001d04860098027116503ce21d8120804f009c0d6856901e609c417f818d10fa0a9437b418d802608240c68a7a8413229c1f58a7a81e7009c009814500ea01642b3856901e6082455e887d15360fb41f383eb07261f2446788d311820c6c44d4209804e08240cb81950726230421d8832841308240fd8886841301d402c802701e6095c05585c50cf617d42ed8209058a003a104c02701e60634285826b0edd06361f5815183ee2222079c013114e0fac51b81fb1105009e013814f004e18d401380f3157a004c0c640f3804e03cc03a80591476054431a80aa82a3171c33a86311035009e0798a7b002603cc43e8027032e21ba013c01300ea016401387c70156171433d85db0bea03d400782c503ee221a07ac07500b2004c3e380ab0b8e19d431885c50cf6176c1028145157e1672013c013004e03d442b8255110d03d6013807500b202ac3b78a2102a1009e00988a51126288401340f381e618d400980f5157a03cc0a7818d91661fdc03a80590156171433d85db0bea228c00782c50b75003e0a2807502a6003c13a820c81e703d406381ad0ad20fb40798393106217ca079c3ed01ea031c1b081ad0a6615a429e880307ce004c03a805901e61f1c05585c70cea18c402c89d314a2230a079c3e701ea2af407940f5802620ac00983ed01ea066422340f58026063410280f502972a0c12c888281eb03d41f3814b0412222a0a5c07500b2052a0c6c569018e02ec00980751002088c0df82ef031a095453e418d818e004c0c643198b6219e4316836285df0f9c02c80ab0b8e19d431882ef03ee0f1444542ef818e0636439888281eb0f9c0098627004f004c03a805910ae009a079c01300ea0164449889704ae009e4e980aa802706b4009806504c203cc1e680270bee142c2dd8a29028a06b42b3856911c60b1446a86c11151009e07a83cd04c20d841ea83d9004e217c5618ae6804f159c46e88d7004e125a07ac3cd0ace0f441e788cb1012125c51b8027119d03ce0098261035a0bbc079818d0026098455e8065028a06b4108850b0b76228c2b3856901e9084651f83e107d62342079c0f3042203cc00981ad04c215a417f82ad029e0d84299853d0b7103ce009826101e6142c2dd801304c20634079850b00ca05140d685670ad2223c07ac2c50d82032407488de81e703cc0c680f51132238a07ac3ed07c22372079c18d00262af40a2805907121fdc2dd807500b202ac2e2867b0bea176c0c681450ace15a444782c50ef20c640a98589119a003c07a80f30f9a237c4e4820d11b613dc2738526871301d42b3856907ce0f8446b88c50f96139444f431b858a0e7a0c6c01304c206b40c682ef832e21920c6c31b0026098417482ef03190d9624e86d686370bbc009826100ea016418d83890156171c33a85d30eca21f439688e286370bbc0098abd00ea01643b286cd0fee02ac2dd85c70cea18c42e2867b0bb6004c0a28075035a01642b388e3092e) (ReplayFast.packedGroup 6 0x15a4522821e802b1724055401395ca004c00a8a8110a9005600a80850b75005604288db010a00dc00980c3016e14ec2998569002a088c019803b01e6051201dc0150ae208ec1108533010a14ac29d856d0ade0f1c262855f11be204c1d4879e802b004c29f8533002a0aec0428a3b006e02c405e814500760dec077853f0a660aec2b98571030a228c1628569112221ac409883d053a05c4378403b80760b1429d853309b215a4448883d053a1d1a079c4d91395026e2298150810b2a04009403b913e216c43f882f079e03742e640378026031456185bb0026031456185330a7e005415d85330a7613842b985710ace15a4448883d053a1d1c3aa8acb028e08ec0c286f2802b004c0628ac30ae615b40a28135061d004e0098855002616ec0098145006e01fc2b4825f0446009400a801d01ca03241b68070802b065c03a8013147615a401b807f04be088c012823b15ce00ec0428069002a222c41b88d7101a034c2e6401580fe097c2b4821f044a088c52a81b7040a01d441e88df03621c8c46a80f10029021603a81970a6614f4224803b80262b9c52a8569006e01fc12f8223004a087c112823b04422a9c034803b026a22fa034c0e907be0322009c0370026097c2854015863e01041d480d3011a005428785bc8077003c3f4800f0fba1fb43ec87cf04ba01041d480d314ba023201bc037007618d442a403b8076212c30f80f28077187c1c940378bbe00ec0348855023a16ec46d853f0a660aec013814501ca00dc448829d107900de16285670ad21aac35687450e920e3c41e839101e222440dd85cd024617542e986690cea16842fc85dd002a08340a68037010a08940b6809b1025047603488a281df011403840698a7e14cc01d82bb001e15c42b782651542048414f884b109e1f4c420882710a20184072829d00d20fac064807b01de0472090caa1007615c42b3856d027201a4033836107d6275c55082650a7e14cc15d85710ace15bc09080e5019201ec1e3814b11861ff44628637100d052e2b38569058a1ab436086c30d7a083c1c6829d1115048629f85330576003c2b385690fba1f443f387ef024104e655082650a7e14cc15d800f0ae2159c2b787df112e227443f882f00c2039414e806907d6032403d86b30d6203be1e3838d0d5d01a6299853d0c3e112201dc03b02722154077814b028a16ec42a82c508760d842b3856910d6205c0a8837b142e01a437c81711025054647185710ada05420a5c5bb11b60b142b885670ada052c24b84af0a6614ec27085670ad21ddc3c08767071a0fec3b6414b8a6614ec27088e308a6052a0a8c4ab02d6237a077c1390bbe00ec0a2815108760f7c01385bb11be0b1452a83cd016a224443581bb01ba02ac2e2867b0bb617d410682250dce05340778131104905460a8836107ba236c2b685710956238c22982110b7605ae2b38569058a1dd424e886a82a3236c47185330a76138422985bb0297159c2b48a26828b003c3f8413980262b0a07ac8c501ba2182066c00f0faa03743f6403b8076228a034c04501ca018c038403b9542227c132800f0fbe0394422889d00c615c42b3856d10b6004c30f80c9095622842298364804f009c12d8259110d009e18c8896801f009c01d8145004e053c01381ad0ad209c417f829b150e159c2b4807d035a05ac0758a2d02da168c00780691566067443440699052064c41d400f804e003c01dc1ad0ad209b417f82ad054a15a401d81ad004e0bfc03481388077054428585330a7a0fb407a400f804e14fc299803b001e168c0668acd060a0ada007c0d5001e20fa01dc027035a159c29f85330ad2067c12882ff053606e403e85a3145a05ac15b816d005e03ac1828223029600ea0dcc027001e210412a85be833f009c0a7819f079a29ec013419f804e05143ae85670ad201f40d6816b01d600bc516816d0b46009c02c82ff04460a6c01d80770156170c2e386790cea179c2e981af023620a20a2c14511b2009e0138ae4828b003c55640f587d61122013c0f50b7603d40d68027033e09840a28150833f03d451d8027035a159c2b4815100fa168c0b5814501d6097c02c883d114622440cd829d037606e42ea86690be105162b985710ace15a41144027804e030407a81510b46159c2b480bb035a05ac01780eb145a05b4551829b0289063603b8a68828b20f4559886a807720bc559885a804f009c44c82110a660d8401380c7001e06b429e803b10be067a01dc00f01e603d451d80c7017606b42b3856902a2168c0b5802f01d6088c42c8144804f02ec07a81ad0ace15a401388c9031a05440b580f9157a2bdc00780f301b20f3402c88a300ee02ac2e186790b62036402c8825007601aa0c6c00f004e232407980f5147603641e680c7017606b402c85670ad205442d1816b005e03ac1118145070e27b45398889106a01dc14e8638828b0f3402c8209028905ee0c68890828b0f3406380bb00b2051443f882f00f20a7405588e114dd009e06380bb01ea06b42b3856902a2168c0b5802f01f2088c57b817b07ca094c06c83cd018e02ec02c8027028a208c03b803b0b3505ee07a817b02a1094e0cd883c841301dc05585c70cea174c0dcc89100b220f40c6c29d023505ee2d18af482a3003c42a40f5801e06b42b985710ace15a41328aa1041203d4425807d145a)) (q (ReplayFast.packedGroup 6 0xa1c0d6465f890202640c4465b84c60bfa32cc659062918f623b863c8cb31664257465588f612a2326c4770411192e07c81628c93103410446458a920e2231ac6e10b2618d231ec4af09520c542cc830e8c77152c1c4463981c6027a31bc05107760c8c1ac46358ce61b82318c471081a0b62276c4f309d918b620681ba8c5713dc33e83a109d9189e2ae82b48c4b0d2c311c40b0415188620582d88c3f0d44107461d8c2a27f454c461b8aba04b415a460b88ea182a308c55d025a110a305c15d05a917fe25b80348bfb121422c4421881219443218420876313e41d845f9896e12d401a45f782ba17d620982d48be70b7c2c345f182260b622f7c429071117b653382ca8bcb0a0c16545e384d20b4454745df803607622edc0510139175602981dc87af016c1eb89e302350bc612b82f08ba7153c0ee45cb84ae172c05582f08b9b11ec0c445c9808a02722e3c493082608b22e2c1a101fa058a2e1c503079112b605a80b30a15129e2568577094d16fe209846f091208b22dec0e904f912f62c084a8865b12f42a3432b865a0cac2a345b9864e0d622d3c40b0411092612182488b4327c40ee459f80c6069c06443098612161a2cec0e90805166e17b80c88b33098c0d580688b13102c500457980ae0d622b5c3ed0a19159614182c68ac711f416c456186b600cc0ee43c194d61a8402e417d81c605f41e0809c8abf299c33e452b86420d62293c03306b5143e4f881d88a1b09c428644e7804a0762272c0b105fd09261e1809e848b09242c182448997038c1df809e8993283c5354327864e0c942a342bb8b5e162a15cc55d05750ac6158853905710f5e1eb8a50898f01cc40e44c58ad227ba261c18f10210da61e88af080d70164035414d80ea0532046c0730119054e03a8152811301cc044436780be0da20f1c05f06cd017602e81e2823f016c08f411b80b6046a045c07301150a5e2a58296852b152c14a42998a960a62211c549084510862a484208527152c14944878cee19321c7c681071d11b6340863a88d719d432444698cf22b8a233c6250c351196312860a888f18942ff44318c4a1792217c65f0ca910b632f86448857197c2f144298cde19921dcc66f0c790e863468660873f188c315439d8cd2192a1cdc6690bd90e4e344856a87231a1c2b5438f8cfe15aa1c4c6850ad50dd6341856a832f0b140cb825b05e1089e078805b044d0d960328aa286c7152c548436180fe27da10dc07f04350c6e2a68564863302041cd40a380f6028a04fc07b013d0c4e2a784c483cf01940f3430d81020e72177c081074107be03281ee83d701940f541e980ca07a20f6c06503d9088e03f8222843b01fc10e42d78ad20b5a16cc55108550b562b38466853f159c23442538ace11aa116c56708c908a60338374813b01ec04e40a180f60282110c54f0985087e2a784ca8423153c263420f8a9e1322106c5510861082e2a8842c8413154421441bb8aa210ba038c06100e106e62a68562836f15342b041b18ad20b620d6c56905a9059603e816482c701f40b1416980fa05a20cfc56708d902161c38084830301244ea417f80ca26ba007c00f0fd905ee00787e882d7003c3f14167801e1f7a0a8c00f0fb1052e00787d28273003c3f3411d8c0e03d633785fc81a706042c2817e81a3283c30e40cd892e104c23540ab8cb6188204dc3130af20c32042c01304c615a4512853f0a6619741828012804f01cc068822d00820222009c56d0ae60c442b9856d061e009c03280130b4614cc29e82bd154600bc0668a128077003c3f24027802600ec461800f0fce01f42b985710ace15a4013823b04be088c0178169031204dc45a402780f221840a18a9f031e168c04280270b762a8446280f5079e02ac2e386750ba622d40c7800f0fce04dc410403b802604e451d85730ada0c3c01d80e5026e026c069807d0ae615c42b385691549034e03085a30a6614f4038837b0889026e01d80d3026e168c04d888b03ea21e204dc83d0336209404d80ed0239034e01d813701ca059c0618aa90316168c03e85730ae2159c2b480d3031205a407588db023b021403c883d023a02ac2e386750ba605ea09cc26515761422066c1a50885021602d805d105900ee2d1807d001e1f743f487d50fa209740c8829d0fe201e402e800f0ad2099455087ed019a0f3c05585c70cea17bc0f181b70376088c3ef4013802600ec4278855010a21341ea831f02722af42ef884b107e0644042884d00be211412d884701b628f209cc03b109e004c55e8855010a213418f83d51096211412d85df1542214441f805f0322037451e412384c209f201dc56d0ae600ec1884121837a077208ec3cf11bd03ce0958444813728cc435403b8026026c0a280e504c22af403285730a6615b42b7853d04fa0c3c01d824d008a01c415e813503da03be1b784448137026c0098261150d034e077886701a61fea077c0dd019e203a04dc013157a177c1c9809b1186231c22985bb118e0f5c4308abd1542021446280f51182082c24e805f015617243348659090d026e009809b01de236a04dc01301e605140728261157a15cc2b6856f061e00ec04d811d049a09f208ec0e504c2019429d8533008a01c415e837b09ae07b204dc8e30136228a079c01301df2a9c042c3eb146d00ee03282bd0c2100de03f85730ade) (q (ReplayFast.packedGroup 6 0xd241ec3470de106860d080fd02c920ee35987629073102422a4837806a0a3c41ac4170a8d20ce3de84850f6d20c600f81dc905f009405f822286930d241e5482d86aa20ae0eb820e9053152439c476f86aa0f2a3b2c1c504ce088a379cab50b190c263fb830888a711ec3b741498af61bca06cc0d902910f5e0ce83d68333066422946538aa21d920a6c4f30ca503c6078814c89bf069426f4805834a20123efc4810fbd1ebe0d387ae82470394091467f84de19fa2fbc4750bed0926071824882d3159c2b481690062285406283a30346004a230c1a508c11dd6022877482fb01340be41c98ad20722413c849061a103419181ba904b15144f54823837a079a410c9b904610ace14382b2903b09840f6481b805e006c0ee4819837a07aa40bc545056d028607180a0902b0fb4357c1ab092d139e27386af132d204e07484a69023156c25984d688c3040c23045c981be1722407c40d05a920360d2864a901712ec01a46ed85fe0b744f54361838a0d82021c0430671137e1f284de8dd31ba40e986ec8a13156426b45078a0e031c28448099486054a403c1070d59201623181649007153c3aa44e782ea05bc4a6423d833a046a00bc23d002e139a2dfc5bf02c920062a081ba8fff11f410644498ab21122184c30b06111ff603380630a8214d4224417b88ca0a62060c0c1015e05ea3fdc40b0c991fe624481648fef019c0318a0c845708ac48a417b877a100a042c08502f51fc623e85a68fdf18cc52b89e114b2002453547ed89660c4a3f4c5410a6a111226fc463092d136e26f853509b51f9e3f3899302e6255a3f3c17502de25223efc50301320f2a2abc55711e223940b888ee8aaf155c47481731201155e0ba816f11cd0afe17087de8373155c15f81b88fcb14042c347e3818202f40338063088a104c24b465f85ce197a3efc47502ba060a3eec60305291f6648581f912191f560fd8203133d1f4e16e83108fa323d40fd897a8f9f140410f47cd89661372379c57f0de505262da863302910bc60c882f08f97157419547c9844608743e3c2870f8b0b7c16b47af84da20c2230c46114211e060e381e68ef30b844e2445388a6054a3bbc055070a0d6a1cac473072a171a3bac0df00e11dbe17381850b9a03e4508466185ba19823b6c06300c204ea3b5c06503d200ac06447678ad20b742c3476588161d762ae85468eab16544f347498aba110a3a3c47b0955198e27984850e8e148428e866309d11d1e24284f30ca6115237bc5830b0206140c1804d013d1bc625982208da713f404383b987120ee41d94455890a1152362c2e70a06026412546bd867a0d3c01a46bb80a2028a339c54b0ce51a7e4ed86e28d1b12cc2c9c36f09b90c6e1ba89fd0525034e069831b0d89034e35d828501a60724040807f06361a943a3819f0db2164c36986f10dc9164e37286a50d7a13dc103847d033e1b642a8868d0dee164c0a3869f05ca161c27f86dc8e8f0c6c35286bb0daa1b942a48745850a1c8a396c02b03cd1aee35d831b81a60c6a391c2ed0d191be61fd84ae8de3081c1c689a88d3b13dc34e43c789020f1a361c97112ca05c449540d38582034a359c28105290cde172833681df156407746ad88ee1882348c96f02e2248a339c60506c5072605c80b701020bfc009419f810201f4238869081a706dc36286bb0392034c34f81470db219cc23886d50d520a14040807d02120a5430089b30826067c17686f08ce71b140db81c901a61a7c0a386c281a71aec339828500f601f423f84810daa152406986b3020e2774354464788ca191a348c40d04a519ce172807b00fa06120e4c6910ce6072435446918ce61aec05c802b00fa1ab40f3869103a61aa2356c225003200ac0ec46738d760a1435282e30d52152c33981d105261194356467380f601fc339469193320a744c04673849a140436e41b7817202dc0db867305fe1a42356c6e509e60e4a348c69106361a7c03d807d0d5a266a348c2c10d221a7a361c6c30db11bc62418a048d7b152c354469182661a42339c6bd0ce6164e2c986f08ce719cc35e46f780fe01f416588430abd1bce2e9824c8c2f13dc10382cb09d610a430b46738ce61bc617686ba8dcf0064370c02b03b917be2f784ea8d9f0e242d685128d6713cc27c86ce8d631ac4359469180f61a44358c6b112e605cc4a9469180f601f435945ab8b561a42359c6b3131d1b5e14189dc8d9b121422b46c3810201f4304c41304a5131e172830e866f01ec03e847b030906de17286bd140605b403d807d01a606140838133026215dc2408475036e1b4c36c86d50d521024040807b00fe2a64304842d08460cdc372838d12c224644d48207098d06de2aa81b68d8305d40b7894a8d7f121c34846bd8d7a0c6c36246bd85821b12359c96702ea2512358c16f02e224b2357c17312b51ab64af817113411aae0ef811a8d430984344468d89ee081c33e8a67058d072e0e581cd0a8d1a260de81e88d0f03a420245f588e617d211bc04d01c208dc04f468583460b440b146838812115a340c06300ce110233fc4d303dd19ee06c83cf032919e603f82690191132613681e681db03b4078891e832b016c51c414d832a13242ee814c8cef015c01a46758972156c2a3466f85d208140d64653885e1a54329842909d219a628d858a8ccb038404f466185e6) (ReplayFast.packedGroup 6 0x11122cdc2f50b3513662ac84d88fbb05741294591839a14762ca848785c20bcc54e43ff8b2a0fde23d84ae85fb0bf433e43bb8d1e163210ec3ff07ee03220e6c21d039a276c3dc41cd93b608743e0821d13b61c9c39f854b09ee07342a2827f050e1d7c1dd87b3090a1e5a1ddc21d13b6121c23f82e102ba182c2c8825309261a3c3ee83ba839b276c10e87270e7e152c27b82e1039a1ecc242838f071219f434784290c1e14722f8c47f0be10eee23f81bb030e0eec413480b8ab2151c25cc4b910151b6e17488848a4b057416b44c58a4a115a0e6c2e1113e0732243c9db043a0b843dc87270f521f0427b8549090e1514143838f0d1e13142c8c75f0c16120c3ce448793b608743dc87a90f821c9c27b82e1090e13162c887b2890f1b6c170815d08ea0b5c4f58865006617dc209883d0926094c33c89fb06190d861408553090d07360ae89eb098a21941b082e102ba27ac0e6803305ae0bdc23a85f70826124c12988a114120c322d4c4850b5218da444c5430a1121f630786828c8f191c21148678a960c6a159c28710ce0aca42fc60d08ad19a60a181828a3b1474102866909d5147624281ad13d60ba40a18a630a3a115a2c8c4850a920e3c2c8868f0cd11646242838f0cfa1a3c30783a10b2218dc27582e910bd1e262a98a6287fb04cc0c143f587ea0ff23adcaab08851c6e1378780843b276c10e46b9882a0dac19946b587ca212228dc4150a8d0e2e1ed884885fb183c22b427780a2061a10ec2fd02ba087413b873d0e6e0fc4387871b0bee120c42c872f0f3a1a4c2d6878884ef087417e815d10b217dc241875b0a961c6c161838f0d1e21f43ce867d07420e3c347866b0ea21ad438886b907e212842c8858b0a26064428d82770b960e2c274487d8ec61e762a9858a8eb7152c38d875b0f2f154c15d470b871e1a3c2c8445587ca0c3217ec2fd0e760bf43a1821d0e6e0e3439e8a030e1620a422a471989661e5a2c9c5590b250bf610e871911120bf43cd879d0f611ff6284826f03cd1e76392854b071216b41f8878984ea144a38fc36f07091c36140889485fb1ff443e84090a96222433e89b3072210bc170879d0e3e22241c8842f0c6e050c386828705ae0bf44f58361114e153c2b4855d0f42151c45587888f3b280c4448391085e0b843ce88a51386050c3dd84830f1121f6444854b06ea27f433e89b3072210bc3de872b05c218dc242814310fa1cac14382d705d2163c28f88628e3f1c3438f47fd94061ff2412c1bf1125084625982108f4f0af430d479786de14221d4c3a90a251e26453836f0ab2137421f836110490c6e140831a8edf27f4431445585c2115238cc7190e651cd612f83108e331cd410e8a0305c21c643c788890f1a152c33e89b3072210bc38f870d0f291c7e3a88553090a162a38cc7a70f121c642a5876e8e331c6427e84f50e3d1c663cb84f70e31223e4e086828e6b223c399470d871a20e2385c70b0e6a1c32447c21d111d22963ce88a50f62116c3de488f94061ff414382e10f1e223c1b088a9114e1314432801d00660d6410848a9850e0b4415cc12d0571223e444854b072210bc14389eb028618dc3c647fd9112152c17087a50f4e1dbe3d6888f0f311b3600e803306b118de20486cc843b0b8410e88a7090213fc31b8347041e143c04a8053030d18de10e8a0905c2229c24084ff14061ff4209839504a6101c3b7850f041e18dc0c2476f890213fc04a876e8ffb13fc10e82e1114e22cc2878312843b13fc0ae88b30ffa01f41108341043a198418982e11152286c17a88b5068e1e4a45ac559152522ce24084ff003e02541aa83ca8637074c18d48ad84ea08ba455c559092e10cc1f684e091532b040ec828d0359226e2a9858c8ffb05640aa815d00fa12dc25a89df0ffa226a453c543096e2192452c7b108121e9a41ec0b71079210603e802111390876420821c914722640d648a1804a073c10c80c8843b087444d489f80fa00ac43247fd892e1ff210ec0bf04391cd627e8734913b0b5c0d8807f1131226e1708899006a05644324899851a0a3c01a467b80f219ea44bc4b7039d22562a589dc87970f2c1e4489384be0872448c3230619223e1c68454911b153c2b4828d096e151a445c38d0cc521e627988789113222427a84f70e39222639584fd0f45217e102885e8e3713cc38d488782260622442c45702860b5a431c1d3052520f606181ab13fd17f627f883c89df153c27f877888ab19f43078389085212142fe84550286148428e84ef14c60814431488389d2146c2c6487f821205ea43ec76310f7074c42d487989f61caa439c351041121be19182ee8e3713e427d871a90db0d443f8486b890a298a324c4710c9121a62ad84bb0a8d219e1b081ac90cb27ac16b826904391f7608387dc90c70ba40d848618a960e3a048c48101211de62b4877890bf050c0d845ff843e0c4c1aa85fe8cdf19bc2c6485d8ab20dbc21f485b85020a4a0bdc17b07251c2e27b84f50e15216616e828705e60b5a42bc04f013910b61c88605052a10b4292842290ab13d43cf485381c60272428c1d10525213e19483e30619213604b824a909712cc2ac85468be715a42f943cb87460f6c1e5484781ce01c22f2c1430bc921161a387de87fb0ff406446d78a961b5a421c3a306620c8c1104841839a06fc189483f882e))))) (q (q (q (ReplayFast.packedGroup 6 0x153c2a685510f510b2e14182070595117e2a982ed0d150cbe197845f0745167e406822c8b3b085c16d4527803a149a051c04d01450a4614886208ac31404189451588fa21ca282c8d7006911ae20987e2889f16042c18184804b00cc0158025003a0b84451444b88161574413442588de11ec0b2441d8b02161412543bd8c9e0c8c00943a5826618821cdc40b0c210c0e356847705230154104428585da0a1416340bd87da29ea045c291011602f2180c4ff043d0a460ba80bc845709ac111421b89e6086c21484e91106145c2d7421b8d260e2428a858c836b06d40b9816f12a906d64a381751321064600f8070831724dc4b6817112f103de4b4817112e902f64a8816f1285022e0b9898c8113074c39f40398e5a0322013c02d06b5005600a8039004e1ab44a5813f02260b0437e4039802a1ab41a5811313b61c12013c6ad002a033c4a58499036a17ac2f485b308d619c4099859508ee12bc0c584a9035203dc03183ef084a015424c8027061e026c17282e304e600e413280690d321a5c2a5869d0d9d00e604d830f05c60b7407482e500c60f7c2a8843d025a06dc14880350386022420183a506a2022c37480391221022620e834b12c2112c374890e804f165423b84af031612a40d480f700c6109402a855103220b8c16e8303087a02f410d88c105f209c41488035038625844888041004e08ac044421b825a034a0c8c59508ee12bc25483df0aa2161c18a83bd04c601a42ce833706961a6a0c5c5690ace15cc4e480130f5e04cc042831481830b940c240bd8396086a039c1690295017e1cd81b2802b0c042c185950d5a05c4067894b093210742df8015062a04cc02f88f7130a258448285b480bf16541808583002a0c54356831108ee12a40d5805512b60ef40b6808300fa03e4325868505ea0b0402f89b512ae14042b0824480bf0ef4041802501820d2c2ea82450a09005624c80cf12961ab402a85bf12b60c041de858308ee165425483df02e205b403980e908060cec1bb801512c216d41cd81b30316064405e807d0b9e017c099830503f6261a05ec39b0366064405e830512cd02f64a2899c80bf0c3c09f82630b3d005600a890711fa01f403181330c79005623b859509520f7c0748499083a00541318305120601f42cf813e802b0c3c02f8015101a04cc47b40159082005405e81a51139017e09988fa802b03a41ef85cf032206cc2f5839b08d60054128825d00d2018c47c401580be00541ea844f121223fc486891a8b7f1ab40b6894b0932107447880f908ee16542548805034a16fa478c18f023205c4067896511e1251620e8905873a112a180c59508ee033c4a581710d5a12a40b685510ece20340a585870932107448289610b6a0e6c1ce81b30322063c180844b02da2512180c30112cf04cc4c149058b2a11dc067894b02e21ab4254816d0aa21d9c406814b0b0e126420e8909120a06444b2c1b30bd611ac2254905920a0c044814961807201aa478c0cf1212261401c818f11e206ca4afc0b1018a100a448c3db1121256e2ca8477095d255e38b80870f0d253600d894c92a70a14164494d80620d6a148c03300620a4231fc18f0c7e046a4a5c59508ee17064e684ae873f0e7c2e041d9809207740ec89498a0208820e2c1c504ce079a16ac2dd05aa094c1f283230b3622724a2c17502e225f4406899c8d7f04b409f43318a820b54129833108a9163e35f858e92330bec04d4915882e111230cc2bd0135115e30c84568b57154c2d58a0490ab21543e0477985c20b5c29881b100fe1de428189fe921b03f440244a187e21282407c471101d242e2da806a92030b8416b48f582121aca478ca6d00d5149616e85248dbf15542ac86de91df11c411648e9869619223e4c26b03961f2206cc3d101b1170e04c85c28fbb11d43ee484180322102416c5031059187e27f861e919b140446647ef8a961cfa351c5690d4518f62ca863c8b9706442e5405b80b61fba473c27b04f20322471c109153117862f08a9891c313cc27c87a291bf093c1268279044523762428a04879301ec04083c891b701f4040825291b304bc222841b0885235e45288a6856f049415b48d58a6e14e408248d3896a0d0c110489388ea224a15ac5430a6a0ad2468c4d10a8d173617285cc8847102421148939126094c2e381a50191233e2ad84dc919b12dc0ea8312919700d40ac889c9193049c082451b8aba146a117c207045d231e24484a8918b29dc0b548358ab220d2454c07d00fe27aa3aec08111510a7e209875c819b033414f48c380ae0882460c13f025a069c17f45df805e177a454c32300690bbe17784b50646083a414c8a90e1d1a8e019802f0ace284435180c50c9f193c00947e3865e0c62340c54b105119763f186808c4f04b432e8627117709b40f4441b87d208a20adc4750836056c45d88bf88aa094a45dc47511260b54186815b13bd055e0ab82d49173156c4528546916f13f411948b5831e0652459c1d306c522ae0d5844085470a8c22248a98e62081c3a148a78aba20d2452c2891149132e02884ca914b0a2c01a48a18d7a227e2ae84170516151a087c47f082200d408782d88cbb157432e43c781320f1a158c12d05610a4614883268b8712042e1489388ea08b2442c4150665219627c8392907b023c0c244538192023c2294827825a) (ReplayFast.packedGroup 6 0x142418043123e040c017844903d50346068893a81af20ac49440d181a224a4093891d033a03fc075826503de065403cc043123e00c4017807700f2249c06b893281a3049c48e819d01fe03ac06d8921127606540178077124e08ac021891f024e247407582c305a224b414e823d01a20bc206bc3e7044605841d1407581d60652021c127028623540028914801700144988127123a03ac011802911d6032c47c80c9126a0f7c1ed893907ae24ca002c127123a0014005892512560a744968043060a24a2021c04300bb07dc472400b9156002a021c00b06de049c018801b008601c405a89e5082e110a005c127123a03ac018800b045201d449a837b11ca017405380a514d6077c285405d8062002c1148075126a0dec4728127123a008c01488eb020224e40ce805d0196035c064892904c223ca080c075126a002c0028127123a008c01488eb020224a42cc80e9125a173c14e8924820300c4005822900ea24d41bd88e5024e247406d810100b901d6093891d00ea04060c7892080eb002c09382ad11ca23e448e80ff01d6017433d8933065e23ca02ec127123a03fc0758a6b04b60652005c127123a03fc07583cd07d20f8c1ee8939126624d40ce807911f20652002c127123a03fc0758005079a0fa41f183dd127224cc49a819d00f223e4534400580360abc00289350016211c472400b8bba001449a8023005223ac07483a6800b0abc07f88f9001624e402188e50406047c49485d713c209642d285b5124a01ac002805c801723e401882af0452105c093891d01fe03ac3fa87f3033a0f4c53480750016247c492810103310abe15788e509aa249412c85dd840624a2285c37715c224ba197c127005e0f4c49d89390cfe0a2c30e832f02090966017826104b11356157836983f62392157c37b126a0ab62888929079e24ea08fc127123a03ac08f425b93c2000448542599276134c0f4425191d607e40fd8929108223920f7c023005223ac06588f901920f8449a4199899e13542a340ff9276096412880eb005e17741f583ed07ce24c449c8933033207bc14d8629005e0964128819903de1fd43f980fd01fe0abc156892d0f920da20ccc5dd07d624c41f38933063e0fb449c8259015203ac018801b004600a43fa87f306ce18bc525825b058622640cc850b0206247a12dc5dd07ce24cc1f6893907d624c412c825101d600bc4758223124e096c49682ff0f5e0a6c314c3d71239177612c8251004600a401788eb01921774111892704b624b444888728bbb00a4128802304b200c400d802f0fea1fcc44c841703d2142e26688d084b3094449d850b124a09644938251005e088c49d83e712660fac498831f07da24e412c892704ba24b405480eb05860b4448f81990bba295c1b3436984b6249a003c19b000e21dc08dc8f900d5001e0cd8007000600f408d89230bb21a845638369115624c21f9c48914210f3e1f588eb04ca008442043a792760ca61328a84862f16fc49041f5905624b20c8c0e707be01844758021019224ec13781f512490606132893a80b7016c1b3404391f60ca44998321125e0c5c0c88935074e0f3c49a88f9124224dc24f83f30c8218a402189230302209a0c8c8fb01ce064247dc41b03ea22ac49241f583ea07e44918181125123e606e892091ef07dc49248f383f62492478c1cb0445036e06d89209157134c49d41a7834e22aa476c00d06cd23ae540893a90472394411843291af095c494893b01d20f842e748c1857a24aa1e0c5111269002e004800b0781224605a80b1016602b410088e501ce2104441c827126910e6074893507a20f4c21c893090ef077c56d48739256165c491484180c20394064482f858605b40b1467780ee096c52c4327864e19da415c3051255209e2888928903f0a9449546c3876a224230ec46313d910e621d8938886707f449143ad8c3a2a5a1d5c08b0d8506be2198439038d035606a81ae83470b7c0d1415788ea055a1d3c3a712fe0eac49a43a7875a0e9c49942db82620b6a26bc54f02410b6e26b881e8023065402d801106cd068e16d81a303591f663ec88ed03f223aa3ecc1fb0406257222ec1a508ba28523eac7d50fb120160fa81fb12211f4624b80cd01911cb63e8872d03f223ca400c0e5009601c2273c10911290f2627f83c88317139c0c543c988fa0d441e4402193b600823f1c34b0b4d03362b380bb016e020403e80cc8e5b07ec101897a8dd30b74454469f8a06271a010c6e300420dbc36546918d22258a01cc94f131605cc4b74021807200840dc86e28d370a1c454403980421ba434d881080431a7c0568021016e02ec05c80390a16136a374c9db0db91b3e03f807d05be06c234ec2dd03611a6e05d80b90a1517fe27f85fe8d3313fc110469788fa0d44400861e89eb13d41c74693849a093c41788768d0b0b7c342821711451a1601a8161113919c628083571055052612680e10139034e25b81d50c3d00ae298857f005601fc00c807b11520524069461186da11122f4c119090616aa2dfc0d500d516be1c183850c220efc2ed457d82121cda294c5290a5e0db421f83df0709135e2d781070afa153c29685290afe1534297873f0f22042438285e9088a10fc0d485d509ae13741f6826f0b7e0624308c0e301be0e122f4c36f0bab153c2a687be8b7f018c09680388b5f)) (q (ReplayFast.packedGroup 6 0x8ae27c8894844f106c3f441fd89e622520fbc321089507b60a3810903d907d60a3840908ae254a067c12d01dd0236067808c83e7157c54641ef82121b5a0f6c5e101a107ae27980ea83c714e422241e18a7214c429f854511e1077e1768a0481bb043408a8034801b037400641c789e613aa0d9c4f7045d056e017815a81af165406b41af8b2a19520cec401094d066e15e89188333102c1814169942603e42b981690ae21fdc03e80310c9e06241318874832f0b8446541958826224a0adc01b02b5064e2a583608323159c14f418f88f21be20c6c28910d106060ed81dd037e10720b1c54b0e7505862058a0311de0592029c053140d055e29b881682a709b40f6414f8a060b4c4268898829b03d4119411f85ca2a7208dc115069a082a08cc59508f60b9432c805c8207051c17e4101820e19a207fc4b30c3d03b61b78559081610fa075c9db0e85039e28185f281cb13ec1ba40db8a9e1f9206bc4770951035627d88ac81a304240bb40cb87c2101a05fc559088902f624a8156815f0bcc143861a81570d1c18040a98d1e184c30684c50591029e2ca8766814b06140268182813b167c304407981f2059203bc04d10a501d6026809c80d720144898201134501a6173818280cf0a840f28597077a229c193406585ba0c3a02fc585061d01762ca84c680b70b9416e816280b30e340a68458808702f40a7403f868a1ffa01ec501041d008e10382848023042c32f400b8a92223a003c503078d001636f865c80070b9418840018002000c492825504ba07d44944003800202a400180ad00b62394475803d125a095c46b8929126a001c0114001801624a402d88e503ee249400589290002016c47280050865002e0008003016a02cc05680e9126a002c12889248017002c498805b11ca0f4c49c893b09a60172005c011123a016c1e883d9126a24ec0058938800b06f400180b300b623940f485dd000603a449a893b07a2134c498400180020014492803d903e016c4728a1b0402248a002c00100b623940fb80d68003016c47288f3000a24a4000892d0047016c4728aaf124600f40018011123a03a449a819b019601640e289270cee16cc08d40058002016c47281fd03ee001449181bd1249002605981e6800b000c059805b11ca07dc0f38924800324b402f8925000a0024000829b002224740cd80030196016c47286ab00d5001614d8011123a066c00180cb00b6239402c846914b2179c507800500461772002c011123a066c00180cb00b6239402c800511d624d407489211252089c2e5891f105e0352011c05b000e2392008c12d0022000c02d88e5004624940218559007d008e001801112420194498843b1272064c074893507a624dc24f805b11ca204c01180cb00b201a41b7874d0d8e019a034c7590c6a019e0f0846880cb008c5208003002203a449a83d103c500fe0118a4100060044059805b11ca1fd43f98781086e24c421c866c8047000c02d88e50022017c49280430ab216c406580af015a00143fa87f300462b84491892f155e06f41558326802324a4008812d1252000c059805b1045000e001805b04062392001c9290006016c472806511e5000e49d802111d60994064800300b623940fd8201124a1a84491400391d6008400b893500b623941f3893307d624c41e28ac70b6e0fb449c88f900be2494268806b00b6239400287f50fe6000c01f803d125e248c55781bd064e0a6c155862880bf0da402dc07500b6017c494405b80ea24ec010806111d6144449a83e100b5017e034893112760084490806111d6005c1328067126a032449988f907a20fb418f893906ce064c24e805f0c6501d607280e7110501a649d83cf125201a407383c080d324ec1e7892907d6008403088eb00b70324137801183f22492006c3d1031e016c006801080cf0f9c132884080b7063c02d405d91d60fa42ee82610ed6010e40e80e9126a001e495829b05520a9448e80071259008e01e8316802f03a4194400b91ca002c011892900ce24c41ea893300ca249449580bf015e0f343fa87f303e6248c13e801704820c2425283b70809002e01088eb00160994034402380ca23da005c92111ca24a405280a703ee2494011892d00ba0a6c00584990c7e06cc00185eb0b6616fa005c29b11ca002c05383cd11d61fd43f9849700861574228841301da247c56d81c70ba2175c52580ab02a6065c1618223124d0176472800b1045010e3fa87f300b9008e49088e503ee249400587f50fe6010c011805d89be24cc1ea893109a606bc0f4402391d6002c076891f00460b0c40f82fe808704641e688eb043a15ac26984d112620f54499846b0889008e053881508a22024261400b84de23da002c8eb0052008c01880051262010c48f800b079a0f641ea83d1127624e4499893508c60c6426f821d07f609bc13289251252064402e400b924201d449d8079001624e40688127123a03fc07588b480eb01dc03a893a80ef036c0c0892880eb01d44928127123a03fc075827104d624b4493819b053a063203ac10104ce249c03b80ff04c224a406d8127123a09b4496819b00e9040601788c103cd0346011802911d6032c47c80c907be24d2005c005126203ac093891d020208f42ec8ac701a224940ce80ff001623b4534400b81b624a4130800a82030344492829b024e) (q (ReplayFast.packedGroup 6 0x21c390421d843a0f3a196c2390005068e3cf87b3071a1f020b2c1a302c908fe0e1832c809f013c11f440f84f206d615584ae81ef13cc3e04001836a03dc000407780ee12ba1ccc7950f0e0e343c643338a6e14d419941498292091a0cac567081d02f605e83990329011e02389d486570cac2224267917a099a263c37103c1131625784a901d20f7c20144c3810e22da0bac1750e590f4e41a83d300690d76018835c88af08242c0820e87b321bc0098a47143e215a1ccc39901910e9e23b875486cb0d94264831086b308141364235846a2092063c0c714c90cc62b3847501b5094e20683d90646094a16fc675074e0d62069c47502ba0cc2002c69706a2034c0eb8004822701fc03d824c80f3044c16f88a900f203721f2c2df00f30a3410b89eb034601e2168c2d100790f6620688bf101d0f2e279838e86331f7c18c8006844f12cc11343618a9613d2197c2e310790b4e16782d2861b067c1ec415b8062056a167c4b508ad05ce167817285ab15a419742cd91b60b520a7c2cd029d025e367836080ab007c04b80550795027604e830d018a192c1f240f988f6173407c80c080d3044c23f806885530aa42f844b982261ab2256c1ab0cb508fe11f8664894b1654257449f82621102246c36f119a12cc3fe848c83c314c40f0449b909e1b0c1c140f38ab20dbc079432985ba0ca2246c5590d19107620e824688d7027431843b78aa20eda234c0dd0c41118e0a184618106030222ec3f709961732087c343021d116617380da88af0d0434c400980121f32229c035069a146a219c4170865087e1a1821e889311ec2ca89f888730ef4156c30f09520ab4257426f8b0209ba21bc4bf0371098613085bc87c302cc0638404843f12cc1ab83e0819712b406541bb843e234c2a780210442150429d8535037510ce2ae88d8883b215c12544118aba102c16c421f8042087c18983570699089e25a8226801300241c143d98c620f64324440f88de161a1fac2e5110d0f9640783e5013902f620980bc83d3282c0f443eb827a04fc0238846813b1034238809c831301440c442d98aa2151c2b882d887c7021446243e18aa20aa41ac433f88fa0f8416c8209067e03721f0c47d081e0aa406e8353041906660cc835b0ff506ee02981ba87bb0c7c188406585e601921edc46f095e12a424682aa87b30cec06e42b785160ada1ebc2bd02310f560f288ce87a710541b44329862e0ca2054c2ed11ba12140a380a8802b10ac35687fb020e00521e8c477118d00560bb801502f10f3e23c84ae879b0b9c1e3c099090206121e2c2ed1366299c502848312a6050c40743c1828e07ca001c59500050ef62ca831482330cdc08c81ae876f102c1b441fd94220302031c2e700c5076614081fc800b00140ec41b9800a06e2105c0050415079e00281e682e300140b84251800a0942029c00500a5037600280dc8233001408c414f800a053a1d3c00509710da6002880a86cf001451a4327800a0c9a00bc005002d0d86002868486b3001445c434d800a17e21a2c0050fa10cbe002883686530014451431f800a239a16ac00505a9065e0028196832b00140ca4319800a1d7218bc0050b35043e002810e843b001410e4309800a2292181c00508a50c0600283f485fb001444c42f1800a2272169c0050bfd0b4600286bc856b001433c42af800a18f2156c0050b31032600280c8855700144da4035800a00d2154c00508210a8e4af87468337030c058827d0335018e2818099049900164ed800480c316541728314800b1b24002806100c61ada030c2bd00c1018e2ca876d031e041c35386d1050208aa030c06300c204fa150c4710c5905d63ea81750fb10a7e17380990a06093a13bc05504ed07862a185390a7e151426e871b111105ce13481e082e3153c2b4888d106d00e601c8690824304840b9817112ed0486000816f12b100e601c817502de250205fc12d027902d62ca84a880cf1ecc24287b880930d741ac84ff0fd900260308049037a135c05f8071001202b405980b50d12156c14f84cf02420c84452806705450a7e0de8049017e002403880ad09ae0184150829e854728640dc42a1809202fc0de812d00110a7e2ae84450fd214f42a281b8853715243d441d9882206ea0dcc51b0a0904963dc87c10cc61eca05fc0bf037a06e409081bd0092018440c81e9024a077405c85f903b106e60dc8819037a22ec05f82bd056a0762105c0dd041509be2ba84ae83cf03bc20a883e837302fc0de81218092077425981d8817f008402484d7037a018405f881903d222ec0dc80c70f7e0ef415040bf809206f403080210242079c1bc826f05361af426684d7113e14f405f426f837a20440ee41e786f204840de8061054504860108379037a012403082a903ce2064137829f02410aa60ee81250d790a8e4d880be854312fc450429f897e142214dc0490241010e0218012850b152c43f426d85ba06b2113c22713b10026004807084cf03a4203425d88c2203422e82d884b71e7c27e872684b31c9c27b87c084af14542a0861e83db051c0f688e3093621f4300425586420a8a08bc40b0412112c12a839a81f704b409e8117005e105c07d80ef0c4d0956190841a84a3102c310844b01ba0c8410440278032009a120c4b3007908f624784a8845f273435f4117825a04f435f8047022d) (ReplayFast.packedGroup 6 0x31616e821505ea06c2031c4490399011e15e80468023120417380990022018a058c1d708a502b60e98672813f027c10181ff1221027e48b8201134902064ed803e80a71b9c0294037873e0ce2008c187040a1792007c53b105a001c28082cf0ac208841a3801114c20efc3ba816b0a22003a008c573002201c440080b3006e092a008c56700220e8c1f381448023004c1f185970075001e0088081015a02ec19b80070b860d1c2034095871a086a048c549085900fe3a0803f0f861e841b0866b09f203141f7851301221d842a5839308ca02c201fc6e3013e02540a687410e0e02443b0828109ce1eac23e8895020e001401f8790818b1d0404a870701221d84140854b013e1b8c062814d0726119427386b30f56041c23e80050f7d03163a0854b0f4213e40628605012a1c1c3a080910ec2256c47a87aa818b1e8427c87410a960e242d6839308ca1eec1f880910ec2144c058c1ff10b502560b3809f012a09e400187bb02961e0c10a86c50f420b8c0d8815d0f6a222c3e1409582ce052c3c1809f05c6141c04a80b1018a055406d87bb078e1e8420283f102fd02563e187930dc60c8c04a85450f261eec0d98387034502563c9816702961e0c04f82e30dc606b416b8525042e05643da80950f420e340dd8595036502562818301012a0c620ddc16702961e0c29287b5013e0b8c16b81430f261b8c1c680590366120c155874682ff027c0a5878302ce055434e809102fe036c3dd87c50a8a1d844d389ab053a26240d4860b135a12143da41b382ce052c3c1809f0dc61eec33187b508ea14940ae8545065e182c24980c882cf0ba43e184f302cd068e0a58783013e1b8c3ee87b511161e84180800682cf02443b085530e82152c345414d89e61f0a0a5c7410a9602443b087c309e6117a070c55305da21aa04fc09f0e0e1ca4048876101c21e840438741027313ec13a887b03a60532070c7bf01c20d4427f847d0376177c12b40e18e82027c1f5872909f602443868760813f1d0407087290272027c3df41398f421ca409c872909fa152c1ba413981221d844fe887a81c31ca43e181cd0f061d042a580910e8a1d82011c553004502460488577015e1e0c07087410506152c17281390c320ba40a5872902ce050c53a82c903a2119c14f88650f41059e0c18185020e026411587a082970a0c0e9886304ea13ec11941398e8202bc3c18273027209e439481b30f8504e60488307057a07a2048c0e1023e0be415e82e5062a07943a081390f7609cc3c980910f4213e41f8886106a9024637183010f7e0d1c27f8845012209f209cc3d701c303843d084f9015e1e0c3a08283112a19cc08383eb03a21efc312822681ab074c06a40e18e821f0c27980af0f061c1c14184e7077a1eaa04fc7410b2a1f0c27787830506027c3b78614813f0a0c10382cb058e050c174809e81b7017423d82e5030604dc06d809f8006017423d82e5030604dc0c280e1014a165409c809f0f7e13bc0d18783029608ec1628166827311ec17281850b2a02643df84590662004c35a81ae81b711ec1728003030a03840528595027212ac06d87be8957027c0d187be87db1bd40848752820b15042a18104802f005c1f684aa898f0944387408981121c9a016c02d098e0f4a229c54f08a513ae13a81b2843f156c2a78569043e0a1c2dc402380460bb437941b383a606cc08e88b289cb075c0ea8034887b015c02888de886b102c1a1835702e1068e2a781a282f7152c0bd435d886a10f40e142d380360d720d1c4ff136d04960d1812480230b3c00882d2824304844ca81210d8225aa26fc6cd09b90b4e466803503ae0b4a26ec501096e075410744d589e61e52210c44b06d6037215bc55d056d0d563358512808f046402340a394b6028a1a0c4fb0e1d08be0848421045d06e6110831300ae06e207dc34106aa0c22051c0a30281011e02380fb12b5118e38481090f590fae3d581090e0d094639081090dd50636205818d04a108ce303860101ea299c1198463152d0c3e0a3873a85f715d42c1831483cb0b9417d830e80bf15dc02f4157825a03bc0f381e502ad01fe1b5844480f701fc03d824a804b085c01243bd8b1211f408b43498c06184c0804095890202541a4410b82b2042c0c141f183e20c3a029c053056300cc41841019532040454b42a3834a0a8a117c1470c6d013602688de83d307a415840fb845e1fea023c12d01f60fac02384a50b0a0ef222ec5c90bb60dfa05ec02d0179094e2388252886700c421942ad8ace27b400983e90d5e15b42b88573060a0084156414f8b2a117203ec07d029d090e07c82430891134627e8672865b0bcc196866080cb0af4032447f81661394188420d939a04dc106445787de129a138c27106210cc617383308447153c2b3819f081a19240c6821e831304440c4404d809a088a105c40b04150c8e15583fe81f70af407d409d88d618c432483230139089e205839b089604b420d82270686115a1fac47f07e9011e09680bf008e04fa057c2bd015d0bbe205855d025a1d6a0fec2ef002503e623d80f903f9133e0968226864b0af435f4255864a09520cbc34f067a065a087c671021d133628088028997042432388f4829b053430342d58ab20b52194c55d0a8e111415380128447052403a80b30445086610c8328899316540ca44af8f32)))) (q (q (ReplayFast.packedGroup 6 0x165406082a301f101c604c85cc80d7041c21a82a08023041c008405f9042191431585ad0751014e39b86ef010e1c3a026c7690f0e1e3437e8795028e0162025c32f018a02f2024c30f0e6100ee564824e8027162400c82e30816280c08d80130b4e188c32485810076012403d804b041613741f285770b020b8c026818108fe215a026c2e3049e11fc03a404b8b020b8c1b582550562093c0be80df08b90126024836f0101012602485890026188c324803b021a169c2bb840b0ff6046c501801905c6012c09581a102661a1c05d83df03e210fc199801e8097162400980490ff611041ef86868093102c2c480130c46192401d85a700320dfc09b81310882111429c833300f212b402f403b8716274435a849f06fd004e1a58a030b1200644ed88550fde00ec04e801308ee009a009c2e30026008402480b50b2a124424783dc80931624501803b00320d2c4ed8855013a1fbc013403b93b6280c009833b0816046c17182f1012e0684077803e8053084418840278ebe1ee43d980e10efd007e01a82fd0b39004e50185890032007c0d380290026031c01340138676007c0d38029007600840868427034e0cec1a5840b0236280c009858900320b8c06e82fd042e0f941db814900920e9409882f505f6012c13d85c706ce1dda025c31f05f501263f48153039d00ee205811b1406162400c82e30c42160408981490bc605cc13482ff042e232401a4029803e069c19d834b0816046c501801300321544014855901de03b40e18127061a00d44ef81b7092e1ab41f281dc8053007c0d3834b0816046c501858900320b8c01486210c62160401d8441034207742d081bf143a196c20e403b8c621ab40d3840b0236280c00c82e3092e031c0ee881b013d00a6014801f034e0cec1a5840b0236280c009858905c61544213810d00a614e40ee86e7037e00ec03785c90262110422a804904c60bec125404980320bfc06485c700f100ee1a5840b003e04342a8801300a614e40148589070a126c09f834b0816046c0ee81bf021a007c0d380130b1200642a8835d02c21bb406b83e08053007c205803b0266078c014403b8696102c08d8a030b121ab431086310092110409a85af007501264f485db00770c140c0402986760d2c0098551081600ec11f401f803e0de41b7834b0816046c19d80130aa21b8401481c3007715543df40298816046c06e8035024e04ea013ca1d0cb6176c15a8244803f0db41b7850d06f2006403540138b120064171840b0ad215bc299853b0a7e159c2b881c905b2169c148833b10de004c0638a1f140611a401380750292093c34981c5003d009e2b3886f002615a410781bd0cb6007e0428379034d0066013801f0032102c225839b07d200a401d8371009215b42b38571055a193c3578209148e06641df83ce8093112c1b8855d081615440e186e710360c9c105403b8736112c1f48551022e08a42b887ca80530e6c22583e9140604b4013801f0032157420585510b1203bc1b5823f0ada14ec2b38571055a193c16c86af00ee291a013c01f13b6102c0968029004e03bc3df40298052280c09680190aba0b8c20585510c46082408a85810ae2044c0a4820703960372013c029089604b400f8527129a009c19080dd006a012c09d4029825a102c2c485030fe2158c1a982e30226007c00c855d081611143a4832107d2106c1ad80290ada159c156864f048e09a435781ab043900a6205855100520b7a00fc019003e194c267803b0032007c32984b708161574312834b0c9a23a4099875b016e108201dc019003e194c25b840b04d9007e2b887e30a7619c400785670ada15a4280801905c6102c2a88411041221bc009801f00620ca415382a506e61d2415686af035601ec52380770606043c10981d5112d00c601d8a1900e1007e2b881168033150c00c8949140600641458289050e14fc2ae82e3081615443f886230412014c2c0804c8033011c00c82890516007c0fb8034803f02dc0cf82ee80330a1c144801f00320b8c20582910b0210f41054029806200a401780dd025e27cc1698049003600a401780fb001e177a097c417025e0a2c00d8029005e15742218611122a0ddc12b81e7056e0ae440d85d3098212fc0dc8191139e1aba0f3c12f005200bc00d81e7051622ec3d34257857a095a024c03100360124219426d828a189a12bc28b025e00c400d802f005203742ae89150c4e0dbc02440fb8a9e03ec21b4255896a221210ac393112a1194141829903a61c5206fc0df06fd009601281cc83830d3c19e83090a9e0dbc259821507a5059607b88e1000e21e204fc1c1037e05944f8406b80d6207404f422f9606052a110c275098506e6110854f113e15740dc8255006902762068a01013907b60f6822e847713ec4334233890a1c2a115c2ed1135089e23d845881b71ba406d410b85c2042a10cc551074d085625d83d4800b0f2400242118616103a107c56707b102e605c8218840f105419540098012084208cc2c1023105fe2b484b30a9e1404466817f05aa0f4c143802c83d3276c3a741bb93b61e420d9c9db0e7906b62a584fb072102fe15e80be800b11f400241a393b61df2073c47901cd061e25780870af905fe461831282d70fb439741678b0a06b40d8828f0849053625a820e82970bdc3e941458a9e212a06dc31704d9) (q (ReplayFast.packedGroup 6 0x5c27880fb05c6096200bc04d0dba005c15e803f02ae01b4192401780061d7c0138085007600fc001877f0ebe0bb439f8283002d009e001877f0ebe0bb42a987b90e7e0a0c2a58061140600ec01387a900d6237434786130aca138c3e04017882621742f480ee80071cfc057875f011a026400184130dba154c3f7801708e60e543e080f707120e3c214868f0b16163424182e90bea08b40af8387072e0c7c276807d06b1000e057875f0e7e000c3828067011a02bc3af82810ad201c4470889509ce041c35687a880cf02bc3af87ef0aa6019c07b82ba80071cfc057875f0076280c3d4840900060734033803b024a1e741e6868f0286217a001c003011b08ec393401780c21c1439f80e50f52042405c808d002e096a072c73f0c62041c42a80b98e1a0266057875e811b0b7436e80f701321cfc04682af057a1c343af40b3806602cc05c40998dba165403280990e4e1e441ed82f504f21f4a04cc75f0536048c072408d823601860468099039a018204cc08d0e4e11d402a875f0fde1cfc14087c10e461dfc0ae80c1010604e2046c08d0132197c083873f0efe03dc36b409982ba0f32046c4750e7e1e7c209808d0efe057430587dd00961152046c00300ee1ee202ec1470075005e39f80170e0a1fbc3cf87b90f82215427a866b07e2144c3c881ff00260a143d44017824a1b7423a82bf02b60574088804b003d000e23d8595002e01e436e800305ea06d43c840038b2a11ec046800280ab015402e40618f821dfc39384eb0e7d0176393873f015e02b43bf405580aa005e00b877e80ab165423d832d0131005e39f805511c20b9423d86dd01da1d7c15e82c30b2a0b9423d806100ba0794139831f05d2005c1a485bb0cd60404289848b08ad048e4fe887b0e7d047e36b877e82371c1408381090c621ea2089c109075901c6281847900e10416082834c805b0dfc026401186c62a640e88010805700ac016410f80560632080c02b048503ee01584c881f300ac0ca40f580561122079c02b11e1029e01580a681cf00ac1b440d5805616e205ec02b0321026601585f280e300ac3aa4015835a051c00a4055805611ec2ca82e30a060354038869f01320f3426480550d46077446f403b93b61ecc073803b0db2018e0bf803e8077018c3cd84f900561dec39d816301ce140401d82e700c61e6c33e83750ce6299c4fe81d100ee1ec423d8755017a0272073c72501e600ec2c880f50eae154c2c6868f0c06039c39240f580761c9417480f50eae08ec39d40f5839a165408f40f38f6e03cc3bd406380561ecc27f803b000e03d42b4806281eb1dec01d87b3000e1c943db80f389d61cea073c87b0e7500ee4ed803a81ab00ac07340cf857a189a01dc73b01aa1dec14180cf0e0600ec00c87a509ce13cc3db40d7807e17f402640d5815e00ea067c72509f6058c1ba89fd0e7600ec45980af0ef500ee4ed87b313b61cec3ab816300761c9427d831a8077276c01d879b09f2140439d87570502058c1ba89fd018b0a4c04fc1d100af1fb401f403b93b61c0c39d803b020e042400287a48077276c3ab873b03b21eda015c04d0056153c2a680d70f7d00ae01d802b0406015a015c02b007603144404057818a1f6a01dc54f0a9a1efc015809f0fc200ec02688b109a60e040158057019d027e101809e80af015c26b409f807614443f5403b813e00ec0158203019f0804438409f80561f8401d81ff0fad00ee01d809e818b00ac0fd81f90fc1027e2a7854d0f7e01341b783828077015c015854f0afe15442bd81db0562174c1af83bf007500ae2ea802b0a9e153429780cf0f2100ae2ea852d0056031458188bd013e048c420826509b1027e06285d50a9e15343c8809f04c21c7a062c5d5018a035406bc52f01de04d416d40d5818a14a4062802b0baa14bc079831e818b153c2a68790813f153c296854d0b261e42026c9db009901ae2a484850812163a026c73300d61da402680f880d7013438b84fb0e6618ec07a806b10ce1d3a035c04d0e2e1ccc330820501a901360dd806b018a1e3c02687690ad21bf4266800f08ee027a026c1bb018a1e3c3ca84f30e660a0c03586fd09ce1e2c23b82c3099a003c2b3804d0906035a062c79500d61bf4399854b09e60e4c23280c50ed2238c3c5845f00321d3a062c06b0dfa1ccc2a584f3072611941e5868f015e1d3c359879d11ea041c242878b0c621e32035c1bb0f2a03ec3b480c5039a001c06280fb0ed20734080806b0bed0406062878f0f0e222c3c640fb818a1e3c39980f90376001c03b878681f302b438b40c58e6603143b485950f2a13ac38b81bb0662003c1cc8075009e0ba410d404f801e165419882270006013c04e40ed8aa60bb41a483ba818b15a42ca80c50e2e089c0dd40c58a3a1d3c11d8732811b08f418f406b8e66152c2b386cb08261224249849509aa023437e83930376119401f81450966156413f84e7052a01ac3c5408d82ba11d4062832f068900de01b808c81bf13e425040dd84ca09c2061c4fd10cd02b627d80ac817b0ba408040bb86860532007c479001e1332054c1c10de1027e3c587330f0e042427c870d015e07a203bc4f907e201da04ec501001e07f2042c7050f7202a43bf407b83a6088203cc2e501860bdc0aa814b030606143bc82370d3901de33988610cd607fc289407588f6) (ReplayFast.packedGroup 6 0x5623d82e5030606942e68595009608f41ff8015062205a407a824907860114262813b08760e0a00ac5cd07fe038c2ca847b047a0b940c181a5002a0cdc18b807f07f618e400d83f280ff17341ff80e30b2a11ec11e82e503061dd4201813b0786168c07a40758e721d4c39080c30f31014e02984790169014e01784a700a61cdc1f781eb077200fc2ca8335000612f4378407384ea07ac289406b88a2125a034c451109100ee244803a80c7057401d406188e200ea02fc46f00750176209803a80ab159c01d401d803a10f2025c015029d012600e80b28083159c04e403d8c12125a01bc225030d00d62ca8438805f000c01786a900c500be01a8681005e159c39885010d52013401b80a9007d00de0f5845f0e5d00d601784710fc60132017c03b006a00bc0d985010d520054377804900c100d639c8681006a1cdc01d873103d619141c88429085e07ac002809500ce0b144de40358e6617f401f4023800a1cc401b80230e5e00d401f4037905200141a086810e7209d402f80030e6e13fc04f89ba806b00d42ca83d108ee0014398827510520d0401b85ef0a4612e4377867d009217b201bc7310a2e14640e386170cce050c02484470dde11841184035800a000c13a8829068206cc01a803b0cc6222c1c387370b1203fc4fa81d104ce032c45789ba806b088c0014033821e045a017c005090a13cc44580330e6e1a0439c84090006001c377802f02061cc2017c005005e00ce44587370b120132017c7390d021214279800b057608cc0a1855305d21f1c39740258cde071a00fc75305da1dca008c28305021d2a002c011000a1eb2008c07500260132002c07500221ef400780050f0a007c384854906ea27f402e4011802200ec00f8709009a00143c2807500261eb40f680ea803f03ac008803b00ea00543de8165000a1e142a5837501c227f43b18a99020e02fa007c8e1001e03da002c04d000a00bc00f400580ea001400a803500d21eb40128011106605b4075804b05020b0c01d86e5006600f41748901051e00da01ec0f10b5500de3e989010d3a150c11a82d1000500d60088075000a0054419804b0076050c0ac803500661eb201ac075000a1b941fa8093003e0aa2012c005002201d400a8833009600ec37285770216007c012814300661eb41fa8093055100ce2a98683085e1a542c54025804a0ba403a8005007a15dc17186e51202060c06080a50d3a151429c82fd046e026c1fe807e804b00142bb810b003e01d400a87bd007a1e8c1f88165002200ec41980eb00960a042a982e30dca2814347846d004a050c0608069014a020c3d6803507620ecc0358387066a12c435c4025802200ec03a8005002a1ef401b804a803f004401d8075000a00543de804b0dca00740198025003e0ba40a180378b5200da01ec00500ea001c001403794061eb2002c011007601043d68409000a15a403a803711c201c441987bd01d61c2402582e30dca1acc2658601066a1e54307803d1072151429c8543070e000c35c882d02e10106020803781d600dc3de8073020e1ab4231403781d61c24025854b002201d401b81430aa600ec17186e5090a21ac17482d7051a0154231816f067e037c3d1403781d6012c1408005112a01d41128011007603ac0258709000a01cc41980370f5a0106470886d01ed00de14084090d06002c328865713fa190c0c98431052e108c18e80d102f2010401b40738ad201d403888e100ab03ac386804a800b03ac08384630d5a03ac00280110096154c2a588330575001647080eb00ea001407b404b815e1d8a01ec60f13661b6c50240118006004403a82e30dca140407d808500aa11d40ae80d302b6023401e804b00e5023623a815d065e0b8c13b82cd0832007a02ac011007e12cc02a8287017901560468075007e03ac1718501010a152c1ba89fd096600443b1870d10b6041c23181d100aa19c405d81490bc6025a042c07501d60014046854b06ea27f4042883a800b001c083800508c5023601f80750dca00440bf80f6810b02bc008c01100ef238406b80f68023021400880eb08c61b5c3c24011810a1eb42a4878502ca01dc03a80eb06ea19f44fe8a67002101de03a80150f7a1e143d1807701d5021603a878500321d8c1e280eb0a96000c33e886d11c101d6075872b00ea02b43c2407d89de000a03ac2dd00ea0bcc15e82b30ab600fa03ac0eb0ec608ec3954037875e00da039c47502b603342724067871a116c29084e880bb238c075405584a60a82027c1050625005e3b986d70e71005600b801502321e4200bc0150b2a11ec28084cd000e0cc40538075009e023c0498017018e100c4e74017857a00c200ac59508f612941fc81af002a140426683311086010a00ac1190007005c00a847b00061dfc02a875f05da1cfc17283490d1e077c00b8015004f11ec24180b4802b1c1439f80150f5204240138003023d0056382801700061dfc39f805d0e4e019c00a803a80cf1c1402e8727002e256c1f7873f0a96000c324846b066a0ed4369879e80bb005c001877f0e7e0a0c36e82e3055e0af43af86ad05da041c1d68295028e18041e2803a804f1c1400b859500061dfc36e84f1004e0964171806101f20172030c95b08ee0b8c10c82af041a01ca013c0170e7e1c14001877f0f52009c01d814702260bb4023875e804f))) (q (ReplayFast.packedGroup 6 0x462a580770cfa299c102856505d201041c48429002200144de805c80230b0c01f80110ab209ac079401b850601dc27387988023140417182c30eca00fc2ac8719048212cc00e852b09c1001e16180010a9601dc1c984650026074402680ab000500060018001000e006c08380bf0a9601dc1c984650a020044062401b8002001c00bc077002e05ec44a809103a2000c13f8011066a090426e80ce8003002c010854b00ee00041c7866b0006006c38a82750a2600fc02685fd003d006e2a58077071e1a3c0838673045602fc00d40218a9601dc10a401f83460fc43b8401980ee07ba009c363001e0a62006c0ad0dd5002e00680af0016004c002400b80160024128823b02d5004e005854b07961a3c279867d07420b7400980158a4609fc28f802480272254005c015001207ac38786810cfa26cc00581b3015e1cbc3ce81eb0d020e242d6849d00e5002e00486810026002c24180528027017c01d400b83d61a0433e89b30e72004c00540158dde07ac0048681072219f421589b3002a000402981770906004e0a188590025005600a801909060174026885d007d006600481eb0d020aec05785530e5d00560d981eb00121a0433e89b3090a02bc009c79d0e5d002602680810ab20dbc009834b0011004e00c8015081602040778131021a04541b7801313b602240ed815100420784073401b83a61c4200cc9db0c4a000a00ac39b08960fa400c8047002a169c030819b00d5005600d80470736112c1f48a03015e097415e812d10da0d2c1ab8343027a11542138015016e00f200dc9db000500560188032801f1bec0848772801b0b84003800f039a00542c08575001a113c052863907ed00360078007039a02bc0028015001a050c031801b004e016200dc75104761cda00ac57500f9003600683ff000e1a94006847b0b2a01e400a82f50556013200ac3ef000e00342ca807d0e3a00142b480f509e20b84188827301d21bdc0a180630a2619ac306871300cd003e006856901e900360e680078006280c0038559007d001e003801509be005401f82e10ad2003c3308859050e1a6c0ac80b105c21a6c00385010482087c049800d049d003e0038015007e003c1708569003e062400d401f8966252200dc0d50a56078200ac03f0a021fb437881d5091a0b84179869b032d003e2b4803f001e015424681d703aa12cc0038949096600ac2bc400f8aee121a006c2390fda000a000c807009a276c00086d50b2a063c00d802d006a005416e800d036a0bd40148074801b201c083804d13b6000436a801b001a04ec037800f002a123c03d4015900e01344ed8001003e003e0268107001a04ec0378015100e276c016816b00361a040008595031e1e6438086d5094e12a41fc800f00bd003600a8807009a276c016816b00361a040008595031e1e6438086d50072017c006819d094e0fe4007c4f900f60f043b9400d802a00b440389db02d61a04241800d001e1e5a006c039094600540268035026a276c40380010e02003401b401f805a120c00a816b0d0216540c7879909f2007c3c440398002201c02689db0e7216540c78799002a1c040218045098e13340014035803601342ca818f100e276c00080150e021b54083813d028217241d580fd084a016c01a402d809a16540c7880713b6000400a8701020e0af4032813d028217142e4808a8037041c00d82bd025204f200dc807009a276c00080150b2a063c0b580750002201c02689db00361dcc00a87010d0216540c78799008613e41e0800300be133200dc015009a276c40380010e021ce43408595031e1e64032814b02d609cc140801b09f20dd400189fd0a02031200dc7390e42006c43d811d098500064038015009a276c2ca800100ca05ac02584c7005a1bbc43d89fd031e1bfc27e8068805b01344ed80150002152408486a900fe00e40d4802d00e21294247806f00f500e600a804d0a92012c4ed8001021201fc354800d05ba041c09d806f00da0124252826f091e01ec0d2850f009e022401c407b81920b742ca82f500f5012602689db00de0424354804b0b2a000403282dd07f20dec11780c9009203741b284db007d01fe4ed805280f71cd40b34071809a276c08486a900960054000800d005a129401bc1a9020e126421d8127084a062c2ab81210fce11341ce80d8805b06a416e859507f2100415583170622097c06d81b1051e1fe2006c595031e0054083800c800300540268595031e012c0838001001b296c05086bb0276129c21d802c8003005402685490096276c40384c700e204242ca818f00f60af40b5800d0e6200dc083807f000204ea006c9db0e6207ac0a181f28003041c0c5841f000217041bc837d00be1f9c2538121028e120c49e893f03ea0bac006407f809a012c2ca818f00e201ec08389db100e00542e28135057a05ac084873105da1ac418287af02e901ee00a8107027a028c2e283aa80e3201c00a804d13b616540c7804b098e1bbc37f86fb03a61342025c9db005e012c4ed8015008601c408486ff09f201a62a48374809704244fe89db100e00542ca804b03a2015e00180558a02015a025c36310b61bec032816a808b021c084807b027217ec0b589fd00ca22cc3b9403b807602d2021c04d00aa15c42ca84a5031e0fe42548069008500560d781070029006e39c81d30e41) (q (ReplayFast.packedGroup 2 0x40078016800b152c03b839308ca0e24214838f0d1e002c00282dd002a214402b4007844a000c000854b00ee001c0078214800f08940054003800e000c0568720800f000c00080190019000e000854b00ee0e4c23282c300260744003801b00060b8c0008501002209340a480510f9d006e000801b0dfd) (ReplayFast.packedGroup 0 0x276c0048003000a0004011870e800b002c001c02f0003001c00180050e2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21484 : (runProg 6 (evenMask 217) (s21484,get4 s21484 0) p21484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h55 h56 h63 h64 h76 h80 h84 h90 h96 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21484 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6056,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u52 (R u20 Z986 20) 52),Z2074,Z3563⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6406,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u57 Z1239 57),(R u126 Z2394 126),Z3875⟩,⟨⟨(R u65 Z430 65),(R Z6764 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u96 Z1633 96),(R u126 Z2816 126),(R Z5019 u60 60)⟩,⟨⟨(R Z700 u80 80),Z7174,(R Z700 u80 80),(R Z700 u80 80)⟩,(R Z1867 u116 116),(R u126 Z3207 126),(R (R Z5577 u51 51) u117 117)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z6136,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1074 u117 117),(R Z2159 u46 46),Z3611⟩,⟨⟨Z297,Z6484,Z297,Z297⟩,Z1369,(R (R Z2478 u46 46) u64 64),Z4221⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z6886 u80 80),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,(R u65 Z1689 65),(R u57 Z2945 57),(R Z5275 u60 60)⟩,⟨⟨(R u71 Z742 71),(R (R Z7444 u28 28) u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1922 u117 117),Z3323,(R (R Z5745 u51 51) u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6244,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1115,(R (R u107 Z2237 107) u108 108),Z3691⟩,⟨⟨(R u71 Z329 71),Z6576,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u96 (R u76 Z1439 76) 96),Z2605,Z4392⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z6918,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,Z1744,(R u121 Z2961 121),(R (R (R Z5410 u51 51) u60 60) u90 90)⟩,⟨(R u65 Z845 65),Z1965,Z3380,(R (R (R Z5858 u50 50) u60 60) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6316 u80 80),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),Z2334,Z3801⟩,⟨⟨(R u71 Z363 71),(R (R Z6700 u55 55) u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1536 126),Z2665,(R (R Z4703 u51 51) u60 60)⟩,⟨⟨Z644,(R Z6995 u28 28),Z644,Z644⟩,Z1765,(R Z3120 u108 108),(R (R Z5501 u51 51) u60 60)⟩,⟨(R u20 Z922 20),(R u71 Z2013 71),Z3454,Z5986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6072,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1034,(R u57 Z2089 57),Z3569⟩,⟨⟨Z268,Z6424,Z268,Z268⟩,(R u121 Z1276 121),(R u107 Z2428 107),Z3879⟩,⟨⟨Z459,(R Z6775 u108 108),Z459,Z459⟩,(R u96 Z1643 96),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5052 u60 60) u117 117)⟩,⟨⟨(R Z704 u80 80),(R Z7286 u55 55),(R Z704 u80 80),(R Z704 u80 80)⟩,Z1873,(R u63 Z3230 63),(R Z5664 u36 36)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6176 u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1079,(R Z2183 u108 108),Z3635⟩,⟨⟨(R u7 Z316 7),Z6512,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1375,(R (R Z2503 u80 80) u108 108),(R (R Z4308 u60 60) u90 90)⟩,⟨⟨(R u76 Z525 76),Z6890,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u65 Z1698 65),(R u121 Z2949 121),(R (R Z5305 u51 51) u60 60)⟩,⟨⟨(R u71 Z749 71),(R Z7646 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1928,Z3331,(R (R Z5777 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6256 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1125,(R u107 Z2241 107),Z3727⟩,⟨⟨(R u71 Z333 71),(R Z6600 u55 55),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1470 u30 30) u61 61),Z2611,(R (R Z4506 u36 36) u60 60)⟩,⟨⟨Z615,Z6925,Z615,Z615⟩,Z1751,(R u62 (R u57 Z2971 57) 62),(R Z5427 u117 117)⟩,⟨(R u65 Z853 65),Z1975,Z3386,Z5926⟩⟩,⟨⟨⟨Z141,(R Z6340 u80 80),Z141,Z141⟩,(R u71 Z1169 71),Z2345,Z3823⟩,⟨⟨(R u71 Z370 71),(R Z6716 u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1553,(R (R Z2740 u55 55) u61 61),(R Z4931 u50 50)⟩,⟨⟨Z650,Z7060,Z650,Z650⟩,(R (R Z1791 u43 43) u51 51),(R u126 (R u121 Z3157 121) 126),(R (R Z5530 u36 36) u60 60)⟩,⟨(R Z966 u84 84),(R u71 Z2021 71),Z3470,Z6008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6092,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1049,(R u121 Z2119 121),Z3589⟩,⟨⟨Z288,(R Z6448 u55 55),Z288,Z288⟩,(R Z1282 u90 90),(R u107 Z2434 107),Z3883⟩,⟨⟨(R u76 Z477 76),(R Z6805 u55 55),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u96 (R Z1656 u80 80) 96),(R u56 (R u52 Z2897 52) 56),(R Z5220 u60 60)⟩,⟨⟨(R u7 Z713 7),(R Z7299 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1888,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R (R Z5696 u36 36) u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6192,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1100 u30 30),(R Z2188 u108 108),Z3645⟩,⟨⟨(R u71 Z320 71),(R Z6530 u55 55),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1388,Z2507,Z4340⟩,⟨⟨(R u76 Z574 76),Z6894,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u65 Z1704 65),(R u121 Z2953 121),(R (R Z5338 u60 60) u90 90)⟩,⟨(R Z780 u12 12),(R Z1948 u46 46),Z3351,(R Z5821 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6276,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,Z2295,Z3737⟩,⟨⟨(R u7 Z337 7),Z6636,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1487,Z2657,(R Z4546 u60 60)⟩,⟨⟨Z623,(R (R Z6936 u28 28) u80 80),Z623,Z623⟩,Z1755,(R u126 (R u121 Z2997 121) 126),(R Z5462 u60 60)⟩,⟨Z864,(R u7 Z1984 7),Z3424,Z5964⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6358,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u71 Z1175 71),(R u126 Z2380 126),Z3833⟩,⟨⟨(R u1 Z398 1),(R Z6733 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1574 u32 32),Z2772,Z4952⟩,⟨⟨Z654,(R (R Z7072 u28 28) u80 80),Z654,Z654⟩,(R u107 Z1805 107),(R u126 Z3198 126),(R Z5540 u60 60)⟩,⟨(R u20 Z971 20),(R u56 Z2044 56),Z3503,(R Z6028 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6120,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1060,(R u121 Z2126 121),Z3595⟩,⟨⟨Z293,Z6464,Z293,Z293⟩,(R (R Z1314 u28 28) u30 30),Z2454,(R Z4060 u90 90)⟩,⟨⟨Z493,(R Z6842 u28 28),Z493,Z493⟩,(R u1 Z1663 1),(R u57 Z2937 57),Z5258⟩,⟨⟨(R u7 Z720 7),Z7307,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1908,Z3319,(R Z5715 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6216,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1106,(R u107 Z2232 107),Z3666⟩,⟨⟨(R u71 Z325 71),(R Z6548 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1392,(R u121 Z2547 121),(R Z4363 u60 60)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6898,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R (R Z1735 u36 36) u50 50),(R u121 Z2957 121),(R (R Z5380 u60 60) u90 90)⟩,⟨(R u1 Z817 1),Z1954,Z3372,(R (R Z5841 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6300 u80 80),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1141 7),(R (R Z2319 u46 46) u61 61),Z3754⟩,⟨⟨(R u7 Z341 7),Z6664,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1497,(R Z2661 u116 116),(R Z4644 u60 60)⟩,⟨⟨Z631,(R Z6941 u80 80),Z631,Z631⟩,Z1760,(R u121 (R u107 Z3058 107) 121),(R Z5489 u51 51)⟩,⟨(R (R Z911 u84 84) u90 90),(R u7 Z1995 7),Z3430,Z5976⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6380,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u96 Z1210 96),(R u126 Z2388 126),Z3866⟩,⟨⟨(R u65 Z418 65),Z6751,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u96 Z1584 96),(R u62 (R u56 Z2786 56) 62),Z4971⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z7078 u80 80) u108 108),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1848,(R u126 Z3203 126),(R Z5562 u117 117)⟩,⟨(R u52 (R u20 Z977 20) 52),Z2061,Z3522,Z6040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6060,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u52 (R u20 Z989 20) 52),(R Z2079 u120 120),Z3564⟩,⟨⟨Z247,Z6408,Z247,Z247⟩,(R u57 Z1242 57),Z2401,Z3876⟩,⟨⟨(R u65 Z431 65),(R Z6769 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u96 Z1634 96),(R u126 Z2818 126),(R Z5034 u60 60)⟩,⟨⟨(R Z701 u80 80),Z7179,(R Z701 u80 80),(R Z701 u80 80)⟩,(R (R Z1868 u108 108) u116 116),(R u126 Z3208 126),(R (R Z5579 u51 51) u60 60)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6148,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u117 117),(R Z2161 u46 46),Z3613⟩,⟨⟨Z298,(R Z6492 u55 55),Z298,Z298⟩,Z1370,Z2482,Z4224⟩,⟨⟨(R Z519 u43 43),Z6887,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u65 Z1692 65),(R u57 Z2946 57),(R Z5288 u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z7500 u55 55),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1923 u117 117),Z3324,(R (R Z5748 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6245,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1118,(R (R u107 Z2238 107) u108 108),Z3710⟩,⟨⟨(R u71 Z330 71),Z6580,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1447,(R Z2607 u116 116),(R Z4408 u117 117)⟩,⟨⟨Z599,(R Z6922 u28 28),Z599,Z599⟩,Z1746,(R u121 Z2962 121),(R (R (R Z5413 u60 60) u90 90) u117 117)⟩,⟨(R u65 Z847 65),Z1966,Z3382,(R (R (R Z5864 u51 51) u60 60) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6324 u80 80),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1163 71),Z2336,Z3803⟩,⟨⟨(R u71 Z364 71),(R Z6708 u55 55),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 (R u96 Z1541 96) 126),Z2726,(R (R Z4704 u51 51) u60 60)⟩,⟨⟨Z646,Z7054,Z646,Z646⟩,(R (R Z1787 u36 36) u43 43),(R (R Z3121 u108 108) u116 116),(R (R Z5504 u60 60) u117 117)⟩,⟨(R Z943 u51 51),(R u71 Z2016 71),Z3456,Z5988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6076,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1038,(R u121 (R u107 Z2112 107) 121),Z3570⟩,⟨⟨Z269,Z6428,Z269,Z269⟩,(R u121 Z1277 121),Z2429,Z3880⟩,⟨⟨(R u76 Z467 76),(R Z6780 u80 80),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u96 Z1650 96),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z5197 u90 90)⟩,⟨⟨Z705,(R Z7293 u80 80),Z705,Z705⟩,Z1874,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z5670 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6180,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1082,(R Z2185 u108 108),Z3641⟩,⟨⟨(R u7 Z317 7),Z6516,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1381,(R Z2504 u80 80),Z4313⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z6891 u28 28),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,(R u65 Z1700 65),(R u121 Z2950 121),(R (R Z5308 u60 60) u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z7790 u55 55),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1931,Z3333,(R (R Z5781 u51 51) u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6260,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1126,(R (R (R Z2264 u12 12) u36 36) u43 43),Z3729⟩,⟨⟨Z334,Z6604,Z334,Z334⟩,(R (R Z1472 u30 30) u61 61),(R Z2612 u116 116),(R (R Z4508 u36 36) u60 60)⟩,⟨⟨Z618,Z6927,Z618,Z618⟩,Z1752,(R u62 (R u57 Z2972 57) 62),(R Z5429 u60 60)⟩,⟨(R u65 Z854 65),Z1976,Z3388,Z5934⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z6348 u55 55) u80 80),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u71 Z1171 71),Z2346,Z3827⟩,⟨⟨Z387,Z6718,Z387,Z387⟩,Z1564,(R (R Z2741 u55 55) u61 61),(R Z4935 u60 60)⟩,⟨⟨Z651,Z7063,Z651,Z651⟩,(R u107 Z1793 107),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z5534⟩,⟨(R Z967 u84 84),(R u71 Z2022 71),Z3471,Z6010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6100 u55 55),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1050,(R u121 (R u107 Z2121 107) 121),Z3591⟩,⟨⟨Z290,Z6452,Z290,Z290⟩,(R (R Z1310 u28 28) u30 30),(R u107 Z2438 107),Z3884⟩,⟨⟨(R u76 Z479 76),(R Z6817 u55 55),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u96 (R Z1657 u80 80) 96),(R (R u56 (R Z2902 u55 55) 56) u64 64),Z5227⟩,⟨⟨(R u7 Z714 7),(R Z7300 u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1893,(R u126 (R u96 Z3303 96) 126),(R (R (R Z5700 u36 36) u51 51) u60 60)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6200,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1102 u30 30),(R u107 Z2226 107),Z3647⟩,⟨⟨(R u71 Z321 71),(R Z6532 u55 55),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1389,(R u121 Z2535 121),(R Z4356 u117 117)⟩,⟨⟨(R u76 Z575 76),Z6895,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1706,(R u121 Z2954 121),(R (R (R Z5361 u36 36) u60 60) u90 90)⟩,⟨(R (R Z783 u12 12) u32 32),(R Z1950 u46 46),Z3353,(R (R Z5826 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6284,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1132 7),Z2310,Z3738⟩,⟨⟨(R u7 Z338 7),Z6644,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1490,Z2658,(R Z4548 u60 60)⟩,⟨⟨Z625,(R Z6937 u80 80),Z625,Z625⟩,Z1756,(R u63 (R u57 Z3031 57) 63),(R Z5471 u60 60)⟩,⟨(R u20 Z875 20),(R u7 Z1986 7),Z3425,Z5968⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6360,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1182,(R u126 Z2382 126),Z3837⟩,⟨⟨(R u1 Z404 1),Z6735,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u96 Z1580 96),(R u62 (R u56 Z2774 56) 62),(R Z4961 u51 51)⟩,⟨⟨Z657,(R Z7073 u80 80),Z657,Z657⟩,(R u107 Z1808 107),(R u126 Z3199 126),(R Z5549 u60 60)⟩,⟨(R u20 Z973 20),(R Z2052 u36 36),Z3505,Z6030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6124,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1070,(R u121 Z2128 121),Z3596⟩,⟨⟨Z294,Z6468,Z294,Z294⟩,Z1341,Z2461,(R Z4100 u50 50)⟩,⟨⟨(R Z514 u12 12),(R Z6870 u108 108),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u1 Z1666 1),(R u57 Z2939 57),(R Z5264 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z7353 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1919,Z3320,(R Z5730 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6224,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1108,(R u107 Z2233 107),Z3672⟩,⟨⟨(R u71 Z326 71),(R Z6552 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1393,(R u121 Z2548 121),(R Z4364 u60 60)⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z6900 u55 55),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,Z1740,(R u121 Z2958 121),(R (R Z5395 u60 60) u90 90)⟩,⟨(R u1 Z823 1),Z1957,Z3373,(R (R Z5845 u51 51) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6304 u80 80),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1143 7),(R (R Z2320 u46 46) u61 61),Z3756⟩,⟨⟨(R u7 Z342 7),(R Z6672 u55 55),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1498,(R Z2662 u116 116),(R (R Z4686 u50 50) u60 60)⟩,⟨⟨Z632,(R (R Z6942 u80 80) u108 108),Z632,Z632⟩,Z1761,(R u121 Z3059 121),(R Z5492 u60 60)⟩,⟨(R (R Z912 u84 84) u90 90),(R u71 Z2007 71),Z3443,Z5978⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6392,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u96 Z1222 96),(R u126 Z2390 126),Z3868⟩,⟨⟨(R u65 Z421 65),Z6755,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u96 Z1585 96),(R u62 (R u56 Z2787 56) 62),(R Z4977 u60 60)⟩,⟨⟨Z683,Z7096,Z683,Z683⟩,Z1851,(R u126 Z3204 126),(R Z5564 u60 60)⟩,⟨(R u52 (R u20 Z980 20) 52),Z2067,Z3530,(R Z6044 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6064 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1023,(R Z2080 u120 120),Z3566⟩,⟨⟨Z259,(R Z6412 u28 28),Z259,Z259⟩,(R u57 Z1248 57),(R u63 Z2404 63),Z3877⟩,⟨⟨Z436,Z6770,Z436,Z436⟩,(R u96 Z1637 96),(R (R Z2821 u117 117) u120 120),(R (R Z5045 u50 50) u60 60)⟩,⟨⟨(R Z702 u80 80),(R Z7184 u108 108),(R Z702 u80 80),(R Z702 u80 80)⟩,(R (R Z1869 u108 108) u116 116),(R u126 Z3209 126),(R (R Z5582 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6168 u55 55),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2171,Z3620⟩,⟨⟨(R u7 Z306 7),Z6500,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1372,Z2488,(R Z4248 u60 60)⟩,⟨⟨(R u76 Z522 76),Z6888,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u65 Z1694 65),(R u57 Z2947 57),(R Z5290 u60 60)⟩,⟨⟨(R u71 Z746 71),(R Z7521 u55 55),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1924,Z3326,(R Z5766 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6248,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1123,(R (R u107 Z2239 107) u108 108),Z3713⟩,⟨⟨(R u71 Z331 71),Z6584,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1461,(R Z2608 u116 116),(R Z4416 u60 60)⟩,⟨⟨Z606,Z6923,Z606,Z606⟩,Z1749,(R u121 Z2963 121),Z5423⟩,⟨(R u65 Z849 65),Z1971,Z3384,Z5910⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6328 u80 80),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1165 71),Z2342,Z3806⟩,⟨⟨(R u71 Z366 71),Z6713,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u126 (R u96 Z1542 96) 126),Z2729,(R (R Z4716 u60 60) u117 117)⟩,⟨⟨Z647,(R Z7058 u28 28),Z647,Z647⟩,(R (R Z1788 u36 36) u51 51),(R (R Z3123 u108 108) u116 116),(R Z5524 u36 36)⟩,⟨Z958,(R u71 Z2018 71),Z3458,(R Z5992 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6080,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1044,(R u121 Z2115 121),Z3574⟩,⟨⟨Z270,Z6432,Z270,Z270⟩,(R u121 Z1279 121),Z2431,Z3881⟩,⟨⟨(R u76 Z470 76),(R Z6782 u80 80),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u96 (R Z1653 u80 80) 96),(R (R Z2876 u120 120) u127 127),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R Z7297 u28 28) u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1879,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z5685 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6184,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1088,(R Z2186 u108 108),Z3642⟩,⟨⟨(R u71 Z318 71),Z6524,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1384,(R (R Z2505 u80 80) u108 108),Z4316⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z6892,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,(R u65 Z1701 65),(R u121 Z2951 121),(R (R Z5323 u90 90) u117 117)⟩,⟨⟨(R Z754 u80 80),(R Z7847 u55 55),(R Z754 u80 80),(R Z754 u80 80)⟩,Z1937,Z3335,(R (R Z5784 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6268,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1127,(R (R (R (R Z2267 u12 12) u36 36) u43 43) u60 60),Z3733⟩,⟨⟨(R u7 Z335 7),(R Z6628 u55 55),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1479,Z2652,Z4524⟩,⟨⟨Z620,(R Z6928 u108 108),Z620,Z620⟩,Z1753,(R u126 (R u121 Z2992 121) 126),(R Z5447 u36 36)⟩,⟨(R u65 Z856 65),Z1977,Z3390,(R Z5950 u55 55)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6352,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u71 Z1172 71),Z2347,Z3829⟩,⟨⟨(R u1 Z389 1),Z6720,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u63 Z1566 63),(R (R Z2743 u55 55) u61 61),(R (R Z4946 u50 50) u90 90)⟩,⟨⟨Z652,(R Z7064 u108 108),Z652,Z652⟩,(R u107 Z1796 107),(R u126 Z3195 126),(R Z5537 u51 51)⟩,⟨(R Z968 u84 84),(R u71 Z2023 71),Z3472,Z6012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6104,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1051,(R u121 (R u107 Z2123 107) 121),Z3593⟩,⟨⟨Z291,(R Z6456 u28 28),Z291,Z291⟩,(R (R Z1311 u28 28) u30 30),(R u107 Z2440 107),Z3885⟩,⟨⟨(R u76 Z481 76),Z6818,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u96 (R Z1658 u80 80) 96),(R u57 Z2933 57),(R Z5233 u60 60)⟩,⟨⟨(R u7 Z716 7),(R Z7302 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1899,(R u126 (R u96 Z3306 96) 126),(R (R (R Z5703 u36 36) u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6208,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1103,(R u107 Z2228 107),Z3651⟩,⟨⟨(R u71 Z322 71),(R Z6536 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1390,(R u121 Z2541 121),(R Z4361 u60 60)⟩,⟨⟨(R u76 Z580 76),Z6896,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1712,(R u121 Z2955 121),(R (R Z5369 u90 90) u117 117)⟩,⟨(R (R Z784 u12 12) u32 32),Z1951,Z3355,(R (R Z5830 u51 51) u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6292 u55 55),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1135 7),(R (R Z2316 u46 46) u61 61),Z3739⟩,⟨⟨(R u7 Z339 7),(R Z6652 u55 55),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1495,Z2659,(R Z4584 u60 60)⟩,⟨⟨Z628,(R Z6938 u80 80),Z628,Z628⟩,Z1757,(R u121 (R u107 Z3047 107) 121),(R Z5483 u51 51)⟩,⟨Z897,(R u7 Z1990 7),Z3427,(R Z5972 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6368,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u56 (R u20 Z1195 20) 56),(R u126 Z2384 126),Z3854⟩,⟨⟨(R u1 Z405 1),Z6737,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u96 Z1581 96),(R u62 Z2780 62),(R Z4964 u60 60)⟩,⟨⟨Z663,(R Z7074 u80 80),Z663,Z663⟩,Z1814,(R u126 Z3201 126),Z5559⟩,⟨(R u52 (R u20 Z974 20) 52),Z2057,Z3519,Z6032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6128,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u117 117),Z2136,Z3609⟩,⟨⟨Z295,Z6472,Z295,Z295⟩,Z1358,Z2463,(R Z4108 u117 117)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z6884,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R u1 Z1669 1),(R u57 Z2940 57),(R Z5266 u60 60)⟩,⟨⟨(R u7 Z723 7),(R (R Z7358 u28 28) u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1920 u117 117),Z3321,(R Z5736 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6232 u55 55),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1113,(R u107 Z2234 107),Z3675⟩,⟨⟨(R u71 Z327 71),(R Z6560 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u96 (R u76 Z1426 76) 96),(R Z2556 u117 117),Z4380⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z6901,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,Z1741,(R u121 Z2959 121),(R (R Z5401 u60 60) u90 90)⟩,⟨(R u65 Z840 65),Z1962,Z3375,(R (R Z5848 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6308 u80 80),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1146 7),Z2325,Z3759⟩,⟨⟨(R u7 Z343 7),Z6680,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u126 (R u96 Z1530 96) 126),(R Z2663 u116 116),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨Z635,Z6960,Z635,Z635⟩,Z1762,(R u121 (R u107 Z3060 107) 121),(R (R Z5495 u50 50) u117 117)⟩,⟨(R (R Z914 u84 84) u90 90),(R u71 Z2010 71),Z3445,Z5980⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6400 u55 55),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1231 u84 84) u120 120),(R u126 Z2391 126),Z3873⟩,⟨⟨(R u65 Z424 65),Z6757,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1591,(R u62 Z2792 62),(R (R Z5000 u36 36) u60 60)⟩,⟨⟨Z696,(R (R Z7133 u28 28) u108 108),Z696,Z696⟩,Z1857,(R u126 Z3205 126),(R Z5570 u60 60)⟩,⟨(R u20 Z982 20),Z2069,Z3531,Z6048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6068,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1032,(R Z2081 u120 120),Z3568⟩,⟨⟨Z267,Z6416,Z267,Z267⟩,(R u121 Z1274 121),(R Z2423 u43 43),Z3878⟩,⟨⟨Z440,Z6772,Z440,Z440⟩,(R u96 Z1641 96),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5049 u51 51) u60 60)⟩,⟨⟨Z703,Z7218,Z703,Z703⟩,Z1871,(R u126 Z3210 126),(R (R Z5661 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6172,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1077,Z2180,Z3632⟩,⟨⟨(R u7 Z315 7),Z6508,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1373,(R (R Z2502 u80 80) u108 108),(R (R Z4306 u60 60) u90 90)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z6889,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,(R u65 Z1695 65),(R (R u57 Z2948 57) u61 61),(R (R Z5301 u50 50) u60 60)⟩,⟨⟨(R u71 Z748 71),(R Z7626 u55 55),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1925,Z3328,(R Z5772 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6252,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1124,(R (R u107 Z2240 107) u108 108),Z3715⟩,⟨⟨(R u71 Z332 71),Z6592,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1469 u30 30) u61 61),(R Z2610 u116 116),(R Z4487 u36 36)⟩,⟨⟨Z609,Z6924,Z609,Z609⟩,Z1750,(R u121 Z2964 121),(R Z5426 u51 51)⟩,⟨(R u65 Z851 65),Z1974,Z3385,Z5918⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6332 u80 80),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),Z2344,Z3809⟩,⟨⟨(R u71 Z367 71),Z6715,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u126 Z1546 126),Z2738,Z4929⟩,⟨⟨Z649,Z7059,Z649,Z649⟩,(R (R (R Z1790 u36 36) u43 43) u51 51),(R u126 (R u121 Z3156 121) 126),(R (R Z5527 u36 36) u51 51)⟩,⟨(R Z964 u84 84),(R u71 Z2019 71),Z3469,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6084,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1047,(R u121 Z2117 121),Z3575⟩,⟨⟨Z287,Z6440,Z287,Z287⟩,(R u121 Z1280 121),(R u107 Z2432 107),Z3882⟩,⟨⟨Z473,(R Z6802 u108 108),Z473,Z473⟩,(R u96 (R Z1655 u80 80) 96),(R (R Z2877 u117 117) u127 127),(R (R Z5206 u60 60) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z7298 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1885,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5691 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6188,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1098 u30 30),Z2187,Z3644⟩,⟨⟨(R u71 Z319 71),(R Z6529 u55 55),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1387,(R (R Z2506 u80 80) u108 108),Z4328⟩,⟨⟨(R u107 Z535 107),Z6893,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u65 Z1703 65),(R u121 Z2952 121),(R (R Z5325 u60 60) u90 90)⟩,⟨(R (R Z779 u12 12) u32 32),Z1943,Z3341,(R Z5819 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6272,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R (R (R Z2268 u12 12) u36 36) u60 60),Z3735⟩,⟨⟨(R u7 Z336 7),Z6632,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1484,Z2655,(R Z4540 u117 117)⟩,⟨⟨Z621,(R Z6932 u80 80),Z621,Z621⟩,Z1754,(R u126 (R u121 Z2996 121) 126),(R (R Z5452 u36 36) u60 60)⟩,⟨Z859,(R u7 Z1981 7),Z3422,Z5956⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6356,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u71 Z1174 71),(R u126 Z2377 126),Z3830⟩,⟨⟨(R u1 Z392 1),Z6732,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u63 Z1568 63),(R Z2744 u61 61),(R (R Z4950 u60 60) u90 90)⟩,⟨⟨Z653,(R Z7068 u80 80),Z653,Z653⟩,(R u107 Z1799 107),(R u126 Z3197 126),(R Z5538 u117 117)⟩,⟨Z969,Z2030,Z3501,Z6020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6116,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1054,(R u121 (R u107 Z2125 107) 121),Z3594⟩,⟨⟨Z292,Z6460,Z292,Z292⟩,(R Z1312 u28 28),(R Z2451 u127 127),Z4056⟩,⟨⟨(R Z491 u90 90),(R Z6838 u55 55),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1659,(R u57 Z2935 57),(R (R Z5256 u36 36) u60 60)⟩,⟨⟨(R u7 Z719 7),(R (R Z7303 u80 80) u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1902,Z3318,(R Z5713 u117 117)⟩⟩,⟨⟨⟨Z35,Z6212,Z35,Z35⟩,Z1105,(R u107 Z2230 107),Z3663⟩,⟨⟨(R u71 Z324 71),(R Z6544 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1391,(R u121 Z2542 121),(R Z4362 u60 60)⟩,⟨⟨(R u76 Z586 76),(R Z6897 u108 108),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1730,(R u121 Z2956 121),(R (R Z5371 u60 60) u90 90)⟩,⟨Z811,Z1952,Z3359,(R (R Z5833 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6296 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1137 7),(R (R Z2318 u46 46) u61 61),Z3741⟩,⟨⟨(R u7 Z340 7),Z6656,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1496,(R Z2660 u116 116),Z4624⟩,⟨⟨Z629,(R Z6939 u80 80),Z629,Z629⟩,Z1758,(R u121 Z3048 121),(R Z5486 u60 60)⟩,⟨Z909,(R u7 Z1992 7),Z3428,Z5974⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6376,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u56 Z1198 56),(R u126 Z2386 126),Z3861⟩,⟨⟨(R u65 Z415 65),Z6748,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u96 Z1582 96),(R u62 Z2781 62),(R Z4967 u36 36)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7077 u80 80),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1845,(R u126 Z3202 126),(R Z5561 u51 51)⟩,⟨(R u20 Z976 20),Z2058,Z3521,Z6036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6130 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1073 u117 117),Z2151,Z3610⟩,⟨⟨Z296,Z6476,Z296,Z296⟩,(R Z1364 u28 28),Z2472,(R Z4116 u60 60)⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z6885,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,(R u1 Z1672 1),(R u57 Z2941 57),(R Z5273 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z7412 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1921 u117 117),Z3322,(R (R Z5741 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6236 u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1114,(R (R u107 Z2236 107) u108 108),Z3689⟩,⟨⟨(R u71 Z328 71),(R (R Z6568 u28 28) u55 55),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u96 Z1427 96),Z2596,Z4390⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z6917 u80 80),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,Z1743,(R u121 Z2960 121),(R (R (R Z5406 u50 50) u60 60) u90 90)⟩,⟨(R u65 Z843 65),Z1963,Z3376,(R (R (R Z5855 u50 50) u51 51) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6312 u28 28) u80 80),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1158 71),Z2332,Z3763⟩,⟨⟨(R u71 Z361 71),(R Z6688 u55 55),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 Z1535 126),(R Z2664 u116 116),(R (R Z4702 u51 51) u60 60)⟩,⟨⟨Z641,(R Z6992 u28 28),Z641,Z641⟩,Z1763,(R (R Z3118 u108 108) u116 116),(R (R Z5497 u50 50) u60 60)⟩,⟨(R (R Z916 u84 84) u90 90),(R u71 Z2012 71),Z3446,Z5984⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6404,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1235,(R u126 Z2393 126),Z3874⟩,⟨⟨(R u65 Z428 65),(R Z6760 u108 108),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1605 u127 127),(R u126 Z2815 126),(R Z5010 u60 60)⟩,⟨⟨(R Z699 u80 80),Z7158,(R Z699 u80 80),(R Z699 u80 80)⟩,(R Z1866 u108 108),(R u126 Z3206 126),(R (R Z5575 u50 50) u60 60)⟩,⟨(R u52 (R u20 Z983 20) 52),Z2071,Z3534,Z6052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21484 ok21484)
