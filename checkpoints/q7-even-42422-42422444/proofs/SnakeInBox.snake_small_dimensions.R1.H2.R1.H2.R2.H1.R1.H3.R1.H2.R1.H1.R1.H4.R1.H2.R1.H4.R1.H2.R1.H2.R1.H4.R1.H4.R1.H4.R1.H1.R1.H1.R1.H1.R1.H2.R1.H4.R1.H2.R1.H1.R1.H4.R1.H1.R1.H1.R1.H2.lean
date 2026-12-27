import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s29439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117002671636152384) (lf 90117) (lf 90117)) (node (lf 12819226795) (lf 137999849750566) (lf 12819226795) (lf 12819226795)) (node (lf 15101239449) (lf 999880487445118996) (lf 15101239449) (lf 15101239449)) (lf 3326235)) (node (node (lf 1663115) (lf 1144050658485190732) (lf 1663115) (lf 1663115)) (node (lf 9371810785588483047582) (lf 1103496271069052996) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345490641) (lf 108862657576982) (lf 141302345490641) (lf 141302345490641)) (lf 136349643497496)) (node (node (lf 14295408787) (lf 138001460477960) (lf 14295408787) (lf 14295408787)) (node (lf 44535120437257) (lf 130849265860616) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503516619794991923246) (lf 12348424224) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 8412616101106624823320)) (node (node (lf 15235113123) (lf 138002265882646) (lf 15235113123) (lf 15235113123)) (node (lf 14966972615) (lf 999906875724562440) (lf 14966972615) (lf 14966972615)) (node (lf 2089087) (lf 909820588183650346) (lf 2089087) (lf 2089087)) (lf 1116992774689177644))) (node (node (node (lf 1597573) (lf 1117019164310814784) (lf 1597573) (lf 1597573)) (node (lf 34638307581975) (lf 134701583302698) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 7231871355800711905300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211569)) (node (node (lf 647185) (lf 1144050659022061652) (lf 647185) (lf 647185)) (node (lf 5033730115) (lf 1103503968053215306) (lf 5033730115) (lf 5033730115)) (node (lf 7248584772) (lf 107764488110102) (lf 7248584772) (lf 7248584772)) (lf 864791188308672523)) (node (node (lf 1269787) (lf 1130496974353940492) (lf 1269787) (lf 1269787)) (node (lf 99740291179273090748661770) (lf 108856349032456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 936857579513495584) (lf 2023669) (lf 2023669)) (lf 1117018062114816024)) (node (node (lf 56628540203047) (lf 1130511268944838682) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206733) (lf 7231790286609372577804) (lf 15101206733) (lf 15101206733)) (node (lf 17249067257) (lf 891820483057057840) (lf 17249067257) (lf 17249067257)) (lf 918828889097732140))) (node (node (node (lf 4630618117) (lf 8486484168583169130568) (lf 4630618117) (lf 4630618117)) (node (lf 136901614297241) (lf 138001997414448) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843421) (lf 891813891221798932) (lf 1843421) (lf 1843421)) (lf 3244363)) (node (node (lf 1695879) (lf 1117018066946654304) (lf 1695879) (lf 1695879)) (node (lf 55531042086981) (lf 101164465094664) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 999907975236206614) (lf 15503777959) (lf 15503777959)) (lf 1008918476045942860)) (node (node (lf 120958896783500) (lf 1130496974890811412) (lf 120958896783500) (lf 120958896783500)) (node (lf 3984911093423145517068) (lf 882796790993436680) (lf 3984911093423145517068) (lf 3984911093423145517068)) (node (lf 2007269) (lf 107764488896580) (lf 2007269) (lf 2007269)) (lf 105560230330408)) (node (node (lf 783720904639398026) (lf 134703328296992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569875) (lf 891789696731185164) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 999906881764573252) (lf 3318163) (lf 3318163)) (lf 1026915280154820652))) (node (node (node (lf 22541666164741) (lf 8412670172889455689804) (lf 22541666164741) (lf 22541666164741)) (node (lf 4362592311) (lf 138002669437008) (lf 4362592311) (lf 4362592311)) (node (lf 140202833862815) (lf 8781559987581718446100) (lf 140202833862815) (lf 140202833862815)) (lf 3187075)) (node (node (lf 14026940557) (lf 16441851912) (lf 14026940557) (lf 14026940557)) (node (lf 8412670172895966150788) (lf 909808493555515400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 495455339820105802) (lf 7453340374375221149722) (lf 495455339820105802) (lf 495455339820105802)) (lf 83569997578264)) (node (node (lf 122058542669978) (lf 16844587030) (lf 122058542669978) (lf 122058542669978)) (node (lf 5436465223) (lf 114354578391048) (lf 5436465223) (lf 5436465223)) (node (lf 17249018041) (lf 855785095410728998) (lf 17249018041) (lf 17249018041)) (lf 1026940568519524392)) (node (node (lf 103365704237220) (lf 16845832356) (lf 103365704237220) (lf 103365704237220)) (node (lf 2023647) (lf 909828289194442764) (lf 2023647) (lf 2023647)) (node (lf 3260687) (lf 7674737355146901635140) (lf 3260687) (lf 3260687)) (lf 1117004869988352054)))) (node (node (node (node (lf 548871) (lf 8412670166292385923136) (lf 548871) (lf 548871)) (node (lf 16040583343) (lf 1130507971215212582) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867118911640) (lf 882786895388737556) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3277089)) (node (node (lf 81000834017446539126980612) (lf 981901274113589332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362584112) (lf 1103512763743715396) (lf 4362584112) (lf 4362584112)) (node (lf 6913040483) (lf 101166210138134) (lf 6913040483) (lf 6913040483)) (lf 109960223064104)) (node (node (lf 84022336846697872777953286) (lf 138001997414408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13490512069) (lf 882790193923571720) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 104465953177632) (lf 16040911055) (lf 16040911055)) (lf 7822338305145354944536)) (node (node (lf 125355869642914) (lf 138003608223766) (lf 125355869642914) (lf 125355869642914)) (node (lf 1712209) (lf 999907975236206600) (lf 1712209) (lf 1712209)) (node (lf 69826908110942) (lf 936849888971980842) (lf 69826908110942) (lf 69826908110942)) (lf 9371810775139363586092))) (node (node (node (lf 1204363) (lf 1144050657679884352) (lf 1204363) (lf 1204363)) (node (lf 105015777091763) (lf 1130511270018580522) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321755) (lf 8781397857995132813332) (lf 6510321755) (lf 6510321755)) (lf 3326257)) (node (node (lf 647215) (lf 9371954915616207143002) (lf 647215) (lf 647215)) (node (lf 14161584323) (lf 1130525566220091472) (lf 14161584323) (lf 14161584323)) (node (lf 15369543845) (lf 122058139484182) (lf 15369543845) (lf 15369543845)) (lf 918839886160166976)) (node (node (lf 10671579283) (lf 1130512367516958732) (lf 10671579283) (lf 10671579283)) (node (lf 120410416455883) (lf 130849265942536) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 891803996690890790) (lf 2056439) (lf 2056439)) (lf 1144050654995529752)) (node (node (lf 88859811120685952419553286) (lf 1130517866014703642) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8265082710607389065360) (lf 8781316788803793485836) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105593) (lf 1071964470836232240) (lf 2105593) (lf 2105593)) (lf 8265096202707324796972))) (node (node (node (lf 13221601413) (lf 1117015866312753224) (lf 13221601413) (lf 13221601413)) (node (lf 1116998273120780440) (lf 138002668585008) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 7453340371076686266388) (lf 1826911) (lf 1826911)) (lf 3178833)) (node (node (lf 7600842271574581133446) (lf 1144037459111002208) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 117111747289283) (lf 936825693675814920) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040039) (lf 882790193923620890) (lf 2040039) (lf 2040039)) (lf 136353670029396)) (node (node (lf 2214846487) (lf 138001058529300) (lf 2214846487) (lf 2214846487)) (node (lf 114912724082829) (lf 999890383049900040) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 122058140057694) (lf 7986798647) (lf 7986798647)) (lf 981894675969933352)) (node (node (lf 95668988559498) (lf 138002265882656) (lf 95668988559498) (lf 95668988559498)) (node (lf 46734747664404) (lf 855774098549620748) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260681) (lf 999907981276201030) (lf 3260681) (lf 3260681)) (lf 1144008871808679980))) (node (node (node (lf 79790579942186610048679940) (lf 8412697194487219961932) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8523341879) (lf 138004682702958) (lf 8523341879) (lf 8523341879)) (node (lf 17114587343) (lf 909811792090447894) (lf 17114587343) (lf 17114587343)) (lf 112159246352395)) (node (node (lf 1812111379) (lf 16441933832) (lf 1812111379) (lf 1812111379)) (node (lf 12027628456416746422278) (lf 84664140349448) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315742821) (lf 91270471270432) (lf 7315742821) (lf 7315742821)) (lf 8043555118842196099096)) (node (node (lf 10625756967207516225552) (lf 137999849668630) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6375989323) (lf 108863999754248) (lf 6375989323) (lf 6375989323)) (node (lf 893021) (lf 936849888703545382) (lf 893021) (lf 893021)) (lf 1144034160575987752)) (node (node (lf 1433647) (lf 138001863966788) (lf 1433647) (lf 1433647)) (node (lf 1843413) (lf 7453340366678639755276) (lf 1843413) (lf 1843413)) (node (lf 3195157) (lf 8191264204709729747014) (lf 3195157) (lf 3195157)) (lf 9371927874227233570870)))) (node (node (node (node (lf 286739) (lf 8265123235300205346880) (lf 286739) (lf 286739)) (node (lf 91880723694654925561987088) (lf 1130512369261789222) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909840411) (lf 101166076821524) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 13758505101) (lf 1008922871877861460) (lf 13758505101) (lf 13758505101)) (node (lf 106115624304824) (lf 1103496271203270726) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789635) (lf 936839987327189014) (lf 15369789635) (lf 15369789635)) (lf 16644137000)) (node (node (lf 1253401) (lf 138002668584968) (lf 1253401) (lf 1253401)) (node (lf 14027399365) (lf 1071941381091704840) (lf 14027399365) (lf 14027399365)) (node (lf 1144045712428351662) (lf 114361557975072) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 8043735262827291246616)) (node (node (lf 125355869642884) (lf 137999716401178) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750363153) (lf 1071967769371164680) (lf 53331750363153) (lf 53331750363153)) (node (lf 141304358887615) (lf 104465953177648) (lf 141304358887615) (lf 141304358887615)) (lf 8412616112101741101100))) (node (node (node (lf 1597587) (lf 918844282260521032) (lf 1597587) (lf 1597587)) (node (lf 855785096552530086) (lf 1130525563669954602) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6510321741) (lf 101165002260500) (lf 6510321741) (lf 6510321741)) (lf 3162439)) (node (node (lf 1302673) (lf 9371972930014716657754) (lf 1302673) (lf 1302673)) (node (lf 15235342531) (lf 666609712007053320) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 936853181466918934) (lf 61029808136231) (lf 61029808136231)) (lf 918844284206678088)) (node (node (lf 10403094669) (lf 134700106694676) (lf 10403094669) (lf 10403094669)) (node (lf 981897982156300426) (lf 12349374472) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056419) (lf 855777398695116842) (lf 2056419) (lf 2056419)) (lf 136350984929320)) (node (node (lf 1035927981061849222) (lf 16845668384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107586627) (lf 101164465176588) (lf 6107586627) (lf 6107586627)) (node (lf 17248821441) (lf 891817192172601406) (lf 17248821441) (lf 17248821441)) (lf 8265123224305089069100))) (node (node (node (lf 882795696851353733) (lf 9371972920119112007752) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 4228210715) (lf 138004682096688) (lf 4228210715) (lf 4228210715)) (node (lf 12913153249393756454942) (lf 8191237155624174780436) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162463)) (node (node (lf 3288473613) (lf 1144050660095803492) (lf 3288473613) (lf 3288473613)) (node (lf 125908377247941) (lf 693635708220506120) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876169) (lf 7453232287984164061210) (lf 1876169) (lf 1876169)) (lf 136354743804004)) (node (node (lf 4228112411) (lf 1130512368053829652) (lf 4228112411) (lf 4228112411)) (node (lf 121510062301325) (lf 891806189405683720) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114783975) (lf 936857585150722118) (lf 17114783975) (lf 17114783975)) (lf 1144024264971190312)) (node (node (lf 59926403964941) (lf 138004682096672) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916693) (lf 7231871351402665394188) (lf 14295916693) (lf 14295916693)) (node (lf 3195149) (lf 1071967774337515594) (lf 3195149) (lf 3195149)) (lf 8486367065097252634678))) (node (node (node (lf 1138699) (lf 8412724216084984234060) (lf 1138699) (lf 1138699)) (node (lf 140200686117039) (lf 1130514569895690302) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332689952801) (lf 107756703186966) (lf 53332689952801) (lf 53332689952801)) (lf 83571943735320)) (node (node (lf 12013707411) (lf 134701314785288) (lf 12013707411) (lf 12013707411)) (node (lf 12027736546106338197510) (lf 93461307113480) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693613) (lf 108862657576992) (lf 7315693613) (lf 7315693613)) (lf 1116992773347000344)) (node (node (lf 11208532131) (lf 16443179030) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 130854232637448) (lf 7449862223) (lf 7449862223)) (node (lf 2056381) (lf 7453340380972290916390) (lf 2056381) (lf 2056381)) (lf 136354743484456)) (node (node (lf 7449485359) (lf 138002266619978) (lf 7449485359) (lf 7449485359)) (node (lf 1843401) (lf 747678904554274836) (lf 1843401) (lf 1843401)) (lf 3227927) (lf 1117019163639726134)))) (node (node (node (node (lf 1106053) (lf 9371927879724791709760) (lf 1106053) (lf 1106053)) (node (lf 12282388643) (lf 1130517866820010022) (lf 12282388643) (lf 12282388643)) (node (lf 414381199000682522) (lf 999889287162609684) (lf 414381199000682522) (lf 414381199000682522)) (lf 3244331)) (node (node (lf 13758734477) (lf 1117018066141347924) (lf 13758734477) (lf 13758734477)) (node (lf 140750441922744) (lf 1103512763877933126) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 108856349163542) (lf 1876069) (lf 1876069)) (lf 1026915282100977708)) (node (node (lf 18143619751945) (lf 138004682096648) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663051) (lf 3221487624) (lf 1663051) (lf 1663051)) (node (lf 17181819088) (lf 909834881834975264) (lf 17181819088) (lf 17181819088)) (lf 8486484142194890063896)) (node (node (lf 56628003282983) (lf 134702523695130) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396644407632502259728) (lf 666609712812425228) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9445881521099734106302) (lf 114361557975088) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 7822338316140471222316))) (node (node (node (lf 872488965) (lf 8486457146985404858440) (lf 872488965) (lf 872488965)) (node (lf 1107989974287311014) (lf 134702925594672) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832853197) (lf 936830091722620948) (lf 14832853197) (lf 14832853197)) (lf 3293511)) (node (node (lf 1433739) (lf 136354072445018) (lf 1433739) (lf 1433739)) (node (lf 46734143692867) (lf 90169348816904) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007335) (lf 936856480001851414) (lf 15504007335) (lf 15504007335)) (lf 136352864723016)) (node (node (lf 14832279693) (lf 137998641659924) (lf 14832279693) (lf 14832279693)) (node (lf 44535388921925) (lf 122056797306888) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 107763145932848) (lf 1859763) (lf 1859763)) (lf 136351656099880)) (node (node (lf 2751774728) (lf 16844718112) (lf 2751774728) (lf 2751774728)) (node (lf 1794259) (lf 999876089398607884) (lf 1794259) (lf 1794259)) (node (lf 3219847) (lf 1071961177267748926) (lf 3219847) (lf 3219847)) (lf 1117012565898772524))) (node (node (node (lf 319495) (lf 1144024264971468872) (lf 319495) (lf 319495)) (node (lf 12953559213) (lf 134703463465030) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862875) (lf 8191246162823429537812) (lf 140202833862875) (lf 140202833862875)) (lf 3342687)) (node (node (lf 5435957257) (lf 134699569741832) (lf 5435957257) (lf 5435957257)) (node (lf 8412670172896167502018) (lf 101165002031112) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930564976683) (lf 891813891624452122) (lf 59930564976683) (lf 59930564976683)) (lf 774702701744554008)) (node (node (lf 6375858207) (lf 1103512760522489876) (lf 6375858207) (lf 6375858207)) (node (lf 990904631520952460) (lf 104457765781512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781943) (lf 8781415882289246978086) (lf 16577781943) (lf 16577781943)) (lf 1144026463994478632)) (node (node (lf 103915460059301) (lf 138000119136298) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002017000365523092) (lf 882782497342357516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326221) (lf 7453367415764194721854) (lf 3326221) (lf 3326221)) (lf 8412616117599299239990))) (node (node (node (lf 614411) (lf 1117018065604477004) (lf 614411) (lf 614411)) (node (lf 864796144030826654) (lf 1103490773510832196) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321437) (lf 91270471270422) (lf 15101321437) (lf 15101321437)) (lf 954846692946640920)) (node (node (lf 1220629) (lf 16844718088) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 108856348950536) (lf 1646665) (lf 1646665)) (node (lf 61030076833871) (lf 891803990382395424) (lf 61030076833871) (lf 61030076833871)) (lf 7527172385566955733016)) (node (node (lf 11476983971) (lf 138001863180310) (lf 11476983971) (lf 11476983971)) (node (lf 16040730831) (lf 1071961172301299720) (lf 16040730831) (lf 16040730831)) (node (lf 2007261) (lf 8781532975879558823974) (lf 2007261) (lf 2007261)) (lf 1144040757645852712)) (node (node (lf 4228243495) (lf 138004682539118) (lf 4228243495) (lf 4228243495)) (node (lf 1646745) (lf 882786895388655636) (lf 1646745) (lf 1646745)) (lf 3162395) (lf 1144050657008795702))))) (node (node (node (node (node (lf 155653) (lf 1117004870659440704) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 134702523793446) (lf 16040452267) (lf 16040452267)) (node (lf 16711852185) (lf 1071938082556788756) (lf 16711852185) (lf 16711852185)) (lf 3178785)) (node (node (lf 1155085) (lf 8265123246295321624660) (lf 1155085) (lf 1155085)) (node (lf 1144019320927797406) (lf 1130517868833275972) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101305041) (lf 111061680865302) (lf 15101305041) (lf 15101305041)) (lf 1143997877296545816)) (node (node (lf 14295441557) (lf 134703328296968) (lf 14295441557) (lf 14295441557)) (node (lf 43985364631620) (lf 84664543035400) (lf 43985364631620) (lf 43985364631620)) (node (lf 13503584176538449985582) (lf 107756703318048) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 900803495471939608)) (node (node (lf 8338730055520019054755) (lf 134704133701654) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714439) (lf 1071964470836232200) (lf 16040714439) (lf 16040714439)) (node (lf 69826975227967) (lf 855785095679164458) (lf 69826975227967) (lf 69826975227967)) (lf 8043645201829859950636))) (node (node (node (lf 1204359) (lf 9371981922920320254016) (lf 1204359) (lf 1204359)) (node (lf 65425170161687) (lf 138000118186026) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956933029609626) (lf 7305658332095684329492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244337)) (node (node (lf 253959) (lf 8412724223781565628506) (lf 253959) (lf 253959)) (node (lf 5033746499) (lf 1130525565817438282) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 108863999754262) (lf 15369789637) (lf 15369789637)) (lf 1035927978913873974)) (node (node (lf 6107160603) (lf 134699570036748) (lf 6107160603) (lf 6107160603)) (node (lf 99740291233317385855918090) (lf 111055640723464) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 1071978764487606304) (lf 2007267) (lf 2007267)) (lf 1117019161626460184)) (node (node (lf 88858040197222780681601030) (lf 1130512368456482842) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027432081) (lf 7305577262904345001996) (lf 14027432081) (lf 14027432081)) (node (lf 2105599) (lf 909834881834975280) (lf 2105599) (lf 2105599)) (lf 1117004869317263404))) (node (node (node (lf 4630683653) (lf 981894677043822664) (lf 4630683653) (lf 4630683653)) (node (lf 136902151184537) (lf 134703730999344) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832804045) (lf 909828289731313684) (lf 14832804045) (lf 14832804045)) (lf 3260747)) (node (node (lf 1433759) (lf 1035951066711900256) (lf 1433759) (lf 1433759)) (node (lf 97926090784102505085681668) (lf 882782497342062600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 936859778536783894) (lf 131407143297191) (lf 131407143297191)) (lf 1026932874287022156)) (node (node (lf 120958896734348) (lf 134700106907668) (lf 120958896734348) (lf 120958896734348)) (node (lf 3984911095072614285324) (lf 891803990382395400) (lf 3984911095072614285324) (lf 3984911095072614285324)) (node (lf 2007253) (lf 108864000524358) (lf 2007253) (lf 2007253)) (lf 1144019866924613672)) (node (node (lf 783720904639398026) (lf 134703462531104) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 909804095509102604) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 1071964475802632260) (lf 3178761) (lf 3178761)) (lf 1117018063456993324))) (node (node (node (lf 40133852209157) (lf 1117009269511323724) (lf 40133852209157) (lf 40133852209157)) (node (lf 4362592303) (lf 134705074077790) (lf 4362592303) (lf 4362592303)) (node (lf 14967070927) (lf 855768595756695574) (lf 14967070927) (lf 14967070927)) (lf 3219847)) (node (node (lf 13959831692) (lf 16844505096) (lf 13959831692) (lf 13959831692)) (node (lf 8412670172896167501956) (lf 936830091722391560) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 495455339820105770) (lf 8191210137324945391642) (lf 495455339820105770) (lf 495455339820105770)) (lf 136349642719256)) (node (node (lf 53330676293657) (lf 16443015190) (lf 53330676293657) (lf 53330676293657)) (node (lf 6376005711) (lf 130849266073608) (lf 6376005711) (lf 6376005711)) (node (lf 2039993) (lf 882806693175001126) (lf 2039993) (lf 2039993)) (lf 1035947767908483112)) (node (node (lf 103365704237196) (lf 134702926430270) (lf 103365704237196) (lf 103365704237196)) (node (lf 2023623) (lf 936849886958714892) (lf 2023623) (lf 2023623)) (node (lf 3293455) (lf 8191246189211708604484) (lf 3293455) (lf 3293455)) (lf 9371864823832450269238)))) (node (node (node (node (lf 155659) (lf 8486457142587358347328) (lf 155659) (lf 155659)) (node (lf 1071961176664260774) (lf 1103489671985922086) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 891794094777696276) (lf 1794139) (lf 1794139)) (lf 3293473)) (node (node (lf 9887797121270329483274) (lf 1117012568583127124) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4362584096) (lf 1130534361507938372) (lf 4362584096) (lf 4362584096)) (node (lf 7181475939) (lf 882796790993436694) (lf 7181475939) (lf 7181475939)) (lf 123154362794024)) (node (node (lf 10256524826167014998022) (lf 134703730999304) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14027399367) (lf 891797393312530440) (lf 14027399367) (lf 14027399367)) (node (lf 16040911023) (lf 107764488110112) (lf 16040911023) (lf 16040911023)) (lf 8043699234030272217112)) (node (node (lf 1026915284114751620) (lf 134706147213334) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750412365) (lf 1071965570347876360) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826908110910) (lf 999900283755282474) (lf 69826908110910) (lf 69826908110910)) (lf 7527172396562072010796))) (node (node (node (lf 1335435) (lf 7822338331533634011208) (lf 1335435) (lf 1335435)) (node (lf 105015777091751) (lf 1130512369530224682) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869909) (lf 765693303735009300) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 81605370723245044590002182) (lf 8486529214475047567450) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15235326147) (lf 1130534362313244752) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 130854232637462) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 136352327852096)) (node (node (lf 14698143899) (lf 1103503963892465676) (lf 14698143899) (lf 14698143899)) (node (lf 120410416439491) (lf 91270471270408) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 936839992964677670) (lf 2023651) (lf 2023651)) (lf 981879282806915112)) (node (node (lf 88859811120685952352403462) (lf 1130525562596212762) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 90169348898828) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 936857579513495600) (lf 17249018049) (lf 17249018049)) (lf 8412670155297269645356))) (node (node (node (lf 11074183301) (lf 8486529204579442917448) (lf 11074183301) (lf 11074183301)) (node (lf 136351858475160) (lf 134705073340464) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034767) (lf 7305793440084505690132) (lf 53332690034767) (lf 53332690034767)) (lf 3211601)) (node (node (lf 1187857) (lf 1144050659827368032) (lf 1187857) (lf 1187857)) (node (lf 125907840311491) (lf 999876089398525960) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892553) (lf 909811792090497050) (lf 1892553) (lf 1892553)) (lf 1008926172627337306)) (node (node (lf 4228128799) (lf 1103486372243030036) (lf 4228128799) (lf 4228128799)) (node (lf 112713566560397) (lf 1071947978161569800) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114800375) (lf 130854233079918) (lf 17114800375) (lf 17114800375)) (lf 1008916274136809512)) (node (node (lf 1417261) (lf 134705073340448) (lf 1417261) (lf 1417261)) (node (lf 414377900465750036) (lf 909817294078165004) (lf 414377900465750036) (lf 414377900465750036)) (node (lf 3293449) (lf 1071965575314260038) (lf 3293449) (lf 3293449)) (lf 1144050656337707052))) (node (node (node (lf 79791760533807327459983364) (lf 8486484170782192386124) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 106115691372719) (lf 1130511271360757822) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114587295) (lf 999883785980035094) (lf 17114587295) (lf 17114587295)) (lf 116557292929035)) (node (node (lf 1812127763) (lf 16844587016) (lf 1812127763) (lf 1812127763)) (node (lf 98531217785703672605851654) (lf 2147663880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742797) (lf 11006246944) (lf 7315742797) (lf 7315742797)) (lf 1116987275788779544)) (node (node (lf 87046201075363972919787536) (lf 138000118136854) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7449731147) (lf 111063023042568) (lf 7449731147) (lf 7449731147)) (node (lf 884828) (lf 999900283486847014) (lf 884828) (lf 884828)) (lf 1026943867054456872)) (node (node (lf 3288719403) (lf 134703463301190) (lf 3288719403) (lf 3288719403)) (node (lf 1745097) (lf 7453367388276404027404) (lf 1745097) (lf 1745097)) (node (lf 3227925) (lf 8191291226307494019142) (lf 3227925) (lf 3227925)) (lf 1117015865104793654)))) (node (node (node (node (lf 548883) (lf 8412697187890150195264) (lf 548883) (lf 548883)) (node (lf 11215841098488869093392) (lf 1103492970520854566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 50033349713947) (lf 891802896105521172) (lf 50033349713947) (lf 50033349713947)) (lf 3260711)) (node (node (lf 112711552868493) (lf 1117015867118059604) (lf 112711552868493) (lf 112711552868493)) (node (lf 1153027620231151800) (lf 1130517868967493702) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789603) (lf 882798990016725014) (lf 15369789603) (lf 15369789603)) (lf 900814492534374444)) (node (node (lf 18143619768341) (lf 134705073340424) (lf 18143619768341) (lf 18143619768341)) (node (lf 14027399365) (lf 11006115848) (lf 14027399365) (lf 14027399365)) (node (lf 2105583) (lf 122058139484192) (lf 2105583) (lf 2105583)) (lf 8412670144302153367576)) (node (node (lf 1368103) (lf 1130494776270176282) (lf 1368103) (lf 1368103)) (node (lf 101553310987325458780586000) (lf 999913472794427400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141304358756543) (lf 107764488110128) (lf 141304358756543) (lf 141304358756543)) (lf 8486403088396713525292))) (node (node (node (lf 1597603) (lf 1117004871196311624) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651925158) (lf 1130534359763107882) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 882786895388868628) (lf 6241820749) (lf 6241820749)) (lf 3211591)) (node (node (lf 1433745) (lf 1035947768177016922) (lf 1433745) (lf 1433745)) (node (lf 15235375299) (lf 76967290437640) (lf 15235375299) (lf 15235375299)) (node (lf 65427854647335) (lf 999903577189629974) (lf 65427854647335) (lf 65427854647335)) (lf 1026930675263766600)) (node (node (lf 12684845205) (lf 137998641578004) (lf 12684845205) (lf 12684845205)) (node (lf 981896882577490058) (lf 104464611000328) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056403) (lf 891806195714146346) (lf 2056403) (lf 2056403)) (lf 1144008871808172072)) (node (node (lf 1035927981531652230) (lf 137999849668640) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1745107) (lf 882782497342144524) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 909831590682116158) (lf 3162371) (lf 3162371)) (lf 8412697176895033917484))) (node (node (node (lf 1105927) (lf 1035937872572366920) (lf 1105927) (lf 1105927)) (node (lf 507946) (lf 134702926594110) (lf 507946) (lf 507946)) (node (lf 12913288357932668928030) (lf 8781532965983954173972) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244383)) (node (node (lf 5435957261) (lf 136354877751398) (lf 5435957261) (lf 5435957261)) (node (lf 117111747289221) (lf 81366008102920) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040009) (lf 7453250302382673575962) (lf 2040009) (lf 2040009)) (lf 136354877988966)) (node (node (lf 6375596059) (lf 1130514567077117972) (lf 6375596059) (lf 6375596059)) (node (lf 121509793800333) (lf 909820588183601160) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089207) (lf 999913477492162640) (lf 2089207) (lf 2089207)) (lf 954875276826345512)) (node (node (lf 59926672416781) (lf 134701315817510) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832804037) (lf 7305658327697637818380) (lf 14832804037) (lf 14832804037)) (node (lf 3244301) (lf 999913478834339920) (lf 3244301) (lf 3244301)) (lf 864791191127326774))) (node (node (node (lf 106507) (lf 1117015866581188684) (lf 106507) (lf 106507)) (node (lf 140200686117023) (lf 1130517868430622782) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332622934096) (lf 108856349032470) (lf 53332622934096) (lf 53332622934096)) (lf 83565568262155)) (node (node (lf 14161191059) (lf 137999849668616) (lf 14161191059) (lf 14161191059)) (node (lf 15503777987) (lf 3221405704) (lf 15503777987) (lf 15503777987)) (node (lf 7315497005) (lf 114360215797792) (lf 7315497005) (lf 7315497005)) (lf 8043645190834743672856)) (node (node (lf 11476967587) (lf 16845832214) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 882809985133166600) (lf 14027448523) (lf 14027448523)) (node (lf 2105589) (lf 7305793449980110340134) (lf 2105589) (lf 2105589)) (lf 1144039658134208552)) (node (node (lf 3154468903) (lf 134704134389840) (lf 3154468903) (lf 3154468903)) (node (lf 2040033) (lf 765693303332192276) (lf 2040033) (lf 2040033)) (lf 3277079) (lf 9371981917422762115126)))) (node (node (node (node (lf 1138821) (lf 8412724209487914467392) (lf 1138821) (lf 1138821)) (node (lf 12282388627) (lf 1103503965637296166) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 6272640663966070390804) (lf 121510733373595) (lf 121510733373595)) (lf 3260715)) (node (node (lf 7527046280383705464964) (lf 1035944469642133588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 140750441906360) (lf 1130534361642156102) (lf 140750441906360) (lf 140750441906360)) (node (lf 59380406698052) (lf 111055640854550) (lf 59380406698052) (lf 59380406698052)) (lf 94567060553772)) (node (node (lf 17593863929864) (lf 137998104789004) (lf 17593863929864) (lf 17593863929864)) (node (lf 58829979623499) (lf 12348293128) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 936856480001851424) (lf 974931) (lf 974931)) (lf 981868288764755992)) (node (node (lf 56628540153895) (lf 138001058578458) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448525) (lf 6124985642184786214924) (lf 14027448525) (lf 14027448525)) (node (lf 9445881521099733975230) (lf 122058139484208) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8043699245025388494892))) (node (node (node (lf 1409359877) (lf 1117009269242888264) (lf 1409359877) (lf 1409359877)) (node (lf 1107989974220161190) (lf 138001460478000) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810651) (lf 1071938082557001748) (lf 1810651) (lf 1810651)) (lf 3342663)) (node (node (lf 1695883) (lf 1144034160576118874) (lf 1695883) (lf 1695883)) (node (lf 46734412161093) (lf 747674506507681800) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 999906875724562454) (lf 16040911047) (lf 16040911047)) (lf 1144024265575612488)) (node (node (lf 103364428988556) (lf 134701181468692) (lf 103364428988556) (lf 103364428988556)) (node (lf 44535388921869) (lf 91262686642184) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 108862657577008) (lf 1728691) (lf 1728691)) (lf 1144014369366392872)) (node (node (lf 1400875) (lf 16443179040) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 7453178237092054122508) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 891820490707484740) (lf 3227907) (lf 3227907)) (lf 8412724198492798189612))) (node (node (node (lf 581639) (lf 1144050658216755272) (lf 581639) (lf 581639)) (node (lf 1581245) (lf 138001998348358) (lf 1581245) (lf 1581245)) (node (lf 123710025195679) (lf 8781541973183208931348) (lf 123710025195679) (lf 123710025195679)) (lf 3285391)) (node (node (lf 3288604689) (lf 137998104625160) (lf 3288604689) (lf 3288604689)) (node (lf 7822338331541218279556) (lf 855765297221763080) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076801099) (lf 909828290133966874) (lf 61030076801099) (lf 61030076801099)) (lf 900803493189976088)) (node (node (lf 12819095707) (lf 1130534358286712852) (lf 12819095707) (lf 12819095707)) (node (lf 990906280989720716) (lf 107756703318024) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023607) (lf 101166210220070) (lf 2023607) (lf 2023607)) (lf 1026937269984591912)) (node (node (lf 95119232770189) (lf 16443015216) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827027) (lf 891789696731316236) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 7453376422963449479230) (lf 3162383) (lf 3162383)) (lf 900819988146356278))) (node (node (node (lf 1155211) (lf 1117019165116121164) (lf 1155211) (lf 1155211)) (node (lf 1144019871287656622) (lf 1130512371275055172) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025212113) (lf 11006246934) (lf 123710025212113) (lf 123710025212113)) (lf 981868290710913048)) (node (node (lf 5704458261) (lf 16443179016) (lf 5704458261) (lf 5704458261)) (node (lf 44535120453701) (lf 111055640641544) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833839) (lf 909818389160312864) (lf 61030076833839) (lf 61030076833839)) (lf 7822320290746845429784)) (node (node (lf 12013854883) (lf 134703462531094) (lf 12013854883) (lf 12013854883)) (node (lf 13893198023) (lf 891820483057057800) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 7674737338654227218470) (lf 2007229) (lf 2007229)) (lf 16643866664)) (node (node (lf 7449468967) (lf 1103475378334548006) (lf 7449468967) (lf 7449468967)) (node (lf 2039961) (lf 891794094777614356) (lf 2039961) (lf 2039961)) (lf 3195163) (lf 8412616123096857378880))))) (node (node (node (node (node (lf 286725) (lf 8043735284817523802176) (lf 286725) (lf 286725)) (node (lf 12819226791) (lf 138001058676774) (lf 12819226791) (lf 12819226791)) (node (lf 15101141145) (lf 765693303332274196) (lf 15101141145) (lf 15101141145)) (lf 3211553)) (node (node (lf 9887652990688889487364) (lf 8412697198885266473044) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1581121) (lf 1103503967650562116) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 114360215797782) (lf 17248821457) (lf 17248821457)) (lf 94560953106443)) (node (node (lf 14295408773) (lf 138001863180296) (lf 14295408773) (lf 14295408773)) (node (lf 114912455614661) (lf 747682203089190920) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538181550126) (lf 108856349163552) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1117002668951797784)) (node (node (lf 125905692565667) (lf 138002668584982) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 909835981346619400) (lf 16040845519) (lf 16040845519)) (node (lf 69826975096895) (lf 882806693443436586) (lf 69826975096895) (lf 69826975096895)) (lf 864785693569187884))) (node (node (node (lf 1335431) (lf 136352327614528) (lf 1335431) (lf 1335431)) (node (lf 65424633159703) (lf 138001058709546) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224362949183415074970) (lf 7453232284685629177876) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260721)) (node (node (lf 385055) (lf 1008926170412744794) (lf 385055) (lf 385055)) (node (lf 13356277955) (lf 1103512764146368586) (lf 13356277955) (lf 13356277955)) (node (lf 15369789605) (lf 111063023042582) (lf 15369789605) (lf 15369789605)) (lf 136351656796214)) (node (node (lf 6107127827) (lf 1130507969470382092) (lf 6107127827) (lf 6107127827)) (node (lf 99740291233317385788735498) (lf 114354578259976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 101166211170342) (lf 2007251) (lf 2007251)) (lf 136349643259928)) (node (node (lf 88859811084653856798556166) (lf 1103492969715548186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101206729) (lf 7453151215494289850380) (lf 15101206729) (lf 15101206729)) (node (lf 17249067233) (lf 936856480001851440) (lf 17249067233) (lf 17249067233)) (lf 9371864818334892130348))) (node (node (node (lf 10000375941) (lf 1117012567777820744) (lf 10000375941) (lf 10000375941)) (node (lf 105565532897432) (lf 138002265882672) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810645) (lf 936849887495585812) (lf 1810645) (lf 1810645)) (lf 3293515)) (node (node (lf 1695903) (lf 1117019166458298464) (lf 1695903) (lf 1695903)) (node (lf 97926681079912863791333380) (lf 891789696731021320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 999913472794427414) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 112159515033676)) (node (node (lf 1302559) (lf 137998641790996) (lf 1302559) (lf 1302559)) (node (lf 114912724082885) (lf 909818389160312840) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800679) (lf 111063023779914) (lf 8523800679) (lf 8523800679)) (lf 918844280247222312)) (node (node (lf 95669055742090) (lf 138001997414432) (lf 95669055742090) (lf 95669055742090)) (node (lf 50583239802948) (lf 747687707492532236) (lf 50583239802948) (lf 50583239802948)) (node (lf 3211529) (lf 909835988728627270) (lf 3211529) (lf 3211529)) (lf 1117019162968637484))) (node (node (node (lf 40134926016521) (lf 9371900864724097204300) (lf 40134926016521) (lf 40134926016521)) (node (lf 8523358271) (lf 138003608961118) (lf 8523358271) (lf 8523358271)) (node (lf 17114587355) (lf 882790193923571734) (lf 17114587355) (lf 17114587355)) (lf 83571943604235)) (node (node (lf 1204243) (lf 134700509380616) (lf 1204243) (lf 1204243)) (node (lf 1630279) (lf 999880487445102600) (lf 1630279) (lf 1630279)) (node (lf 486447590205374506) (lf 7453376403172240179226) (lf 486447590205374506) (lf 486447590205374506)) (lf 1143997876691861528)) (node (node (lf 10625612834976808763408) (lf 16845668374) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 7449747535) (lf 104465953177608) (lf 7449747535) (lf 7449747535)) (node (lf 2089211) (lf 891813892429758502) (lf 2089211) (lf 2089211)) (lf 119853881704488)) (node (node (lf 846771849111306380) (lf 138001461313598) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14967005383) (lf 999900281742016524) (lf 14967005383) (lf 14967005383)) (node (lf 3326223) (lf 8191291225207982391364) (lf 3326223) (lf 3326223)) (lf 1117009268034928694)))) (node (node (node (node (lf 286731) (lf 954868681233039424) (lf 286731) (lf 286731)) (node (lf 35737416622121) (lf 1130511269750145062) (lf 35737416622121) (lf 35737416622121)) (node (lf 52233044189211) (lf 909808493555613716) (lf 52233044189211) (lf 52233044189211)) (lf 3162407)) (node (node (lf 9731940485) (lf 9371927890719907987540) (lf 9731940485) (lf 9731940485)) (node (lf 106115691421881) (lf 1103492972668338246) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 891803990382395414) (lf 7181492323) (lf 7181492323)) (lf 126450682626059)) (node (node (lf 10256632915856673923078) (lf 138002265882632) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14027399367) (lf 909811792090447880) (lf 14027399367) (lf 14027399367)) (node (lf 17114718415) (lf 108863999754272) (lf 17114718415) (lf 17114718415)) (lf 8412634115505134338072)) (node (node (lf 125355399856260) (lf 138004682096662) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750412361) (lf 936859778536783880) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826907979838) (lf 1071957877793341482) (lf 69826907979838) (lf 69826907979838)) (lf 7822320301741961707564))) (node (node (node (lf 1597579) (lf 8043699260418551283784) (lf 1597579) (lf 1597579)) (node (lf 135802505339063) (lf 1130514568553513002) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241869901) (lf 828755799856988180) (lf 6241869901) (lf 6241869901)) (lf 3195205)) (node (node (lf 1187979) (lf 1026940568922259546) (lf 1187979) (lf 1187979)) (node (lf 13624729795) (lf 1103512765488545886) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 891817184522125334) (lf 1892455) (lf 1892455)) (lf 136352327884864)) (node (node (lf 14698111123) (lf 1130525561656688652) (lf 14698111123) (lf 14698111123)) (node (lf 8043708269824413548682) (lf 93469494558728) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 93469494607914) (lf 2023635) (lf 2023635)) (lf 1035922479140667432)) (node (node (lf 819750800901554310) (lf 1130534358689366042) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107603027) (lf 747674506507763724) (lf 6107603027) (lf 6107603027)) (node (lf 2105569) (lf 1071978764487606320) (lf 2105569) (lf 2105569)) (lf 8486457131592242069548))) (node (node (node (lf 13221666949) (lf 1026930673317609544) (lf 13221666949) (lf 13221666949)) (node (lf 1116998273120780440) (lf 138003608223792) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825498701915) (lf 7453367392674450538516) (lf 69825498701915) (lf 69825498701915)) (lf 3244369)) (node (node (lf 1140957193) (lf 1117019166726733924) (lf 1140957193) (lf 1140957193)) (node (lf 125908377182403) (lf 1071933684510195720) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999689) (lf 891802896508174362) (lf 16711999689) (lf 16711999689)) (lf 136354072682586)) (node (node (lf 6375612447) (lf 1130507970007253012) (lf 6375612447) (lf 6375612447)) (node (lf 121510062301381) (lf 93461709930504) (lf 121510062301381) (lf 121510062301381)) (node (lf 2040055) (lf 909831589339938878) (lf 2040055) (lf 2040055)) (lf 1026930672914726952)) (node (node (lf 26941055131661) (lf 138003608223776) (lf 26941055131661) (lf 26941055131661)) (node (lf 50583239688212) (lf 747674507178983436) (lf 50583239688212) (lf 50583239688212)) (node (lf 3326217) (lf 936859785516154954) (lf 3326217) (lf 3326217)) (lf 7379562420672666271798))) (node (node (node (lf 79791760605864921497911300) (lf 1117012568046256204) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106115691372703) (lf 1103490773108179006) (lf 106115691372703) (lf 106115691372703)) (node (lf 9371954918371161129118) (lf 11006115862) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 119855827861515)) (node (node (lf 5570224147) (lf 16443015176) (lf 5570224147) (lf 5570224147)) (node (lf 12027736542807803314182) (lf 11006033928) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315742765) (lf 12349374496) (lf 7315742765) (lf 7315742765)) (lf 7379517368183718068248)) (node (node (lf 1335331) (lf 16442064918) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 114361557975048) (lf 6375989319) (lf 6375989319)) (node (lf 2105595) (lf 1071957877524906022) (lf 2105595) (lf 2105595)) (lf 136354475016232)) (node (node (lf 3288719399) (lf 138001998184518) (lf 3288719399) (lf 3288719399)) (node (lf 2040021) (lf 81366008119316) (lf 2040021) (lf 2040021)) (node (lf 3162391) (lf 8191291228506517274698) (lf 3162391) (lf 3162391)) (lf 9371954895824997842998)))) (node (node (node (node (lf 548899) (lf 8486484164185122619456) (lf 548899) (lf 548899)) (node (lf 11215908654132681342992) (lf 1130514568285077542) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 423388948615282762) (lf 909817294615035924) (lf 423388948615282762) (lf 423388948615282762)) (lf 3309863)) (node (node (lf 11610988677) (lf 9371954912317672259668) (lf 11610988677) (lf 11610988677)) (node (lf 1153027620231151800) (lf 1103503967784779846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007331) (lf 909820588183601174) (lf 15504007331) (lf 15504007331)) (lf 918828891312324652)) (node (node (lf 13745439023113) (lf 138003608223752) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646789) (lf 91262015504392) (lf 1646789) (lf 1646789)) (node (lf 1958097) (lf 909831583300042784) (lf 1958097) (lf 1958097)) (lf 1117009266021662744)) (node (node (lf 30239321546787) (lf 1130496975293464602) (lf 30239321546787) (lf 30239321546787)) (node (lf 12396576851988690042896) (lf 1071978764487606280) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140203773386943) (lf 108863999754288) (lf 140203773386943) (lf 140203773386943)) (lf 900814490588217388))) (node (node (node (lf 7158066364012550996100) (lf 8043735289215570313288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1107989974287311026) (lf 16443179056) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101305051) (lf 891794094777827348) (lf 15101305051) (lf 15101305051)) (lf 3227975)) (node (node (lf 1695889) (lf 1117019166055645274) (lf 1695889) (lf 1695889)) (node (lf 8338874188302428700867) (lf 693631310173929480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 531485236082262054) (lf 891820483057057814) (lf 531485236082262054) (lf 531485236082262054)) (lf 1035937874518523976)) (node (node (lf 12684845197) (lf 1130488178797658132) (lf 12684845197) (lf 12684845197)) (node (lf 981897982089117834) (lf 111061680865288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056371) (lf 12349374512) (lf 2056371) (lf 2056371)) (lf 864791188308672552)) (node (node (lf 8486322024707295297670) (lf 138000118136864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698586323) (lf 891789696731103244) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 936853188446388286) (lf 3187075) (lf 3187075)) (lf 8486484153190006341676))) (node (node (node (lf 73735) (lf 1117019164847685704) (lf 73735) (lf 73735)) (node (lf 507930) (lf 138001461477438) (lf 507930) (lf 507930)) (node (lf 12913288357382577569822) (lf 7453376399873705295892) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3277151)) (node (node (lf 2214731785) (lf 1144050660230021222) (lf 2214731785) (lf 2214731785)) (node (lf 125907840311429) (lf 747678904554258440) (lf 125907840311429) (lf 125907840311429)) (node (lf 136354878750920) (lf 909811792090628122) (lf 136354878750920) (lf 136354878750920)) (lf 1144040757645852683)) (node (node (lf 4228112407) (lf 1130517865612050452) (lf 4228112407) (lf 4228112407)) (node (lf 990906280989769924) (lf 936842186350477320) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114783927) (lf 828755801064947750) (lf 17114783927) (lf 17114783927)) (lf 1026932871938015272)) (node (node (lf 59376849494058) (lf 137999850700838) (lf 59376849494058) (lf 59376849494058)) (node (lf 14832803989) (lf 7453232280287582666764) (lf 14832803989) (lf 14832803989)) (node (lf 3260685) (lf 1071971072872398928) (lf 3260685) (lf 3260685)) (lf 1116998272918487094))) (node (node (node (lf 221195) (lf 9371954907919625748556) (lf 221195) (lf 221195)) (node (lf 140200551833775) (lf 1130525565012131902) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332622934048) (lf 111055640723478) (lf 53332622934048) (lf 53332622934048)) (lf 900803497418096664)) (node (node (lf 12013756563) (lf 138000118136840) (lf 12013756563) (lf 12013756563)) (node (lf 15503843527) (lf 12348211208) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 101166210138144) (lf 1957999) (lf 1957999)) (lf 864774698452910104)) (node (node (lf 12013838499) (lf 138001460477974) (lf 12013838499) (lf 12013838499)) (node (lf 14027448519) (lf 909831583300042760) (lf 14027448519) (lf 14027448519)) (node (lf 2105565) (lf 7453367402570055188518) (lf 2105565) (lf 2105565)) (lf 126450951569448)) (node (node (lf 4228243499) (lf 138002669273168) (lf 4228243499) (lf 4228243499)) (node (lf 1843353) (lf 81367081861140) (lf 1843353) (lf 1843353)) (lf 3293463) (lf 136351656525878)))) (node (node (node (node (lf 1204357) (lf 1117015865775882304) (lf 1204357) (lf 1204357)) (node (lf 100067571941522) (lf 1130525563401519142) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610245001371) (lf 747678905225494548) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 253969) (lf 1117019165652992084) (lf 253969) (lf 253969)) (node (lf 1597507) (lf 1103496271471706186) (lf 1597507) (lf 1597507)) (node (lf 7248584802) (lf 114354578391062) (lf 7248584802) (lf 7248584802)) (lf 94567328989228)) (node (node (lf 12416393365) (lf 1103473177566429196) (lf 12416393365) (lf 12416393365)) (node (lf 58829979639883) (lf 104457765650440) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 999906875724562464) (lf 811091) (lf 811091)) (lf 1117012564556595224)) (node (node (lf 30239724199971) (lf 1130507970409906202) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027432137) (lf 6272559594774731063308) (lf 14027432137) (lf 14027432137)) (node (lf 9445881521099197104318) (lf 130854232637488) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 8265060173910305767468))) (node (node (node (lf 4630585349) (lf 8265123239698251857992) (lf 4630585349) (lf 4630585349)) (node (lf 106115288719513) (lf 134703328297008) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 855785094202769428) (lf 15101305045) (lf 15101305045)) (lf 3162443)) (node (node (lf 1302663) (lf 1144050659424714842) (lf 1302663) (lf 1302663)) (node (lf 55530505183301) (lf 765688905285599240) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 1071964470836232214) (lf 16040911015) (lf 16040911015)) (lf 954875280248963148)) (node (node (lf 120956615032972) (lf 1103473178103300116) (lf 120956615032972) (lf 120956615032972)) (node (lf 42336231399437) (lf 101166210138120) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 114360215797808) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 900825483422728232)) (node (node (lf 7181017131) (lf 16845832224) (lf 7181017131) (lf 7181017131)) (node (lf 1728659) (lf 90169348980748) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 909834889216999492) (lf 3252619) (lf 3252619)) (lf 8486511174787770613804))) (node (node (node (lf 1368199) (lf 8043735291414593568844) (lf 1368199) (lf 1368199)) (node (lf 1548461) (lf 134703731900490) (lf 1548461) (lf 1548461)) (node (lf 17114603743) (lf 7674755343157132083220) (lf 17114603743) (lf 17114603743)) (lf 3309935)) (node (node (lf 5436088337) (lf 134700106678280) (lf 5436088337) (lf 5436088337)) (node (lf 8412634141899923931268) (lf 882786895388639240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 999900282681540634) (lf 61030076604459) (lf 61030076604459)) (lf 918817891967893528)) (node (node (lf 14966579355) (lf 137999044263958) (lf 14966579355) (lf 14966579355)) (node (lf 1695823) (lf 108856349163528) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 882796790993518630) (lf 2040055) (lf 2040055)) (lf 136353669611560)) (node (node (lf 103915460059277) (lf 16845668400) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728711) (lf 909804095509233676) (lf 1728711) (lf 1728711)) (node (lf 3211535) (lf 7674755366246876266558) (lf 3211535) (lf 3211535)) (lf 1117002670965063734))) (node (node (node (lf 1269899) (lf 136353132920908) (lf 1269899) (lf 1269899)) (node (lf 1144019871287656606) (lf 1103492972534120516) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101321425) (lf 12349374486) (lf 15101321425) (lf 15101321425)) (lf 1008889888475185176)) (node (node (lf 10182981044251920580612) (lf 16845832200) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 40136939708425) (lf 114354578178056) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 891806189405683744) (lf 69826438324303) (lf 69826438324303)) (lf 8043681219631762702360)) (node (node (lf 15235080355) (lf 138001997414422) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 909834881834975240) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 8781559997477323096102) (lf 1810621) (lf 1810621)) (lf 139646433312808)) (node (node (lf 7449600047) (lf 1130496976098770982) (lf 7449600047) (lf 7449600047)) (node (lf 15101239497) (lf 909808493555531796) (lf 15101239497) (lf 15101239497)) (lf 3244315) (lf 8486403099391829803072))))) (node (node (node (node (node (lf 548869) (lf 8265096213702441074752) (lf 548869) (lf 548869)) (node (lf 16040452263) (lf 1103486373450989606) (lf 16040452263) (lf 16040452263)) (node (lf 16711950489) (lf 101165002129428) (lf 16711950489) (lf 16711950489)) (lf 3244321)) (node (node (lf 9887797105876965343236) (lf 8486484175180238897236) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35738356162593) (lf 1130525565414785092) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564942032) (lf 122056797306902) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 100064618266664)) (node (node (lf 954846693886673028) (lf 134703462531080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13490512069) (lf 101165404733448) (lf 13490512069) (lf 13490512069)) (node (lf 17114718439) (lf 111055640854560) (lf 17114718439) (lf 17114718439)) (lf 9371846792941266337816)) (node (node (lf 94569074278532) (lf 134705073340438) (lf 94569074278532) (lf 94569074278532)) (node (lf 8781650092566125297862) (lf 936857579513495560) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438225983) (lf 909828291207708714) (lf 69826438225983) (lf 69826438225983)) (lf 1116998272247398444))) (node (node (node (lf 1597575) (lf 1144019866924957760) (lf 1597575) (lf 1597575)) (node (lf 64875347238950) (lf 1130507971483648042) (lf 64875347238950) (lf 64875347238950)) (node (lf 1810525) (lf 7674593213570546450452) (lf 1810525) (lf 1810525)) (lf 3309873)) (node (node (lf 647199) (lf 1117015867520712794) (lf 647199) (lf 647199)) (node (lf 13624713411) (lf 1130534361910591562) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 114361557975062) (lf 125909316706469) (lf 125909316706469)) (lf 900825487650652224)) (node (node (lf 10404368998033136959498) (lf 1103489670241091596) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 113813212455107) (lf 122052099178504) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 882796797436133414) (lf 2007219) (lf 2007219)) (lf 1143997876692402200)) (node (node (lf 88859811120682653817520134) (lf 1130514567479771162) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101206673) (lf 7674512144379207122956) (lf 15101206673) (lf 15101206673)) (node (lf 17249067201) (lf 999906875724562480) (lf 17249067201) (lf 17249067201)) (lf 8043735273822407524396))) (node (node (node (lf 11074117765) (lf 8412724213885960978504) (lf 11074117765) (lf 11074117765)) (node (lf 136352328261814) (lf 134704133701680) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810637) (lf 1071957876316946452) (lf 1810637) (lf 1810637)) (lf 3342667)) (node (node (lf 1695919) (lf 136354475098208) (lf 1695919) (lf 1695919)) (node (lf 117111478853827) (lf 909804095508938760) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892581) (lf 1071978764487606294) (lf 1892581) (lf 1892581)) (lf 1026937272333533268)) (node (node (lf 2214846491) (lf 134702523645972) (lf 2214846491) (lf 2214846491)) (node (lf 121510062301387) (lf 936839987327189000) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523800631) (lf 114361558663248) (lf 8523800631) (lf 8523800631)) (lf 954873077803057192)) (node (node (lf 94569476931722) (lf 134703730999328) (lf 94569476931722) (lf 94569476931722)) (node (lf 50583239802900) (lf 90169349111820) (lf 50583239802900) (lf 50583239802900)) (node (lf 3227913) (lf 936857586492899398) (lf 3227913) (lf 3227913)) (lf 136350985437228))) (node (node (node (lf 40134926082057) (lf 8265123241897275113548) (lf 40134926082057) (lf 40134926082057)) (node (lf 69823350956087) (lf 134706147819630) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070879) (lf 891797393312530454) (lf 14967070879) (lf 14967070879)) (lf 100064618266635)) (node (node (lf 1543675923) (lf 137999044263944) (lf 1543675923) (lf 1543675923)) (node (lf 56630151028807) (lf 1071938082556772360) (lf 56630151028807) (lf 56630151028807)) (node (lf 495454789460115498) (lf 7674755346455666966554) (lf 495454789460115498) (lf 495454789460115498)) (lf 7379472332187444281368)) (node (node (lf 10625756950164884619280) (lf 134701314785302) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5302214727) (lf 107764488110088) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 909828290939273254) (lf 2056411) (lf 2056411)) (lf 136354072313896)) (node (node (lf 103365704188044) (lf 134703329083460) (lf 103365704188044) (lf 103365704188044)) (node (lf 135254830104774) (lf 7305766414088694906892) (lf 135254830104774) (lf 135254830104774)) (node (lf 3178773) (lf 7674755370644922777670) (lf 3178773) (lf 3178773)) (lf 1117012566569861174)))) (node (node (node (node (lf 548875) (lf 1117009268706017344) (lf 548875) (lf 548875)) (node (lf 35737416605737) (lf 1103490771497566246) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909905995) (lf 1071938082556870676) (lf 52232909905995) (lf 52232909905995)) (lf 3211559)) (node (node (lf 11611021453) (lf 8412724220483030745172) (lf 11611021453) (lf 11611021453)) (node (lf 141300197744825) (lf 1130514570432561222) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024067) (lf 909818389160312854) (lf 6913024067) (lf 6913024067)) (lf 16644104232)) (node (node (lf 10256632915856606773254) (lf 134704133701640) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1646791) (lf 999883785980035080) (lf 1646791) (lf 1646791)) (node (lf 17114718383) (lf 111063023042592) (lf 17114718383) (lf 17114718383)) (lf 1117004867975086104)) (node (node (lf 1026915284114751620) (lf 137999044313114) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750395977) (lf 999910174259494920) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826371108926) (lf 7453340383171314171946) (lf 69826371108926) (lf 69826371108926)) (lf 8043681230626878980140))) (node (node (node (lf 1335443) (lf 8412634141893413404744) (lf 1335443) (lf 1335443)) (node (lf 135802505322663) (lf 1130517867088445482) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 7231889370199221420052) (lf 6510321749) (lf 6510321749)) (lf 3227973)) (node (node (lf 1187975) (lf 1117018066544001114) (lf 1187975) (lf 1187975)) (node (lf 14161600707) (lf 1130534363252768862) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 909831583300042774) (lf 56631493189671) (lf 56631493189671)) (lf 1144019866924613643)) (node (node (lf 981871590588432522) (lf 1130534357749841932) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 927853687049044106) (lf 11006246920) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 101166479605802) (lf 2023603) (lf 2023603)) (lf 94565113888808)) (node (node (lf 1035923583015338118) (lf 16443015200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933443) (lf 76969035350028) (lf 5704933443) (lf 5704933443)) (node (lf 2105537) (lf 882809992917844030) (lf 2105537) (lf 2105537)) (lf 1117009267363840044))) (node (node (node (lf 13221798021) (lf 1117018065336041544) (lf 13221798021) (lf 13221798021)) (node (lf 136352328261784) (lf 134706147213360) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825364451359) (lf 7674728321559367811092) (lf 69825364451359) (lf 69825364451359)) (lf 3342673)) (node (node (lf 2214731789) (lf 136354743533668) (lf 2214731789) (lf 2214731789)) (node (lf 125907840344261) (lf 81365337014280) (lf 125907840344261) (lf 125907840344261)) (node (lf 2040037) (lf 828753601236353050) (lf 2040037) (lf 2040037)) (lf 136354475335776)) (node (node (lf 2080595991) (lf 1103489670777962516) (lf 2080595991) (lf 2080595991)) (node (lf 114912724033677) (lf 882798990016725000) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 936856485639094340) (lf 16712130743) (lf 16712130743)) (lf 136352864206888)) (node (node (lf 59926672416811) (lf 134706147213344) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916741) (lf 828753600296828940) (lf 14295916741) (lf 14295916741)) (node (lf 3178765) (lf 999910180299456586) (lf 3178765) (lf 3178765)) (lf 8043645207327418089526))) (node (node (node (lf 79791760605869320014209030) (lf 9371927886321861476428) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 140200686117047) (lf 1130512370872401982) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 12348293142) (lf 1843297) (lf 1843297)) (lf 123154362793995)) (node (node (lf 10403094675) (lf 16845668360) (lf 10403094675) (lf 10403094675)) (node (lf 12027736546106405347334) (lf 91262015422472) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315693645) (lf 107763145932832) (lf 7315693645) (lf 7315693645)) (lf 8043600154838469885976)) (node (node (lf 2886000675) (lf 16844718102) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 122058139484168) (lf 7449731143) (lf 7449731143)) (node (lf 2056413) (lf 7305766428382346068006) (lf 2056413) (lf 2056413)) (lf 1144037459110920232)) (node (node (lf 4228259887) (lf 134703731736650) (lf 4228259887) (lf 4228259887)) (node (lf 1745049) (lf 90169885769748) (lf 1745049) (lf 1745049)) (lf 3211543) (lf 1117018064128081974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012567240949824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11215908654132681310224) (lf 1103496269055787046) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 423388948615217178) (lf 936838892379308052) (lf 423388948615217178) (lf 423388948615217178)) (lf 3195179)) (node (node (lf 13758472325) (lf 1026937270387376212) (lf 13758472325) (lf 13758472325)) (node (lf 140750441922748) (lf 1130525565549002822) (lf 140750441922748) (lf 140750441922748)) (node (lf 1035953273856082082) (lf 107756703318038) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 954857688062918700)) (node (node (lf 18143619768329) (lf 134706147213320) (lf 18143619768329) (lf 18143619768329)) (node (lf 1712329) (lf 93461307195400) (lf 1712329) (lf 1712329)) (node (lf 2105553) (lf 891820483057057824) (lf 2105553) (lf 2105553)) (lf 8412697165899917639704)) (node (node (lf 30239724216359) (lf 137999044444186) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396644407632502292496) (lf 666609712141336588) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9445881521099734106334) (lf 111063023042608) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1117002670293975084))) (node (node (node (lf 1089541) (lf 8412670170690432434248) (lf 1089541) (lf 1089541)) (node (lf 1107986675685277862) (lf 16845832240) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853205) (lf 909808493555744788) (lf 14832853205) (lf 14832853205)) (lf 3260743)) (node (node (lf 1302667) (lf 9371981937213971415130) (lf 1302667) (lf 1302667)) (node (lf 1613893) (lf 76967961526280) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 909834881834975254) (lf 15504007367) (lf 15504007367)) (lf 109960223342664)) (node (node (lf 12684796045) (lf 134700106776596) (lf 12684796045) (lf 12684796045)) (node (lf 1679437) (lf 114360215797768) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 104464611000368) (lf 1859795) (lf 1859795)) (lf 100062672109608)) (node (node (lf 26940786663433) (lf 16442064928) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916739) (lf 909804095509020684) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 999903583229689918) (lf 3195139) (lf 3195139)) (lf 981879283881033772))) (node (node (node (lf 188423) (lf 136352864485448) (lf 188423) (lf 188423)) (node (lf 344090) (lf 134703329247300) (lf 344090) (lf 344090)) (node (lf 15101321435) (lf 7674737328758622568468) (lf 15101321435) (lf 15101321435)) (lf 3318163)) (node (node (lf 3288473609) (lf 139654620758122) (lf 3288473609) (lf 3288473609)) (node (lf 125908377182341) (lf 81367081844744) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084331) (lf 855785094605422618) (lf 61030211084331) (lf 61030211084331)) (lf 16644137066)) (node (node (lf 6375596055) (lf 1130525562193559572) (lf 6375596055) (lf 6375596055)) (node (lf 990906280989769868) (lf 12348424200) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023655) (lf 7453250308979743342630) (lf 2023655) (lf 2023655)) (lf 136353132675112)) (node (node (lf 59376648142860) (lf 134701584252970) (lf 59376648142860) (lf 59376648142860)) (node (lf 14295802005) (lf 7453250294686092181516) (lf 14295802005) (lf 14295802005)) (node (lf 3293453) (lf 1071978769453793374) (lf 3293453) (lf 3293453)) (lf 9371810780636921724982))) (node (node (node (lf 352267) (lf 1026932872340865100) (lf 352267) (lf 352267)) (node (lf 140200551833759) (lf 1130534361105285182) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332488618016) (lf 114354578259990) (lf 53332488618016) (lf 53332488618016)) (lf 918817895927611416)) (node (node (lf 945853788618653843) (lf 16442064904) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8486430125394151096454) (lf 107756703105032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 882796790993436704) (lf 69826438324327) (lf 69826438324327)) (lf 1116998270905221144)) (node (node (lf 15235063971) (lf 134703328296982) (lf 15235063971) (lf 15235063971)) (node (lf 14966989007) (lf 999903577189629960) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 7674728331454972461094) (lf 2105533) (lf 2105533)) (lf 136354877718568)) (node (node (lf 7449468971) (lf 138003608797278) (lf 7449468971) (lf 7449468971)) (node (lf 2040009) (lf 101165002047508) (lf 2040009) (lf 2040009)) (lf 3326231) (lf 1144014369366818870)))) (node (node (node (node (lf 1335429) (lf 1117018064799170624) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 1130534359494672422) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 828753600833699860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178801)) (node (node (lf 385041) (lf 136353669791828) (lf 385041) (lf 385041)) (node (lf 4765294659) (lf 1130517869235929162) (lf 4765294659) (lf 4765294659)) (node (lf 6778798148) (lf 104465953177622) (lf 6778798148) (lf 6778798148)) (lf 136350985707564)) (node (node (lf 12349284500) (lf 1130494775330652172) (lf 12349284500) (lf 12349284500)) (node (lf 99739700883462732043010058) (lf 107756703186952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7919648850) (lf 1071964470836232224) (lf 7919648850) (lf 7919648850)) (lf 1117015863091527704)) (node (node (lf 56628540137507) (lf 1103489671180615706) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724066449) (lf 666609713886167052) (lf 114912724066449) (lf 114912724066449)) (node (lf 9408965512754617893054) (lf 909831583300042800) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 8412634126500250615852))) (node (node (node (lf 1409392645) (lf 8412697192288196706376) (lf 1409392645) (lf 1409392645)) (node (lf 136902151184567) (lf 134703462531120) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 882806691967041556) (lf 15101305037) (lf 15101305037)) (lf 3195211)) (node (node (lf 1433735) (lf 1026943867457142880) (lf 1433735) (lf 1433735)) (node (lf 55531042054213) (lf 76969035268104) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781959) (lf 936857579513495574) (lf 16577781959) (lf 16577781959)) (lf 981896878281670732)) (node (node (lf 120958896783508) (lf 1130494775867523092) (lf 120958896783508) (lf 120958896783508)) (node (lf 44535388872717) (lf 855775192826560520) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 104465954013246) (lf 2040053) (lf 2040053)) (lf 981890277923356712)) (node (node (lf 90068884478223274941366282) (lf 138001460477984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 76969035431948) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 936856486981271620) (lf 3285391) (lf 3285391)) (lf 1117015864433705004))) (node (node (node (lf 1630343) (lf 8265096220299510841420) (lf 1630343) (lf 1630343)) (node (lf 1564735) (lf 134704134553680) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 8191264177221939052564) (lf 15101321375) (lf 15101321375)) (lf 3252619)) (node (node (lf 5436219409) (lf 137998641561608) (lf 5436219409) (lf 5436219409)) (node (lf 8412670170696942895236) (lf 891794094777597960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830516477995) (lf 1071957876719599642) (lf 58830516477995) (lf 58830516477995)) (lf 1026904284635398168)) (node (node (lf 14966841503) (lf 16441933846) (lf 14966841503) (lf 14966841503)) (node (lf 5436465227) (lf 111055640854536) (lf 5436465227) (lf 5436465227)) (node (lf 2105593) (lf 891803990382477350) (lf 2105593) (lf 2105593)) (lf 1144030862041055272)) (node (node (lf 103915460010125) (lf 16443179172) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827015) (lf 891813890684928012) (lf 1827015) (lf 1827015)) (node (lf 3244303) (lf 8191264200311683235902) (lf 3244303) (lf 3244303)) (lf 9371846809433940754486))) (node (node (node (lf 1400971) (lf 1144026463994724428) (lf 1400971) (lf 1400971)) (node (lf 1144019871287591070) (lf 1130514570298343492) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17248821471) (lf 107763145932822) (lf 17248821471) (lf 17248821471)) (lf 1026904286984699928)) (node (node (lf 10268876947) (lf 134702925594632) (lf 10268876947) (lf 10268876947)) (node (lf 44535120453641) (lf 122052099096584) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291535) (lf 909820588183601184) (lf 69826438291535) (lf 69826438291535)) (lf 8265042148516679974936)) (node (node (lf 12013887651) (lf 134703730999318) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 936856480001851400) (lf 16040714443) (lf 16040714443)) (node (lf 1153058959936684220) (lf 8781650069469870669862) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 139654620758056)) (node (node (lf 11745452199) (lf 134701314867238) (lf 11745452199) (lf 11745452199)) (node (lf 16711950549) (lf 936830091722407956) (lf 16711950549) (lf 16711950549)) (lf 3277083) (lf 900825485704495168))))))
set_option maxRecDepth 524288 in
private def p29439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173a73fc3731cfd3bd61b5836f151d3b0e30686150b6a17042e186391d853bce2ef80aa9de302ac2ed85df0b6a16f42e186351d873b0c0364eef8cbe18d2776c16d03913bae0b781a49dd312c47724e7f80f6159c73f4ee78ae215b42b285350a5208dc14d827a9dcb0a8c1784ee39ca60804770c02f03913b7e10081c89dbb26e40a4896e944b159c1b5836f13db29147128a40937b389454b4973937a3a7c73b89ed12e6289275cc0e501d63a3c4ca49738c4a26f44f682050ae215b42b280771d720a6c13d827f043e05140af815b12e53b6e4d18e25134d3b66034800302113b5e06f83651d8d3b26764836512213b562e88ecd8cc6188275cc9bd13da28da753c08106e603224f6c2050ae215bc2b2822b1d4e0a0a4dec20500ba27b40b88eb9040a18942b8856d0aca3b340a2815f02b60a6c13d821f13793b4e76880aa9d9f3b3c0554eb18cbe17c24dec07b1d6226f451b4ed18be2299632f85de937b3b044b9c97311fa015c0f880d7137a266c532811701d63b3e2f08e1702113b3610285710ada159472e4ecb8156177c2de85f1021d3b260f88eb51d8f02ac2f182150c4f17043134ec59d8a26ac0ab895c9d8b053c0a989889d87001c1754ec180ea01dc4ca4eb581be035c48849ed840a15c42b6856513da3ad275fc995029e25aa759c6610bd927b64f6820500f63ac4312814502be056c759807703ee27744b28991136227dc06d83711d2e045c4774e9780ae3a5a75ec0691cdb02ac73685c294cb25cc532805706e202aa75dc20500ba3ae611581ac9d67081402e81ad045628924f6c571040a01ec75881e10c4a159c00f802f00663a3c75b80b1018a05140af809b066a0cdc4f6802f1d1e01dc0fb896513ba26444d889f713e203ac06d8eb29d6f15c4102856d0aca3ad613f828304560a6a4f6ceb512d527a64f488ef05fa27b2399c5650e5e1ccc27b872c9d6b26d45118995146228b406d81f100ea03ac759c37108220022758c17903913ab625682f08c4b18944fc4ea5843e0a147554e4f9c420842534c1ed00b215940558e710bbe0a142de827b0c22087c0d146259d4a29a40e5856503b628cc528807703d618940a2815f155e26344e88e6700ae036c05585df0b7a18447278a1f1d5a39c47398eaf850a087c13d4ead836e2462727c05d040a05c472781ac9d1b053c084462593a2189448c4e8b8b6a17b408546259d4a29a40ed8a330c4a081450f8a5103d61594746827b050a3a2a746cea514d229440db81db146605bc0f5821f1d1a2632755c2111c42068a754c6610c1918967528a6914a2076c51985710ada159413f862505353a9e0ad81409d4b3a7c5344ea38cc617ea750c11102c93a7e2b88e9d83c6079c03f82011cb53a6e0f38e5b82e60722321c6610c6117fe1b0805b02a602ac2ef85bd0c6a0ba22dfc127015617ec33185dc8013049c2fd85ff0b7216fc2ee86430156002418f4a699cb629a274cc5ff0cb6190a73ac5b50c06059a72dca511cee28cc72d89d10c4b246402a80db1cea07ac03b862502be056c557898d135a399c08b8e9781d63a560558e938bbe3a462de85f1021518960f58565050609fc1158285131a287c08b86249d1f056c7294e5b8aca07a41028a1f14a2396c13d828513a22464745c625022e2632312c1b701b639d40b286090b7e189410b4e5b9cee28cc72d8a5113f207344978205143e05bc0f480c3043e3a2c4c64e8d80b2068c30685b50b86035c73a8e89022e000c0344e8b808e061c0178e53135a053c07589d112323a2602c8117036e04240d18e878be6196c3094e858ae215bc09f4e83821201a4740c5ed0cc2170a2f4c6630bd1396e72d818913f139de03f8e769cff0d241984e0f8102383a73ec5c10c2939ee71283e69cf3185405585c10bc539de10081c48313062400f81909ceb05244c640a3814a028c739c16f034539c61088e6f8156187c736c6610bb539ae2368e6988de05a2733c56706da0da4732ca9b1c4a2a9a731c0bd017e0a0a730c05d040a05c40d64e5f87ae041a72dce5b0ac629a272dc5650f961f1c48c8731098e1f1424685451cb612d272ec29b04fd396e0db8a509cb3008472bc033030d39562a2858a9ca7159c728c07d025d393e1158a6884fb031c236427b84fa030c13d4e4d8aca08242888e4b818a09fa724c5a30a0e16620bec17b02fa14f2717c25b088e38ba723c25b0a8615fa722c09106b5390e1c485189c83086401a4e3f82ee00d271ec047031538ee2a3858c9c73058c1454e37888a15fa71ac19b044d38ce1d185189c6315942a585989c5f02440a04e2d84b615fa715c1ff038538a622182d106a9389e00e803105b507060b981d90381120615684809c4b02041bd82ad0669388e1098e218c1a198430f4e1f8aca169c70ec2590afd386e02f855705ed386631b8e178cb617ca70ac2f7096e12fc29e4e138176030401a417782ea05dc29e4e1181022454707c37d066938361c280c89c1710fc1ab4e0986be0e5a328c6610ca1381e21f835a9c0b18c43308648890302041bd832c88f7120423d857e9c07243420889149bff02041538dfe9c030dd402f8305054a0bda6ffc34506e60cb26fec44704ba15fa6fdc5330a4a096c6fcc4470afd37de216831b082937d610181c49be713cc0ea4df1887e15fa6f7c26104a506d60bc81ff0369) (q (ReplayFast.packedGroup 6 0x3d362e186610bda043237ac5650de93d2e30e8f498cae175a393c26504a91bd639382650de93a1607c8e849e8b08ac14b4f3f82f207fc0e44f2b85fa2682792c1651d233a443034f1b89820f9a788c2550fa6097c787c5710ada0a5a780c07114011d062f180aa8e6f15943be85710ada095412f826504d21d0439b8295047e1dea413c2850fa51e162b287c904ca1e123fbc16f1e0239ca3e9c5650fa6098413488268fa715943fb82650fa53b9e1d085189d9329c41b58a769d5f01f47574eb982b60a0a757c1c7038a00bc0618e529cbb00e401d892502622532727c26904a91ede08b81151271028e3db862501463cac3984e43932a13744d340a38f6e25cc0518a05036e23f23dbc0a30ae215942b682090f6e3972701ce0311cd113e091844f13551ede10480a30a52159429980c502be14445348ee68e5f07ac0f689fc8db30e14236461780ae28c475c8157021d028e051872f0c2e08ac4b489b311e6045c36c4617814601c43db82090c2e39dc76085670aca09ec1418285018a057c28884bd12d227f47928a1d00ae07ac7638e2386da0da478d4a6989860f9a3dbc071041215940ad8e8f050600bc00e822b030e27523bac0ef1d1d1cbe051872f00e11a1608e813e8b7312f428842438aca1dd2094c5650486090413d40a3814616e473b85710ade3c4c094801d1d1e3b043db86850ce63ca402381408f6f16e4397c2090aca1cba094c5b904121594094872f8e5e1dd6141823d04fd1cbe10485290aca14cc062815f0a22064625d83e6825339dc0948e8f1d8216e41048f13014607b402c86850ce63ca42b18191049e0a1426385650e5714441ae8ec68db3158c375468591ea26d44b581b7022e1b62339c20903da01642b2816f14d20d7428884ad1c463baa094c5b904123c4c0518e770aca1a140628511095a00a40188567018a0cd401781ed032601640948ec1030e3ca4395872f1cde0c743394685806200a401785b904123c4c05181ed0326016473b85670aca09fc14281871e521cac39786851ce20d7418e8511066a12b4339cefb1459028e2dc820903da39dc2b28145013a1704141827f043e0a1430b8e53005e00740c38f291c9e028a2dcc5b90c2e0514729803100fa159c33986251cee15b42e084dd0dca0cd4399c3730a311b964e48149130119ce2dc85670f6e048c12f82548c2f3c3c4ae814712c117064da814912d516f62628e251df516e62de81b70c4a39dc78988f50b723aba2dec4ff0b7a18940f6819300b2159c29885290e661cbc34284c509fa38947378f1101b613744e445bd8aca16f413d82430f9516f62b282410f9516d62b68e4289ff1dd4312807109fe16d42dcc36b06de3c322dac62500e21dd427f80db00b207c42da88f500ee02ac79e85dd0bbe178c2dc85bd0b82185c31f86110cba19cc75781cd11b601ec3724eaf80b218940f880770156177c2de86110bba16e430b816f0aca06fc26e8f0d096206ac10f8ec7050a09ea372cf2900ee07c42b680470dca243426e8501095a12c4484805f0a3203841ba830d01360bdc19b829d06411b962b68e7f0a3119ce0b7807700b207c42b281cb1d3e06fc26e890d1e1a39fc2588ec91d5e06aa2dac07f040207140e481cb1d3e076c017816d1e523a3c534807511cd13fe06d81b709fe01fc10081c503923a7c012802f00663a3c2da8f4100ea19cc08b895c8b6b159c1ae836506d60dc419a8a9f154603840af80c889ff06dc06d80590aca3d1479f835d06ca0dac1b78f4709fe16d42e18f491302045c37284fd0dc13d262b38e25125225f401c811700d13d1e2b38a2d1c4a28aa7a2c0770ce6045c4b54f3f836e036c02c81f10aca02ac2ed85df0b6a16f42e186111e7a25ac08b80690dca1b8400284f703493cf602c81f10156177c2de86110bb616d430f8f3c8eeb01c402c862503e225cc2b385310a523c4c47581b71e7e272471284c5138a0dbc258868d0eea3d044da8f43837a39ba79fc05903e201e41b580ab0bb6177c2da85bd0c3e184479f89b51e8301fc10081c50392072c0b68a689e7f01640f88f3d8aca39cc10f827b1e770a1410b4f398ace0cc449483370072021a79bc16f096206aa79ac0591ce606a42588a2a94cb29947394f338cbe1842798c0eb1d953cbe4b5894111ea3cb608a81089e5713243994f29836e23ba793c6071e2f197c2e344ff80b207c42b285db0c1a02ac1b5836f1e1a06dc77584f909fe1df2786c567121a38944844ee380b206dc786407192e601c479289691e2e05244d9407180e201d403b899313fa056c7714f2581b626ca78bc97312d2015c3128f1d03e202ac2ef85bd0be23c5c4d94f23843e3b2a78bcf17022e23ca78bcf171e43015c0854f1f822e059278ec56706d60dbc78dca151c4a2842765c0571d953c5e07280eb1e2d3c6606b80d11d6a39fc46d4f179d1e264a78ac0c5050524a62b380811c4a0cc4494834915253c4e06d80d711d53c4673b80db13693c3e0a4814f131d3b3630b8ecd04253c3601d80689e1728542588a8e9dab3b540444f098cc61742737ce6f04253c1e10f8e729e0b159c4c989a7096238944d14f0380f201642ee85df0b7216f42fd8611034a00440934f01837e183e3078eff8cc6185a532ca650c213bf602c8eea9df728544868eeb01ae388a77cc1470156021c77bc5db0cc2) (ReplayFast.packedGroup 6 0x314058805508de042c2f686610b86246c17c83df14de0bf417f8a6b14e60d3c1d4491b8aca087c13d811701aa015403781b71efd17f61428565034e087c13d82611411175608b80d5036e07b47414263895a14420d3c2630baa01d402a8117028a17547ad891b036e17c432f85fd01d6030c0d381270822277452681bb02be3da248dc11701aa05140618e8303da07cc4ee45d5822e03540c981450baa3a0c350c1ed132d17560c981b7132d069e08b814500aa069c32d85f30219069e08b80d50b92175430985e10ae215bc0c9814101aa051406280c3016e01542b3803d034e38941988e7f0696026453d8a83038a0d8451481f30155069e00281a7036e29120d3c11701aa051406280c300aa159474181a703f207ec2568a710a2218922eac5710ade064c0a0813f00aa01a403581b7148a011406280b70ace38941988335069627a404c8e5684c715c42b781930282045c06a8145018a02dc02a8567132601d40758f5b0bda17cc2f886610cb6197c2e185e10bfa049c1318a151c4a0cc473f834b1422286450682ff007a01aa131c075028a14d42948411143a057c11d8a09104e098c18e80aa8327051406280c3016e159c0ad815d03261a84776891b141228744d98e2313fa3abc0e481cb00660cd450a80790baa0a1c50045d5822e3e347b681651ea218247b5865b127e17540988085123d246e0ae8f651e3e24d4733891a926b159c294853300ee01e473d8a2c92373d940ae815b028a015448d8a27136a035449c8935015524e67b280c5018614a42b2853303fa266c51949358d423d944da81171271246e350815b028a01545348f91126a045c4df891b03ea00e405585db0cc2173c04281cb1ea626c27c8ca6902b63e3c0a28055127202aa7c7c1f503d628ea49cceed0d42051402a8f8f0bbd246e48d813112713d4e0b88f53030d3e3e32f85f102193c7e7b286a102ba056c0a2805514ea273451880d500ee07d47c780ab0bb619843018f1f050e29327c7cf6502ba28c403b86a1139a045c06280b70ace3e3c5518e25066a2a5c1538361150e2aa401e82fd1cfe24b47af81cd14993e3e06280c30aca0d9c1b58a97155e130e26185109ddb3bb40ae821f032628747b28a3102421cdc06280c3017a02dc2b381ad0066174419a8aaf09ba2a8a776c193018602dc7768e231f0f27f4772c1c902e62752711c1931c46056c5048f6d02421cdc0a280c5018601542b2807703ea02ac2ef865f0c6a3e1c50a84dd143e14442568ee5097628427c6c0390076247c098893e9f0f064c71180c5016e01542b38e25066a284414e82a705d20bf45064e238ace388a733c3710ba2399a7c1c1fd14653c6e14382169ddb087c0ae80c3017a14a42998f1b03651a860ae89891e72056c4ba819312d23d944b581f512c203540a2805500ee02ac2f186570cba048439b80c5018602f405b85670ba2263426e8981066a00cc35084ad035d397623883988d43161c28245d1818a030c2b285b88357030c05b8e7303463bb44b5419382b606ac4ba81f912c203542e885350a52064c11d80550ae215b414b896f036e0a1c3508f82835706ac534c0d51e2626e20d5c5d102421cdc0ae8145018a030c02a8a69036e26e44ee81ab0cb63e1a534c5d102ba051406280b700aa39740fc8e83126a045c49c89cd0262246c0398f8b14d218527c5c0c3016e39cc0d18f899dda26d2741c0551db2195c30a81a3002200147414ed980aa172c2fa8ed89e9b0dc47334e5d8ba2056c0a280551cba26fc06a81171e9a01a23f4c5670aca09943f449c5939238944e24f878be605147c2c055022e043278fc1451e3d17460ad8f85044217440db8a3a9f0b056c02a85710aca15b44b0897501aa07e414b8f7f036e0a1c7c182690d5d3e0e4b0815b12ea0a1c0ae89891e7205147c0c0ab0bb6198430f82169e73159c1b4836d130238944be45d182b601541108e5d137e035408b80690b86171433086630bb617b42e88f3903da28ea79cc15b137e045c0a280551e722534073810a9e73056c4df80d502ba29d40a280c5016e0154098892500e602ac1b4836306da3ce45384f7f947608844b741ab83e605bc03b85650bc2184c05581ab095a13e42888e67155d3df675885fc8c3b195c30e49dd93ba288c72dc07f1cb53dee1288a329ef30cd4522462f8cbe18ba7bbc189031a3dd60b981e29ee718ac31d4ef79dee02aa7b8c04703b605cc0c34f6f8bba02aa7b6c0d513653dae07389689ed3288c7b3c25114753d9603f8f3e926b045449a4f279e4e059275dc1711d753d8e0758f61822e3d427afc055019a02140358f5d9e2e174a7adc0eb02113d6672980ef02853d4e2b8856f1e1f012c02381428e6f3d4c78887370dea3c3c120823d1eaf1c9c4124f5584ca0a227a9cf110dea1cdc78785650482235a787c5350a52047c3ba823494d3195c2f185d701560d8c1b4836d1e7227224cdca690a211cde37a899b02b63c3c39b499b9e221cdc4cd823f0dea1edc3924f5180aa03540a4816502123a1675886068f6f394c07787b693371cdc2b8856d05351ede3db8933126b04644b047378dea3c4429a85290aca3d3c11a823702b6081413f46f59e221cdc2b8856d132e24d44c788e7036e266c4c9822b133a0a5c4ae81170de924d67428935023a266a7a7c563049d1766327862b0bb1))) (q (q (ReplayFast.packedGroup 6 0x3d340a9807500aa3bb40558f9f81ae2912776c4111ef228b40a9807100aa15947764f7988223de27cec5ff1f2d3e6e50a8a451f3306dc79e4f978ada1462776c5df0cbe17c41288a710506087c7b68eed13913de603f8f7893e302041bf856713e138161b080d90aca144425683951c0a3e4a7cac147139926e60db89b89f230d7c02a82a31f213e4e02a8f9185fe0baa7c5c08f03cd26e64dc8e729f0f198432483949ea7159c7a94f5b85fe0bf45414e8980e21594141821f148a12f40f58a1502de3a244e44f53810227c619a802713e13a4603f81c9004a3a424f8c567010227c41984e918ae201fc0e281c9019205cc7c3492180aa0bfc17745ff824a17fc49082091f1629d2490c98900e215947c58a75050609fc10f82851ec227322ffc515124201d42b785671f2202041bf8331066a0a74153835b01063d4c0f482091d2217fc7ad4f539f2202042b3837f066215bc19a82a706b6009c7a94f919242104409280710aca3db45388209050609fc10f82851ec227227c5c251146201fc1018f89839227de0b989f69ea701c404880c893e30e8c0644921882209444908f5300fe080c0e481731f0627c27c3c0e103cd3e0e03f8203039200cc2b3837f066924861288515082215bc2b38f8101020dfc198833500660a74153835b01063e0c7c38921040607227c3c0750bff036417f85fe9f0707a40f781c914453e06516807f04063de60e4817313e124b64968e7f155124be4978e7f15553a4653a8a73124a104474849219462248451784111cfe28b2038ca6900e117962f280aa9edb262420889809ed728ac1288a6e9ec73d1c1b58a329ea33bd47a84e658ace39927adc56714de29d4712841114e13d4e7a3841114613d4651381f714ed11562c384549e930cdc1984f39822a042a798c055022e042a795c7371c87390c4d6432589ba0c9277ac1f51f05399e17285d18a5214cc1f341ad8ae215bc0a04193843e06b2038c0711cce064c51d85d112e5130e2b284c28327064c733899700e23d941288a229ccf01c42e88e669de301547784e679cce274402a819300e2399c4b98f651c4226fc7608145018a02dc2b38ef5136a13740d380ab0bbe197c31a8251134e389419a89a31e3f0a741538f2b05d1088e111851e9deb06ac37a4e799e6225aa733c19300e23d947608145018602f402a85710ada399c4b985191c4239e40e581e103c605c473f81af035a130410f8e8b01563b1c2ef82870cbe26744ba85f11ddb045c7ad4e8b9dea2a6c1b38aa69cf301c47b281931cf23a2c4f24e7980e2030c05e8e789db7176c0554e919cfe29c2745c99104a2276273cc171035e131c0c44e678ba201c2710cf8f03de289a4f4cec1132a05bc10849c58ace0da41b68eda937b12ec520497992f207ec0fe8a0892f3287c0fc8a7692cb26f455145fd89ba27120d5c251136901c603880c3016e06ac4b581c902e625922e3c30f05ed084673c81a4835701c40d589891e7225a4108819312ba01d40a280c5018601542b281f312f2263428884ad0b8e069430a86570bc617f24bcc07112d207cc0d589891e72064c4ae8075028a01544bc8981082213744b080d50156177433185fb0c7e27161928013024d25e60c9895d00ea051406280b700aa159c712833512fa0a7415384b112f20bf417586350cbe177c2fec0ab01aa25820d5c07112d206ac2e3c1b712dd06ae038815f12ea25840d5828712dd06ae03889690422057c4ba81f90a6a14a411d8055035606944b782110326257403a896101aa25d40a280550ae215b414b87d313d2263427c8e208423030c05b816d02de07244b541ab80aa01c40af8975032625744b4896101aa06ac0fc860d0cc2187c10b8f7e835707e406180b703561834330861f04a225ac0e281cb042225ba0d3c56706d60dbc4e2407180e2069c2fe85c69caf072c0e24e23937206a22e3c0710b8e26fa710c1fb00aa035c7c049e983da031406185650a2212b40d289b99c42085a2e3c0711c4627344f481a70b8e395c0c9898f00ea051406280c3016e01542b289b901ae399c4e88511095a085c311865f0c2206947758f889ccf26e41b88f411e7a26d24f4c071032627a44c74e2382be26fa4f4c1a700e2171c03889e9050a26fc0d380710aca09ec10f8e231caf07b44dc4e2380aa03ac0a28f8b0c2a195c2fa810e93d3069c03885fd832617f44c749b39e92185248dc1b714991fa61288a308bfb08840fc80eb028a015408785f30cb6184c7c585c7836e26e20d3c0711365065613087e88323159c2b287cf04d22062038c5fd02be069c0ca80c50186159450080710a2214a42998190832b057c08b80d50326051406280b700aa159c48d89e90c0e182432f865b0b76171c2f885e11c4601a40db8197032a265c526807501d602ac00b8369053a3de2711c117028a0154001810a93d3045c06a814502c9246e0c981450baa27a22fec91b028a17f42ea81a7032627a67b18996923717f40c981a7022e264c0758f508bfb069c2fe891b1411266e78b86229237064c4c980c3016e09447c345fd8326045c06a814500aa08844ce80eb1e49069e14281a7123617f249cce6d00dd24d674585c29237064c2b2821f04f608844ce80eb022e03540a2805512363a440b3491b8ae215bc0c981410aca087c13d8221133a03ac0b08117028a) (ReplayFast.packedGroup 6 0x28c2549c1f31ce527c609085710ade3a2c4f88a929dab18cc541c6630c7d0cc6040833092cb159c1b1835f12c916d602a80ab0bb619842e1806d000a0842092c0550bbe197c31a82e902470a8c1288f80802b29a42b28ed5002a16d410285b912e5005654181230ace04942b280711daa11b400a85b508fa01d42b38a1914922a4c4c281b71c4a053c54f836b1e7a3d0451740159506048c76a801514ee16d473a8a19149207b431d4e758a2a29da711ce750bd92a0e76a8a8314f625cc2da4a83871215b428c81231daa159454181e90a2212ec4de81ed14212a0e76a81230b6a18ee03880550aca082413f82830a220a1410f84ad097626f450881b71c4516d60918125002a0f7c5374123824a159c2b280711daa11b400a85b5024629ec4b98eec8c5302ac2ed85df0cc2197c2e1863500d60bb600382e8824716d476a8015024a01d402a82ed14ee0dbc1778a9b02450bb62da8567024a15940388ed508da00547cf863b06ce0bb417e85ff1dda020419a8209054e3d4c54142ed9daa16d47cf863b06ce005409085710ade0bb41048a7313e229c2176cf9f00e201542b28511095a14545398a1914923e2413f81b705da0a143144f9f8a2a28640f68a488c7716d409285670aca01c476a846d002a0154776820904fe144414284ad0a2a3e2450c8a4905e206dc314c63b042e18ac3144f89853a0a8c7cd8a9e9ddb11f453945b58ace04942b280711daa11b423780150b6a18c617f836100aa3bb4104863105d20a741518f9b14e13c2e1f482da9ddb0d842b28511095a3bb2091c6350cbe177c09180aa85df0dbc17285670aca01c423680551f120a741518f9b1e1617fc1774f9b8ace3e5604083349f130dbc2b3856500e211b402a82f109623e6a776c2ef0c6318c4330864907313b56092856d06ee0e1428c4a9b83e207ec500401594d2094400a4a8b8aca0d947c48e64950f0c041c944c3840e130a53dc5651f1124be1ef8a9a925301542568211036e26f2227c15100ea113a2ffc2ff08fa2a7a00ac151024a01d42b3801506320204712837d06620cd419b8033054e17fc5068f3f1f06071c0e5892f1cca28445208a7b06ca06dc01e89291daa3e7a497c5671c4a0dbc1b08a8b125e3bb401e8f5d0111283618c81210ae215bc7a38361145e27c673f81408bff159c1be8081066a0a9c14e8e2504be01542ff8f3f1f0625e405585db0bbe198432f85c30c6a3bb44f88fa1142127c602a82e905e20bf42588a0c8bff159c2b2807106fa11b42378081066a0a9c14e8331066e0c6402a8f47145217fc17e86310c6a198432f86490bbe0e4c0558a2f03d227c477a4015824a1fa400a83df1d1500567ca81fd02a2049403a80550156177c32f8635002a3d945168a8707be28aa543cf6500aa0a8c54385ff80e201542b3856508da0ba417f85fe950f0ddc51782ff05d100567ca8125150e0054092815100ea3e8c7d2c3df14213e8e0fe805501560f7c7d0c07f0bbe197c30885db0cc2187c0fe8055148206dc7cf81cb038e05b40d1822112f93e7e0fe82129f3b06dc109401583fa01d40a880550156177c32f86110c6a0b947ce8a151e1629140db81a5002a0bc27cec07500aa02ac2ef865f0c6a01c42b3856505463de477280c708da0ba417f8f9b88fa2862772c07f1dc93de615180550156177c32f86351ef12a1e0fe807502a22a1a7cac1250fd2097c29a852914662a9c03f8f3f143e3e5418e823b131a209c07582211ec227427caca3300fe3cfc50f825f12f2054403a844f13191fa62b283850fd23e2610385b88fd32aa43f483df1de337fc547835f0a2a2a4a6ffc36706c2145454f4aa983de07e450047e9870a054403a80550aca02ac2ef865f0c6a18443f48aa91456246c101826295530e140a88075125a2a1e4fe844f12d524b62b282030976144248dc055142228ac520807f040607240db816d03491fa62b3856500e20e1423680551f020a8c17882e9095a0bfc28882030bff11f4517444f81d6088476541258ace17fc092844f1c4a2a5c3f4892d04a229d47ca8aaf1f1207dc1b7807500aa05bc258891b042124b606680d912591fa62ff8125155e159c2278e25152e0dbc040807514623cfc50e81fb09621fa44fb8a7502a22a1a3f4c1250fd12a1e0408f3f143a2a1c2b38e25152e246c7784a878ace389454b82fd05fe2a1c6ff8aa8889f049422787e981ae2932227c5ff024a2abc551836b0fd229d44fb8a3109ba113c7c4c9731439113e2ff8125155e27dc51880750242159452681b70efa113c79e49f780fe08047c447e9824a27dc7b287e893ef04943f48125143a17fc557836b00ea054402a8a4d036e27da774c0ab0bbe197c31a8ee89ef312c417849f780fe07f473781cb13ee071a7a4c1cd1e92178a092c567024a38942e84a778c4a29da30bc5f100e21594141821f0c2e25aa7b6c4b10a093bb602a8a1f1536294454581b7007a0bf40364a7f866e0e522f1c0390111049620885ff1e9a054c03a8aa71dda049451685e314e208147cf8f9a8bc710440928251145904962ff8f4d00ea054c77681e900aa104452280d70156177433185b701723cfc50a8aa7040229c42c380c7017e3e740928505095a3c2c7008a7f061a00f417b829d002e067c7658f6c8a0b02ac2f186570cba1412776c5ff08222a9c7bc8a2d03ee)) (q (ReplayFast.packedGroup 6 0xa5c0d38e25047629c414381908c7f15c42b3856d14ee28cc03f8f3f143e0a5c4e881b7050e1cfa30bc123000a159c555836f06d627c47128a9e864b289452843238246098c51383231e8e0c641b487e914610c8e5068dfe84c70d747c1892d1de104965248a2304063a42091c015024a048c192862512e62a6c19182630b7b01542b385310a5215943b4876509ee06f426e85bd0ec50c8e091832512e62a6c3128125000a005403a812100e201542b385310a5215941778323123627f40db87690eca13dc3b184c505ca3d1c75f8f0301550c8e002812502460bbc1928973153601d402a8377064602ac0a989f6864701c42b28123018e0a0c10f827f050a001409282ef06ee0c944b98a9b0bbe197c30b83230bfb01540db8fa285df28bc10082ee864b048c092800500e215941048283064a07ac28a821f00ea26142fdc0eb029e3b2a2dcc2090506087c13f828508ab01544dc43258246082409280050a2a0bbe03885650506087c13f828500aa28bc03f8f3f1cee072450c81cb02da06dc0f68eaa8247049400a807500aa159c7a981231eca388405585dd0cc617ec31f82ef064a11541288a7714de38942fe8a7088ab0c9417780051ea601d402a812502463d9471080ab0bba198c31f85db0cc2173c00a856708aa29cc53b8f8914e2020473f83731e92249222ac251064b048c7b28a271ea6049471080150ae215b41928379832a0a5c0c843259eca01d410f8e7885df00140918565040e0c9412882ef14e50c961038f650aca28bc177c3790b71048e0028f53024a005403a80550ace048c4bc80ab0bba177c331865f0c7e1844177845504a229cc5378a0914ee38940db8a711dd60c9425682a11c0229aa22ac2ef000a3d4c03a8055024625e405585e10cb619542ee86630c7e176c33085c3024a0054038856708aa29cc5378f931412289c7128e91036e29c405988431c0229ac01e82a100da0c7c17c833707520f7c237845114e9210e03f84ad108511561778f5300ea015409189790156178432d8655002a22cc50f8fa508a922ce7a9807500aa048c4bc80ab0bb6198430f8125002a159c2b281b70ed2099410b42ef9ea601d402a812312f202ac2ef865f0c2204941778251141229dc0db84b11dd50bbe09189791ea6049403a805505de28245138a77036e01fc258884384220c360b681c7039639ba177c015000a048c7a9807500aa25e405585e10cb619542ef865f0c6a0c3450f89fd06460bbc22ac45514390c8e0638ee4861b005409185290a620b942628f5300ea01544bc80ab0bbe197c30885db0cc2187c09281b7061a01fc7378217039606540e3821f02da068a186c2e50ace15945198f35096209a445b412382461454094c00504a229ca091c515024a001450c8a2f14e607e403f8203039207140a8816d0396048a092c005002a01c42b38a49024a0c8c52888b314820bb41ba891b144613743b28a37061a210c033871b025222e248dc2011d2122ce4b98a0114a215c42b385310a520b9425884c51166246c0dd84dd037a29143da8e7f03c5246e511820113b9049603a8055147605441918a5103fa02ac2f0865b0caa04945208a3b14a2054400a83df08aa2932092ca3b02a201d402a832314a207f405585df0cbe18d40028015024a3d947b4412594a22924092837705dd0c8e0028515149100162b3800506ba02a41b0836506be25947328a8b0c760c8c7128a7104a21fa2191c36506c20d7c7328a6f151e3e0c1288a0c85db159c4f64005871215b4002851884c706dc780412380ea015405585df0cbe184400a81b71ce2068c10f8194800b048c0388565000a0824141826314f608ac52d426384c60bb431d872f03da24b450842ed80e215941048283043e01d402a83850706284454b81b703da054c7a080ab14ca28aa131ca41070624b4261863b1f3e288a002c123000a3d9453d83831ed500167a9812304c60bb400a807500aa159c2b2800514de2824712892d036e07b45388a27015605bc2ee89290cc6144431f80b9016639bc0e581cd124a2794023809b066e06f4191400584a201d402a812304c607bc05585df0cbe1844176891b1456001402f84bb05f20c0417b82a51451246e2b28203125a1444256891a85db005403a80550176031c1c283831e7a284453781f9036e02ac2ed85df0cc2197c30f86111cde085c0e58195038a087c7398a2a84c729041c1892d1ed1048e1c4856d02461462092c2e50a5214c426285670aca28ec5008a51149a161c25888b682473e0417f80150ace159409182090a22132c264884482473e0453d80710ace159409181511e7a11b4237863082470bfc03a805502463e3c05585db0bbe198432f85c30c6a3d9c1288a09036e0bb40364123824a048c55481ed1411048e0928f8105fe01d402a8565015600147c1820304c6048a002c07500aa02ac2ef865f0c22176c330861f0b8627f451381b700da00140d18261042d049651d8a231f0604927c0c3890ada3e0428c4a9b92f22a6c3124fa3818e02ec0e481c502da072c7554fa18e5e3e7e0f98a00824b0bfc03a8055155204940554f9394e60dd45374f9181562a0c2ee4a5b8706296a7c4c2a306493e06299852905ca0e141f34f5382a2053c4ba4f3d82a2054c53a4eed87060e142e841238bbe197c31a8f911f26048c53849f793ee) (ReplayFast.packedGroup 6 0x18d41868f1f1f350c362b6873285db0dfc53d412991662aa42b380bb1c4a020418c800500e204a417689a31422035c09781b701de24ca094c0bb0ace389404080710a5214cc09482ef825e00c419a837d07cd04a655481250632001402a89ad132e264c782836f01ae06dc0948f9b054e268417e85b51d8600340d24129800a0dcc1be82ef135104962b38e25000a01c402a837f1f063e6c01882a71ca626844cb89a313263b0401e82fd01ae06dc03685c30cc2176c05583610a2a26a205dc0050e6e04940948f650c2e04940948f650ce6159c03e8071025e03bc0728a691dea02ec02a830d151e26044a98a2d022a01dc19180ab1e9a0f7c551432380aa3a4a186c12502523d94339856700fa01c409780ef01ca29a477a805500f20c340558e8b06d20dac1ef8aae861b001439b8f650b7a01542ef865f0be20c3426e85f4861b177c32f85f100aa1852094c8b3024a02ec4bc830d0ace01f4038812f01de29a4094892105d904a6092897901760c340028737025206ec191832506d60c7431f43239d5e072c03c856700fa01c409780ef01ca29a402a80ab0bb6177c330865f0b9e17c419185dd1f1a021448f81db13a9177603c80550156176c330861f03963e72191c05512de25141918a0082531b544978128861b00144d68673132e269c4c9807906d617740db80d700fe001402a80ab0bbe197c308895d04420c340d140bb824a001439b80bb1eca29a430b8ef50be517fe14381648be719cc2b3807d00e204bc07780e505ca3a2c002873700aa17cc03c80ab0bbe197c2f885bd0bfe137430acf3912b517fe02a85f59e7225022dec5bd131917ce02a8a2d1302254c03b81151d290de65228a2309ba294205dc8b3024a25e41bc856700fa01c409780ef01ca00bc29a8529047629a41728e8b0aca02ec733846d07e211f41fa87b70dda0bfc2ff8aab143201e47bc40bb818e072405d437985ca3a2c00289ad134e264c1bc85dd8296263a1bcc079000a265c06b8f78824b3bb453d88b31dda1774421807d00e229a42b3812f01de246c10180e51552015409289fd12d224fc50a8077022a042c2f9865b0bc20de405541259dda159c2b28071024a11b42ee884300fa29a4097802301de03940188aa90bea18540db83df126518565228a411efe25bc03c82f71d960e941af8a488beb3bb42b380710bba210c03e8a69025e03bc48d820301ca2aa402a84ad137a06dc4928eeb00ee05bc30a89290cae17d41bc89810b8f088408743798a6a14a411d80050e6e15c42b6831d06f1049677685dd108601f40388567025e008c0188125142212ec2e341259dda1774421807d00e229a42b3812f004603bc48d820301ca00c45548125036e249449985c7125a260445b8952926725f445b8950925b05bc03b8055095a24a477583690c2a26244ab86570442045476c4125948a3dfc4b7812500f23b2a48dcaa90aca144425d89bd142222cc4be891b12a124964a088b712d5210e5548005134e268c4c983df000a268c49689950e6e01e44cb81b701ae015405489ab138a3d0a207c40f0a3d17767768a7b0bb91f3607081428bbb3bb43e688b314d2159c03e8071025e03bc29a8529155208ec42182030bba2914490ca151302254c48dc1b7116f088408a8e82916705540a589608bbb0a8c1b380791552159c03e8071025e03bc07280550156176c2ee85df0cc2198c32f85c30b6e17c43088769116625a479c893e9167159c03e8071025e03bc072805502de005c01d8945126606dc1108e728ed3159c03e8071025e03bc511894112d61da44fe48438ace01f4038812f006200742b285110996131c28a8e6708da0fa41fa82df0f6e3d6c37647cd9dda00144d38a7b000a265c03885710ace14d429485650ada264c421846d08fa0fc44ae823b13520a5c4c7822105fe0a1c3e64843800a264c0db8843040626541b3807903de035c39b805501523d0a421c2a3000a1cdc2b385650a22132c28a89a905fe381418d87488fd33e3c7108a228ed30454771476587060f9a36ac56700fa01c409780ef01ca001439b805500f20dac26e89fd128225ac08a8221021217cc32d85e1015603544da41298152159c03e8071025e03bc072805514662abc09480771e9a17cc32d85e10daa02aa376c5650dda09a438346d581aa2742339c0051e5519564b58f61136902ee1ae80050e6e015405d80770156177c32f85f10252137450a89810646254a094c055131a256c1918a1e81770d7406380bb00aa04a44fe896b00f208840558ed11e5d185e0aa898d130216f626e896a8647088479642ef800a26b44c984b105ca14a429884c503fa03641ae80550aca02a44d585870daa02ac2ef865f0c6a24820d3cf3912a9065632185c2824700140388567133a289c03e8122825300140388567134e28b4091cee1025d02a60aa8159131100560558f870bb50016534801500e2048c1ae80a9025200143128973064a185c1b78f1d12363d8c0db85bc800b14540024125948a0da45264005800a048c094812506ba029c00a80750ace292453d8a19036e19cc0de8764824b13d412f835d00e2049473a82ee8253069c1288123025200142b38ec914ee38941b789f08253145409481a6832306540c841a78246001400a85710ace14d4294856d06460c9431f836f06d63d8c03f8f3f13e2)))) (q (q (q (ReplayFast.packedGroup 6 0xde62ea8cfe866b11b41dc8424853308841288c9485230a642bb82908177359c1108ca4815718ac323409d835a00144808005121a02ac7b2856d0ae20a5c04e800511f23c4c47188eb02aa0a1c05d88df01ce044c00288e3063b015c79240bb800a23d447c85710ace159409880ef11b6078c72981cd0f0a1e0c0ae878909be02ec48a40ab800a2404002890d013a14d4294823b0ada15c414b80aa8323180c0b240ab83220484788831d00f22aa405b800511f23c4c47188eb02aa0a1c05585db0cc2180c7508244864b039c0898108835b001447e412989a6091a05bc05700b225a204ec0b71eca04a44d3809d035a268c1b382a31eca3b044ce898f029606b44d1805b132a07d44cb80db0156177c32f8635040e01744c881711d5a06ba191c17105db081c02e84bd035d088e0b8818c825304bc05b8f65025106b61c184c2816f02dc0b641ab80fe37d20b6c00511cd02de05b812e824b080c28840b785da2aa40a880750ae214d429485650ada0a5c0d680b70186049450a8a45154e272402c828701b608ec4c087d304421f5c12884fd145a395c7634125835a030c05b856d0ae20a5c176816d089206ac0e2832303b626c40e585350a5208ec0c884131552054403a8325050e036c3e9831d13f2136c19a89690446049219ac0591d8d0c9629a8529047606442098a0114a23dfc09288271bee159413280990fc504960c884130aca04943e941ab8a6a14a411d856d0ae20a5c5548f690356064406d87d3063a16f47bd84dd089e27f20b6c56d0ae20a5c192816d149906b6002890d05da001409482ef064a06b419a88ea824b136c09287d6866b2aa40a880750ace159414380db066a287c78e837908da39a4304865b0bc202ac02b896886f315b4186433581b60a1c0a880750ace159402c833506d602ac2ed86610c0639ac02c807f018e0ddc0e281cb03b63b5c4fa433580b2036c14381510ace159419a846d1cd2181c32f85f1131a03ac2e3433580fe031c0e281db13f10c962b68571052e0bb400285670aca24644758e03122a0a1c2c38818864701fc2b88e9b038905b629a852902d90c361bb851885db0bb409442ef800a23e2176c07f040607140e4817303962aa40a88075000a098c47c800511e623ac7898f2900b20a1c73841a781be0d8c05541938bc202aa0b6c41104760642097c005120104a6002825111e904962c1851e82470014477410b9dee022205dc585081d027672186f480e3001447580dd1221001605d8129017601c42b3856502460204002812f00620cd4063837d04fe0a0c142821f0249001609180810216027405280bb000a01c42b385651326265c0b68995040209fc14181c9050a087c01985fd066905b60028997132606dc2b381231c4a268c18c810b014e027405280bb0e6e0154298852902da18942628f05037a1cb47758e9f1d8639fc17f89a882db042c04e80a5017601c42b285b8824702ec0388567024601f4097802f1dbe048c05d816d0c4a042c00287370b821374372416d817601c4085809d014a097c2b3856509ea082413f8283050a087c2e08edd024a0e1473a846d0c7611bc3188455143104962b3807d00e204bc072810b024a3d840ab89cc824b25840a689888247042c04e80a50176001403880550aca264c4cb81b7024601fc73b82010392072c13f828302da3a92091c0050216027405280bb00e2159433985b91329042e05d810b14d2048c17689728247042c04080710ace04940978031066a031c1ae837f1536048a092c10b0ace389405d800500aa14c429489931346265c0db81ed024a1894262836f096227a43468f40821702ec085812980e23ada085ca69017601c42b38565021607a413f8283050a087c094807d025e00bc07281c91f421952094c0050d42264a085c0bb00e2159c085807d025e00bc76f81290176001439b8055032618941bc836f06d63c7427c8f47036e06f477d419382520d742b3810b00fa01c409780e501761594104851104fe0a0c142821f0caa18ec1b38e89130104a608580bb02460804094807700f228b2094c0050e6e02ec0858123040208241bc862500aa02ac2ed86610b861da426e8f991429048e2b3807d00e204bc072802f017601542b2827f05060724142821f0f6e195403b80ab0bb6177c330865f0c0617c40b2810912c1042e05d825f000a265c4d3899302160dac1af8e751351042e0db8005134e01e405d807100aa15940558f410bbe19cc4ca865f0412184478382828177001403880550ace02ec4ce897500fa04bc534802f00620394077810b14e2389419a833314de031c1ae837f06e60df419b812303923d4453a807702ae069c055410b800a02ec4ba899d0ace01f4038812f01de253408a80e5004600bc534873700f2042c5048f65144e1fa426e8a77040e064c094815714ea0e1453d412980aa04a4055419386ba0d9c2618a6e825301542ef865f0be2064c084410b817625d40858149137d042e05d8a3b000a25d44ce856700fa01c409780ef129a04545348ee30b8619842f680e500aa042a05dc0bb02523d943f482ed1166159c7128081000a01c42948533061a0bbc4d1430d8ace389404080710a5214cc177830c834f01542ed85df0cc2197c32485f10646069c4c2432385fe0e52186c00500aa265c76089ad01ae0dbc05585df0cbe) (ReplayFast.packedGroup 6 0x1b82376c5030b8e0a6408786ed0dc2045c4bf87698ac6093c09b8139051e15fa376c6e10beb046408b8bfc8b2301b400382e88a0717d4665448f9d0a3c82225c65d19a1089606d8788821f0a6432e88ef044a036c0a3805903d601dc57d80eb021e044474a89051216171c09b81390afe0a3c13d85910b2623d2087c2990cba23bc112814715f603ac48585c7026e04e42bf810f0ce50ebe1ae836306c20d945c78b851722057c02f86ec844b23f4088890911fa044406d814702de01640f5807715c224140748b35008e140c5c688f3037e072c04d8447069e04fc5be825b008608943a08ef3042239f42f58017104e068a112c90503d605bc57080e9028e09ec5be804300ee016406d890d171e2bec3b482250896059c30385eb1e66005c77e848f075d112e22589119e423df4093490d8b2a2e441b783df170923ce0a386191d623c8457d450381b607ac03b861b037e072c04d8337088e069c09f8b8f04b609ec2c0859517220d943a086090a05186e30d8eff0bfa3dbc0b2836306ca23ca484c0b10166036c0a3890504f20a143058164920b087c3b48afa8c1702c405981eb0c16180c480c6271e76238a47ec8fd0dc1206640c827891fb2b8447cc11315f523d65c78371172123ce5c78b91050a165413d48ef8cba17d40db8b2291d700940c348e78a2e15fa2fac65d02de2c8c06b85f51786073432c48e382de3aa40d18843843e09e22facd0f05321974591884311ce30340888c7501d6053c471810f843e043c2fa48e7822a31d2421cb230cba0a644218d0f18ea1da410f811d11c700144e38137027219cc2bf4843964619740b7805903d601dc4218c0c91bf05dc0c748db854a0bda1d7c3af01f922de06b840f00d200f462648b382de01640f58077182a210e074840f0076170c2e28ea90b6617a40d18efd104f123c07e8549075f0ebc28f48198412165a3fbc5530b2d1fa60a780eb1e411f5e10f81a28fa700fc04247b7854a0c2416f478982de19660f586588f0b26044bf857e8ed317d474385f28ddb0824064465d99f62d143768b4501b607ac32e4561851e158239bc4a905bd19766b3865d184a323c399c0eb023a158c125824f043e0a147b0465d9ace01dc0748563191e1b546b3803b01d2051c2f3860301fa05940b38285085e091c10f865d0bde3b2c7518127075a112c20a472d9d6218b237ac28504f11bb608b8c8e8dcb12a40c446d59d6618b2350c0e1069e026a346c2a505bd19ce14782490b4209ea331c0851e9606fa330c5d30cbf3ac4790465d843e323c08a85f28cb73a0403446599d9a06fa155c2ab055214f22b0c561048d195e2d2855308ba165a309ceb31e41043e3098e17021d08e62ad823a846308c42978238834f037c0d3465582a63a5a004c0790011042e039810a84230164108464f819e3be2323c05f1c2918fe06c8a868c7b0d8c72e463b83de3c6a227c1f9089d18d602d8f368c6301cc7af432582920c92316c1491e6117560a485d48bc701cc2f1462b800a380a312c04b030d187e2b38e1080db0154036406980aa01a2035c05500d501be02a806e834701640d1408980e602220dfc077037d049e03a812685d7016c175408580e60212190c07906410ba602d82e885e3016c17841a580b206920d4c0590351043e02b810e821b015c086410980ae042218fc079063d021e0398086811701cc04540178cbe005a2f5c65f0bd5185e3308eda8b6719842d946158cc218f2308c62b0cb11836315864e8c13195c32e45fd8cb618222dbc6630b6d16ee331862c802f16ec00b45b78b6e005a2d9c5b3002d115602a814701ae04640db803b08a917e610081c88beb016454945f381d6015c74645f18aca39222f6c07f1c55070603f81c0865b0204196409b80f6026a197c081065d0cce0408332836301740d841af80ba06ba0d9c05d0365072603f81c8838701fc0e141c580fe07120e3c07f038d167e2b2859e8b3b15942ce45998aca16622cbc5650b2d166e2b2859a8843159c21044238ace108a212c5670849107e2b3841e85ef017c17b44ab8a8212aa1ecc54307b117860028f0c836b01740da45df800a24622eec0051229176e00289108b8f001448645c1800a24222dec005120916e600288f48b6b00144794585800a23aa2c1c00511c513f600288de89f3001446d44df8b4a15fa1d8c1b701b6051c0b7807503da0164074811900763b8c2e186610b6617e43068017024e3bac739848f0762136e2a4851e88ab3c9c03444138396061a207c0d71dc504f6289857e827704f42be813a8533103c14c8d711b3e33846c78b75195e104c08b8d14882711546248045029e035c0b78075036e07b402c8d15098601a403784131a9a00f417c80e1012237646ee82ff1bb60a9425482dc898703ac0a785c30cc217b4798441381ae104c06b8069007a3764037807b0396026c19b834f1bba069c17f8ddf07be376a22ac0eb029e035c02c89351dc5069e0d3836308e2176c33083798c920e5a14cc4c305320de45868cd518d205542ea8cca881f115420782990987355c1288cd08533088414c8c68881f1154207845506f209446ab437986f209446c0437984a2054464a837916a511566b88d9f19c2363c5ba8be903da01d40b781b701ae0734209cecd037d103e6688b0d19aa2eec669805903f206dc03981cd0fed)) (q (ReplayFast.packedGroup 6 0x15c74a496986f625a24c7cc0107be2fea4c6c14913133b4c086498582b6080413c498187d20fc416d497d888e02640a14979891212724bac5ab0afd25be21e857e92d701d403b825692cb14fc4b24969855a0bda171c09903cd0b6616c802105c525962d4857e92c3038404d495d80920d2c15382da92b7126c28e83c492af156c1f3495585a212aa4a9c457084125462d6857e846b156c11a494d826615fa4a2c44d082d2506100827e927f16bc2bf4939820a0f6249ac493092200d2499c38908e524be1dc8420925b0e84243441988561062494c50f0a1a03241d38486924b143c06449218aa6166a48fc4650b35246e0b981c28c73122c2724419875a10622cfc2011d7106962a9859e801b016431c8eef1cfa3bcc00681a4923301e41b58616922b00740c3490d8afa0d52484c439084924161988f95054e381a480c04b0319054e480814f02a524064808c6302ae338a480c15502a20564635415382a6054465948fd9e1218ca47cc03f00ae033c042832511eb3acc2e748f38a820632044c0d1067a010404448ef81a20cf4020810a85d700f417e82eb032b065403548e391c62c8c0668bc291c703540678ac691bf154c2cc41d3810a074c0b348b782aa088408448b389520c5416e47d7877210d422b841e8f6f00e404347898f120d8c1b68de68f1337b41b08de88f0b15542cb42b185620abc29e4769887e0d5205dc0bb1b651cce15582da8ddb0dd417b46d5820e11140a046638a1a165a32ec3ad082919661eb82de8cab0c2417b461d86c6185a30dc541031118662a985a508ba166a309c03906020cfc03585f59eba021a2ebc4290ad5158606383a88987169c2cc44a7888615fa1c5c5630811069e0af81a685330a7c174408b84ba079201bc0370116365a112c167010e074e7848604811700dc0458d86835310cc2b541a7841238320d1c5eb0ba5043e74381a88117129c0b781ed021e073401b808b16d5043e01b8cdb006e2f8447784a7006e0a645b5810f022e3292087cca5021e01140db80db1a8a068c05980b101c237340d3806900de00f417f8dbd1b8a12a41eb87b6834f036c0f68658834706dc087804501b6068c11281cb01360d3c261838b1b79068e0db814701b601dc0f680591b9a08940e5809b066e130c0d3806f1b9e0bfc1ef8dc4821f0ec462140378532043c01b8cd517ba341c5af81a3186e1ccc64d41a38346033c0a3825f01d2112c759862d1935022e01c80cd0cc500de0878299094e07b42b080db006e334c5dd816f039a06fc30c8f1718d22c340db8039022e01a201bc03701162f5c0e981171929074e01c81b7028e036c03485c50b923c242fe8085010e059c0e983af886215aa045c1ed02de022c01c85f4811706dc06d8bb701d62f2c045803d17d612a40c481cb0449022e08b867300d100de5a9861315f6186c01b811102de051c03a80db03da01640898ac715c2073402081bf16fa3bfc30e83d71ede175c083808b005200c419b82db0622038c1d78b8c8c3705bc0f6861a8c272bec0f6816f0c25186e2fa8ac68c2703ac56381cd11e606fa2fac0db039a198a2b0cccb11de33fa253ccd10cba355a087c299021e33545af8d07094e326a281c0330319129e0a380eb0346035412f86130897180c14481648347045c64d416986ea0ea2087c299021e097c129410f8b8e112c0b78169021e06dc4858b0d11de068c22ac139026e239a147c1df0afd068e57088f9161a2b8457d81eb028e03a406d88f3037e083c18e410f8532097c12a81690a06112c2e38299021e068c22a8111022e158c09b81390f0a0a3c1274455808a038411281cb013604dc09c834f08aa145c3c2445581b6175410f84a714fa15842bf438b807a01a20d1c5f501b603840b781eb1166011c3c481cb01360d441a7813f116e096c2e181891d52068c10f84cf048d05a6225816f00b2171c14c8169016602d4065838b036e242c5868b8d1646051c30d8ae115f603ac22a81110ed1186e0a380e911f211560f5807708aa06fc10781650c06185c1b0836506c62e145c88b8f0976165428844558c32186c758821f02122bea1c5c29904be09540b485030896171c14c810f0716047422a44a7807a130c0344455822211543768111019607ac03b8bfd01d6129c1b1865488ab02c405981eb08aa103c14288e30b85129e62f84a70ce71b542e144a7819601bc17f83df18a90e2e065816f03d60e2c02286e1022e25fc6618c830f12072c09b8139094e32dc01e830100da170c2b18ea90fae092a253c3d7020e00bc07980f1031e129c29e857f045a19ca36ec21f048d182e01982dc87171bb42fa838a8b23185c2f285c31ee616421c5c147019601640f5807701221b74305816707160e3c49c460b8196182a32cc5c31202172a0b4c44b02de01640f5807700f60a640b481110cb206dc5868b8d11de051c06f83af0c2e1d04301861d037e209e10781648cb30a6412f865904a91b962e485fd02cd19660b485030222112c0878659008a011c4594659823a036c088816f116619640e5809b088e1b941aa46ed876231720b4c44b02de01640f580770b8e01ec14c86ed036e2cd44858b0d171a011c477814701be0ebc30b87410c0618740df81cb041e026c19b8169002a11bc23882f9171e158c2048e2907660f8446f46ed8a061bb45868c69022e) (ReplayFast.packedGroup 6 0x102c33a86ab16522c8c488c2a3136a3b5418f46ab8d02058c355466785f60bfc1c6838f07220e2433a8b671702199c20e83ef06aa19dc3548163163d16fe17c8391071a0bfc17d81990aea168c2898687081631a433a80c1017a017449783350b7e2d0457b8b83161207ec58245bf8816014c4a683d7131224440fd8b0f15d62b3c57480e900ea051c2df4b0f960a2c0c568814901ce044c6004b0580a601d4075814f0b7d24465808b1115ce2444594498980ba2bbc5828ad512222c524a6c05d004e006416f840912ba131c25481110da625345778b0516962cec03a814f03e23a5a4a6caed09622d8c5668b1103da01cc20c4687818202f402e8053004e11b45a48aff172a07ec3368b0f00ea053c2f28f731f2a26d45c7419985f60bfc1c6838f072219d406080bd004606645b38b810cce253423686870b022bdc02e8b4100a601d40a7844f16e616545c181fb1ed925364818b8115ee01745a08c69017e02f41da843707b211944a68b09089e2dcc4c4857e929b240c4a6466785f60bfc57b82f90812044408e8b1f17d605240738f210bde2a0c333840b12222c2420e8b7d12130a8c18f466795ee052402e8b41018202f4011846d0cce1a1e7288b088ccf01d42278e9716e607ec2ca8b8283330bfc1c6838f07220e2417c867500ba312420481110cce066459e8b6f15ea30545f484650cda2c1c20cc14f1d2d066662482f90cea0e241c8838f071a0bfc333855308120444013801905be12a4251854118d2017408e8b3907b6119429e866d0d0e066456a8acf15a210640a4844f1d2e2b6c0fd859515cd1a1e02e8b1515d62c0c20c814f089e3a5c58e81fb0b2a2ca20ccc02700320be416f84a9098e0bfc1c6839103322bb2336c0bd004639420ccc05d02921b4c0cc8b2a83430eb41e2419981ce10644c881f90342066434382291665106603c80750cd6106433646678cea1024088802700320b7c2a082db18d2017c02e890916de2d2457f8b27088e15fc6418b770cce156c11d853b07cd320e05f80bd13130a3413f49098cea009c00c82df0a820b6c63480c1017e02f423684390afe242412d827e92131024088890900ba014c59e8af5182a2d945f4815504422622484c0c1017a11b41ed8409004e006416d811d121210744ae813a921310e4484813506ad31d605f80bd18e931266348c4898eb0a34140466780a608840fc8667131931ae12d8103049131a606080bd0aca159c23685dc98930f4c6248e470cea0fbc1274c6384423b3a624c2fb05fe2d9c1eb8c4898bf16bc7164c49871a0e44554805d167a2fa457a8ad901ce30040a48b1a8347021c0d180fc982b01cc03c866915820d2c5b54c0193220fbc3324be983da2d5a557cbe116d119d62b183ed0cea008c00c83fb020d19e627884a08ceb19e41fd8aaf152e0fdc02f8027003219d417f8301099e0b7c6dd467987ee2abc33c867f823e19d233ccaaf004e00641fd8679099e0b7c5f4867e97d7017c5f582ff0602312a5f5c05f15be0bec56e4be9857e2d9a5f0c2ff060236ea5eec5c30c860ba247ec8fd010d2f5e07d83cc85d70a7c1754bcb80be01746944bc380ba34aa5ddc99b04252a5e54b8aaf82220fb42b18aab954e2aa65548aab15b2044c57a4aab96362aa6554811702322fda554cc07022a31ba553c0230032041a551c43911cd2a7e57f8b2702262b9254dcaff04422dda54bc3fb07da19f433c842f08e525f612e897c9527039c4c84a8f822e04645ff4a8b887615fa543c05f19462da408b8d0c94f701746924a77817e02f413c4a75836e34d2338c1b70ce129ce02f8d4294e3017c5b48a6f836e3652535c019004a063220dc0c1004e0d1c20d832c800f172431b82ff05d2001c035400d83da0032108c1ed042129a629b853b0305299607a80f1027d296e70982f687070e0c17b46638b46198a528c34b149b0a9c1964a498aaa1662522c1f101a23bca322c3210a0218243224a4180ae055c3a04a3b87760acc29e4a37883a1202488c14f01d6044c48845078a0e15442cb4a33876628c62ad853c944f13bc5134a2f8b623872516c2bf0792147424d43c78a360f1a515c441090d28a61dc841f12d20f9a513c2bd09352896214844d0829288e12e809903c5287e6e18b7105fa372a50ecb3d1ac60bf46b24a199aaa359c26e8d6c8be315442f84a1584be1662508c26913892826222825b1411283622383568d8b13cc36249f5886a27d2504c543127d1a76275869c940313d42cc41e580f6006c03f802b031a07924fec25913b9275612d89d493f30dac28249f7891612724fac08100fa116421146c589da1b124f8c3ad078d27a6040807d086e27a24f6c0f902751b5603d8029003601f436a813a93d30ed421249e5807201a24eec07b00fe078a4eac07b00fa11040a049d184b20a6a4e6c1ff02f206ba4e4c04901351d4e3ad8753057a1d1a4e3c4f71ca927160de8252937f15cc2b6818182fe060429e49bd82e206ba4dcc25d12c119561528654936b0dac15189b189620bc24d6c32f1f2a10e449749ab80f20da430b49a981a2036c55b46c381ae036469e46b38916126a358c6b30d620afc36146b385820aec3594195832a0ba24d3c3830b2d268e0f681f11851268601c833b010d26760258106932f3c24043499581b20d7c4c849939aba35e406b836b1323))) (q (q (ReplayFast.packedGroup 6 0x4cc66e8d6b1952373c5f280eb029e065a345cde507ae1cdc6a94675804600640888e5f00be19d417f86aa8ceb19d465c81171a3519d623e8cbb022e34721c6c38d0cea1b3a227c68b089e017c4718c5717d60be44d9840115a31cdc60949b380be2b7c5fd8c0b022e31042b1868093470b7449fc4a91825238e02f844f18b211f4345c38d089e017c56f805d18461a2c61a444f889e0bf417c88e3127e1a6c27e86448d1706dc345493f85fa0bfc4d948e385f2113c17e82ff11c5065e1b3819691c70fa44718c510e6e3062471c3e908fa238a227c44f07e619d2227c38d15ca017456a8acf11ba2b6427e86cf08ba115c23c847d08fe2b4c571814901ba0d84259866d0afe2b4403a80eb089e3b2c56d821f18e912ce02e8ad503da2b5a1c6c46f03320e3433a84b315c624fc569811115c618de567814900ba2b5402f8adf00a6145456b8ae71346036c1b784b100160bc400780131321002e31b8eef1c2e3bcc0058f20927f0be406080af0752017456a8acf00be2b7c029840908860ecc1ec8ad3068a0d3c0a48ae1156201e41b380cf0a2a2b5c57389a31dd112ce2378c690cea0e3417c805f0966241c5b4811d08121b4e1ea8c5f049d147e54d857e8967147c2598199071a0be4634867500460094369890f166e26741ea893e8da731a433a80c1015e0ea4553854308862c1228fc4b30cea06641c682f918d2006401288fb16da2cc420483d511ce09740c344b38cea06641c6805d023a2db459e8b310a2a2dc425886d3098e29aa257c48b09d21272108c11d049d03b60f680531ede08442db84b3095e03b428f4b0591ce2a6e12d824e871b2a6c17c8675071a047420483d50a8606646348025160a0bf449f8675023a10241ea854318d2017c02e8c811aa234a44738d3b161e33c2582ca9b05f219d41c6811d08120f542ab8199160a2c446774b0595360be433a838d023a10241ea854316092c462a18c690cea017463f8d4f1a4e239c69c8b0f8baa087c6354b0598d219d4012893f8c4a093c12c893e953719d454d8b0496170d245d14b0580ba017c6118c35154706dc3474a9b83320be463482fd0d3619144d9cc4f136629ac60b49b38952305a471cc4f0e6e305a34dc0270032150c2a082df129d191606080af0752145434d805d1842314c25881fb06de0cdc05f802511c63134151864509ba072461748e380ba308461981b701ae314c0fd8337017e00941a3834911ce2e8412e81c3185e073477e89b30bc51a6e19b8345069e0d34473869b04ba238a34dc05d183a2e6c12e805d1852309405f80250386306c0e684dd0d35238e02988e3180630ec6078c611752035c0db81ed022e052403c836714f700e475e48e380a60dbc54d88e3181a2ff461b8ba5022e05240db8073007229ea54dc4b103f60dbc05f8053004a01e4151864509ba070c5f98b9d1856301401c80cd036e045c0a48a7b80d23c5c522438d83320be406080bf015e017c02e8025071a31146208c1f07520bf419b8c3f068a14546218c4706ce0a8c0fd84b10c8a13740e48c2c871b0be433a838d02222a1c17e840907ae29c665081171a150e3633a838d0d01263e19b805f00ba014c17e803d1aca328c68681fb01aa052403485c30b8a24647848dc50692021c5ef49899b8e1a8e17e8dbe871b066417c83ef0d460e324a6c7371a8d1a8e17e82f900ba1a8c48887371ac606dc6c94737804e006439b491194ea29ea351c6750d1d0036006800f05e10e3663480c1015e017c6e38ca31a1a0ea406a838d19b203ac3168e170b92199c0348039007a2f7c1a78dba8ccf017c02e8a711ac90e36099866d018202bc1d4805f14b22a8a0ccc2f900be009c00c8199071a2da45f0866718820f5c16f84a91a85199e1c680f9023e066402f838d16d2328c08a8666872312a4535419780e600e404385d30b9e3c5c758861700d2065c084438d871a0c040cc82f90cea017c1c886a30aae1aae65a81171a2d1aa62a0857e8d470e441c681990cee046408b898e8cef017c639811518150e461c6830103320be402f805d004e00641c8866707de19dc16f86a28cef19dc180805f00ba1a8e5f58cb51ae6039c68b862d1c2e17242078da08cef12a433b8bca8d0f10e433646778952017c640805f0cee1a1c02f85c31d663c840738c128d0f304c2078d3a8cef017c0a48cf08ccf19d4340449f8912127a1c8c675023a1a021c6c19900be2e24343838d0722199c088811d15be2c8402f8af90292039c02e8b430cee2642343c05f00f201d45c28b0b083a19b2333c05f03322c840cc805f15f2052433a82f9081201745a1838d071e0e441c4866715be039c0898c010cef07b45ae466780be241c63483d707aa199c33b816318be1aa2333c05f15f20524634867506b6017402f8b4315f2241c09b81310afe2c2c2d7851300ea03ac1248b8b043e07ec76545bf81320d6a2abc11d07ae10220ccc391071e0e3417f81990b5e144c17c85750b461a1c2df86a30aae199a351c40b00ba014c5a48aef16962cec20e81f1168a01e4151831f015617940a48b148aaf0ee42058557083a1aac580891115f5155e05f80bd00be2e541f384b10ab6155c1408a9b0d451aae2058675004e006435583ef05be131c4a68149131212c4369498980a62d8c5c881ed00f20a8c7c8831e929b1b4c2588b288d57) (ReplayFast.packedGroup 6 0x2b52006c05f00ba0014006810b1aca308c02e805f141e067a085c10b007a0034002819700be19f43458483090a1a6c0a683d514b215fc00c802504ba061c53943d581aa1214241846f00be147c5fd8c35036e0f5228fc563000a0474363851e8d37001402f8c0b1a1a270c0cf468b801a00140cb844905f21a2c34d805f0cf6302a34dc00d00be3432345c0c10cfa02bc17c83a9021600f4006819700be1a2c3338a870a2a263c6e5468b829a035406080af0752017c029868b17f6045c5a4851518b630d41b881b700d2170c4d5861718aa01cc585468b800a112433dc11d0cf519f60858301001a0014008805f1b8e315c372819e8c8b08842ea43d5822e1af2181c3d5088210220cfc563023a008c00c86d3020d042e0068011032e017c6dd8c4b0216067c68b805f1b76312c08e8cb5022e19920cfc05f1bc2047465a89b308e2045c33e410b801a0e24181400d801a0bf4008810b17f2045c604410b821600340888b0e8217003408882ff05fa0014008819708920be4538867b0c89003608582ff05fa065c1b6801105f2017c02e8053033e055c34589891ac6145450f8d930962035c0db800d12991a2e17c801105fa0bfc345811d07ea1912345c19705f2004417e82ff0216112434583a1161e313a345c645000a19ee363805f0ac610241e883d507ce092662f855b04911916002869b0c8a313a332c3f30d010e5e22886110bed067e0028ca119722fe408e856312ee0e8420483d51609042e17f82fd0022065c17c80c1015e017c0cf810b023a0fd41d48988833f0db4002805d00a61a6c6278bf91842191428b81570906113c6048c331742045c039894c82170bfc17e801105f2042c6df8cb90ac6346c08b8680821703040578b0f0751004617c80270032004416d83ef00320be401380110cca158c16d83cf032e112402f83e70ab6092a008c66500460064345801081db05340ab8aea80230e5c076801107422b8a008c1970cf60e5c076810b02ae0db402e819f11c60d3c1a58011184d238e02e8053174e2e6c5cf8345174a2e6403c81171299067e1b683370216055c1d08a5082170cdc1b68bff069e2e5c5f6814d17ea2b3c066803900ba2fc40298019004a07b408589a317dd03b61cb84fd032e19ec1b682f904220adc02e88e30c8a2ffc613815715ae2e9c1a5801198ba0a8c61c807903da06dc06b8053129a3bcc0318eef01da0bc4008819f1d952b5e27e82f904220adc322833714a330e4066803900ba309c0298019004a07b40858c171347072c254818a91c70db45718acf11c60d141a7815715c22ac402e8ad500a614545738ad7136a3bbc522493f84ba1aa2471c07300f22ac41a58ae0872f19ec17f8197066e0db447184b3159e055c060805315a603741cb86490ca226ac30b845115c201cc2058a511561238e33d82ff032e11c4569467b832e017c33d88e318ae24fc2388c0a927f017c56f8b4917f6055c1b180d905f2014c013801913462ce42f2860d127e0b74568c337072d268e02f82f9004e00644d1805f08920cdc21c8b4f17460d2c20f83b515a12d3e02f8bfb15be2d240ab836301b2014c03985e50c1a0e5a5a4c05d00be308c0f68c349673030402f807300f22e8c5288c5491c7238c3324b33837a37ba54dc05f0d0714dc29583e68cf7199417c867b0906017c2e08211090a15fc013801907420b6c20083ff153519ee17c805f0cca065c22480c1015e0ea41a6834511c62fec62a815706d22ccc1e7841f07de017c5fd8adf0892302c1f381170aa619ec33e844d0d052cce02f80c1015e0ea4471834f1746158c02f8adf00e62fec02e8c2300a61024088894d18691a3e09988e68ccb0be4332868f0e6e2cc2347c2f9004e006433282df0e6e133c488868e8ccb065c02f83d718822fdc1b68157180e017460f8bf715b2014c08b811f0cca25346184b078a762b6e29783e6929b035c0db81ed0c2e26442e1800300d11b96548830114f11af6372806888ff06dc5e54479887e0b6a227c019137215fa1c6c0bf004a072c0e18ab9039a2cb2108c0270032150c2a082de832f0e34227819708f211f42418b6f0bba244c62f8563042111e60cb844f129a11e45c98b6f05f6047456d8b8088f3113c1c68197129a017423c847f0d7a0bec5998111023a10040d68b3d15ea23ec58d857f02662c1c0758be905f62d9c17c802700320b6c19b8c1501ba2bd40a4836113212cce5998adb16cd2cce01180191cbe1b1c2de857f1613158c54d46c7804600643634aa7817e009455383d704ba070c5a745fb83e601dc0118019020e150c1eb857f15ee04cc6358b09043e17ea363c543020d1af60cb844f071a1aac5b646b18d621af415e86c6929b065c1c6894d089d2c4621589f0929b017c5b486ab823a2c3a0cbc38d089e065c1f482fd06020adc02f894d08fa1aac6e4494d80be008c00c86751311065e1c6844f05f2017c0cb847d162204742008b33129a0be402f82ff0e6e350a599cbe11b7d2c46227838d161f0fa45534ae59a220bfc68649b39a2e0bfc68d4197832e34744d98adb87ae2a9a4d9c11d1a25238e1eb86aa832f017c0118019032e378c6e4868b87ae19d608e8106832f19d417c82ff0d16120c24283e9032e3704355c11d154d065e06a800500ba014c013801905be0b6c2a08337068a0d3c553857f023a)) (q (ReplayFast.packedGroup 6 0xc0c5b3829f00ba2cf402f8515143e0dbc4d8447f88f6003457a80e7163605247904109801a11ec57a805d167a23ec0d6830305f2014c0858ac108fe0cdc1a28b6b06ce0a8c58d8017807e01cc0738149032e033c2e985cf1d62005c30b819d0211172e0a48661032d11fe17c80c1015e009c00c847e821703040578019069e0ea44dc85ad021615fa23dc5cb01aa035c6804353804e00641a9847a8b9700342e5830305fa01743338d63081e364a333c00d0076172c03483911221172e33385ca8d17375c6e784dd1b15199e333800d0b863acc18182ff1a22329c343c1490cf7039c7904667801a03e408f82f90b8a3c2418182ff00760304057867b07520cdc1a786870cce112454b86808d0f31bc0cb8bb08cf717242fe846f08fa199c6378ca9029a059a333c00d0b863acc07386671a2619de0ab8f208ccf199c00645cb86060bf402e8d6305fe36fc2e586270b863aa405f805f004a145450f8d93096207c40db82131dfa072c0e18d848ce700ec4cb447f9e160ea21d8c44507a10c0e02f83b11a0a00341d8830300be31cc07380f90cee017467c840f0b8a17a478480d700760be402980fd078611fc69086731a2e0aec15c8087051e2f0467e8f7119e119ce02f802700320b6c19b834f010e2f0223fc05f05f20e2418089b30e6e33c21d8c00d06060be402f805d01aa04641d8847f014e05246518c8d197e32641808199081e32d42e685630c1a19cc36784010d0119ce013801915a20b6a23fc303001a046402f805d08fe35ec65f8dab0bd7039c2e8447f8606003408c80d500760be402f805d060206640b386071e2e17ac034847f0cf6103c64686731ae519ee02f8da1193219ce39b80e7078603f20ccc46f0331199e07386728ba319cc207447b87a60b6a23cc40f03da39b21d8c303001a0be406080bf017a02bc02f805d076205240a3814b029a328c6468c67195a330423c866d051a09fc22c813507520cdc2e844798762052402f814d1982051c633897b0b8211ec02f897b0b820be406080af075210f634388e687630c0c00682f9018202bc21e83a9076211e433d868b088e199a355c1971eba103a345c0f90af2050a33dc0c1015e0be41d4811900be014c1a483510cce25ec54680790a2a28fc54c836b1299199e02f85c111cd11e606080af05f20ea4181805f0b82003402e8a0f08f22f4c31dc35111cd11e602f805d191a039c06080af07520cdc01d863687630be406080af087a0ea419b8303001a046406a803b017e02f402f805d00a60ec423c85d1191a2f4c6af819702ca174c14282871d6235bc42183248ba3017c31d8667036e11fc5ed8c990ba229ac0e58259099e1b7447c463b8232035401d80bf017a017c02980690b8617142e58eb31e12189c0cb8bb517b60c9431d81ed042e087c37a8be68c6f065c39685d28ba3017c28f8d3a889f039c31643b1818202bc17c843d07520c0c00680f9017e017c02e8019004a25f409a81870386113c694805f199a0ec4699447f88fe113e02f8d3a887b10f423c805f0b8217441d084410b5a113a302c4830d15174602f8019004a23cc4f544798606003408c80d50076181c78b80690c0a3c2402f8479010a072c28f847f1a75147e00c88ea88f3017c02e8bd3081e2f6a21ec46f0606003408c80d502cd0c0e02f85c1001a00644838af901ce2c8408981491e423ac43038303087a2e1c2418479019e2b141ea868a88f311bc02f8af90292044c0b3443d88de017c57c814901ce044c7908eb10c0e03740b3430380be2be40068b210292039c0898f211d62181c2f782f906062e1c06e8167033311c40cc4303818202bc1d483371e12017c57c8b2101ce01745a180f9017e014c012897d04922b141a7834916f62e1402182a1051e070c5a8428f80ee05bc2db4249807e065e06780868217009c00c843d08f1004600c8025051e061a006c19700220034085824906060be428f80c1015e0ea422485630cf62b4c31b8111081212ce22183d187660f62181c249001a00440cb805f00ba014c0d688fb15b22da459e8af516ce0db40ab829f0a2a287c5ab84b105e23dcc2f2845515810926006801100be09245b48b6705f62db2124c011001a1744259811d0ac60be418181970892017c085840907a20f9c29482488d37017c34ccb1f164a0bec590469785f62d1a0efcac905f62b0a0cfcb5b05f62d82085c00d032e042c0ef8ad30a3e12cc0cf45e580e607b406885e483bf042c0068b1a8217042c0068011032e017c0a681df035a23ec56c8b6916ce0db417d829f16da120c34b8699158204dc345469980a601cc0678be90bc91a5e02f8b6906da3dcc17884b10a2a2dc20efc00d00be12cc0ef8adf00be17040cf468b890a15fa0efc44103bd0e360f6838c8cfb2bdc33ac2fb15f9077e0cb8011001a12cc28f810b03be15fc24286ab0ba117ee17c86b08ba32fac571451f8892017c2e844b3804600642a1867511b90e360f98b4c83bf077c567811d1611077e1b6814d071a077c2be857b0ae2014c00c80250ac6067c55884b3030e01cc0678a2f0326093c1238e170222087c08641df803200940ef8186871b11242be8577090e0db400c838d07ab0e844dc438d8ac62cbc2be85710aee036c1c683d515ba04742fd8aa687ab097454d83e909561a5c15f86988217003402e8b3d0d56) (ReplayFast.packedGroup 6 0x1e41b385f7157d029e5928b61171a0d9c03c805d168e04442db401780220be40138019002e02861f782da802f00441a582f9002e104c050807315922adc0cc866f08021cdc55c40a18022104c050839116250286008834b066e0be400b841302220034073830300ba02845648abb157e0d842fb40a18292044400680e70639005e1a2865e8023104c0848111001a039c18182f9018202bc0cf841b0022029c0a480a107520cdc1a4801715860c763308248802f0be406080af07520d2419b814901ce0a7c021801706de174478481970a2a2b3200bc0c1015e0ea41a4814900ba005c55d8abf03da036c5494017818202bc1d483370292017402980cf002e2a4c59d81f10bf50a36292852107cd0286088841b014e039c237847d063a0a7c021828d02920cdc1a4834701420db41128aca868f017402983471676005c55f43478292039c02e80db044a2aec31b8aca863b052402e8b4116b62e040f680db06da2642146c0c1004e0cba116c22d045214f2053c0a701ce0be402e801911d22c5458c81ed063a0a3423e8b2702ae0db44c889a9069226e2146c8e9063a0a342bb80c1017e02f405783a90a2a0d24594836f0cce19b453b841d04fe08b42cb431d804e03047cd80af0c0a0ea41a388e6814f039c18e829f0be6029c050836f091e10f433585ff0ce71454594466b8a2a2d8a2fdc515169510f628a8b78863b039c58f8b5b16e6052406d8287063900461818413033e106c088800d01ce01740298011087a0d9c15185f316822c7c5ad8b7303da052406d8c628be7039c02e8053008617cc58a8b19163a07b40aa88b704423b3c2f789a9051e2c5c7b88b128be7010c073805d00a605242f98b59167622dc11081f90bde3b3c14780cf169a2afc7b88b2e8be7039c02e85b7167e07bc23f45b781ce17da21ec05d00a62c8c5a28b5f16ea052406d81ed04423b3c1b785151721004618184130222003407380bf00ba014c012801116462d145be8b5f02920a7c02180db0ba23c241478b53166a070c0e581db010a2b1a008c10904860c0c209819f0836044400680e7017e02f40298367054610f42bb857b0afa0a342fd81350cd6010c13c821f002216dc2f783250be62c0a2dbc05d00a616dc3398b2d02de2caa339c0bf004a07760ee81c28cd70d9c073805d0cd517de0a485f68bf715f420d811101ce0be406080af00ba0d641d4847d080217ec335cb4116b607b458f847f829211fa2fdc57d06b2006401285fb13da19b420f853704ba112e0c384aa887b0c0c08482430826067c20d8111001a0be406080af087a112c1d48669888e0d62333c05d162a2c6458189a903da053c549444b8486120c24284010afe150448183590bf510f61b380e700ba112c21e847d0c0a244c47488f111ee18de0ab85f6887b0be406080af07520d4433381490cd218dc06d88f7087919a602e88e711e207b447b466791d210f231bc3671321112e07c82f9018202bc22583a906a204fa225c05d08fa181448988e911e223dc472815701b607b474b4243817e02f4121809c88370304013807908363e6c2e3441b8836077c03c844b06a20d2448588e68897077c17c80c1015e0ea433484010c0a19ac15d89028837077c03a807900e6236427c8ab5158e106c47341df80e601dc05f802503be2af412e81c283bf01d403c8019026a26e41a48b0c833f0c0c209869b022200340cf8b7f00860a7c0a4844b01ce014c2e88f090bd20a3c5aa8b3701fa0aec0cb8f7103bd17462f78f20833f0c0c209819f0d36036c0a48111001a0664227c1670292039c247444b80ba1a5c5a0441382220c0c00682f9000a0bf42e884130896042c681805d000a042c67b89c101ce0304057805301ae103c0f685c31d6619dc68e847d075214541a8834911ce347c68c81351232053c664444b88260c0c17e805d089633dc1c88ce88897104c2e8800d0896113c06680d7177d113e17c865f066e044422786368cbf0304057802700320ea420082da8c6f0e44675444f889e0e445de444f881e19cc2e2444b88260c0c17e81091a06158c551441381aa174418182fd001a001408882f90c6e17ac32f841305f2030405783a90692042c0a4800d01ce0c0c0298da30a2a01e41b38da903f63b3c30b82210895104e2f582fd089e2f642098d38889f0be406080af07520cdc2f5803b089e17bc784819707222f1a32fc0d50222009c00c846f08fa100432f83a105b5197e0a480e71c4619dc6d3410b8422042a31bc5d106060bf4006811105f20fd40a480d50076197c33380c1015e0ea41a28337029200ec073805d0a2a1b94358863717991ac602e86d30d7a1ac2372c36f06ce35f2369c07300f22f5235ec0bf00ba00940f881eb03923562358c0d5007601740298f6f1e12065c1c88bc48ccf030405783a9066e01740298bd10a2a01cc0cb8d791aba173c1b781f10c2d197e06080af07520524073805d069e0d246ba851500f235e46ae81f11325174618182ff05fa0034088805d0cbe17446bb83911785174617f85eb1a7a0bf417f80e7072217446d2441381aa00ec00c8025089e17bc78484130109197e17e82ff00be26cc1c88cf28bef07b423fc0db132111ee2d1857e8213003407c8aa908f604245b6800d15ea039c58d814901ba066432f8af50292181c0b3410988f6042423f85f71ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x18f60188021020d17ee04c825d0b6e17ea31dc121028118e627486388c6f151c133858a8bf7150404c825d088e17ea31ac5a70b2d18ce0e480331f2918c62b18b1a8c5313dc50f461f9b3234042388d9a8c270eb45124611877a14f2302c3bd12ad17fe1de80f68bef17dc46345fb91ce0d6a2fbc44d117117ce010818c8bdb16b424345eb8a4215fa2f3c39b0bcb0dfc08545e38a7e25d2273c48d09ee139a2e8c1730955172e05f80348b7f015c4c645b78952079a2d9c05f18bd164e02788b283a7033c0e9400781b2001a28fc0731489077627481dc851f016414745078a8628ca261c4291289123e0698612890b037431e448383ee18d223cc0390c6104261af8108802f057400b4453888e16fa21ec5af13a1106e27486b28827099c71d43d5819a178a060c0050c3d017e01280bf0392008c05e8e531d82160c0b680eb00be1704013856701823e542e3836705de01742da81ed0aca053c04e8f131e460a0a1d8c4f30d390e462d18506871716847184353870a080c064435189e225e21a3c02f003a0632192c6290002003c0ca431d8aa6130a181c17103610a7e00782e8848714ec11b4225870a057c2ca846c8423119449741df8b4a166a0eec2c10d65068e16082bf0e89068644e82c110f50666254819782e6062a0bcc3b50841042e2d7851882130a8419c831e81d312ec1c140a782f217b2029c27f0f0a09e200bc37d083a11b2008c44104ba2542006ceef05d100260088303014e00240068aeb05f2030405782ff002e0ea463b401785f20bf41088583088e239c17f8c76801b002405380110606003407c80e9021203b408482f900a60d4c1a8801680a70be417e82110b06239c19b82f905fa084408c80d505fe160c06080bd00ba014c00b8c91069615fc6618c9d00f20d9c15181ed081e170c30a8617063e052c0a6840b196233142c9846c82130be417f80c1015e009c00c83a9002e0b742548c8481d3002405380110606003407c82f9018202bc013801901d204241d4801705b60f4c0a14109801a03a400480f901db111c0a140e980220024053810901d22bf40cc85630d9d03a6470858305f20304057863b0751002605380110606003417c80c1017a02bc02e805302160adc17e80430cfa2bbc57581a10752145419b8af31602036c0f6836f096203b409a834915d22bec0748147001210444fc840b15fe160423640ed80ba2bbc57981ed15d6036c19b81a10afa014c55983590c9e068c57480ed0cda107457f410b814e0044181800d02162bdc008819682170bfc0858017072232120e0c1cb0109042e0e0822505f2160c08580c1015e0ea419b8391023200ec02e8bab18f21aac63d41c1817e01746388c8b0232145464b8cbd036e07b420784b10b863aa477e8c93038231fa053c0110606003417c80a703ba0bf40ef8211090612142c1857e842308444bb41df85fa11f40ef8243029a32ec1c88c8683bf0bf40ef824398e208961c88c6c83bf0bf423e82f900ba014c06a811903be08941218cbb19162ecc1b68135192e31940f6840f00ea39b2121c58300ba014c0858345175a2ee45db836d00f211e45d74225804e00644dc89811765077e08c80d5007611bc02e822502ce074c19b860703963c5c034851f03be06dc63c41df85fa009c00c8981192d0776053847d0022160c181800d05f2238457f80ed0c0a090c0ef81dd1565090e1b685830032042c4dc813515ee0cdc1a48ae9053e2bec0748411063e3a6409341dd8022029c181847d15fe03b41b68aeb001a00fc06781a380ba2bbc0298af303da3dbc784808515da072c28f41a1817e009403b807315e2077455940a78022029c1818017032f0e4457640a785f20c0c0088017001a03e417f8c77151e029c20087371909029e008830305fe3274008830305fe01743388c90802f19f417e82ff19710046181805f002e029c17e801113660c0c05382fd05fe005c008805d1aee003408a85eb1b490046008800d002e042407c82f9018202bc0cb83a909660e2a0cbc00d014e04540cb40a7802e004400680e702120c0c07c80190342044c2c281a30486121424188e9163215fc1ea88e9014d090e00680170342044c34d422185f62e4a053cab71352029a0d1c0f905f2158c1d884088343005c0088109001a0be40cb838b01f20ec20cfc44507b1065e0088664802f0044084800d0ac6005c0898680802f04242b1801700220c0c00681970d01067621581a0832f16142b182f90422039c07c80c1015e0454592810b156e2c644d480a70812065c1d440a780ba2c540f680730b0a014c237860508fa2a7c0ab836d0bca3b2c308821f0442114c58e858118e9005e00680170226066406e8149089d005e181801705fe029c0cbc2d114d62c4a053c2f9004e0c0c00c82dd05fe12a4589401785fe065a008c3f50606003408484130022005c05383ef07f6065c0cc86ce832f0be439b8b12814f044407382f900ba014c0138019014e01cc01f8197171a2d1c592836705460524067819f066e0b6c1e180fd1526179c75985b3033a0c920cbc0a705f20adc088865f066e00fc073805d04862c545a28149019e065c1b382a3044a068c2e7842f0c2a068418f4243807e020c0cf8b19164626a44cb8633136a19ca0cfc03f01ce172a053c2430222039c17c805d014e042c5638ab71576) (q (ReplayFast.packedGroup 6 0xbc0d780a082f71a4c03d846d07c20fbc096853d049e00d40bd8a928b13272405980b104fe012416d8e2700660aa40d78589156a394409f85571525162622487cb0b121f1c27b87c48177014c3498ac10952128c024807b0a82144c28a8ac50136111c4aa82cb14d217b41c281a70a22081c1fa80ba94d30e0c0248ac50136111c56b80c7018a0e1413f809d0afe04d409b842314d22b7a573c0e71ec129a615b8a690366156c0be8ae387562b863df87af13da0f1256fc383115229a256bc38300922b1404d84470a22030c1038209013a15fc09a8137066a29a6349804900f62b5c01a8a6915b6060a56bc605048e2b5608f8408958b02cc05a8510958312a4251805300920714059820301360d3c4aa85190aee16b42548541038a02cc10080c70186071c05380490136111c0178ac115863944204868515252b0e1dc8ab49583027423683b907c206024dfc7bf089a1ee2029c4a900a5253616d82a512ad250610d803491930ddc1d448a9840e06ba43ace4d0139163e66f8d8d04a236e22c4c5890b1e1514132882090cb01644a647ed856e232c3f1c88110ca11de46b8ad710b5014e12e805312ba21fc06380c504fe07844e680a187de02ea029c25d0a8202840298951024b093c0d6405384ba07844e688a90142012404c81250a82128c02982010177093c549405384ba111404780990176145c47383a9013a03141bb8052817709740f08519017615b40e4817f0a0e0ecc13d824d08ee26fa3efc2690fa911de1f08d491282352a05dc1c90ada05fc4e681bb0132141c1d989bf049a09ec1f08829156a21bc05d87df15821f8c23b8ac3071e0a1c6da40bb8fda21d405d4477871e11da454c0a10092026412e854105b600cc0f0840903922544100809c814309740f08049013222a406381c900660282454c3ef158921d64648875063622a2562c04901320494047825d0a820b6c7138033054a0aa40e480c3040202744a883a90a3215d456a8ac5156a112456f8785904a1e144104adf83762ac256cc43110c52b16728846d15b2255c123894115892b766ea85871b692b663428d4895ab02640dd8ad5084a048412b4ad789d60d0e1c783428fc737bc3f147df9bde1f7a432c42f0862219256ac737128b22f442d88a1128a2202322cca91ad6366c5b78db70c8a344a568cca91ad62dbc68984130ba925062c38d3e824b09740f08541040604940e480c506fe00cc4a0809d15a20b6a569c55b077a086c29e4ad1888a04f2560cac10e852b3e1128238959b163c72a88b5089a2312565c85b05762282564c55b046d2b1e0b0895704f5283604c8a0c958b2a9c31bc6370b1615143f8458b84ca162a561cd5b14ea2d5a155c21d05552b066f7873a957f01340834abd902e113440e4abb8fce1f843f2898f0fb92ae607880f30a792ade728813a956b10ec20f4ab387760ad2558c26504a52a9e4018817101e263c4004aa39b6e33741288d8a92a311044a840bd817a09fc1184a9f811e050254dc25d1533023c0f143279c1624141938e0e952f32e457b82ff19691a4e0048692864b0bfc1924a93966231f46928d351a7e19146764a8785822a1a547ca8f085610b44314a8f911610cc4364a87857e20ca33cc2bd0cf124a62d284411252165a53bc5af052d29ce4d18e7a94e316bc14d4a6b89e215aa528c0dd0029291615b841a946713c427487c6944b113438e4a1f8b46166244ac5a314911cb63968894911b10bc214888c93f3083c6f949ed885e21da4e8c4711b6926e624584e2936b10bc21488348d6f066c25a46b38d661ada4c9c01f005e264a4d8c13f0282011408349a9818a0ea24d1c37d0661265e263889c9327041c09f498f8576067237ac38f0de9263621d89649313111c4b2498186fa0cba4bac0fb1621217e224859a8e6f1cdc42f4945875a0aec1e24883803e00cc16d485f90be10c4214885c90bf217c21688828cff2aa4004867e927310bc21588a69243083c1444811885e10ac4084387812225741a7838701912466214888a889700cc01084910895244605e846d153519c6338835891f3150423d487f85a21f26153832e8f4b1f2427584ed0f491f263e484f310fd23ae1f7871c91cb239427584ed0f4523963e384f310f92226217842911111b962d086e491c737946f582fd172522de24688cc8ab31564216842910e51566453843110d912562ac84950a7922ce45784291181046e033811a90df22cc214843110dd22ce43a842d115122961f787208ba3013c02583d8838717440e145e586620dcc2f248778f4e10a43d4486789da1aea421c4471c891f06215843310d1174624985d08f4310ac21788a48f3f013c16f478589ee15142c44745873a114a39bc42b086610bc433472d885610bc45446f582c611da372c54b0b2d1b3e27a84e08d7b1ac434e832e8d6713a435946b18066008435846bb891a13dc27046b78d6e13c427787a08d6f1f0427988768d6713b4275879e8d630acc153844a8d5f12ac26882da8d5713ac27488788d3b0dcc1bf85188d370dcc1974697855a0dec197467d891613a42704673850e161c357466f8aca19ba338cf9507360d6a337c5530a790b4e22182d3127119b612c85e28cd7168c490466780121aea332c0090d71198600486b68cbf00bc01881c9018e3e52319c0c3018a18ca327c15b04fd) (ReplayFast.packedGroup 6 0x14c22542878f0e06fe4128867104105be5b08da505fa36aa05fc61f050e274205dcae51635009e02984c70a82072c12e8099004e02fc22085ad12a214c42b384ab0666076c05d85c7013a16e428c82ef0bbe09ec4b981eb0dda137410f85b50b8205bc241860f037d02fe05f8493004e025404c807b06560abc192432b817e129419543359c26244401a432b804e02fc249852b0a6e097426381e10392030c063846d05ee0f9a157c43b070102fe02984ab030a009c04a8099098e15041578335017e1bb41c18a5b0a320ef41954381878204b41df898108490cd62b383b90a7a0f841df40bf812a023c04c825d066601ec05f83bd064902fe03d80bf0176199401a83350c0a18444648f96817f01ec2b781390a7a156c123867f017e00d219ac247017d0abe02984ab03b606140138095011e026412e84c701060abc34b82f70dda0e0c1c08519158615d426b42af866a0aba1dfc43b156a1084197812d1c250cd621d853500f62c1c2318467065e0cd409683258cca00d2157c0830e6e11dc553852f0a7601ec332803502f60f9c13d824704ca327c4648b651b0636446da80f101ea335c61e814f022a1a9c0f583650649009e12e8053098e150424884ab0792009c4a881ad088200c411dc24f048e14a43428e8f1ca608ec06189bc804f0f242488053011e026412e84c70a821cd401382ad055e05a405d8519065715b41f1853c804f150402984c7092212ac0ed83c90e6a009c047825d00f61d0c2b383bf0afe14f415a85130656156c3acc27b0606082c0648467025704ac21042eb89620baa3a1c08304ba026426b8735813215bc3a18ab307c60ac21e4c49100a600c4019809904ba131c2a0853b0a6a08744a887350e8615fc289875904ba0f2441489690812255c20e86850edf2004412862910410f264b4809904ba020c4ab8449083a1dbc132858d0a36151409f899710aa21ec07c82bb07911dbe465888115961f8a3acc96906620df44ab47438aea10ec39dc69d06611cd612e853512a214ec047809901060ad439a81690a3215d426b83df1569135e39b8477154e1a9c3938121027e03e4558856b09ae227c4f888b88e730994145473584ba14d44a88099010613d405d8427087611dc55386a784ca2b3223bc8cb11022b2c23b4689801202bc3444053898e014a2c4c80f113e108e0de8ab0870f09943ef41838472091a05fc40901fe047a050c6931585014e05085ad00a6257434e887e80a7014c0e58153014216b428c84410952128c024807b0a8221d42f6838508460e1c5628511013602fc10382090596060c12380af1a7e09a439c43878882014c0e581530bda0e14024807b038e080c01283868847014c0e58153014216b428c8441009215042f6838510ea12a4251807b0cce108c56285110136069c10382cb0306091c0578d3f08bf1cec13087428847199c22080530396054c02485ed070a01ec0e38203070f00cc1f482db0122117c06440a18952128c02981cb056e020c050895d054e0d2c4e480b3016a1ad47cd8423048e0e1a211c1cb0b110f161328920870f06cc05783871a7e0eae13482650e690e1e3b787510eb213cc05340a18142091c13d84a900a60e1c69f82650faa284441243878ff220a459988d6815f2cc453a8d248143028403d804900a6072c16889c9015e128c16686b5013a0e1a1a1c6a1110220a44fc877e845f0ed455a40a788620d0a050c4a90946014c0e5815300920adc03d85410d4e0174053895505b605ec2238995045608bc4a082050a7a193c13f83ab018a057c17b851108461fb41e2889f112602844454995813a014c353807b009201740e5895502f6128c15b85410ab614f41d583b9078a227c449888b111b13b42eb43c592720f12396c88d0e59255601982cb035e02cc4e446a78d4e014c0e581531282012435a809b059612a4251807b0a82198473b8182928315b472685188fdb20a442d877f041e250235ac0b3016209fa353c7ed00a5198633380090d4e1ad4330894d84ca271a3f6c04900f608e43f682cb0cca05ea3f6c53b0396012404189c9129a02c405a844908da10ec21281210fda25540de8f5692ab2ac43c249419a7a34ec17f8b2e8d4306f446b469387b60f840bb418382f6060c01a86118ab61842050c44d0d15014e02980a112ba0d2c4e480b510fd16264e480af009201ec1c3c50702f708644a040bd80ba02fc05e40bb8a2621d42bf40a180a6054c05d85190aee16b4050415380921a82050c0bb00a62b0425484a30a8202841a78955059614642b6869300920adc03d840902f62b0c0a9813115c20eac08f82470ab614f407a8e4082a71024088834f088e1a140a982f7018e03141ae827f1546163c3e5858715ba36446d98d8319ae327c0f580df00f210620a9c44708121a145618111069e1a4c02482b700f616241c38a65006a054c13d820504322b220a9c1e90f96054c5518add06c60c942c38d8d195637445b88cdf00ee03ac4ca43259b222d946d880df00aa0c92532c0ff077a2b6c07b458995c62b1a0bdc07b07c20f6c29e817b026203d408f80350432091a0bdc4470d0a162419a80c704fe05ec0d78a928b13057c532803502f705f454940a18176014c25484a3009215044b085190ada15d42c482cd0b12272405980b104fe02d402483d7079e04fc0bd8ab51ca2))) (q (q (ReplayFast.packedGroup 6 0x11342c68545138a234a01bc02704b600dc26380bd0882111c09c80c500920b6c019820b02a6014c4e440c5898e12ac0628ad4841716bc0f085f9052d031653b85370b5e082c28c80e1075223240b480c7018a255c141420b825a08240628283024b08f420440a18f461ee405087ae817b16bc12d8541024615fa01bc0270b5e096c1428541008e3dc401b844112a212a42c281ad0b72131c0928077026205b40a3811d0496267401781870b06072c02b82ef052e07ac78984ff04d61caa01bc4a9004e16bc12d8541006e04e42bf81ad023a102201bc4c7004e16bc12d8541006e04942b78447017a023c21e8297094a082c116824a8417082c21e823d050603141d485110215085644988731092263c453420b818e08241d4810a824b3dc402385af04b60a142a0857f0ace16f40d685b909fa010c0928187039602642f282ef013a171c0f58ebb054216d409f8f131d1e0854072828f0c41049612d813f01ff00cc01785671ca23a3c06280bf9f36027201bc4c7004e16bc12d8dfb017a10f401b8408817b011c04d896100a72b140854037808e16bc03d823d006e026c0c2829707760ef47318034806f02cc0588283052d009e01b83e9004d00de013844500a6131c03d8541017e03fc0238f71006e14ec29a853902ea0f642bf81870262040c08085170a260264127821d017a00d4092820b10de20a4465888110b61bd4394420b8ab2082c41281831005082e22283d90206082c156873904760f7c3458dcf1b82374c19c887c847715642fb823b089a058c475423b830621ca105c2b504fa099418c8e3904750496210842507be0c641058125047609f471c876e84fb1c1439186290e4908ee43988c7118a13ac35d420b9196220421888d7030713ac2b5412584ca1dba07fc44500f612ac29b849109260f6408181050202093c01a80bb80ba1a2201bc053004e03fc04c820b017e131c2a084a5030611141d983ef024a093c18181ad11ce14f41f083e30c8a02ec2ac8abd04ca00da105c4450a82159c1da83d90262109421083e106fa28ec19740ff804e014c07f844502620f4207fc54100a6009c0238187092603fc0c1c27b024b0fbc092850681ff011c0c3818301fe232c46b87cb111a22f207fc047030e060c0b883ef049e06b434986450bee2af44df84ed04ca03fc2b5840d19ad060e2228567076a0f640988182817f009c2228053026e0f4205dc8cb10b620a405f80ba81ff1ee407bc423117102864c78796806f15ac566828915a217dc27b84eb10f5009e01b8441004e014c2a080a1095614c42488951026a03dc07f88e5151e15aa07fc3a1121a383c2f640f78a6e11044a940a1806e110401384c70a82011c0c3802f02ea028407b85710d2617b207bc44112a208ec0d640a18742258204bc205035d00de01b82af004e014c2638541012e028404880f7065203fa0c1c693084103fe4b48047030e3dc43308183077203fa096c2090a2103fe21d856700f6108409a857f0a26255c3ac40f7877203fa050c047030e159c04d80b5065e028204bc053098e009c3308037055e01ec2558493012e03da07fc43b0ace10941aa813511cd03de07b852b0a6e10ec514843b0892260421281210e4e1e1207bc52b0a6e01ec333820b012f025c01a812d0a7214dc20480ff01ed082e21d820b065e0df4514420b88761094090816104ad060e2b3869282c31a843e5403785d602442238183008e0abc0138053098e15040c3820b006e0a1c18c83550736058412f8825138e20820b0c51502c100de1058047030e05c40ba802f1ee20244223827d071214541a4839b064a011c0c38171005e3dc41958e5104be00dc1df893904f6087c1e4825f06850cae13d821f0792097c0ad83bf12720d0c01bc037065613dc55881bd0f890efe2c487ae86870d0c4df825508220e064e288b886870d0c55884dd08e6231a1a1cdad1a4635fc5ca85d5198d0c9628a8047030e05860b880251ee201ec0b0427d888e0d544b48f951c1e031c062837f04fe394428c857704fa26c2105c047030e05c40ba832482c3082c04e80c911ce04d40b0432590520c9412f8239066b09843fc42eb8306011c157802700a6131c4b0809b016602c405a86b5158a070c17b846d0a3215d42bb89bd030e00bc0ba8e5113260ccc13ec1110472091c551858f05d62b720c1c183154e111c13e41838686014c2558493055e131c1df818304fb150402984ab0a62025c24982af098e01ec13e88e7026a04dc29c853701ee0cd213ec52b0a6e0e020c1c053098e009c15784ab09260d0c1df85390a6e0f040c185190aee09f435a809b008a112c327813e8793057c23680c704fd09f6231853904fa0f22225c0b30186112a231c0b5018a112e04d801d008a394409f43c985ee1a0a13ec2651a7e093c12386850472057413e81ae877f14e429b8575088e0efa175c3630b0e34246d78d611b622d9406e82ea877f0f0428c818381c20ea446486ed018e031413f81af077e060c6a48957048d060e2c381831a7d0f0627a88a90782031c062827f077d0f0627a851104120efe11c86368687014c2558493055e009c26385410a6214e42958333088e14dc1a1838186aa25a470783e68687199c03d8333012e00d422388e7026a04dc07b433386861f2a195cacd064b1f2c490877e82c31a4c0b042af804e) (ReplayFast.packedGroup 6 0xba2357c2fb0531198e0c081c886130d7c1508320821f043c08640d9829607bc30b406d81b201b2074c30901d10c362d180c9064a0c3433146a784ca207a2c4c58904c21fca350c2650b110e1e1f183dd0a7907561c381d488cf119c095c43b02551a762d185e486ab111c1aa46938d2634b40f78d308d2707ac0fa8d3684471504111468b898a13521e4c07707911a2602782e08d0f045c4dd46858a7e091c47d4683854e0b7a33fc9910016004c174467181f613c4516466789de1e2a0c7c2df0066063a330c01f00660b7a26fc44109bd195e32b86c108521afa32bc42d08621b2a045c07b00fe022a1e4c1f50791045608a8c3c8c9f00cc018821c89bf159426f464588ca1fda31dc4c109a90f567ae83d48c6f0bfc4f5462981b2035c5234503809e140c16f41fb83f607b452746258912126a0cac0d90329188619286568c3f11a4331461181f61c8a307c5490d6d182e2a1825d1c6d17de27a8a148bdb007c30545e58aa611ac2cd45df82e224022eac5430ace10dc2bf4085807e033c04284f30491172e2be81e28b6f02fc153809c8b1f0e843b44589904609a43e8453384060722113c5490336089a173c05b05ce185a093c0eb024d14ae12d81408a2700e40354511803a00c416e42ab806600c41554207840e06ca108c4370421143606b8bbb00d9063e027818e89f3159c4c644f786fa0cb2273c25914ed1376027812489af11945614487919e13bc43e448382ae19ea23bc36705460ba20bcc43702f1118e12f885e88c3035c036444b888a38b2212c3b908ca0f9a211cb3d09622da2113c261044d001e1b080068833044c3434071889201c2208c0990cd1103627489b887c3159447c43d1819e1f4a029c43500a50f2602b8ece8017015c0054195860200f40354003822e001c17f8e170c5a004c0018194878301d420c434388820d0c1dfc5a508ba121a1c0c42d0ad50d0e28a8656866b118424343258a1a2492175c27304e20322169c049009a04ea157c07b01020d6211ac53b0469095e3fe84f70ffd02e605c85ca82c30eb41e5415b82be09fa01bc1e702860504077899c804f009c01b815b037e0614223825d0a82058211dc4a9037d056e013803704ba056c0f181bb0c76095a0eac335105106fe12e81e682c3078c0e480c302c20d6c28b823a82b711042ba803704ba009c0df818502b506fe01b825d004e079a062c4930189056e0f181c90166031c101815a82c300dc12e80270b6d02860de81d480a7115c4974037898e06fc2d68053004e00dc1d08e0b0d3a241422b85ec806f00dc3d280a110521f2c3bf8161041e075201bc0a1037e16b435e88e5055e1f5c01b4295837a138a01bc03704ca24843ab87770ef61d9c18d86ba806f20944108803006e205a051c2ef014613e2143c3f5049d06fe26380a105d6199c0df8053004e0c9414a835906b602043588373074619c41da83d905a60404143432585d606fc16882958f96232c14a888085d7131c0df80530142009c17582d106b20d6c04086b106e60e8c33883b507b20b4c0808103049e0a1c012805d030e1a22143c541006a124c25582870a2a08543ac42eb81420abc175826512420c92194c27b1a7d0bae3c3881d10060a5627983ae83a304140a141bf837e235c3e588a10652232a0dfc2950142014c01384c703a20d6418c82af077e06fc175842f06560cce276856a86570f143bd41d1898e028401384a9055e0efc0e88825103a0ca6276842f0ad50c96211877a83a30bac217856b09da07443bd825f12410bae21188c683a32ac413281d117910abe3c387c5129a1f1a14ac8e5051215aa147c57702850a261448ad911250a26217843310e504960408124850f159c14340ed9ca203bc076428782f609f61dc8a30847715fc7ac814082a71ac419740c1816226a2029c44501421104223843b084e131c1998aa704ca014a050c0270a82096c2d780a1088225440a081430eea0a5a050c5af04b6009c2a080a1088a15fc11d85af088a030207fc6b11f29028e73b80a3039a16e2060c54104b615fc298815301fe12aa050c5af04b6009c2a080c1014215fc07f823b9d3e0a5a10ac173038d03fe12d8141028603fc31240a1804e0284204825b03c616bc14b843d047a167c08e813a82b70ea428c40bd82b63942050c4470876109c06085af04b6082c10a899d098e0284223843b084e08f44a28447087602f2116c1bd04ad085621d80c104b616bc013813b041639440ad8296841700bc48a40c18b5e096c0138541018215fc29884ab02a7017c0a0814300fa03fc0778775009a0274092c2a700690306223843b084e009c12d81e7098e16bc06080a1852a097c029c94500a6231c09287be80a7014c050412590e623144538037837a00da060c0c10876111c21389448183049406040c5803e00cc35740c1804e096c0f3843b088e131c05ec2150876111c05080bd00a7014c1c040bd84d22aea038c3690f1100de18d84e6804f009c2d7825b0a8200dc222857f024600dc1f480270b5e150412d8037088a15fc0d6807105de02f42998445026212a41ec40bd8b0a159c2948533088a05b4342814709fe131c09682250ec901c62d7854104b611142bf8f710b7201dc2b3812f013a07d418c8e7f0bca17842ed833701320b4402d83610d6216f406082fb02b201c400a40538142)) (q (ReplayFast.packedGroup 6 0x1f74081885b04d2151c01288490ed21b9c32388448ed3213c41d842f0ed229ac3cb47698206216c13487691057288c0dd82528ed3213c0fcc873106500960fc8103004a1da4415840104951da642d87dd04d21da412a482b90762114588810310b607e4220825b0fba09a407c813f0827048412a4161885605820fcc4131092040c42d88010fba09a42a386e70b1a2114224843b03f224ba209c84f10560fa4209482b89d2215a209c83b0206216c2b5843310660e842d688010fba28ac22484128fa709743c6c099088e0502323c2691c76112432382548dcf11342c64647824205e2225c5b10ae90ed60f18177008d07761588646820707741f681028507168c2a1844a8207040c2d181dd0a8615942254103909e1b9c38285a303ba1594141810309e213bc3cb878d1065040e42481030ad610a442283b5033e291442b478f8aca168c305478d84ba129a37cc553123d1b9e14181dd109e15942d1860b10021e5c42481630516097c3648a4910ae13d4367c1bd08191b360de86388d93200413087dc88d311a406445e5817a179472846b9817a15d2141c3e903b901fe30f82828013002403f468180121f4a141c0090505199e0048ea6824b002409244dd80121372186c0090619199600489348c43002431042eb80120baa192c009064905ee004817a834f00240d340c98012032201ac0090069189616086f88afb1d34490879083bb077421d855308ca0e44514445989e2199a13bc4ef09d220c20efc0090aaa077c13b8928825700244fa84590772154c0958928872b096c4c441dd872a07742be8837099220e429f85a30aca37f41a8878c8afb0e5429f81dd0b4615946fe83f30cca18943c7883d09e215f2312c62512ea0fec3734665907e1e4421586650ad518962788240872b20ec4228625109e0e54120466589da2132312c1dd0403168c2b28dfd02e714841718a2302e607260e48533040216621cac4f1072915f64da856a83bb0774416882b105e20c42748241885615aa0eec1dd106a20dc277838083bb09042be82c109de077431284c910a515f641f83ad0afa0e442248df7109915f641f83ad1096213424686650afa1b92332c31b09d61b3a120c24110650cb672d81e28483213c41d81dd10ad041e41d8a87109d002643a800880bf0bf46bb40258b62008e12d829a8013002433240198b5e182a004c3f90d0200241f586c901f62c44366400988760fac011801900120fe4083824b15521a02004c3f90032008c083821f0012096c142805f003200942d786a9031a15fc49d89af11da2b9c4b140bb85fa3482004c0bb00123d3a0fcc12103f104a6205832c80130fe405d800904821992004c00902521ae443ac563017504a609480ba90e713bc2b540bb90ea21cc05d83f90d0121d643983eb02222aaa439c0bb0cc91d4e1eb8abe81770fdc00c8025099e063405d46638402198a34ec5631a690f362b483cc8cff09dc34e42838ea60bac3a14279915e1134460400f84f218d4141400b8cfe003c005486f9eca078a1e4c36507310dfe0aa83c8808f011c0c64115822a2d921a9c37f065d01fe03f8352894f150c25348678076035408c806880ef01dc0f58ef290bf217c43c84f30f85217e27884ef0f4520a651987c309da233a2bec4491bed0d6e2be835a8ff3154c15287f905ed118e0b18e3908c611d2411c235040a090a40cc0cd13c91ff625b865483f3098412a41f583f207d46aa46638a5e149c29a853b0cc51fe623489a68e83051c3a047f782923e1232ec42b0cb9028627680a08fe7096c7c547ed86ce2422184c33906111d662d787588d5f0d8435740a39d3e028a289c0cd0a25187e2a9861e8fc713b44fb41d789e2075a13ec56704f91f7e12c81e68faf11bc4f64495843212521cbc3970cf51f4e0258e3e8e83033c0b3458780ae05543a0452d80920a9c1a582dc8407080c48d4505861612040298168848714b4121415982b2161c28247d1955e371a3e5c20503651e961c4831906a91e562a48e348f1705cc29947899eee079a2eac25b0b5e17523c2c25d12c90b8e12e82e28eff158c21e476f8912289a3b4c12100a51bd62a186f4887f16b421f892c8ecb0b6416f80491c151d560398055019a29ea36cc4d1004d1b1e1eb87648cb3013432c464f8c9e0ac22d9c56715150e56274879484ff133c3c884af0f29089667a8c89022e2cf2104c3610729056e2d7857480bb017413f851501c50176104815f0b2a08940ad825b02860a0c2d9805d0a4e1b1c11e8ac882b708242ca815a80070d84001422588761104112427f8b2a057c10481a700fa09fc29589d508761b623a9c2eb0d3a0c92365c37d0d95068e0d187530ea91d96026863d05bd1d4e3a981a305761d320d1c1a30ea5166e40c859a8eb309642ea47438aa6287a22dc4f309de1eca095c45b0255071e01981c68e6b00bc00e818a8be3057c2f8472b8b5a37c237ac5ad12dd0d6e1ad83570d970a9c7ca46c1861e13044b446bf86e60d2419846bd82ba394235dc07303d6073473742c98592067a35bc9391232224a2ffc0db0bfd15d612d8296851f15d4147461d81ba1872092c049024901b601e830100d9164602a85908d6b05f40d745ff83e23bca074c2a501d110e610d85fe88433e541978439084111860db84608d630e4c19b848108a3102c228400b8016) (ReplayFast.packedGroup 6 0xcce19985ad0a320e9401343338aca16b428c83a5121a1352089c3330682044c46a8283113a169c43a88b5132e21ec268898f10a9044e1a085410226137445a411382261fc420d82691189106e2c0891106832334469847506820c64199841b056e10440d0434188ea233446984e90666096431c867d037613d40f1810b010613541ce83a510f60684355834084d3151c13486e687970f2c24d44578866256a199c3330fbe1f12199c4570f8a0ccc4694457918a10a421789b31169044e2d7851d0b5e11d444e872304b6044c462842f12ea22d42b585b30a8226ea089c113116a11042ad845707e228a2089c11308ea2c4444e447588ea1844462856b0852175445a46118c22233425788d28c2311142a188d30c8e1f1470f83fd004d11d646984eb09da13a443d87c5122a2332089c11312e62352089c611113a0fac42a89b1118a26d445a84290e46096c226847508e6044c1c7887b0b5e160c25349bb919a13a446949b989d6234a4dac6111367175444e49b18c220fa444e47df91a6191e0de864704a51e26220825b0fbe3c3c3c443cd81f60f3451649a989520b624d3c4cf020513de20e84f6879f0f3c16f405d834e01ec02e499b944a1ca22b8c1230a2215c42b784cf07c1265e12d85410aca169c6fc426784ce38e24cac42f08c5264e2748978852b13b414a495584d21e52050c20f014124d626786d88a7b216c132880089bb16bc4a940f58a7a05dc07a84dc8bb3016c03c83671de508262ec820891c7013c465c04903cd1fae2628f651061142628484c4805b097401647e58fca10bc3f542cf859e009a41dc121045918fe0de86ea88bf0d7c19c863e84130bec10443ab8756117a34dca3b0d35007600e89348ac302cc2b0438b8f96081c1c5481192aa3502249cd6506da35aa01bc25d006d0886471822105fe0c046f14185892606142554807907610cc41947a58a7e15942d08dfc882b0eb40ce8473082a0adc3d242d5809e00d2165c2cb05aa05ea3d4c89f085e231a3cec76d085e1d72309ca0d0632184a11ac54f0a7e08d4118470d919610bc45046ab918a10c443d4327901e10bc40e42af8d561e743d441d1874e0244193409590221c32016c09503a1006e00d802d05be0aba389c99d02851c364028429100d17ce08e897c8bd714a42f54511806617ca092c5ed0a220492384c4ad09a91c0615e84a08c4b1c3438982bb0e0114be3848624866b169419a417f82fe14ba141c565050526362d78e3282b307f40ac44378aa610da4c0c14301de02f24b9c26f02b525be18b851892c30c6c2e3495596620bf46a1495384b616ca43ac25d10e925460638e4a8a3b096c11e829a85af0b5c166851c83a311140e84883910624924a6c26f0ae924e612d886087ab0f5440c491982ba032221ac5ad08690e5e0ab8396916f2a6423447998e3a0c6c387447b8aca11ea37dc51501c60c92362c879115e0c6c46746ab886210bc3cc44e3837a27142fb84e2890f1aac24341818aca06040e4416f82de24e448c41078d2a041a353c6a711a113ce27988ce8b3b02f4728815d0b391a6622d886881771a644d983010175189637d86250e0113ce0de87c2856b14ec15a445988b220bc27987908d2b22dc4a6889887631b141d88694929b0aec15f8878916f0af415f8862886b159c21a44e18cfa22dc270470788ba21fc1f346ff861e0f9a08ac115193d1bf637e8707089a1bfa4a2c1490b05250625b838692730c0417f8da0926b00c416f4925892612aa3e8c925167919d654b87d10cea2be2496c04f05b924a62218358924b359417f8d6884432e041108b88923f350c17f8d46831f12a40c7491b84e20c32034c217133601a202fc05f168e2d0417d8b4280bf017c18082ff1ae5017e02f8d7a92332d6c17d8b5c82d703540b547d186020bf465f45c18bb616f417d85c08d471f4448c86a316d90ad629c82b492332f8417d8b6688bb031c78a41df88ba077a43ac56708761aa228ec66510e90f2e28e83ca88cf154c233491584ba111c428491187e2009a335c25f0cd5022e0458f8b0191241612e89048a5f14bc29986630b31195e4f486568f3b10cc3ce490d8a820042484c27b14a9241621d885091f313441a1802690e3081c28c486f8366081c102874290c31114428c4d107c114360db850c907b0bcc26a446b836e3642234c46b08d1136e24684da9037096454f43c981be0f22001c0d500051eee2b8886e876f040c42842c9876e0b223d5c0551d791aee06886ba81b3036c06c461d829a1872384c2bf057a1c22365c09d1c4a1b2c1f347a18f7610bc3d5476b8fae1dac0de87a08ed706f444488908d4310bc3b5450d83da14322c4c6a10b111f063e08861085a22122cdc81b085e2022233c46708ca166a3b4c769107a21c2475c54118bd05661b8815887c30f8401348a7885a20fa446c25d0de921de07081e28faf1f5c43b842b0f6110de2328437145109d613a850f1129220622085b11c59028e051809c90ff057c236487582f6141a35ac3a30736032221ac4350afd062e0198021031508d611a86b490a70ecc1f3483d8866223a233c3b908cd20b612d8a708f1309643c44277905a09dc4264835994e045c5b6483183c2011c0f1482d84ee13ac4174769886210bc430426d84da0322341c3a105c62834229804f0d05191e12f844a804b)))) (q (q (q (ReplayFast.packedGroup 6 0xa8c1b38bdd0a2503a606a803d044a01ac2e185c51d6616ec16180130c5a3222072c1cb039a355410a8d24816b0fb426a40ad87be3592049c3df01263592052c3930c9a3bbc357400181ca35a40008d65167a025667a809380063222036c4a9015d00061ef806d000101ce18783e307ba0772036c0e51ad235ac007c47119e9003618a892c800335ac0008bcf19ea2cf40a680e51ad20d8c00780cb016a0034326865307260cdc19d833f1ace358c2288a4c801b003c78b81c0800300046b28d6b00da359c1518b3d01ca35a46b5800f00e600346b14073807a117c19c864d0c9618bc5418094801b359c1518cf5029a356c02d80e51ad20d8c00780cb00e63554006807680e7012469281db033101b66ad80e51ad20d8c00780cb00da170c2e686430c1a01cc1c983c9053a0cdc1a98d6c80db03946b48363001e032c036839880e7003c0728d6906c60ba2036ccf500b603946b48363001e19343248eef00da0a7c30e406d9ab602d40f881eb1ada3554036832f006614ca036cd5b03d635540f88d6d167a03940368d68800303946b48d6b06c600040568d67055a02945e78b3d1ab607c40f580731ada355432683531e2e01b6049834b0406358c057806c814b35ac0008b3d015a359c05280e51ad20d8c00780cb01d2170c2e686510c1a1ac2074c00f038102b60728d6906c601cc326864b0c5e2a0c6ad81f1167a35b400780e51ad203a46b1803d06720a8404ac309095e0b12000c0e51ad235ac1b18073167a33d40728d69001e032c11280550c9a192478b861d000201aa039c00f01ca35a40658398801f05cc07280b5001e12ec04a400f82e602d45018a0503160abc6b18655054a1ff42568941097e0f746448d5b00ae35ac6b680cb016202cc0568073179e01240bd8cf5001e0a446b081a50ce60562039c0e51ad235b40f88d6b02ae015c1b280cb016a280c5028073148205643048d610a02198c6aa8a190d7626b407a80ae855f03946b4829386022cf20c5c3df02e71f44072c0e50a2a35b2072cb3d01c22f3c01c80cb02e60a4c50e80e5044a01aa072c2931aca0dbc0728d6b1ab607c459e805501c22f3c0398cf50196170c0c58617028e333a149c0e505130f7c6b540e59ab607c459e805501c22f3c01c807319ea032c1b8814d1ede185c7848603044a1eac0728c1f104e0f42072ccf5029a03845e78073167a0dc46ad81f102e6358c02a851f1e2e0a2450e82251a4a02b45018a05009632241ee83e308fe05dc0728035055a359c47781cb1cb10a2659e81c1844a144a0c5c5c31ab607c459e805501c22f3c0398cf5019607040c58616838303845e78cf51a4a171478480b5015a280c502836f06d635946b382ad146e0cdc1cf824912d2386c60f83e5096e2ae4340417399ea05cc0c5c149191105ce0b98d6506de356c0f88b3d00aa03845e7803900e6032c7b78f09031608943d5418b86222cf40708bcf007233d406580af0952013c14481c103150a2616e8659066e092460f41739ab607c459e80e1179e00e40398cf5019602d40568a03140a0c141528e1b07be0f746b58c89044a0dc40a687ab08fe02bc072817705a9025659e8d690fa20c0432a8d62806f05cc2678095006e0c9c3d480a10f3905ce0b9856912f20a220b9c03705120a4c3f18172852700dc3f184c90f510a2604a80370b360a240508292838f15046fc4095884e02542b388eb038e18643b480950ace0e52149c6a10eb50a2645f842f112d071e213825b012a159c2f180370fc61ea20b9c8c3085e226a04ac6b7006e072c04a825b084e178c10a876b0b71025601b825b0396109c35b85e30ed627640e38e77038a031c05f4037855e1adc0b980950512106c04c842708ae15cc149823d006d0a4e04c825b1d3a0a4a22bc4dd012905ce144841b012a109c22b8e1f0b4e05ca22bc2af0e1a0abc3f28e4f02420a2420d809504b61e3220dc457055f0abc04a85ab0a7e096c20d42af85120254213866d01323a7c04e84d30bce15c47cd4289855e109c39b85670f0a0a2204ac0950512025423a8611064d186644c842f1181184612e833304021c322a3c2611055126e13a80c888eb025422bc7af085e1efa129c2e30f16288a04ac53f0b52094c20d84270f0a15942b3872d012a09944158736883716cc3eb42538ad2097426484cf04a625e43d042538f7a10bc3d641cf928a16120dec82504c21fd20d0c4cf1229044e3198e5280a7044c02988d50402234c43d84eb02260684355856a82271f1408988210eee02844694053822620841328253156209540dd8121039e2314029887b144606f2129c1131eaa20820dec7c5037a234a0e7c1131042099471c872307de2274217856b1562044c4108f55039e1f1412e833310f6044c410826504a609547aa812100a61aac4dc856a80a7106c1c080528837073c0d087c486671e3409087268343068412f81131042099430c88d4834316b419981a10a320e941d0887b0836110449f84d48343044c1998e4d08ea16b4220893f119a227412981bb144621ec0d084ef08ad11d619981130a8611d4726801088eb0ccc2d68519074221ec446841b8ace3a7c73f88d312c222d2029c05311690cce12e844110a2110412e833302261354202841b025e04f220dc24f14a50cce2d68519074a0e8442a887b066623341a0c4ef0e01) (ReplayFast.packedGroup 6 0x10b4423882f019f02643c440ad909e1e4405687d9109a28441db40ad847e06244f080ad07da20da056c433072a20ba052c91f1661027e36785f71389026e1f68036812b133c47c40938f321c92043c8570f2e0206246829480eb11ac5b24051823a0142036c2750cfe1ad2035c19b000101365b881b71b3901162118b7080570114015888e808b12bc4484041847e10f201fc1b503c100ae26788928053271412f815a802713442c08026801f13241c5400b8eda207446380a10f7d001e116877a8003000467a4003870a16540964001800205340018c1f044a322420c8eb11c2e181c2e48007013e059459e800b10cd001e0008c890006307c07380071ace0da40a68079044a264406a8b3c801708346ad40019ad60f7c00587d1001635ac1ef8a1d1ad60ddc007847d00020ea419b80071ace0f7c6b282a306ce000c60f834d069e2f3c12485cf0c2a0c840038a03140a14544738d251432013c25481d9032d002e6b583df1aca001c6b380030016307a007c3df1aca001c6b38003183e0be4005c47700da3222003c00700160a22003c007179e33d4007804d0089002e67a814d000e2f3c0018c1f001e0dcc067822500020c2c0158c890bde113c784846f00820ea2003c029069235a467a80071ad611c41b180dd066e004c1bc4007815a33d40058ccf028e01d4035803f00520d246b48337000e358c040800108a6021c0f480c902be35840fe81f5035635b2043c2fb06c2016c528400b80d600fc01483491ad2001c6b182fb06c233d406e8081044a00040ae80c903d232240a4800a80d700a41a48d69000e358c17d836119ea037419b8d6b08e2029201fc029069235a467a80dd044a0df401f4029805235a467a80071ac6000c60f806b07be3594644836105f60a64036ce19083101ae67a80291ad20374112803f9ad6053423881670026180a014ccf50002280c022830b0a0a12040b481350869004e0038d630c863acc35780291ac9001e0098007179d00a61ef802b1ad5003e6b48003183e00fc1128b3d091e358c00780290676001c6b3400f9ad2089459e848f1ac6034c3e8800f07be359c6b589a10ba63ac4015c003183e0894015401380020d2c4e4825d062a257409283ed07a60f82003c003183e0894003800f07be35ac64481570cf6385c2e485131679001e0038d69068a011467a4007967a034c0368d6506c2000c60f803f054e089403585c30b9a190c30682e90026322411280071c2e0d843f48677199e35ac53f84f680db0e243e8400f87be35ac17c837b12d2000403684810816003c6b483a9098e0fa416c400f8006307c11283631912003c1cb406d866e0d2c5e78c890006307c11281570cf617bc784824919e9013602085d31d62000c60f84191911011659e80d5008a17242fe83730002013418b83a8809b0894237847d02ce05346b5404581aa000c60f803b044a219c0358a1d054e164c05740418006307c19b834904922f3a015c4831911000e5028a03000600ac5e78001008a01040158bcf000604dc5018a050e550106008809a8057000c0158d630082333c07783f50ea5010667a8b3d0106000c220846f044a04843a081410c0e15dc78b8eb10a260104001822508fa35ac64480eb0ced010651583df0fa100ae0018c89008211bc1128cf50292074c0728d5a8053144c06685f4800700a417c822500062f3c59e8d5b01ca11e2001c0031406281422a40039ad22cf411280031ac606542e485fd19ea03742478bcf0262333c0a3816708e2024c6b5400399ea322401483071aca000c59e402999ea2cf401580291ac608940268d6900da123c5e7406d940a01b2026c02b140a2cf406a804d00db04dc09c8964809b00a46b18b3d007a00ac1128001179e013404385d31e2e144c50e84c902d225a4334404d80020cdc19e80c10ac2199c6b3402b8052358c1128cf5167a322406a803d0056013403585c31d661fdc10f8024809b33d46448b3d01aa00a46b182250002280c5028293143a35a41ef851502d235ac6b68d5b06e207c41e08ccf088e1a3a015cc89167a33d40148d63093200ac1498a1d1ad20f8c1ef85150a2e165c013402b807a0354112800100d6170c2e285cd0c863acc2dd860d0c5a004c1628337005635a40b488c91aca124c14c402b812612146b54029805235940748001167a013416c802b07f633d464480031ad20ea430f8026805703a40158abe809b00ac0148d6501d22cf40268d6901e2322467a8b3d044a0d3c5e783451ace03d41b382a3019a1b4c19b809505e212b403688190292170c1738eb30c2a04341908549091a13ec25a40f187f62afa036c06d09a9025659e80cd00720cdc47e404d805202546b2402b991203bc66782250fd217bc78480e91c4e0cdc0148d6519ea2cf406a80031ad20d3c3db8bce805303a402682a50d1a03c40158029098e296a078c13301d2013434684a301e603c4026868d054a0b6c5018a05157219bc2a682ce826703a4026868d054a00d43328a03140a34940ba838681d30fac0748d6907da0fbc1eb8d63044a2cf4180870481d3089400080e907ae04cc1f58169075223246b5822f143a0fbc30f86fc826703a4000837307d60ea2074c443066e0f0c1eb8d63167a08945018a0519ea03540748a1d11ce14546b68d5b03e20f7c6b583710266333c1e08c8881eb)) (q (ReplayFast.packedGroup 6 0x10cc05385430e29029e218871f04ba10d203ec2530215018e499861280c30f144004035812a002a018c26b04d900b6031806101b90066016844504ba04fc018878f00be00d400c827a806b00c400c83d707d20fac22283ef005a0ecc01883ed0f1e017c2a1824d03aa36bc5b2803506020bf46da8db1021a05a41ba83e307be193c2108410806b04d4400885b1092099c3ee403187da00b41f784450f1e0fac02f83b307d20f5c018824d03aa2422018c5670a52206c0188707013a1f4c53940318b7a05b42b382e507be38942f085830c56104407a81690c02176c0558108805b00b4098825d03ce0414080807d00f200d40f180b500be261401885a907d611141f085108063182c089809c805b029c0168031016b1d642d786b8814f017c1f5825d014e00b605d897d0059029e22283ed07de09341f483b3033e0adc16482cd090e050c0418aa9026a1c3c053871e805b0ecc0cf83eb005a0b72051c3b503c101e67ba81e680e31fbc46088af04d2234202fc3eb017602d4222805f0a86156c03883b302ee02ec2e8818c80bf01c405d855b076614c42b7807900be142405185df07b1017e03883b30ade02ec0d6805f0bbe08ac2db83d880bf01e402f85670a62156c26283e9159e214a051c5670a62156c0d6850904561b2a03cc0050ade159c2b28071043e0ecc17282f305ea389405f807907d20f6443f877512d63b142c185e1035a17740b6822b06d203ac05185b503b60e341778f131d9501e61d980710ade174405d82dd017e159c71282e5000a15941f7821f07d221fc36385830bc213f40d685dd01ce01e4115815706d2028c2da81db069e0e341778eb51d9501c61f783eb024609740f080bd00be141c25c83b30a8612541f685f90ab601c411940bd816a02ee1f5844504ba0fb41f0405f80be02361f48087801624d202fc3ed07d6017c2a185350ab6097422282190a72021a02fc25d07de1b5410c821b0766017c0cf8105107a00d203dc2190ab609740e4883080e3139c127405f87da017c10c821b00e201ec01a853505ae0b1c15285390ab609742a18445010f135409e87ea80e309740f384a9043209740f3818d00bf0974471400b80e2187c02887c909ae187c03880510f920adc079814f098e19fc13a85a309a215542b285410016038411d805f099e1454251859915a602f416b80c505a62adc0d7873301f208a4057816080bf15940278e5904160b5c16d400b80a219fc13a861f0952022c2d1894d0b4614640388051099e03cc2b2854109462b4c16b8559098e014c27a82b70176168c26885550bca002c04382d30e6614ec4ab844903320674239838f10d9014626780f301761554212861f00e209d426380ef00a203c4198813b029e059410585a30bca032c2688519094a13d40b7808d02f609bc001805f010d05be2d1827501e6131c07780510a3219fc37d41658b4609740c2808f031504ee2488ab281e3168c13a84c701de014405d84ab01e214dc4ab85950a3103c6255853904ea131c11c80ef835e26f4492405180a2145444a405181e601c405d81650aaa15042b2813b0d360e2413a826f00a202f41de860501de112426780f1033e00dc239800a817b135c05e405181e601c405d8555027609bc11b8515099e0144127811d08710146079814f01c2168c2aa84cf0b2e093c0b784a500a219920b7c0bb01e601c409d854107b619ba09dc14f01c2168c2aa85650a8214ec29c821b09561454322859d0e760ad4340813a82cb09d42d181c30aaa06140e440bb81e6053c263861f0b4613442aa85650a821fe417b80330042124415884ab030e097405d817f10ed02ee2d180f3098e134430f82f7006600843fc84910956061c12e85650d52053c28c8533011e172a038c0f3029e02440cb405f843e1a8c0b780bb00be088412781ed00e2044433a85bf078201e40b241998f5e020444f419781e609d433f86b5029e187c2d185650a82071c42184a3059609f41ad41618ece05843ae4087810e014a079c0f3132e03cc26785650d5a1b5c34880a10bf61a7a079c0f30ad60ec412e89dc82f715942a08ad302f600d40b88238832b3d1414d418f928e25242bf404782e2011a0c5c1c903c505d646582de82e710cc27782c10795059e1a3899c82cb2c3467382ff19c9057e192851882b70afc1e6415989820c0a0a7c61f0cfe126a0a3c23f035904d609a87028283133c0564135826a12bc0564135899e1c12099c265105504b6274856a824f049c36f84af0dc1049e26786e28227159c089412585520f3a086c25d153d03d60a7812681e7195c01b40f184ba22da074c1a10d05022e12e808a81cb013c0c740dd81ca037436d40e587f61d3a06ec74f07e6039439e80dd0e9603a4132875081d3039439e874f0a9a16844ca80e881cb1d3c29f85ab04b60fec36d83ed0e8e25d407240dd8e9e03741fd86da81bb1d3c07480dd0e9603ec21789750e9210ec078846508921d441e3858c81e3104c49740e987da1d1a072c5b30e9103761f9874e81a724d4056c0ad109e034c3ec80dd0ff6096c11f843d031227844c484590ad503763a680ad076e09944908791105609dc2b540d3843e213c1db87d90e9a2554264884a815b213c1db80ad0ff609942be83b7015a1fec132882b04ba20bc27c88a6815b109c0568259109e25942b3883f0852) (ReplayFast.packedGroup 6 0x292c28a8aad03e2035c012853f00c22a1401e82fd02de018c54a836b050a2a844b486c1095a286c36e810e80c3292c0f885410a860b641a2834f154201844954069862e05aa031c0d700d1012e0b5805714c625c451a81570a2a299c0f8837100c6015451a80d70276385c2bc857b0ae619ec0b289df031e012c0004057922605ac2a0853f0a860a34185805707420b64083890280af0c2c470853f0a86102447d811102ae015c47b811d11d2237433d8eb10a2a245c0d2c37102f5067e777870905e105e60db8178833b281c0db8a3883370fe4012417194f22a0417f890282d715cc28c85410a4214fc29286ff051a12ec26a40df8c52037c47b414b829a05aa0a0c0990d1104d64ed88ed036e274a074c5410af605c407441198c6e27ca081c53f0a86102423e828c819b035c066892281d320c40c440dd809e15042bd85430312144447982e1069e01e2025c04b044502b608885410a86046408b893102ce258a031c9710d0e23ea030c36b0ea900fe2a0853f09a9009601283f300c200fa020c44d00c500fe020803f026a0fec012403f807e02b44208975107102b601284cf015a00dc012803f0a7e16a426485b314d609743c940d38ac606b2020c4c9004900fe0a0814b01d212b4012825d007e133c02080d304ae15ac199827681a7052c01f8041004a133c05681410a8a12bc2c587fe80830104012403f8296097425680dd007e034c0cd85b5004a133c4c480ad04ee25e2069c1030fb612bc0694141804a0504081899310b1052e01284cf004a02b41a8827e8207269c01240e9804a133c056856912f101861f680248053052c00a402580521e5c030805100490186030802900a21e5a030c061108a02b40818849085207e401480e90f2d040e2d68061108a040c05383811065040e014879704a63b9a014c02910020674081819e833b06744008035033f14f449080dc833b1b244e2885680c306743cb819f0206216c0d280610e9d06960ce8797005300a442b419f833a1e5c01384c70b46014c42b855302a506760ce88330ace10ec12e83e1033e21cc056419f9066201c21886f5109106760ce802501d3215c05684e900be03a405e419d804e0144081419984ba2a64186414f84ea09740a7861f0cfe023c196808a82eb039c0b640ed84b638bc04880ec827b096c4c0852a82731e7c0ba41098b4e16644c682ea810f055c09e4051926a168c0d084cf0326021c25484d1098e014c0c6887500a221f442b889f131e22e2028c095006e02542b58139021213ac11380510fc1042640184eb1049021e0848095010d04e63ab84eb0ef504262678193048e06fc26884cf04ba0f8409c8108832724d44fe85650b5e061c3c7807f09a217ec2ba81931535065e0f68112832717e472d8882831b1e3c07f418b901e133c404880d09d2062c4bc880a831713244074153891a03ca09bc03717ae00aa005c0950b46002c23340ff81fe187c0a984d7012a03fc26788e50ab215aa07fc4c70aca168c25382d10c3e12cc1f5843701fe04dc494418784e2143c18e4185830a203c44f80a10eb90616014889e82ff25ac2c340d992d603620bdc96b0bfd05e64b5859082df25ac3d5416d92d611fa0b2c96b10c905864b585be827b25ac4c8401592d6005209dc96b032504b64b58616823725ac779411392d63b1a086c96b1ce10426554811f0125041621f81a71dcd02e605c81ae807f0c0c01f41018ac60292007c10106a2003c08283fb0dd104162b18581001e01ec3c18499031203d40ad87a707fe33b40b187b08203132403d800f093220543da81890ec6083c34e40fb8be20e4203dc5631059003e3d2800e80e709cc273400f8efe158c2c080f505f216842a5853f001e1454372847d06ee0ea412e83db030221da007c58101ea0be424c83ed05b2187c1fd83f3001e16842b2853f0d4601ec039400f81de152c01b85a1001e00ac38884631009003e07a815b01de1bbc2648563001e1c64035812681eb03bc07a810309a6132c45c88af1326014a07ac4d1134e2112079c4ed09c503be07788bc81e3066c0dc40ef899e22c425788ba81d7058c07d811a81970ab415984c4810b173c042856a81770ddc48c40ab91a204ac46040a7812a121a049c0ab0e1e02ec38f872501961c8424580eb0e52029c38e8093133613ac2728df70a36130c12886e6814f02ec38f80cb0e4202ac3878431018a029c37b875914d61baa075c0c50f1e03ac3758725018a029c37b8083088a20ec29540eb819603143c786eb0e4a1c8431f81d68197031405389390ded02ae06580ab018a029c37b80bb0e3e1c9427485d50bae1c72065c0a70dee03142d3856504b6129a062c0cb017600dc06287250342060c38740c58e4a1c8427480c481971c9437584ed018b02ec05ec0370ad502ee39280950175029e39280a7017712bc39040a7818a029c0d0870e814f029c38e80950e3e0314392831b04ba218438a83ad0cba266c263800b00a6136c37840b5898e014a053c0a70e5202d439280bd042102d605a872101760684062c6eb0e4a028437140bb8e1e1c940538729025600dc0c140b5814e1ca405a80bb02f21c9405ec83b0f1e1baa05dc0a708ca1ca205ac725014e1ca409580370259029e371826512421bac053882b0e1d029e2c080a709de02ae49a8720814f099449086eb0ad6))) (q (q (ReplayFast.packedGroup 6 0x222c02480c5008e16946fe87b9012a19c4457404987ea011e01b803f800603bc223847b0402096c3dc8817007a00d453588ae807b1ee43f3826112421d9a01dc2bf004900e626788128053134c012401782a622e200ac4cf0e2d002634c845b09e21e6a003c41911ea0922001c03f0ae625bc0238007007e132c0014007800e015c293853f001208e40254009800e28e402b8a0703da23fc06b819d007e0be42a08543050a085c3118f1708c201bc01d89e30222059c4a540078af615cc14b8015008e11943a18515001200fc003805700920be4293853f04721a14123862914be28d44cc800114b229741af81ef02a205e200ac0570a4e08e42bd8573052e0182004c0470ae614641c280570a8214fc7ca8511026a1dc4257877a800f150c01f83f1006e001c18c80470892048420e82f9002e160420b80f4800f00540038057026a00fc1fc8127015a26ba003c03f000e011c0ae83171ee2011c2b9851901c6002200ac00700ae06ec01f85790a8215cc2a180150626146427a8029026a14447b883570d1100a62a0853f0ef610343b840159216240c476803f0092241c47b85411ee2062446c81cb01a2022419e8209062e243a003c047007e012402b84cb05f2018c001800711ee241c478890b11fe016c0f6836711da145400a890f1206037c19c802911d1001e0038315007d00562bd85410a86013c288818902823dda003c055007e012402b84cb008e018c001812105f200e401e862900d2001c5078a0b142e281c509836103de0ce400a815512cd001e01f82f90a7e06dc003850c80d300fc02480570996011c031800305f2291c51f8a3d1472288452189ff06c207cc19c801502aa25b201ec51500c500e601d803d0072253c098892680c700fc2b9896e80c314fc0ea4057807e0c5c024803f05f215042b985430a32132c19188a910e2273400f803311da27cc4ed89eb0d86275c4ef805506c207ac115896313c6055403b80151dde0cdc17086af13cd012e1238a52807f00fc47d803f008e150c29f8049120e0094025890305f6243c23e88e10a2a245c1b788f703e21024088811d11d205d446e404b8a86150401f850311d901261ef8046807f011c1ef80250a8214fc2a1803f0d2a00942a0854305b2011c29f8171147a29e423e851513821024544811103e20dbc4bb816d14ae039c08e894e807f0094023853f0a8600fc024830105fa2a4423e840913d60bf42a081890be62962024c0250a8615042bc801b008e14fc0b88a3d14f211f41d180d70a2a1024544811103e20dbc4bb83c1133e02ec02481b713ce282c0ff80e88093279c28a8111008e012449380990c35012619b85790a8215cc04183d506b2072c00b841d0e6a167201fc03f009203744f54049947e150c2a085790ae614fc28c8a9100961024088897b00ae0d5c546804906be0b7c01982ed141e05940a489c280af150c012854100ad012e2a18541004a012c5468057854e1e7c08c404b808e270c2378a910ae6146451f80d70a82150c2bc801b066e015418c835f1c121d943258649053a2a0c06c831f14da102c0e881a6807f15042a1802505fe00fc1d0804b0eca27cc2a08510809715042a18056807f150c2a0802505fe14fc204804b130600fc54e8057854e1e7c4f9403f804a0bfc52385730a3204442a085430af2006c18c836706ae00fc25e8057142e05140b24057808e0e1428580910191012e1d180470a7e150c2a085790036148c290851500961d0c23482050d15012e28a834f019a0d1402383770a7e150c20481110a820074025846d10fe1af4061814500ae01842bd80dd03ce0714349406185460d9c2a0853f033e176202bca43154a25fc4d281f106de0f02025c345066e102c02580dd13dd012e2a0853f06ce0a8c3f6819f0c81011e034804b02d615e42a0857b0a7e150c02382d9069e0e842ab8142808f05ac025806900c2015c0318047004a150429f854307421a52023c06900ae05ac02580610af214842bd853f0a8614941f384090222047404280470f9a05a2042c055136e257c49b80d70a2a055c33d89cf1d6207c41b8811a808f012c034853f0a86102408e81110a4a14841f3805702d6018406a814d008e24c44a1851512b207c41b8816102ca24ec10f81591279011e030814d00d214fc2a184090222015c0b58055008e219c2e18f171d6619ec4b68515034a262a023c0690a4a148429f83e700ae1504023896d036e13542608966808f0cdc034853f0a86102408885250a420f9c02b857901ce10642f78eb11e120924023892306b206dc360891c808f015c06a806100d205ac2a0853f0692011c521851509aa0da4260808703f627fa023c061029a015c06a806900aa150429f81b7008e18ec09a40478a823dc402389fb14260da403b40638a8214fc2a18a3d1382018c19b83a10812044408e8977129e10642f78e171e121724124840f124e279c0238a0a80c72704290853f0a861494031803707ce10240b4811d12ee03844a7892708323acc042406380c6040c1b4869714f9040e4e081030a2a2a22081c977022e11bc0a68a3d01ae015429f81f1025a180c0a58285050d018e4e0814d147a015453c851506da2a240bd8eb112ee040c08b811d0cf6253a030c0690096015c0b589871496150429f8061036e135450d84c1051901864e581170292) (ReplayFast.packedGroup 6 0x5cc33c803d113d00ae02d8829118e00ac2eb8055113d016e49a80578dae015c02d8035001e29ac0a787c680b7018441281bd00b60144038405b80ae003c53587c70402021a02bc061104a015c02d81bd00e31f1c490877a80b7016c0308825118e015c21887f50a8e21f2030c0610dae154c2738073030e246c0cc8e5b0fe5018602e88e500b6231c1d7887c80bb096c223806080b7025402d887d074211042d2812b0dae10fc19a81d102bd016e007844100ba016c19a80fb074a014c3b7802480bb11041d383be80b71b5c310405780b6231c02b84290109016e36b81de80af231c02b86d70ad6053c02cc0351051015e01b83ef1c72024a02ac5d50011013e20f800880630aec01240298022096c2b685650ace002401482e303c200c428e829708ba167c43f83310c5500c6014825b03c23d942b681cb050a0bbc2da805903da3ca40e782971e2613fc131810c805315b401481110ade159c2b2801104b60a1428e829708ba398409e887f0132076c1988585039e0bbc2da85dd0b8e3c4c397805913560642014c1ad0ace096c1428193005204bc04e8e250062009402786bf0a5a1702027c25b0ade01e4480814280630c642f0805b0ace072c17781ef1e3200c419889a306ba02a408940318ade159c1f580991446197c38940298ade159c2b681cb050a04f475d81cf011e02640ed82ef016e1cbc27f8f1300ba177439d811306d2171a008c19307e61104008825b0f12013c04789d50b62072c142824b08960654018835d005216144a282ef0b6a02dc06d8196809f11040d680288023101c20084050326033c0838193080a100406782d90b7a0042007c00f0112013a007c00f00aa01fa007c089103e003c45988290ad5015602a80570012022440f823d07de226458880f9023d015602a8089103e003c038408980aa024414286a711a20224045409180ae002404f856b0856024204fc055050a1a9c03e8055050a1a9c045c0a70f850216004825f0b461be202ac08500aa01fe0498057001225d404f405587de226402b8009075a168c2a9805510f2233c24386c5131e37dc01284490996165c27a84e080ab015440f88cf040201fa042c8cf00aa207c03fc0a30f85015614285810da2154c30f807f016602c402b80ed00aa066472d808a80af015c0558879010a15ac00c8433113102ae02b800f103e02b42c0812b08ca02ac335856b051600dc0b188a4815b003c46886a710561f0c007881f04ca029e490877080af20a4007881f0ace097402b85a311a2004404440a381421dc200ac5af002901de2d78076809f207c2d8804f00ee028a027c81f009e13cc0c489d91cee112a051c0cf0d8a16c4067844100521cec2e3409f80322262042c08510be15ac4608879086602461f48898810b217c1d7887880ab207c12d88d100aa23042d38879050601a444c808500121c844c7819a8113006401b8133010f121c2b54085810a207c04388d1103e058c39c40879132154c2d18994810b096c042844708de226421780610b5e015c468800904f21052042c899085e217c2b540838ace004203ec82b014d01de12e80568007000c051406f8006193a034c00312a5018e001818080c3000c23d4057800616ca02ac00309bd013e00188808023000c008404b80060aaa024c0031bf9011e0018ab8807f000c3374029800628ba010c00302f9005e0018176802b000c2bf4013803e008424b400f80061372004c01307f6003c00a873f001e0054379803f004a019c00487cf002603c42648814802b005c01f80250052004c1f68037002a133c023888505762f5a023c03f00260fb400b8337099e0b6401282bd008e06242b18d40808f1dfc00940158026133c00a8017007e00941a0871680731a8c0124017808e005c00980d30729005e42e8013099e21a401f802507f6056c38540098026133c009803f002e051c1ca8025001221a402388850f820aec5eb83fb0e2d0026009803f002e051c01c83950b5600943b78979093e002415f860b10b900e60098017028e096c4c48013009200fc01284c911560d044354017801e00fc0128013002a1bcc023818b02b600e2007c00f002b0fec009400f802e004c2648015001e004c023804f06a2221a015c3c30179003e00a80130052012c00c8017001e00ac027c4d302b60092007c01502c61ce4007404b80961ecc00a801307ee0fb4012815b0f4d012e24c8016801f004c077800f002d011e1f68012802b004c00a80470dd209944908126808f072c12e804b008e0ccc38540478dd20cdc38d8019008d012e00a8012808f011c385401581de003c00a40478e2210cc0c14017802e00a61f98012802f005c02380490052004c3b087b300320fec44280eb0e2d00a601480128093133c00940478f620144451403f89a6004a00bc013099e1d8405088ac802700fc4368013115e13bc2b5803f151e156400b803d87fa009200bc013115e00fc1a0886c8027014405a86d90026205c2d787b90aa6005a009c01301de00d401e403f807e160402386d9115d011e0018499088e011c12d85af0afe17ac02487b9013201f474f839d0736094c3dd809d017e032c26a40498fc622e2023c03f102e0994023882b0f71011e01f80f7102d00fe02380ef0b4606343c7803f115e1ee42b4897900a6154404f88b8808f000c07780f50aca)) (q (ReplayFast.packedGroup 6 0x5c12e80191061002e01f803d0002087c6a580af18fa30444e680e71a5e07dc6a1836f06fe058469f800b0cc2025a006c0010a2a006c01180110026087c1ef89690dda00cc31e8511003230446a580af18fa34bc04b80e71a7e0dfc1b8836b1b9d002601180110026002400686ed0c7a2aa4093400d80120044003804b003a0f7c6e080230026049c01d800d026d0076011801f024d00260118011001200b409340098022007401280090042045c650801f800a008c008801e8043001401180110016007e0238aa8803b000410f8ca31a1a03543fb81170cb5006600080511eca08dc3318230801f0004063804f001d00560008823137a090a000c02b0001002601181268003004400e801b004e0004004801303463502006c0190029002600d800305b200841eb81270086016c08a4001804e010400e801b003e000401881ad031214440e5860b00b200340d1800919422d9c0018d9303da035c1098627005e158406086ed00ae00dc0268dbb1b7a0d9c0bf402f80620112013c041003a006c00f8031004e1444006802f008b00e41c18518805f000c020856101821bb428a80370089009e020801d003602bc00fc1b30362031c2b080330bda009a00ec447035a000c018801b00b2062400e887100a9007600d8189035a01740d8801f005e00cc024801d0dda0494014405d8006006c0c48055808602bc02d8d3e809b01745b24045800201d402a8001009a01142588a6e809f013c4a8405b809e0eaa007c235001d01663c2800e80ab013c2c440518a9e003a024c54d001d010e027827a806f013c14040358ac6003a018c55f001d0086201800e803b008405c4007801e134c00783fb001e0fcc0038013003a2984018828f006a01244d48d46806b03946a34031800e004c00e8d47135212a44be86611c79001e00980371a22007462280511b7e010c02d83df194e374c07384190bde2a0c2f480fd006200d4003802b17c625a46a3856b1b9a3dc41b48d8909b20c8200ec00f00aa298402880471b7e004c0158969099e0d5400e405594c200e4023c7530d8e003c2ae84a3008d014641a8d108017003c2b1800b0c620094685403b801e133c3b98051001e004c3af84a112f200ec266877880a313a43be404f80f6003a020c3f3001d00a66a18d41004a2cc2013c2f70071008e1fd800e803311340134015801e1534224844d07ce00244b4804e8023134c007c01300a2025400780290312096c2208014801f004400c8051012a12840074011808200443c3818b00b2008c40140118082062c15b8019035215ac40180370b1e025418c800f0d9a0042020c00300aa2284132804100be1eba020c00311420064099856b10c600dc216804080bf24843ae40238582008a02cc2b703421d1402c40558036003c01d83f100a3006405e402380a2003a00cc023001e13a400840138032004c0c4805480bb36bc0128db080ab0fb402a83ef0006048c504824d03aa0ca2009c3eb07da004a02ac08d00a9016e6df8b6d004a371a02ac3ed001e0044245805f00a90056091801480b300ec007401d803a189202bc3730251009617e802480a70bfc012404b8602009201fc065004900f60338024806b0ae4012400988760022013c3b90011008e00186d8803b1264297401b800624d2009c0270007004c0018023003a134c26786b3088e00d403683ed003500d6009801d099e008c35984d30056168c01a87f912d20d5201ac01d09a6009400984cf03120402011c01d0686026c2b5401d8056014c0018035001e122424e800300b2004e028825d03ca053c001400b8ac63432001c00b0a9600ac2d1856509a6187c009800307b6165c00e84cf0ac6145401e401d8016152c01185a300b6159401584d30c3e004c00183db0b2e0eec0128057099e0974122851502721a8a009c06f05ed000e005854b099e168c2b2801304ba018c00140138016004c2698025099e158c0c488108027002c26980570a96133c01585650096007416f801f043a004c01f405b87f6002a02bc3ed001500f60c480a50049008e00585a30ac6008a005c02b0b46002c10387cb11bd002e01e8201001500f601e801080ab20a424e403d8056014c24685a30aa600f40798730807b154c005802b00a600f43c0806b00ba091a01ec02b00a61234005803d0d4a028404087d509ea18d40848377021500f601580530b46152471a825f1402183a005c02b00a6168c00587570fc200f4035824700521e8c1a88795001e097c02d85531402020201ec02b10dd002e01e805101fe134402a8025131e002c0044055830a1eba005c03d0016168c034403d801e13bc015897900a500ae26484c7001e12bc00840298022064c257800e802300f400c80570056004449a8828802300ac01480090022209402b88d704ba241419984868083020c004402b805600f63e38011104a015c19588d68057227c02b88d700222094132882b035221f2014c89f0482015c46b8029118e227c215805b105201042434029913e10ac01487c7012a29ac0074029913e10ac2b5805711ae0044412826500f9004601e802b0b5e064c00880290c1601244638889010d00f603b802b80b620a42d7802b118e01a42eb8008805700ac12d87c700b6003c36b844104aa048409f80f900aa00f443e4055889616bc71781048057097c225802a807b) (ReplayFast.packedGroup 2 0x6a000c020802b003600140d68000800b2cc40088013000a002400380530096006c00580390a06350a005c011001e236c17b85111a81002600485150036004401f803d000a008c009800d0002002c36380288003000402880150312))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29439 : (runProg 6 (evenMask 217) (s29439,get4 s29439 0) p29439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h18 h26 h28 h29 h30 h64 h68 h75 h78 h80 h84 h88 h90 h93 h107 h108 h116 h117 h118 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u154 := (R (R (R (R u26 (R (R Z1310 u18 18) u25 25) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u140 := (R Z3433 u208 208)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s29439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5596 u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1169 71),(R Z6408 u88 88),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2281 108),(R Z7050 u75 75),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3449⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5752 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1604,Z6610,Z1604,Z1604⟩,⟨Z2488,(R (R Z7208 u18 18) u75 75),Z2488,Z2488⟩,(R Z4042 u60 60)⟩,⟨⟨(R u78 Z473 78),(R Z5996 u68 68),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1831,(R (R Z6763 u68 68) u75 75),Z1831,Z1831⟩,⟨(R Z2848 u56 56),(R (R (R Z7434 u28 28) u80 80) u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4843⟩,⟨⟨(R u65 Z856 65),(R Z6212 u75 75),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2021 71),(R Z6860 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3211,(R Z7637 u88 88),Z3211,Z3211⟩,(R Z5220 u60 60)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5645 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,(R Z6450 u88 88),Z1358,Z1358⟩,⟨Z2344,Z7099,Z2344,Z2344⟩,Z3546⟩,⟨⟨(R u7 Z306 7),(R Z5788 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1666 1),Z6662,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u58 58) u178 178),(R (R Z7249 u28 28) u75 75),(R (R (R (R Z2586 u18 18) u52 52) u58 58) u178 178),(R (R (R (R Z2586 u18 18) u52 52) u58 58) u178 178)⟩,Z4319⟩,⟨⟨Z599,Z6056,Z599,Z599⟩,⟨Z1894,(R (R Z6786 u68 68) u80 80),Z1894,Z1894⟩,⟨(R u121 Z2949 121),(R Z7469 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4892 u60 60)⟩,⟨⟨Z935,Z6264,Z935,Z935⟩,⟨(R u120 Z2070 120),Z6893,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3291 126),(R Z7705 u88 88),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5682,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1430,(R Z6508 u88 88),Z1430,Z1430⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7130 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3665⟩,⟨⟨(R u71 Z329 71),(R Z5841 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1729,(R (R Z6721 u28 28) u68 68),Z1729,Z1729⟩,⟨(R u116 Z2649 116),(R Z7275 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4528⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z6124,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1949 u166 166),(R Z6810 u68 68),(R Z1949 u166 166),(R Z1949 u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7523 u18 18) u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R Z1070 u93 93),(R Z6318 u80 80),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2128 121),(R Z6939 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z7745 u28 28),Z3326,Z3326⟩,(R Z5299 u117 117)⟩⟩,⟨⟨⟨Z155,Z5711,Z155,Z155⟩,⟨(R u29 Z1554 29),(R Z6552 u28 28),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2437,Z7162,Z2437,Z2437⟩,Z3866⟩,⟨⟨(R u71 Z364 71),(R (R Z5962 u68 68) u75 75),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1763,(R Z6742 u68 68),Z1763,Z1763⟩,⟨(R (R Z2740 u61 61) u181 181),Z7364,(R (R Z2740 u61 61) u181 181),(R (R Z2740 u61 61) u181 181)⟩,(R (R Z4764 u84 84) u117 117)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z6176 u75 75) u80 80),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u7 Z1984 7),(R (R Z6834 u68 68) u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z3115 116),(R Z7588 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z5166 u84 84)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),(R (R Z6364 u18 18) u28 28),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6995 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3386,Z7798,Z3386,Z3386⟩,(R Z5462 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5611,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z1175 71),Z6416,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2294 108),(R Z7074 u80 80),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3472⟩,⟨⟨Z270,(R Z5764 u117 117),Z270,Z270⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6626,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),(R (R Z7217 u28 28) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4142 u84 84)⟩,⟨⟨Z514,(R Z6004 u68 68),Z514,Z514⟩,⟨(R u116 Z1847 116),(R Z6771 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2857 120),(R (R Z7444 u28 28) u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4849⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6224 u75 75),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2030,(R Z6866 u68 68),Z2030,Z2030⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7647 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,Z5246⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5652 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1368,Z6464,Z1368,Z1368⟩,⟨(R u62 Z2351 62),Z7106,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3551⟩,⟨⟨(R u7 Z316 7),Z5822,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u65 Z1694 65),Z6680,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2602 116),(R (R Z7254 u28 28) u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4426⟩,⟨⟨(R u78 Z626 78),Z6076,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1899,(R (R Z6792 u68 68) u80 80),Z1899,Z1899⟩,⟨(R u121 Z2954 121),(R Z7494 u18 18),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4903 u60 60)⟩,⟨⟨Z942,Z6276,Z942,Z942⟩,⟨Z2078,Z6900,Z2078,Z2078⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7711 u88 88),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,Z5270⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5691 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1443 u90 90),(R Z6516 u88 88),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2401,Z7139,Z2401,Z2401⟩,Z3689⟩,⟨⟨(R u71 Z333 71),(R Z5849 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1743,(R Z6726 u68 68),Z1743,Z1743⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7299 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R Z4582 u60 60)⟩,⟨⟨(R u7 Z710 7),(R Z6132 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1954,(R Z6815 u68 68),Z1954,Z1954⟩,⟨(R u57 Z3033 57),(R (R Z7528 u18 18) u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z5130 u84 84)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z6328 u80 80),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R (R Z2160 u44 44) u58 58) u170 170),(R Z6950 u18 18),(R (R (R Z2160 u44 44) u58 58) u170 170),(R (R (R Z2160 u44 44) u58 58) u170 170)⟩,⟨Z3355,(R Z7751 u28 28),Z3355,Z3355⟩,(R Z5309 u117 117)⟩⟩,⟨⟨⟨Z162,Z5726,Z162,Z162⟩,⟨(R u29 Z1566 29),(R Z6568 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u107 Z2444 107),(R Z7182 u75 75),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3931⟩,⟨⟨(R u1 Z392 1),(R (R Z5970 u68 68) u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1787 u43 43),(R (R Z6748 u68 68) u75 75),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2777 62),(R (R Z7398 u18 18) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4776⟩,⟨⟨(R Z782 u14 14),(R Z6184 u75 75),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u7 Z1992 7),(R (R Z6841 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3191 62),(R Z7592 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z5171 u84 84)⟩,⟨⟨Z1129,(R Z6372 u18 18),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7003,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3413,Z7820,Z3413,Z3413⟩,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5625,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1203,Z6424,Z1203,Z1203⟩,⟨Z2310,(R (R Z7085 u18 18) u28 28),Z2310,Z2310⟩,Z3501⟩,⟨⟨(R u78 Z288 78),(R Z5770 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6634,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u121 Z2541 121),(R Z7222 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4184 u60 60) u84 84)⟩,⟨⟨Z546,(R Z6012 u68 68),Z546,Z546⟩,⟨(R u108 Z1855 108),(R Z6778 u68 68),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2877 u117 117),(R (R Z7448 u28 28) u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4860⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6240 u18 18),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2048,(R Z6873 u68 68),Z2048,Z2048⟩,⟨Z3246,(R (R Z7688 u28 28) u88 88),Z3246,Z3246⟩,Z5252⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5659 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1388 u75 75),Z6484,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u62 Z2362 62),(R (R Z7118 u28 28) u88 88),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3642⟩,⟨⟨(R u71 Z320 71),Z5827,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1701 65),(R Z6713 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z7260 u75 75),Z2632,Z2632⟩,Z4470⟩,⟨⟨(R u78 Z683 78),(R Z6102 u75 75),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1921 u117 117),(R (R (R Z6796 u18 18) u28 28) u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2958 121),(R Z7503 u18 18),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z5071 u60 60) u84 84)⟩,⟨⟨(R Z967 u84 84),(R (R Z6296 u18 18) u80 80),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2100 57),(R (R Z6907 u28 28) u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3306 126),(R Z7734 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z5285⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5697,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u29 Z1461 29),(R Z6532 u88 88),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2423 u43 43),Z7149,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3750⟩,⟨⟨(R u7 Z337 7),(R Z5862 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1755,(R Z6732 u68 68),Z1755,Z1755⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7326,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R Z4688 u60 60)⟩,⟨⟨(R u7 Z719 7),Z6144,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1965,(R Z6822 u68 68),Z1965,Z1965⟩,⟨(R u121 Z3055 121),(R Z7547 u18 18),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z5137 u84 84)⟩,⟨⟨Z1086,(R Z6348 u80 80),Z1086,Z1086⟩,⟨(R u108 Z2166 108),Z6963,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3373,(R Z7758 u28 28),Z3373,Z3373⟩,Z5438⟩⟩,⟨⟨⟨Z194,Z5732,Z194,Z194⟩,⟨Z1588,Z6580,Z1588,Z1588⟩,⟨Z2463,(R (R Z7194 u75 75) u80 80),Z2463,Z2463⟩,(R Z3978 u84 84)⟩,⟨⟨(R u65 Z421 65),(R Z5978 u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1791 u43 43),(R (R Z6752 u68 68) u75 75),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2790 62),(R (R Z7404 u18 18) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4811 u60 60)⟩,⟨⟨(R u65 Z840 65),(R (R Z6194 u28 28) u75 75),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R (R Z6847 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3199 126),Z7599,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z5181 u60 60) u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z6380 u18 18),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7040 u75 75),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3425,(R Z5501 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5631,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1276 121),Z6432,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u61 61) u173 173),(R Z7092 u18 18),(R (R Z2320 u61 61) u173 173),(R (R Z2320 u61 61) u173 173)⟩,Z3521⟩,⟨⟨(R u78 Z293 78),(R Z5777 u60 60),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6650,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2560,(R (R Z7241 u75 75) u88 88),Z2560,Z2560⟩,Z4230⟩,⟨⟨Z557,(R Z6028 u68 68),Z557,Z557⟩,⟨Z1871,(R (R (R Z6782 u68 68) u80 80) u88 88),Z1871,Z1871⟩,⟨(R u120 (R (R Z2928 u88 88) u118 118) 120),(R Z7462 u80 80),(R u120 (R (R Z2928 u88 88) u118 118) 120),(R u120 (R (R Z2928 u88 88) u118 118) 120)⟩,Z4878⟩,⟨⟨Z924,(R Z6254 u28 28),Z924,Z924⟩,⟨(R Z2055 u56 56),(R Z6886 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3259,(R (R Z7692 u28 28) u88 88),Z3259,Z3259⟩,Z5258⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5667,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1392 u75 75),(R Z6498 u88 88),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 Z2382 126),(R Z7123 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩,⟨⟨(R u71 Z325 71),(R (R Z5833 u60 60) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1714,(R (R Z6717 u18 18) u68 68),Z1714,Z1714⟩,⟨(R u116 Z2643 116),(R Z7267 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4506 u60 60)⟩,⟨⟨(R u78 Z696 78),(R Z6112 u80 80),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1925,(R (R Z6803 u18 18) u68 68),Z1925,Z1925⟩,⟨(R u121 Z2962 121),(R (R Z7514 u18 18) u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z5100 u60 60) u84 84)⟩,⟨⟨(R (R (R (R Z994 u18 18) u28 28) u52 52) u148 148),(R (R Z6308 u80 80) u88 88),(R (R (R (R Z994 u18 18) u28 28) u52 52) u148 148),(R (R (R (R Z994 u18 18) u28 28) u52 52) u148 148)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6914 u75 75),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3320,(R Z7740 u28 28),Z3320,Z3320⟩,(R Z5290 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5704 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1541 126),(R Z6542 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2430,Z7155,Z2430,Z2430⟩,Z3757⟩,⟨⟨(R u7 Z341 7),(R Z5954 u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1759,(R (R Z6738 u28 28) u68 68),Z1759,Z1759⟩,⟨Z2729,(R Z7355 u28 28),Z2729,Z2729⟩,(R Z4751 u84 84)⟩,⟨⟨(R u7 Z725 7),Z6166,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1975 u118 118),(R (R Z6830 u68 68) u88 88),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3059 121),Z7577,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z5147 u84 84)⟩,⟨⟨Z1107,(R Z6356 u18 18),Z1107,Z1107⟩,⟨Z2187,(R Z6984 u88 88),Z2187,Z2187⟩,⟨Z3380,Z7770,Z3380,Z3380⟩,Z5448⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5741 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1600 u93 93),Z6602,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u108 Z2481 108),(R (R Z7202 u18 18) u75 75),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z4010⟩,⟨⟨Z440,(R (R Z5988 u68 68) u88 88),Z440,Z440⟩,⟨Z1818,(R (R Z6757 u68 68) u75 75),Z1818,Z1818⟩,⟨Z2837,(R Z7416 u80 80),Z2837,Z2837⟩,Z4838⟩,⟨⟨(R u65 Z849 65),(R Z6204 u75 75),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2013 71),(R Z6855 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3205 126),Z7611,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z5186 u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z6400 u18 18),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z7045 u75 75),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3441,(R Z5508 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5606 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1171 71),(R Z6410 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2284 108),(R Z7052 u75 75),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3469⟩,⟨⟨Z247,Z5761,Z247,Z247⟩,⟨(R Z1605 u93 93),Z6612,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u108 Z2491 108),(R (R Z7209 u18 18) u75 75),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z4046⟩,⟨⟨(R u78 Z479 78),(R Z5998 u68 68),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z6764 u68 68) u80 80),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨(R Z2849 u56 56),(R (R Z7436 u80 80) u88 88),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4845 u117 117)⟩,⟨⟨Z859,(R Z6214 u75 75),Z859,Z859⟩,⟨(R u71 Z2022 71),(R Z6862 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3229,(R Z7643 u28 28),Z3229,Z3229⟩,Z5239⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5646,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1360,(R Z6452 u88 88),Z1360,Z1360⟩,⟨Z2345,Z7100,Z2345,Z2345⟩,Z3547⟩,⟨⟨(R u7 Z311 7),Z5817,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u1 Z1672 1),Z6664,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2589 116),(R (R Z7250 u28 28) u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4350⟩,⟨⟨(R u29 Z615 29),(R Z6058 u88 88),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1895,(R (R Z6787 u68 68) u80 80),Z1895,Z1895⟩,⟨(R u121 Z2951 121),(R Z7487 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4896 u60 60)⟩,⟨⟨Z938,Z6268,Z938,Z938⟩,⟨(R u120 Z2072 120),Z6894,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7706 u88 88),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R Z5266 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5683 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1439,(R Z6510 u88 88),Z1439,Z1439⟩,⟨(R u126 Z2391 126),(R Z7131 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3666⟩,⟨⟨(R u71 Z330 71),(R Z5843 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1734,(R Z6723 u68 68),Z1734,Z1734⟩,⟨Z2658,(R Z7278 u75 75),Z2658,Z2658⟩,Z4530⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z6126 u88 88),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1950 u166 166),(R Z6811 u68 68),(R Z1950 u166 166),(R Z1950 u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7524 u18 18) u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z5126 u84 84)⟩,⟨⟨(R Z1072 u117 117),(R Z6322 u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2136,(R Z6940 u80 80),Z2136,Z2136⟩,⟨Z3351,(R Z7747 u28 28),Z3351,Z3351⟩,(R Z5301 u60 60)⟩⟩,⟨⟨⟨Z156,(R Z5715 u60 60),Z156,Z156⟩,⟨(R u29 Z1555 29),(R Z6558 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u107 Z2438 107),(R Z7179 u75 75),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3868⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R (R Z5964 u68 68) u75 75),(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1764,(R Z6743 u68 68),Z1764,Z1764⟩,⟨(R (R Z2741 u61 61) u181 181),Z7367,(R (R Z2741 u61 61) u181 181),(R (R Z2741 u61 61) u181 181)⟩,(R (R Z4766 u60 60) u84 84)⟩,⟨⟨Z777,(R (R Z6178 u18 18) u75 75),Z777,Z777⟩,⟨(R u7 Z1986 7),(R (R Z6838 u68 68) u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7589 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z5167 u84 84)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),(R Z6366 u18 18),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6996 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3388,Z7800,Z3388,Z3388⟩,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5612,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1177 u88 88),Z6418,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,(R Z7075 u80 80),Z2295,Z2295⟩,Z3473⟩,⟨⟨(R Z271 u14 14),(R Z5766 u60 60),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6628,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),(R Z7219 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4162 u84 84)⟩,⟨⟨(R Z515 u43 43),(R Z6006 u68 68),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u108 Z1849 108),(R Z6772 u68 68),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2858 120),(R (R Z7445 u28 28) u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4851⟩,⟨⟨(R Z913 u84 84),(R Z6230 u75 75),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2032,(R Z6868 u68 68),Z2032,Z2032⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7649 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,Z5247⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5653,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1372,Z6468,Z1372,Z1372⟩,⟨(R u62 Z2354 62),(R Z7107 u88 88),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3613⟩,⟨⟨(R u7 Z317 7),Z5823,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1695 65),Z6688,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u118 118),(R (R Z7256 u28 28) u75 75),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4462 u60 60)⟩,⟨⟨(R u78 Z629 78),Z6090,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1908,(R (R Z6793 u18 18) u68 68),Z1908,Z1908⟩,⟨(R u121 Z2955 121),(R Z7496 u18 18),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z5065 u84 84)⟩,⟨⟨Z943,Z6284,Z943,Z943⟩,⟨Z2083,(R (R Z6903 u18 18) u75 75),Z2083,Z2083⟩,⟨(R u126 Z3303 126),(R Z7713 u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z5271⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5693,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6522 u88 88),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2403,Z7145,Z2403,Z2403⟩,Z3690⟩,⟨⟨Z334,(R Z5852 u60 60),Z334,Z334⟩,⟨Z1744,(R Z6728 u68 68),Z1744,Z1744⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7301 u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z4624⟩,⟨⟨(R u7 Z713 7),Z6134,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1957,(R Z6817 u68 68),Z1957,Z1957⟩,⟨(R u121 Z3045 121),(R (R Z7530 u18 18) u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z5131 u84 84)⟩,⟨⟨Z1076,(R Z6338 u80 80),Z1076,Z1076⟩,⟨(R (R Z2161 u58 58) u170 170),(R Z6953 u18 18),(R (R Z2161 u58 58) u170 170),(R (R Z2161 u58 58) u170 170)⟩,⟨Z3357,(R Z7753 u28 28),Z3357,Z3357⟩,(R Z5312 u60 60)⟩⟩,⟨⟨⟨Z163,Z5727,Z163,Z163⟩,⟨Z1584,Z6572,Z1584,Z1584⟩,⟨(R u107 Z2446 107),(R Z7185 u75 75),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3935⟩,⟨⟨(R u1 Z398 1),(R (R Z5972 u68 68) u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1788,(R (R (R Z6749 u68 68) u75 75) u80 80),Z1788,Z1788⟩,⟨(R u62 Z2780 62),(R (R (R Z7400 u18 18) u80 80) u88 88),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4782 u60 60)⟩,⟨⟨Z783,(R Z6188 u75 75),Z783,Z783⟩,⟨(R u7 Z1993 7),(R (R Z6842 u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R Z7594 u28 28),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190)⟩,(R Z5172 u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z6374 u18 18),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7010,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3415,Z7824,Z3415,Z3415⟩,(R Z5492 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5626,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1205 u56 56),Z6426,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2313,(R Z7088 u18 18),Z2313,Z2313⟩,Z3503⟩,⟨⟨Z289,(R Z5772 u60 60),Z289,Z289⟩,⟨(R Z1654 u88 88),Z6636,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2542 121),(R Z7230 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4206⟩,⟨⟨Z547,(R Z6018 u68 68),Z547,Z547⟩,⟨(R u116 Z1856 116),(R (R (R Z6779 u18 18) u68 68) u80 80),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R Z7450 u28 28) u80 80),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z4862⟩,⟨⟨Z917,Z6244,Z917,Z917⟩,⟨Z2052,(R Z6875 u68 68),Z2052,Z2052⟩,⟨Z3247,(R (R Z7689 u28 28) u88 88),Z3247,Z3247⟩,Z5253⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5661 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1389,Z6492,Z1389,Z1389⟩,⟨(R u62 Z2365 62),(R Z7120 u88 88),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3644⟩,⟨⟨(R u71 Z321 71),(R Z5828 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1704 65),(R (R Z6714 u68 68) u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2633,(R Z7262 u75 75),Z2633,Z2633⟩,Z4490⟩,⟨⟨(R u78 Z684 78),(R Z6104 u75 75),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1922 u117 117),(R (R Z6797 u18 18) u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2959 121),(R Z7505 u18 18),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z5072 u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z6300 u80 80),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6909 u75 75),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3317,(R Z7735 u28 28),Z3317,Z3317⟩,Z5286⟩⟩,⟨⟨⟨Z88,(R Z5698 u117 117),Z88,Z88⟩,⟨(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157),(R Z6534 u28 28),(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R Z2426 u43 43),Z7151,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3753⟩,⟨⟨(R u7 Z338 7),(R (R Z5864 u60 60) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1756,(R (R Z6733 u68 68) u80 80),Z1756,Z1756⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7337,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R Z4702 u60 60)⟩,⟨⟨(R u7 Z720 7),Z6148,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1968,(R Z6823 u68 68),Z1968,Z1968⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7558 u18 18),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z5138 u84 84)⟩,⟨⟨Z1092,(R Z6350 u18 18),Z1092,Z1092⟩,⟨(R u108 Z2173 108),Z6964,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3375,(R Z7760 u28 28),Z3375,Z3375⟩,(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5736 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1589,Z6584,Z1589,Z1589⟩,⟨(R (R (R Z2475 u44 44) u64 64) u176 176),(R (R Z7195 u75 75) u80 80),(R (R (R Z2475 u44 44) u64 64) u176 176),(R (R (R Z2475 u44 44) u64 64) u176 176)⟩,(R Z3979 u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z5980 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u107 Z1805 107),(R (R (R Z6753 u68 68) u75 75) u88 88),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 Z2792 62),(R (R Z7406 u18 18) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4830⟩,⟨⟨(R u65 Z843 65),(R (R Z6196 u28 28) u75 75),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),(R Z6848 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3200 126),Z7605,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z5182 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R Z6382 u18 18),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7041 u75 75),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3427,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1277 121),Z6438,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,Z7095,Z2330,Z2330⟩,Z3522⟩,⟨⟨Z296,(R Z5779 u117 117),Z296,Z296⟩,⟨(R (R Z1658 u80 80) u88 88),Z6652,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R (R Z2581 u52 52) u58 58) u178 178),(R (R Z7242 u75 75) u88 88),(R (R (R Z2581 u52 52) u58 58) u178 178),(R (R (R Z2581 u52 52) u58 58) u178 178)⟩,(R Z4238 u117 117)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z6044 u80 80),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z1879,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R Z7463 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4879 u117 117)⟩,⟨⟨Z926,(R Z6256 u28 28),Z926,Z926⟩,⟨(R u120 Z2059 120),Z6888,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3260,(R (R Z7694 u28 28) u88 88),Z3260,Z3260⟩,Z5260⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5670 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1393 u75 75),(R Z6500 u88 88),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7127 u88 88),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3651⟩,⟨⟨(R u71 Z326 71),(R Z5834 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1723,(R Z6718 u68 68),Z1723,Z1723⟩,⟨(R u116 Z2645 116),(R Z7269 u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4510⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z6114 u18 18),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1928,(R (R Z6807 u68 68) u88 88),Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R (R Z7515 u18 18) u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z5101 u84 84)⟩,⟨⟨Z1023,(R (R Z6310 u28 28) u80 80),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6926,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3321,(R Z7741 u28 28),Z3321,Z3321⟩,Z5292⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5707 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z6544 u28 28),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2431,Z7157,Z2431,Z2431⟩,Z3823⟩,⟨⟨(R u7 Z342 7),(R Z5956 u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1760,(R Z6739 u68 68),Z1760,Z1760⟩,⟨Z2731,(R Z7356 u28 28),Z2731,Z2731⟩,(R Z4756 u84 84)⟩,⟨⟨(R u71 Z745 71),Z6168,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1976 u118 118),(R (R Z6831 u68 68) u88 88),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7578 u28 28) u88 88),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z5151 u84 84)⟩,⟨⟨Z1108,(R (R Z6358 u18 18) u88 88),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6985 u88 88),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3382,Z7776,Z3382,Z3382⟩,(R Z5450 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5745 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1601 u93 93),Z6604,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2482,(R (R (R Z7204 u18 18) u75 75) u88 88),Z2482,Z2482⟩,Z4018⟩,⟨⟨(R u26 Z456 26),(R (R Z5990 u28 28) u68 68),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1819,(R (R Z6758 u68 68) u75 75),Z1819,Z1819⟩,⟨Z2838,(R Z7417 u80 80),Z2838,Z2838⟩,Z4839⟩,⟨⟨(R u65 Z851 65),(R Z6206 u75 75),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2016 71),(R Z6856 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),Z7613,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R Z5188 u60 60) u84 84) u117 117)⟩,⟨⟨(R u7 Z1148 7),Z6402,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7046 u75 75),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3443,Z5592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5609,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1172 71),(R Z6412 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2286 108),(R Z7070 u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3470⟩,⟨⟨(R Z268 u14 14),Z5762,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1606,Z6618,Z1606,Z1606⟩,⟨(R u108 Z2497 108),(R (R Z7210 u18 18) u75 75),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u78 Z484 78),(R Z6000 u68 68),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1845,(R Z6766 u68 68),Z1845,Z1845⟩,⟨(R Z2850 u56 56),(R (R Z7437 u80 80) u88 88),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4847 u60 60)⟩,⟨⟨Z897,(R Z6216 u75 75),Z897,Z897⟩,⟨(R u71 Z2023 71),(R Z6863 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3230,(R Z7644 u28 28),Z3230,Z3230⟩,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5648 u60 60) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1361,(R Z6456 u28 28),Z1361,Z1361⟩,⟨Z2346,Z7101,Z2346,Z2346⟩,Z3548⟩,⟨⟨(R u7 Z314 7),(R Z5819 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1689 65),Z6670,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2590 116),(R (R Z7251 u28 28) u75 75),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4364 u60 60)⟩,⟨⟨(R u29 Z618 29),Z6068,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1897,(R (R Z6788 u68 68) u80 80),Z1897,Z1897⟩,⟨(R u121 Z2952 121),(R (R Z7491 u18 18) u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4899 u60 60) u117 117)⟩,⟨⟨Z940,Z6270,Z940,Z940⟩,⟨(R u120 Z2073 120),Z6895,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3293 126),(R Z7707 u88 88),(R u126 Z3293 126),(R u126 Z3293 126)⟩,Z5267⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5685 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6512 u88 88),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7132 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3668⟩,⟨⟨(R u71 Z331 71),(R Z5845 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1735,(R Z6724 u68 68),Z1735,Z1735⟩,⟨Z2665,(R Z7284 u75 75),Z2665,Z2665⟩,(R Z4540 u117 117)⟩,⟨⟨Z705,(R Z6128 u88 88),Z705,Z705⟩,⟨Z1951,(R Z6812 u68 68),Z1951,Z1951⟩,⟨(R u57 Z3029 57),(R (R Z7525 u18 18) u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z5127 u84 84)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z6324 u80 80),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R (R Z2157 u44 44) u58 58) u170 170),(R Z6946 u18 18),(R (R (R Z2157 u44 44) u58 58) u170 170),(R (R (R Z2157 u44 44) u58 58) u170 170)⟩,⟨Z3352,(R Z7748 u28 28),Z3352,Z3352⟩,(R Z5305 u60 60)⟩⟩,⟨⟨⟨Z160,Z5716,Z160,Z160⟩,⟨(R u29 Z1557 29),(R Z6560 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u107 Z2439 107),(R Z7180 u75 75),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3895⟩,⟨⟨Z387,(R Z5966 u68 68),Z387,Z387⟩,⟨Z1765,(R Z6745 u68 68),Z1765,Z1765⟩,⟨(R (R Z2744 u61 61) u181 181),Z7377,(R (R Z2744 u61 61) u181 181),(R (R Z2744 u61 61) u181 181)⟩,(R Z4767 u84 84)⟩,⟨⟨(R Z779 u14 14),(R (R Z6180 u18 18) u75 75),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u7 Z1987 7),(R (R Z6839 u28 28) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨(R Z1127 u118 118),(R Z6368 u18 18),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 Z2226 107),(R Z6998 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3390,Z7809,Z3390,Z3390⟩,(R Z5471 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5613 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1187,Z6420,Z1187,Z1187⟩,⟨Z2299,(R Z7076 u80 80),Z2299,Z2299⟩,Z3498⟩,⟨⟨(R u78 Z284 78),Z5767,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1633,Z6630,Z1633,Z1633⟩,⟨(R u57 Z2518 57),(R Z7220 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4171 u84 84)⟩,⟨⟨(R Z518 u43 43),(R Z6008 u68 68),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u116 Z1850 116),(R Z6773 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 Z2859 120),(R (R Z7446 u28 28) u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4853⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6232 u75 75),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2035,(R Z6869 u68 68),Z2035,Z2035⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7651 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,Z5248⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5655,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1374,Z6472,Z1374,Z1374⟩,⟨(R u62 Z2356 62),(R Z7108 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3633⟩,⟨⟨(R u71 Z318 71),(R Z5824 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1698 65),Z6706,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z7258 u75 75),Z2613,Z2613⟩,(R Z4464 u60 60)⟩,⟨⟨(R u78 Z632 78),Z6092,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1919,(R (R Z6794 u18 18) u68 68),Z1919,Z1919⟩,⟨(R u121 Z2956 121),(R (R Z7501 u18 18) u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z5068 u84 84)⟩,⟨⟨(R Z964 u84 84),Z6292,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2089 57),(R Z6904 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7731 u88 88),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,Z5272⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5694 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1445 u84 84),(R Z6524 u88 88),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2404,Z7146,Z2404,Z2404⟩,Z3691⟩,⟨⟨(R u7 Z335 7),(R Z5855 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1746,(R Z6730 u68 68),Z1746,Z1746⟩,⟨(R u116 Z2700 116),(R Z7313 u18 18),(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R Z4642 u60 60)⟩,⟨⟨(R u7 Z714 7),Z6136,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1961,(R (R Z6818 u68 68) u88 88),Z1961,Z1961⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7533 u18 18),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z5132 u84 84)⟩,⟨⟨Z1079,(R Z6340 u80 80),Z1079,Z1079⟩,⟨(R (R (R Z2162 u44 44) u58 58) u170 170),(R Z6960 u88 88),(R (R (R Z2162 u44 44) u58 58) u170 170),(R (R (R Z2162 u44 44) u58 58) u170 170)⟩,⟨Z3359,(R Z7754 u28 28),Z3359,Z3359⟩,Z5431⟩⟩,⟨⟨⟨Z164,(R Z5730 u60 60),Z164,Z164⟩,⟨Z1585,Z6574,Z1585,Z1585⟩,⟨Z2451,(R (R (R Z7188 u18 18) u75 75) u80 80),Z2451,Z2451⟩,Z3943⟩,⟨⟨(R u1 Z402 1),(R (R Z5974 u18 18) u68 68),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1789 u43 43),(R (R (R Z6750 u18 18) u68 68) u75 75),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 Z2781 62),(R (R (R Z7401 u18 18) u28 28) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4801⟩,⟨⟨Z811,(R (R Z6190 u75 75) u88 88),Z811,Z811⟩,⟨(R u7 Z1995 7),(R (R Z6843 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3195 126),(R Z7596 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z5176 u60 60) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z6376 u18 18),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z7038 u75 75) u80 80),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3422,Z7834,Z3422,Z3422⟩,Z5493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5627,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1206 u56 56),Z6428,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2316 u61 61) u173 173),(R Z7089 u18 18),(R (R Z2316 u61 61) u173 173),(R (R Z2316 u61 61) u173 173)⟩,Z3505⟩,⟨⟨(R u78 Z290 78),Z5773,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1655 u80 80),Z6642,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2548 121),(R Z7232 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4212⟩,⟨⟨Z548,(R Z6020 u68 68),Z548,Z548⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6780 u68 68) u80 80),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7455 u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4866 u60 60)⟩,⟨⟨Z919,Z6248,Z919,Z919⟩,⟨(R Z2053 u56 56),(R Z6882 u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3257,(R (R Z7690 u28 28) u88 88),Z3257,Z3257⟩,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5664,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1390 u75 75),(R (R Z6494 u28 28) u88 88),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 Z2377 126),(R Z7121 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645⟩,⟨⟨(R u71 Z322 71),(R Z5830 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1706,(R Z6715 u68 68),Z1706,Z1706⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7265 u75 75),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4494⟩,⟨⟨(R u78 Z686 78),Z6108,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1923 u117 117),(R (R Z6800 u18 18) u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2960 121),(R (R (R Z7512 u18 18) u28 28) u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z5089 u84 84)⟩,⟨⟨Z969,(R Z6304 u80 80),Z969,Z969⟩,⟨(R u121 Z2115 121),(R Z6910 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z7736 u28 28),Z3318,Z3318⟩,Z5287⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5700 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157),(R Z6536 u28 28),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R Z2427 u43 43),Z7152,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3754⟩,⟨⟨(R u7 Z339 7),(R Z5868 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1757,(R Z6735 u68 68),Z1757,Z1757⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7347 u88 88),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z4707⟩,⟨⟨(R u7 Z722 7),Z6152,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1971 u118 118),(R Z6824 u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3057 121),(R Z7568 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z5142 u84 84)⟩,⟨⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R Z6352 u18 18),(R (R (R Z1098 u18 18) u30 30) u150 150),(R (R (R Z1098 u18 18) u30 30) u150 150)⟩,⟨(R u108 Z2175 108),Z6965,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3376,(R Z7762 u28 28),Z3376,Z3376⟩,(R Z5441 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5737,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1597,Z6592,Z1597,Z1597⟩,⟨(R (R (R Z2477 u44 44) u64 64) u176 176),(R (R Z7196 u75 75) u80 80),(R (R (R Z2477 u44 44) u64 64) u176 176),(R (R (R Z2477 u44 44) u64 64) u176 176)⟩,Z4002⟩,⟨⟨(R u65 Z430 65),(R Z5984 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u107 Z1808 107),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2825,(R (R Z7413 u28 28) u80 80),Z2825,Z2825⟩,(R Z4834 u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z6200 u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2010 71),(R Z6850 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3202 126),Z7606,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z5183 u84 84) u117 117)⟩,⟨⟨(R u7 Z1143 7),(R Z6384 u18 18),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z7042 u75 75) u88 88),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3428,(R (R Z5504 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5636 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6440,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2336,(R Z7096 u88 88),Z2336,Z2336⟩,Z3524⟩,⟨⟨(R u7 Z304 7),(R Z5781 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1659,Z6654,Z1659,Z1659⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u58 58) u178 178),(R (R Z7243 u75 75) u88 88),(R (R (R (R Z2582 u18 18) u52 52) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u52 52) u58 58) u178 178)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u108 Z588 108),Z6050,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1885,(R (R Z6784 u68 68) u80 80),Z1885,Z1885⟩,⟨(R u57 Z2945 57),(R Z7465 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4881 u60 60)⟩,⟨⟨Z928,Z6260,Z928,Z928⟩,⟨(R u120 Z2068 120),Z6889,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3261,(R (R Z7696 u28 28) u88 88),Z3261,Z3261⟩,Z5261⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1426,(R Z6502 u88 88),Z1426,Z1426⟩,⟨(R u126 Z2386 126),(R Z7128 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3661⟩,⟨⟨(R u71 Z327 71),(R Z5837 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1724,(R Z6719 u68 68),Z1724,Z1724⟩,⟨(R u116 Z2646 116),(R Z7271 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4514⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z6118,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1931,(R (R Z6808 u28 28) u68 68),Z1931,Z1931⟩,⟨(R u121 Z2964 121),(R (R Z7517 u18 18) u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z5115 u84 84)⟩,⟨⟨(R u29 Z1032 29),(R (R Z6312 u28 28) u80 80),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6932 u18 18) u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3322,(R Z7742 u28 28),Z3322,Z3322⟩,Z5293⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5709,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6546 u28 28),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2433 107),Z7158,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3824⟩,⟨⟨(R u7 Z343 7),(R Z5958 u68 68),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1761,(R Z6740 u68 68),Z1761,Z1761⟩,⟨Z2735,(R Z7359 u28 28),Z2735,Z2735⟩,(R Z4757 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z6172 u75 75),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1977,(R (R Z6832 u68 68) u88 88),Z1977,Z1977⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7580 u88 88),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,(R (R Z5155 u60 60) u84 84)⟩,⟨⟨Z1110,(R (R Z6360 u18 18) u88 88),Z1110,Z1110⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6986 u88 88),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3384,Z7782,Z3384,Z3384⟩,(R Z5452 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5748 u60 60) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1602 u93 93),Z6606,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u108 Z2485 108),(R (R (R Z7205 u18 18) u28 28) u75 75),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z4022⟩,⟨⟨(R Z462 u14 14),(R (R Z5992 u28 28) u68 68),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1822,(R (R Z6759 u68 68) u75 75),Z1822,Z1822⟩,⟨Z2839,(R Z7427 u80 80),Z2839,Z2839⟩,Z4841⟩,⟨⟨(R u65 Z853 65),(R Z6208 u75 75),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),(R Z6857 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),Z7622,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z5189 u84 84) u117 117)⟩,⟨⟨(R u7 Z1149 7),Z6404,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2279 108),(R Z7047 u75 75),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3445,Z5593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5610,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1174 71),Z6414,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2287 108),(R (R Z7072 u28 28) u80 80),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3471⟩,⟨⟨(R Z269 u14 14),Z5763,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1614,Z6620,Z1614,Z1614⟩,⟨(R Z2504 u80 80),(R (R Z7212 u18 18) u75 75),(R Z2504 u80 80),(R Z2504 u80 80)⟩,(R Z4130 u84 84)⟩,⟨⟨(R Z490 u90 90),(R Z6002 u68 68),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u108 Z1846 108),(R (R Z6769 u28 28) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2856 120),(R (R Z7438 u80 80) u88 88),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4848⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6222 u75 75),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2024,(R Z6864 u68 68),Z2024,Z2024⟩,⟨Z3231,(R Z7646 u28 28),Z3231,Z3231⟩,(R Z5245 u60 60)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5649 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u155 155),Z6460,(R (R (R Z1363 u25 25) u28 28) u155 155),(R (R (R Z1363 u25 25) u28 28) u155 155)⟩,⟨Z2348,Z7102,Z2348,Z2348⟩,Z3550⟩,⟨⟨(R u7 Z315 7),(R Z5821 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u65 Z1692 65),Z6672,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R (R Z7252 u28 28) u75 75),Z2596,Z2596⟩,Z4422⟩,⟨⟨(R Z621 u14 14),Z6070,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1898,(R (R Z6790 u68 68) u80 80),Z1898,Z1898⟩,⟨(R u121 Z2953 121),(R Z7493 u18 18),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4900 u117 117)⟩,⟨⟨Z941,Z6272,Z941,Z941⟩,⟨(R u120 Z2076 120),Z6896,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3294 126),(R Z7709 u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩,Z5269⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6514 u88 88),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7136 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3670⟩,⟨⟨(R u71 Z332 71),(R (R Z5848 u60 60) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1740,(R Z6725 u68 68),Z1740,Z1740⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7291 u75 75),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4566⟩,⟨⟨(R u7 Z707 7),(R Z6130 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1952,(R Z6813 u68 68),Z1952,Z1952⟩,⟨(R u57 Z3031 57),(R (R Z7526 u18 18) u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z5128 u84 84)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6326 u80 80),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R Z2159 u44 44) u58 58) u170 170),(R (R Z6948 u18 18) u88 88),(R (R (R Z2159 u44 44) u58 58) u170 170),(R (R (R Z2159 u44 44) u58 58) u170 170)⟩,⟨Z3353,(R Z7749 u28 28),Z3353,Z3353⟩,(R (R Z5308 u60 60) u117 117)⟩⟩,⟨⟨⟨Z161,Z5725,Z161,Z161⟩,⟨Z1560,(R Z6566 u28 28),Z1560,Z1560⟩,⟨(R u107 Z2440 107),(R Z7181 u75 75),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3915⟩,⟨⟨(R u1 Z389 1),(R Z5968 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1771,(R Z6747 u68 68),Z1771,Z1771⟩,⟨(R (R Z2745 u61 61) u181 181),Z7383,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩,Z4772⟩,⟨⟨(R Z780 u14 14),(R Z6182 u75 75),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1990 7),(R (R Z6840 u28 28) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z5170 u60 60) u84 84)⟩,⟨⟨(R (R Z1128 u88 88) u118 118),(R Z6370 u18 18),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z7002,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3412,Z7818,Z3412,Z3412⟩,(R Z5486 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5615 u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1193,Z6422,Z1193,Z1193⟩,⟨Z2306,(R Z7081 u80 80),Z2306,Z2306⟩,Z3500⟩,⟨⟨(R u78 Z287 78),Z5768,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1639,Z6632,Z1639,Z1639⟩,⟨(R u57 Z2521 57),(R Z7221 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R Z4182 u60 60) u84 84)⟩,⟨⟨(R Z519 u43 43),(R Z6010 u68 68),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6776 u68 68),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u120 Z2860 120),(R (R Z7447 u28 28) u80 80),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4857 u60 60)⟩,⟨⟨(R Z915 u90 90),(R Z6236 u80 80),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2041,(R Z6871 u68 68),Z2041,Z2041⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7654,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,Z5250⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5657,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1385,Z6476,Z1385,Z1385⟩,⟨(R u62 Z2360 62),Z7110,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3635⟩,⟨⟨(R u71 Z319 71),(R Z5826 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1700 65),Z6708,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,(R Z7259 u75 75),Z2629,Z2629⟩,Z4467⟩,⟨⟨(R Z651 u93 93),Z6100,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1920 u117 117),(R (R (R Z6795 u18 18) u68 68) u88 88),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z7502 u18 18) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R Z966 u84 84),(R (R Z6294 u18 18) u80 80),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2091 57),(R (R Z6906 u75 75) u88 88),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7733 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,(R Z5275 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5696 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6530 u88 88),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2417,Z7147,Z2417,Z2417⟩,Z3696⟩,⟨⟨(R u7 Z336 7),(R (R Z5858 u60 60) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1750,(R (R Z6731 u68 68) u75 75),Z1750,Z1750⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7322 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R Z4666 u60 60)⟩,⟨⟨(R u7 Z716 7),Z6138,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1963,(R Z6821 u68 68),Z1963,Z1963⟩,⟨(R u121 Z3048 121),(R Z7541 u18 18),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z5136 u60 60) u84 84)⟩,⟨⟨Z1080,(R Z6346 u80 80),Z1080,Z1080⟩,⟨(R u108 Z2164 108),(R Z6961 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3372,(R Z7756 u28 28),Z3372,Z3372⟩,Z5435⟩⟩,⟨⟨⟨Z166,Z5731,Z166,Z166⟩,⟨Z1586,Z6576,Z1586,Z1586⟩,⟨Z2454,(R (R (R Z7192 u28 28) u75 75) u80 80),Z2454,Z2454⟩,Z3947⟩,⟨⟨(R u65 Z418 65),(R (R Z5976 u18 18) u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1790 u43 43),(R (R Z6751 u68 68) u75 75),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2789 62),(R (R Z7403 u18 18) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4805⟩,⟨⟨(R u1 Z823 1),(R (R Z6192 u75 75) u88 88),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R (R Z6845 u28 28) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3198 126),Z7598,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z5177 u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z6378 u18 18),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z7039 u18 18) u75 75),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3424,(R Z5497 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5630 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1207 u56 56),Z6430,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2319 u61 61) u173 173),(R Z7090 u18 18),(R (R Z2319 u61 61) u173 173),(R (R Z2319 u61 61) u173 173)⟩,Z3519⟩,⟨⟨(R u78 Z291 78),(R Z5775 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6644,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2556 u117 117),(R (R Z7240 u75 75) u88 88),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4214⟩,⟨⟨Z551,(R Z6026 u68 68),Z551,Z551⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6781 u68 68) u80 80),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7461 u80 80),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z4877⟩,⟨⟨Z922,(R Z6252 u88 88),Z922,Z922⟩,⟨(R Z2054 u56 56),(R Z6884 u75 75),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3258,(R (R Z7691 u28 28) u88 88),Z3258,Z3258⟩,(R Z5256 u60 60)⟩⟩,⟨⟨⟨Z35,Z5666,Z35,Z35⟩,⟨(R Z1391 u75 75),(R (R Z6496 u28 28) u88 88),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 Z2380 126),(R Z7122 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3647⟩,⟨⟨(R u71 Z324 71),Z5831,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1712,(R (R Z6716 u68 68) u80 80),Z1712,Z1712⟩,⟨(R u116 Z2642 116),(R Z7266 u75 75),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4498 u117 117)⟩,⟨⟨(R u78 Z695 78),(R Z6110 u80 80),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1924,(R (R Z6801 u18 18) u68 68),Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R (R Z7513 u18 18) u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨Z976,(R (R Z6306 u80 80) u88 88),Z976,Z976⟩,⟨(R u121 Z2117 121),(R Z6911 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z7738 u28 28),Z3319,Z3319⟩,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5703 u60 60) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157),(R Z6538 u28 28),(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2428 107),Z7153,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3756⟩,⟨⟨(R u7 Z340 7),(R (R Z5871 u60 60) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1758,(R (R Z6737 u68 68) u88 88),Z1758,Z1758⟩,⟨Z2723,(R Z7353 u28 28),Z2723,Z2723⟩,(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u7 Z723 7),Z6160,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1974 u118 118),(R (R (R Z6829 u28 28) u68 68) u88 88),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7572,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z5146 u60 60) u84 84)⟩,⟨⟨(R (R (R Z1101 u18 18) u30 30) u150 150),(R Z6354 u18 18),(R (R (R Z1101 u18 18) u30 30) u150 150),(R (R (R Z1101 u18 18) u30 30) u150 150)⟩,⟨(R u108 Z2177 108),Z6976,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3378,(R Z7767 u28 28),Z3378,Z3378⟩,Z5442⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5739 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1598,Z6600,Z1598,Z1598⟩,⟨(R (R (R Z2480 u44 44) u64 64) u176 176),(R (R Z7197 u75 75) u80 80),(R (R (R Z2480 u44 44) u64 64) u176 176),(R (R (R Z2480 u44 44) u64 64) u176 176)⟩,Z4006⟩,⟨⟨(R Z436 u75 75),(R (R Z5986 u68 68) u88 88),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1814,(R (R Z6756 u68 68) u75 75),Z1814,Z1814⟩,⟨Z2836,(R Z7415 u80 80),Z2836,Z2836⟩,(R Z4836 u60 60)⟩,⟨⟨(R u65 Z847 65),(R Z6202 u75 75),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2012 71),(R Z6853 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),Z7607,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z5185 u60 60) u84 84)⟩,⟨⟨(R u7 Z1145 7),(R Z6392 u18 18),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z7043 u28 28) u75 75),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3430,(R Z5505 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5641 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,Z6448,Z1341,Z1341⟩,⟨Z2342,(R Z7097 u28 28),Z2342,Z2342⟩,Z3545⟩,⟨⟨(R u7 Z305 7),(R (R Z5784 u60 60) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u1 Z1663 1),Z6656,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2584 u18 18) u52 52) u58 58) u178 178),(R (R Z7248 u28 28) u75 75),(R (R (R (R Z2584 u18 18) u52 52) u58 58) u178 178),(R (R (R (R Z2584 u18 18) u52 52) u58 58) u178 178)⟩,(R Z4248 u60 60)⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),Z6052,(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨Z1893,(R (R Z6785 u68 68) u80 80),Z1893,Z1893⟩,⟨(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185),(R Z7467 u80 80),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185)⟩,(R Z4887 u60 60)⟩,⟨⟨Z932,Z6262,Z932,Z932⟩,⟨Z2069,(R Z6890 u88 88),Z2069,Z2069⟩,⟨Z3263,(R Z7699 u88 88),Z3263,Z3263⟩,Z5262⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5681,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1427,(R Z6506 u88 88),Z1427,Z1427⟩,⟨(R u126 Z2388 126),(R Z7129 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3663⟩,⟨⟨(R u71 Z328 71),(R Z5839 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1726,(R (R Z6720 u68 68) u88 88),Z1726,Z1726⟩,⟨(R u116 Z2647 116),(R Z7273 u75 75),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4524⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z6120,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1937,(R Z6809 u68 68),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7522 u18 18) u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z5119 u84 84)⟩,⟨⟨Z1046,(R Z6316 u80 80),Z1046,Z1046⟩,⟨(R u121 Z2126 121),(R (R Z6935 u80 80) u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,(R Z7743 u28 28),Z3324,Z3324⟩,(R Z5296 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1553,(R Z6550 u28 28),Z1553,Z1553⟩,⟨(R u107 Z2434 107),Z7160,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3854⟩,⟨⟨(R u7 Z344 7),(R Z5960 u68 68),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1762,(R Z6741 u68 68),Z1762,Z1762⟩,⟨Z2738,(R Z7361 u28 28),Z2738,Z2738⟩,(R Z4762 u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R Z6174 u75 75) u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1981 7),(R (R Z6833 u68 68) u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7581 u88 88),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,(R Z5156 u84 84)⟩,⟨⟨Z1119,(R (R Z6362 u18 18) u28 28),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6994 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3385,Z7784,Z3385,Z3385⟩,Z5453⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5749 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1603 u93 93),Z6608,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u108 Z2486 108),(R (R Z7207 u18 18) u75 75),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z4026⟩,⟨⟨(R u78 Z467 78),(R Z5994 u68 68),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1825,(R (R Z6761 u68 68) u75 75),Z1825,Z1825⟩,⟨Z2842,(R Z7428 u80 80),Z2842,Z2842⟩,Z4842⟩,⟨⟨(R u65 Z854 65),(R Z6210 u75 75),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),(R Z6858 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7631,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R (R Z5192 u60 60) u84 84)⟩,⟨⟨(R u71 Z1167 71),(R Z6406 u88 88),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2280 108),(R Z7048 u75 75),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3446,(R Z5594 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29439 ok29439)
