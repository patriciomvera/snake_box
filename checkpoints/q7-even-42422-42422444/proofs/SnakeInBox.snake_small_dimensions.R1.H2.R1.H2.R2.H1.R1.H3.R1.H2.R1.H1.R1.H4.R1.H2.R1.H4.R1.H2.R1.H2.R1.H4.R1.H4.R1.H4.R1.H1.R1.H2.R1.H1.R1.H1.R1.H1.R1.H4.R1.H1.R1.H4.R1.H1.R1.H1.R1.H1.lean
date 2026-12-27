import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s35862 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506539) (lf 90117) (lf 90117)) (node (lf 6778331173) (lf 1035913684256079900) (lf 6778331173) (lf 6778331173)) (node (lf 8338874188302428700867) (lf 1080969471739166784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 7231862342004387381256) (lf 16577781959) (lf 16577781959))) (node (node (lf 106507) (lf 954857688062918700) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 8264961094718503436332) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 116556286312532) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 7674611223571009454092) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 1008911876090232839) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849705) (lf 100061330079798) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898653840) (lf 693631316683603980) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3211535) (lf 1044926384021225508) (lf 3211535) (lf 3211535))) (node (node (lf 120409073901723) (lf 1053965465221333003) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115739) (lf 8043735281518988918842) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060489179290) (lf 1103490771497566246) (lf 122060489179290) (lf 122060489179290)) (lf 3350935))) (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 819747496929968168) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 116561924366468) (lf 1080980466318344264) (lf 116561924366468) (lf 116561924366468)) (node (lf 13355992207350703931434) (lf 7305793433487435923464) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 86321394720901) (lf 94567329103916) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068262641749675245580) (lf 864785694508711980) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323533) (lf 8053882966) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 6051225691885624573972) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 112155286896647) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497287824) (lf 8265096208204882935862) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1531272257522515988) (lf 134700106776596) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326235) (lf 1044928583178731558) (lf 3326235) (lf 3326235))) (node (node (lf 86322065875085) (lf 126451891093515) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 1035930176930496570) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 1103500667773452336) (lf 14967070879) (lf 14967070879)) (lf 3440973))) (node (node (node (lf 2483134469) (lf 9060286475) (lf 2483134469) (lf 2483134469)) (node (lf 3288670247) (lf 8486367057400671240232) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852103) (lf 1080987063388209224) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175161575) (lf 6124985642184786214924) (lf 16175161575) (lf 16175161575))) (node (node (lf 385041) (lf 1035927976698888203) (lf 385041) (lf 385041)) (node (lf 1062946280693858444) (lf 1008900881242652716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966989007) (lf 1053965466160939104) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 7674728322658879438870) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10537312389) (lf 1035940071326973963) (lf 10537312389) (lf 10537312389)) (node (lf 303125) (lf 8634085132875273601078) (lf 303125) (lf 303125)) (node (lf 65427317907527) (lf 1103496267982045206) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260711) (lf 1044942877098541098) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 7084369465202851627036) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 918839883811356736) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 127556503167044) (lf 1859683) (lf 1859683)) (lf 3490135))) (node (node (node (lf 319495) (lf 954855489039663144) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 981877084455125032) (lf 128104984289417) (lf 128104984289417)) (node (lf 99740291233316286277107722) (lf 954875279242330188) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 24696987728) (lf 7305604284502109274124) (lf 24696987728) (lf 24696987728))) (node (node (lf 1695883) (lf 1053944574500093963) (lf 1695883) (lf 1695883)) (node (lf 1433767) (lf 8633913996089433210934) (lf 1433767) (lf 1433767)) (node (lf 101553310987325458780586000) (lf 134699301470216) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 1044942876024799258) (lf 3318163) (lf 3318163))) (node (node (lf 14563860617) (lf 123154631229526) (lf 14563860617) (lf 14563860617)) (node (lf 855784546461073558) (lf 864793389747929146) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272277) (lf 134705073340448) (lf 15101272277) (lf 15101272277)) (node (lf 3375413) (lf 7674737355146901635140) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 864776898415689756) (lf 2885984291) (lf 2885984291)) (node (lf 12953567408) (lf 1080969471202082880) (lf 12953567408) (lf 12953567408)) (node (lf 56631493189671) (lf 127557845344344) (lf 56631493189671) (lf 56631493189671)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 95119098552483) (lf 7084324435803647606824) (lf 95119098552483) (lf 95119098552483)) (node (lf 46734412161093) (lf 1008918473160097864) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404841) (lf 7231871349203642138632) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155211) (lf 981879282806915083) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 7527109346167288709164) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 1035944469373681748) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 7453277316283856453644) (lf 1007699) (lf 1007699))) (node (node (lf 11879456909) (lf 105559827677195) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833321) (lf 1035927976699035702) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 1103473177566429196) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 8191120070829955956772) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539944263818) (lf 123154631426144) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11585104751532957909018) (lf 102261292974138) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034775) (lf 127554489901094) (lf 53332690034775) (lf 53332690034775)) (lf 3227975))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 8855256902879259574312) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 6711590984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442827) (lf 1044942874816839688) (lf 15772442827) (lf 15772442827))) (node (node (lf 112711552868493) (lf 100064618414134) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 1008900880974020652) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 8634085152666482901082) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1108019663920054450) (lf 882786895388737556) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 9060401224) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 954863184614424630) (lf 483379) (lf 483379)) (node (lf 119311307530437) (lf 1103486372243030036) (lf 119311307530437) (lf 119311307530437)) (node (lf 3473693) (lf 7969849215037097885734) (lf 3473693) (lf 3473693))) (node (node (lf 86321998758028) (lf 128650914381835) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732417495893935570990) (lf 954868679756546112) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332689952801) (lf 1103490773108179006) (lf 53332689952801) (lf 53332689952801)) (lf 3178833))) (node (node (node (lf 10000343173) (lf 864776899422322716) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 954855485617012776) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 131948912345160) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974503) (lf 7231790286609372577804) (lf 1974503) (lf 1974503))) (node (node (lf 647179) (lf 1080963975187660854) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 94566053871660) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 128650914381924) (lf 1695947) (lf 1695947)) (node (lf 3113082) (lf 891797393312579610) (lf 3113082) (lf 3113082))) (node (node (lf 954848892909928580) (lf 116557561380948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309015) (lf 1080963973644058678) (lf 4228309015) (lf 4228309015)) (node (lf 103367511432038939215052822) (lf 765696607303057434) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195179) (lf 7969930282029413957674) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 8043600157037493141532) (lf 14966579351) (lf 14966579351)) (node (lf 12819325087) (lf 954868679890862144) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 972886379418288198) (lf 15772475619) (lf 15772475619)) (lf 3473755))) (node (node (node (lf 1368199) (lf 1035920282600914984) (lf 1368199) (lf 1368199)) (node (lf 1044928033423917192) (lf 1008898683561574440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 129206509478091) (lf 981896877006602316) (lf 129206509478091) (lf 129206509478091)) (node (lf 202317723467824) (lf 738667307118886924) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433759) (lf 102263910498362) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 7527136373262611120182) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573325) (lf 1103478674856214536) (lf 123709085573325) (lf 123709085573325)) (node (lf 3514795) (lf 909820588183601184) (lf 3514795) (lf 3514795))) (node (node (lf 118757323341960) (lf 9060679766) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220062870) (lf 954865381221662778) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 50033349713947) (lf 1103486373316771876) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506485) (lf 7969930296323065118788) (lf 3506485) (lf 3506485))) (node (node (lf 12013838499) (lf 981870486714122268) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 981890279936835648) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238163494748198) (lf 7231754255613330292744) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424613)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 774711505958748292) (lf 8264916056523206393896) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042086981) (lf 1080976068271767624) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638249640) (lf 1044926382142177288) (lf 15638249640) (lf 15638249640))) (node (node (lf 1155085) (lf 94567328940076) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 864785691287486508) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495237412451287052) (lf 1080980466855444564) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 7453340366678639755276) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 1053947874981527616) (lf 14027202705) (lf 14027202705)) (node (lf 106114751733905) (lf 7822338321638029361206) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916691) (lf 1103490769752735756) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 1044931881579446308) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 131948912345099) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 981886981401952314) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393488019486) (lf 1103496269324222506) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408201))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 8633913988392851816488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113263053914246) (lf 8053768264) (lf 113263053914246) (lf 113263053914246)) (node (lf 1062978719843958954) (lf 7674755336560062316552) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112711552966797) (lf 100064618528822) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 94566053642284) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 119854821310554) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 7674755343157132083220) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 128649974579211) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 1035927976699150390) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109332) (lf 1103496267847827476) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211553) (lf 1044943976341749798) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 131950724448368) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405495) (lf 105559827742784) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457250336) (lf 127556100513854) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391829))) (node (node (node (lf 11074117765) (lf 85769960259595) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 918826689671823400) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101460473106039078920) (lf 126451891093576) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1974447) (lf 7969660049559096819724) (lf 1974447) (lf 1974447))) (node (node (lf 81605370723245044590002182) (lf 100063611633675) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1080958476622889004) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1080992561483350122) (lf 1712209) (lf 1712209)) (node (lf 2023615) (lf 7453232287984164061210) (lf 2023615) (lf 2023615))) (node (node (lf 10256777031044682629126) (lf 116557293060180) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65425170161703) (lf 1053942376416755766) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882133) (lf 936833393143447578) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457325) (lf 7674728336952530599984) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293661) (lf 8855256896282189807644) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 8634031095177303195712) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 1103496271471706186) (lf 15772442787) (lf 15772442787)) (lf 3211615))) (node (node (node (lf 9740205138888510980100) (lf 92367030124555) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 1035920281325846568) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439491) (lf 112158239916108) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175145169) (lf 909804095509102604) (lf 16175145169) (lf 16175145169))) (node (node (lf 1187857) (lf 918839886428602432) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 8265006136212335362102) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556881) (lf 1103492968507588616) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 936856480001851424) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 119853479051275) (lf 50031738724379) (lf 50031738724379)) (node (lf 991287) (lf 102261292859450) (lf 991287) (lf 991287)) (node (lf 12765696388194831515674) (lf 1103496268921569316) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440955) (lf 1044946177512521798) (lf 3440955) (lf 3440955))) (node (node (lf 15235080355) (lf 85769960620060) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 1008911877701107776) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 7305586267904576503816) (lf 128108608643239) (lf 128108608643239)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 7084369471799921393704) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 1008922871206674504) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 58830516477995) (lf 7453277314084833198088) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 80999653353768227677749252) (lf 1080958476085461003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 123153356161110) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 1044943974596919308) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 105561169854471) (lf 1812111379) (lf 1812111379)) (node (lf 7084346957107568115856) (lf 8633995060882726027318) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 48933972369477) (lf 1103500665357533196) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195163) (lf 1044943976207532068) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305635348) (lf 9329115236) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466155454618) (lf 1035930175722520634) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025195679) (lf 1103489672657010736) (lf 123710025195679) (lf 123710025195679)) (lf 3244363))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 7822284270745919422504) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 119854821228616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177933) (lf 5534689831825006821388) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980976582794) (lf 1008906381149601846) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 954857687056285740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 1035951066443448416) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 7453250300183650320406) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704491029) (lf 8053653515) (lf 5704491029) (lf 5704491029)) (node (lf 12550824083) (lf 8634058111277509328950) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1103473178237517846) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309861) (lf 1044931881982099498) (lf 3309861) (lf 3309861))) (node (node (lf 4228112411) (lf 756690507358601244) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 105561169920064) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101313240) (lf 1103500669115629636) (lf 15101313240) (lf 15101313240)) (lf 3539285))) (node (node (node (lf 13221798021) (lf 837761898996252712) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 954855488033030184) (lf 128104447402121) (lf 128104447402121)) (node (lf 50032947060803) (lf 954875276960628812) (lf 50032947060803) (lf 50032947060803)) (node (lf 1892559) (lf 6051225687487578062860) (lf 1892559) (lf 1892559))) (node (node (lf 1433745) (lf 954865381221548043) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 837769592020877366) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 134703731400778) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162371) (lf 7305676349792728727578) (lf 3162371) (lf 3162371))) (node (node (lf 12282224791) (lf 116556286296071) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 7822284280641524072506) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 134703462531104) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211569) (lf 7969885249331675054128) (lf 3211569) (lf 3211569))) (node (node (lf 10625756967207516225552) (lf 7527136358968959959068) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362477601) (lf 1008911876090413120) (lf 4362477601) (lf 4362477601)) (node (lf 195719848542244) (lf 134705745363024) (lf 195719848542244) (lf 195719848542244)) (lf 3375457))) (node (node (node (lf 11342520453) (lf 864785690750451723) (lf 11342520453) (lf 11342520453)) (node (lf 90068884478223274941366282) (lf 819749695013699628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 1080976068808933452) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057856689) (lf 1044925282898968588) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435957261) (lf 105562176667712) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526761) (lf 8855301946572114755638) (lf 97318524526761) (lf 97318524526761)) (node (lf 1008921229322190992) (lf 134705744773128) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 972886377069330464) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 119854821228555) (lf 120407194837147) (lf 120407194837147)) (node (lf 991297) (lf 102262635036730) (lf 991297) (lf 991297)) (node (lf 122610245001371) (lf 1103475378334548006) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162431) (lf 1044953874765119568) (lf 3162431) (lf 3162431))) (node (node (lf 1351717) (lf 981870488727535644) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 105561170149440) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 936823494652723208) (lf 135805324288199) (lf 135805324288199)) (lf 3359083))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 155653) (lf 155653)) (node (lf 6778363941) (lf 1053928082765594652) (lf 6778363941) (lf 6778363941)) (node (lf 1613893) (lf 954875276826345544) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 7453223270889304653832) (lf 16577781927) (lf 16577781927))) (node (node (lf 221195) (lf 954857684640038923) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 819749696892747820) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 8634058127770183745620) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 7969759128750899150860) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1008911878707740736) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607919) (lf 981884780365283382) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 134699569905676) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 7453250307880231714852) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 123153356161031) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 8265096210403906191418) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 1103496269055787046) (lf 120410617757850) (lf 120410617757850)) (lf 3547567))) (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8264961092519480180776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 116556286296136) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 7453367386077380771848) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787525) (lf 837769595577647158) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351106279510458380) (lf 918828887084433452) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 126451891093590) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 7231817312605183361044) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 112155286896651) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827363070096) (lf 954863183272247350) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12544182333624451366932) (lf 1103472078591655956) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3375389) (lf 7453277330577507614758) (lf 3375389) (lf 3375389))) (node (node (lf 86321998758028) (lf 126453166309478) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356244535) (lf 1053944575440011322) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708908190) (lf 134705745100848) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457357))) (node (node (node (lf 4630618117) (lf 126452897726475) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 8633941009990616088616) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 123153356161096) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974507) (lf 6272559594774731063308) (lf 1974507) (lf 1974507))) (node (node (lf 647185) (lf 1035927979182309430) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 8486511174787770613804) (lf 1433647) (lf 1433647)) (node (lf 1712335) (lf 1080987063925211232) (lf 1712335) (lf 1712335)) (node (lf 1007723) (lf 1044942875756363798) (lf 1007723) (lf 1007723))) (node (node (lf 14295474325) (lf 1053954470104891403) (lf 14295474325) (lf 14295474325)) (node (lf 169328146415636) (lf 1008906380142968886) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232641372183) (lf 1103500666028621846) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 1044943976610185258) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 819740898920677404) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 8486421113790339317824) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 1103492972668338246) (lf 6913040483) (lf 6913040483)) (lf 3359067))) (node (node (node (lf 581639) (lf 92368037134376) (lf 581639) (lf 581639)) (node (lf 792726454291169416) (lf 981877085797302312) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291233317385788735498) (lf 1008918473160179788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 24696987696) (lf 7453178237092054122508) (lf 24696987696) (lf 24696987696))) (node (node (lf 1302663) (lf 1053944576715079738) (lf 1302663) (lf 1302663)) (node (lf 1564847) (lf 8855274924974350483510) (lf 1564847) (lf 1564847)) (node (lf 101553901283135817486237712) (lf 1103472077786349576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326211) (lf 1044943975536443418) (lf 3326211) (lf 3326211))) (node (node (lf 14563844233) (lf 6711590923) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974220161190) (lf 8633941019886220738618) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034163412) (lf 16443572256) (lf 15034163412) (lf 15034163412)) (node (lf 3391797) (lf 7969885260326791331908) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 918820090991411228) (lf 2886000675) (lf 2886000675)) (node (lf 1581232) (lf 105561170034752) (lf 1581232) (lf 1581232)) (node (lf 65427854647335) (lf 134705745477726) (lf 65427854647335) (lf 65427854647335)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 95119098552453) (lf 7527046293573482151976) (lf 95119098552453) (lf 95119098552453)) (node (lf 55530505183301) (lf 112156897542216) (lf 55530505183301) (lf 55530505183301)) (node (lf 16108036326) (lf 7453232278088559411208) (lf 16108036326) (lf 16108036326))) (node (node (lf 1269899) (lf 1008900880973791243) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 8043618180232095678508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104516) (lf 116556286427220) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1007667) (lf 7674638245168773726220) (lf 1007667) (lf 1007667))) (node (node (lf 14026940557) (lf 105562445217856) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 1053942375476953142) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151123) (lf 1103475376589717516) (lf 5839151123) (lf 5839151123)) (node (lf 3522835) (lf 1044928583044513828) (lf 3522835) (lf 3522835))) (node (node (lf 8043618171440365453450) (lf 126450683117579) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104751532957843482) (lf 102262635151418) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001999) (lf 1103489672254357546) (lf 53332690001999) (lf 53332690001999)) (lf 3260743))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 819747499211669544) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768226848774) (lf 126450683002952) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442795) (lf 7674737322161552801800) (lf 15772442795) (lf 15772442795))) (node (node (lf 95118293049477) (lf 100064886849590) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 94564711465004) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 1008926171352268890) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 891794094777696276) (lf 2007253) (lf 2007253))) (node (node (lf 12013756563) (lf 123151745351691) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 981884780365398070) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 1103489670777962516) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490077) (lf 1044939578295173158) (lf 3490077) (lf 3490077))) (node (node (lf 10537304204) (lf 128652189565034) (lf 10537304204) (lf 10537304204)) (node (lf 11732417495893935570974) (lf 105558888218688) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 53332287299617) (lf 1103492972131467326) (lf 53332287299617) (lf 53332287299617)) (lf 3244369))) (node (node (node (lf 11074084997) (lf 1053928081825431563) (lf 11074084997) (lf 11074084997)) (node (lf 2751766537) (lf 92365688209448) (lf 2751766537) (lf 2751766537)) (node (lf 48933166948361) (lf 8053882952) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175128783) (lf 7305577262904345001996) (lf 16175128783) (lf 16175128783))) (node (node (lf 385055) (lf 1080963975456096310) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 8634112148975479734316) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 131949449314404) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 127553683849242) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 981901273039798283) (lf 1237015) (lf 1237015)) (node (lf 3691307031) (lf 100063612010550) (lf 3691307031) (lf 3691307031)) (node (lf 1777753) (lf 1103489671180615706) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 1044953872214982698) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 8264961085922410414108) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 8265096213702441074752) (lf 12819292335) (lf 12819292335)) (node (lf 15504007363) (lf 1103503967784779846) (lf 15504007363) (lf 15504007363)) (lf 3490139))) (node (node (node (lf 1630343) (lf 1053934678895296523) (lf 1630343) (lf 1630343)) (node (lf 1044931881915957384) (lf 1080956277062664232) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 120410282221763) (lf 1008918473428697164) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177961) (lf 765688905285763084) (lf 16175177961) (lf 16175177961))) (node (node (lf 1695903) (lf 105562176553024) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 7822284278442500816950) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595533) (lf 1103486371437723656) (lf 132505178595533) (lf 132505178595533)) (node (lf 3383707) (lf 972874282441244704) (lf 3383707) (lf 3383707))) (node (node (lf 14496743560) (lf 8053768203) (lf 14496743560) (lf 14496743560)) (node (lf 9076653868811560468630) (lf 102260353335354) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002698) (lf 1103489671851704356) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522869) (lf 1044949475913236548) (lf 3522869) (lf 3522869))) (node (node (lf 15235063971) (lf 1008892084880998428) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 1008911876358930496) (lf 5033746499) (lf 5033746499)) (node (lf 1612353544697462822) (lf 7453115184498247565320) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 92370051022980) (lf 8855211866882985787432) (lf 92370051022980) (lf 92370051022980)) (node (lf 117111747289283) (lf 112158239719496) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957033582760) (lf 7453250292487068925960) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 42333143965709) (lf 1035922479140667403) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 7527136367765052981292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920055308) (lf 119854821228630) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13651140118577370775602) (lf 7674728317161321299980) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 936845489248239752) (lf 1053947873035026443) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132504104607913) (lf 918834385313693750) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569923) (lf 909804098797781004) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 7969849213937586257956) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 131950724382820) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 1008908577824047162) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913148743045081579550) (lf 1103500667370799146) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490121))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 837761897721184296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 119853479051336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 7969930263337716285448) (lf 16175177963) (lf 16175177963))) (node (node (lf 6346382602072256233604) (lf 100064886964278) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 7822338316140471222316) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 1035947769116541018) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 1044953870738587668) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190509587) (lf 131948912115723) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388643) (lf 1053942375477067830) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 134705744871444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244321) (lf 1044946175365038118) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 6346436651858344083484) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405487) (lf 1035933474257174592) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401054597152) (lf 1103490773510832196) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424597))) (node (node (node (lf 13221601413) (lf 85771236081692) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 8486421100596199784488) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 1080992560946430024) (lf 1663051) (lf 1663051)) (node (lf 1925351) (lf 8191020978444014092300) (lf 1925351) (lf 1925351))) (node (node (lf 1187979) (lf 100064887242806) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 7084387493895012302902) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 134700107522068) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577716415) (lf 1044926383350136858) (lf 16577716415) (lf 16577716415))) (node (node (lf 10256777044239291965446) (lf 116554944118795) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841255) (lf 1080963974181027894) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 134705744920602) (lf 53332287348809) (lf 53332287348809)) (node (lf 3506477) (lf 7969876242132420296752) (lf 3506477) (lf 3506477))) (node (node (lf 10625612834976808796176) (lf 819740902141902876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592305) (lf 8855392024062220468288) (lf 4362592305) (lf 4362592305)) (node (lf 1053968771877191842) (lf 134705745313866) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 92368305848360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32438613270563) (lf 1053934679835361320) (lf 32438613270563) (lf 32438613270563)) (node (lf 129207314800843) (lf 8634112166567665778764) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145137) (lf 6272631652368769122316) (lf 16175145137) (lf 16175145137))) (node (node (lf 1140957193) (lf 954868683179196480) (lf 1140957193) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 864791190724673590) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178579089) (lf 1103496267042521096) (lf 132505178579089) (lf 132505178579089)) (node (lf 3260681) (lf 972885277557686304) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 1035947767908483083) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120705079) (lf 1035930175722291258) (lf 8120705079) (lf 8120705079)) (node (lf 104576584825607806998102042) (lf 1103500666968145956) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3473723) (lf 7969930297422576746566) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 918820093944234012) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1035933474257403968) (lf 14161584323) (lf 14161584323)) (node (lf 16577798375) (lf 6272586614173472079880) (lf 16577798375) (lf 16577798375)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 819747495990444072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112163408068740) (lf 116554944118856) (lf 112163408068740) (lf 112163408068740)) (node (lf 1630370142498865226) (lf 7674638242969750470664) (lf 1630370142498865226) (lf 1630370142498865226))) (node (node (lf 81000833945388945089052676) (lf 94566053412871) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 126450683117654) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 1044946173620207628) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 105562176946240) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320616) (lf 8855355989767643299894) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 46734814781461) (lf 134705744805900) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244315) (lf 1044949473765752868) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635340) (lf 1053968763756265483) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466155389082) (lf 1053944574500438074) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321423) (lf 1103490772168654896) (lf 15101321423) (lf 15101321423)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 864783493203755048) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 123152013983816) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177901) (lf 5682263784414951669772) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046286980775231620) (lf 1008906381418037302) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 94564711579692) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 1080987063388242016) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 7674611229068567592982) (lf 2023655) (lf 2023655))) (node (node (lf 5704425477) (lf 9329115208) (lf 5704425477) (lf 5704425477)) (node (lf 837769598262853778) (lf 981884782378696758) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775720983) (lf 1103486372377247766) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162407) (lf 7969849217236121141290) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 774704904525938716) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 7822338327135587500096) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101313232) (lf 972885279906660420) (lf 15101313232) (lf 15101313232)) (lf 3359063))) (node (node (node (lf 7231862348606289805445) (lf 864783496492089384) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 92365688324136) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979623499) (lf 8265096220299510841420) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892527) (lf 6125012663782550487052) (lf 1892527) (lf 1892527))) (node (node (lf 1695889) (lf 102261292744715) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 8043618185729653817398) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 1103458883646619656) (lf 62127843418185) (lf 62127843418185)) (node (lf 3187075) (lf 7453250302382673575962) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 116557293224020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 864793388808405050) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 134703730999328) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244337) (lf 1044943977012838448) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207516209168) (lf 864776896133988380) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953567408) (lf 105559827857472) (lf 12953567408) (lf 12953567408)) (node (lf 1603336999258325028) (lf 127557308473424) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408225))) (node (node (node (lf 11342585993) (lf 864785695783780396) (lf 11342585993) (lf 11342585993)) (node (lf 90068884532267569981440010) (lf 7822239236948668891180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 1008922871206690900) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507057660081) (lf 7231889365801174908940) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731785) (lf 105562445103168) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 864791192066850870) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080978823360118928) (lf 127552476635144) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3244301) (lf 972891874627551264) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 119856096542810) (lf 102814874558611) (lf 102814874558611)) (node (lf 991273) (lf 7822338323837052616762) (lf 991273) (lf 991273)) (node (lf 120410684874907) (lf 1103478676869480486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 1044957173300052048) (lf 3244351) (lf 3244351))) (node (node (lf 6778298403) (lf 1008892086491807772) (lf 6778298403) (lf 6778298403)) (node (lf 15235342531) (lf 8634112159970596012096) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 972852292208558088) (lf 128108608413863) (lf 128108608413863)) (lf 3391851))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 6778298373) (lf 1080949680529866780) (lf 6778298373) (lf 6778298373)) (node (lf 55530236715075) (lf 112155958018120) (lf 55530236715075) (lf 55530236715075)) (node (lf 15503777959) (lf 1044925282630533128) (lf 15503777959) (lf 15503777959))) (node (node (lf 352267) (lf 954857688331354156) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 8855256905078282829868) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 981901275053113428) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 8191120057635816423436) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 1008911878976176192) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766697) (lf 1008906378532159542) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 1103472078054785036) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 7674611236765148987428) (lf 3260687) (lf 3260687))) (node (node (lf 6862900449933387776138) (lf 123154362990688) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32439015923739) (lf 8634031091878768312378) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 1103500667102363686) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162439))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 819747497869492264) (lf 100616656707747) (lf 100616656707747)) (node (lf 56630687899719) (lf 119852807929928) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726059) (lf 7674728314962298044424) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293082253) (lf 864791193073483830) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 954857684640268332) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062963875027697860) (lf 128650914381910) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859763) (lf 7305604288900155785236) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 116553870278667) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8634031089679745056822) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 1103475377126588436) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3391773) (lf 1044931881713664038) (lf 3391773) (lf 3391773))) (node (node (lf 10537353364) (lf 1080992560946429963) (lf 10537353364) (lf 10537353364)) (node (lf 34638576148527) (lf 1080966173204283450) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 127555160989744) (lf 1843297) (lf 1843297)) (lf 3490125))) (node (node (node (lf 4630814725) (lf 774704900767711243) (lf 4630814725) (lf 4630814725)) (node (lf 2751782921) (lf 864783495485456424) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964745) (lf 126450683117640) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175161551) (lf 6493920523659648335884) (lf 16175161551) (lf 16175161551))) (node (node (lf 253963) (lf 1053942377423388726) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 1008900882584829996) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1080990361923141732) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 738675003700281370) (lf 1007707) (lf 1007707))) (node (node (lf 14295408773) (lf 112158239719435) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 1035927976699265078) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 134705744887830) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326247) (lf 7674755355251759988778) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 7822239228152575868956) (lf 14966579355) (lf 14966579355)) (node (lf 12819325111) (lf 8633995066380284166208) (lf 12819325111) (lf 12819325111)) (node (lf 7181475939) (lf 1103496271203270726) (lf 7181475939) (lf 7181475939)) (lf 3391835))) (node (node (node (lf 1122439) (lf 92365687947275) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957412) (lf 1008898682219397160) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 113813212455107) (lf 112156897624140) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317723467824) (lf 7674539165976971395084) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433735) (lf 102263642062906) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 837769594302578742) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 1103473177297993736) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3416479) (lf 765702099425329184) (lf 3416479) (lf 3416479))) (node (node (lf 10067542152) (lf 126450683002891) (lf 10067542152) (lf 10067542152)) (node (lf 1107989974220161174) (lf 864793391090106426) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1794139) (lf 1103473179177041956) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 1044943978355015748) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 954848888547246108) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 981890278594658368) (lf 1597507) (lf 1597507)) (node (lf 1612353544697692230) (lf 5460866824533992112136) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3375461)))) (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 774711505958748292) (lf 774711500656181288) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042054213) (lf 1035940071326974024) (lf 55531042054213) (lf 55531042054213)) (node (lf 131957033582760) (lf 7674593206973476683784) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1400971) (lf 94567060504620) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 8264979109117012951084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12248998395249496195084) (lf 1035944470581657684) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811091) (lf 7969786150348663422988) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 1035933476472012864) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 1080963973643829302) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 1103478675124649996) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 7453277329477995986980) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539877081226) (lf 128649974808587) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11585104749883086422042) (lf 981886980059775034) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001951) (lf 1103490771766001706) (lf 53332690001951) (lf 53332690001951)) (lf 3293511))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 8264979106917989695528) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 128649974693960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 7969885227341442498568) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093893) (lf 918834388870463542) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 1035922479140896812) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 1053962166686482522) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023543) (lf 7453232284685629177876) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 6711476235) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 1008906378532274230) (lf 3959840803) (lf 3959840803)) (node (lf 119311307415701) (lf 1103490770289606676) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522845) (lf 7674728331454972461094) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 131950456012912) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 981890277923422272) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315920) (lf 1103496270666399806) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342673))) (node (node (node (lf 13221568645) (lf 85769960259591) (lf 13221568645) (lf 13221568645)) (node (lf 3288670217) (lf 92367030386728) (lf 3288670217) (lf 3288670217)) (node (lf 48933703852041) (lf 1053968763756265544) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175128751) (lf 7453151215494289850380) (lf 16175128751) (lf 16175128751))) (node (node (lf 647199) (lf 100063611633671) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 1035922480349102124) (lf 4228243499) (lf 4228243499)) (node (lf 1695943) (lf 1053968764695822438) (lf 1695943) (lf 1695943)) (node (lf 1999084) (lf 6272631660065350516762) (lf 1999084) (lf 1999084))) (node (node (lf 47832446984211) (lf 1008922871206674443) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307680295) (lf 1035927977907241014) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 1103490770692259866) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375405) (lf 7969849220534656024624) (lf 3375405) (lf 3375405))) (node (node (lf 53328528793629) (lf 819740900799725596) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819292319) (lf 954868680830386240) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 134705745281094) (lf 15504007331) (lf 15504007331)) (lf 3539291))) (node (node (node (lf 1122313) (lf 1080956278874701864) (lf 1122313) (lf 1122313)) (node (lf 1044931881915941000) (lf 92367030616104) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 129206375243971) (lf 1008918474770874444) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177937) (lf 882782497342226444) (lf 16175177937) (lf 16175177937))) (node (node (lf 1695919) (lf 105557948629003) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 864791189785149494) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 1103489669972656136) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178761) (lf 972881979022753824) (lf 3178761) (lf 3178761))) (node (node (lf 14496727176) (lf 9329115222) (lf 14496727176) (lf 14496727176)) (node (lf 532535) (lf 981886979388538938) (lf 532535) (lf 532535)) (node (lf 12765696389844703002650) (lf 1103490771363348516) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3359035) (lf 1044953873959813188) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 85768618442780) (lf 11476983971) (lf 11476983971)) (node (lf 6644392003) (lf 8634085138372831739968) (lf 6644392003) (lf 6644392003)) (node (lf 15638257891) (lf 7674476113383164837896) (lf 15638257891) (lf 15638257891)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 774711502937882664) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111747289221) (lf 116554004594760) (lf 117111747289221) (lf 117111747289221)) (node (lf 16108036264) (lf 7231916385199915925512) (lf 16108036264) (lf 16108036264))) (node (node (lf 42334217707533) (lf 1053936877918584843) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 123152013983830) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023669) (lf 7969876222341210996748) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1053947875249963072) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 918834386253217846) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569875) (lf 1103496267310956556) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 7674728330355460833316) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 9060679780) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 8634085135074296856634) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195727) (lf 134705745051690) (lf 123710025195727) (lf 123710025195727)) (lf 3162443))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447494) (lf 864783492264230952) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 126457193447558) (lf 1035947767908483144) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726093) (lf 1044949471886704648) (lf 15906726093) (lf 15906726093))) (node (node (lf 7526974222789667537028) (lf 981884783385329718) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 918828887755554860) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 1053962167626055770) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 7969741119849947774998) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704425491) (lf 131950724382792) (lf 5704425491) (lf 5704425491)) (node (lf 12282388627) (lf 100063611895862) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 127553281941524) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277089) (lf 7969930279830390702118) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 6715371533333206204444) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 1053947873035092032) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179345) (lf 891820486613844036) (lf 123710025179345) (lf 123710025179345)) (lf 3473749))) (node (node (node (lf 11074183301) (lf 774711497837576203) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 918826691014000680) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 128650914381896) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925327) (lf 1044916486805815308) (lf 1925327) (lf 1925327))) (node (node (lf 1187975) (lf 864793392096739386) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 837769591081353270) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 134701181263908) (lf 62127843434569) (lf 62127843434569)) (node (lf 1827007) (lf 6494019610548032061466) (lf 1827007) (lf 1827007))) (node (node (lf 84023517546408279781031942) (lf 1035944469373550603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 864793387868880954) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 134701180551200) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522861) (lf 1044942877501194288) (lf 3522861) (lf 3522861))) (node (node (lf 10625756950164884652048) (lf 837755300651417628) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592289) (lf 954868682172563520) (lf 4362592289) (lf 4362592289)) (node (lf 55531981545509) (lf 127556905820234) (lf 55531981545509) (lf 55531981545509)) (lf 3318163))) (node (node (node (lf 9740205152082650513412) (lf 819749699509993516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 58827831877675) (lf 1080956277599633448) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 1035940072535146572) (lf 129207314768067) (lf 129207314768067)) (node (lf 16174948529) (lf 7453223273088327909388) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731789) (lf 954868683447631936) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 8486367065097252634678) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353681) (lf 1103500665089097736) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293449) (lf 127556502716448) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 1053962166686400523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120623145) (lf 1053944574500208698) (lf 8120623145) (lf 8120623145)) (node (lf 122610245066955) (lf 134705745002532) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506491) (lf 1044949476047454278) (lf 3506491) (lf 3506491))) (node (node (lf 15235113123) (lf 954848890963263516) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 1053947873035321408) (lf 15235326147) (lf 15235326147)) (node (lf 15638257863) (lf 882780298318970888) (lf 15638257863) (lf 15638257863)) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 7527091329569755938856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 116561454579844) (lf 1035944469373550664) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630370142498865194) (lf 7969786148149640167432) (lf 1630370142498865194) (lf 1630370142498865194))) (node (node (lf 81000834017446539126980612) (lf 94567060668460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 864785693166534700) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 128649974808662) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 7969930265536739541004) (lf 2023651) (lf 2023651))) (node (node (lf 82814444134824463330082835) (lf 105561169854475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8855234388183685070992) (lf 918834387595395126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972254741) (lf 127552745070604) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 1044953871812329508) (lf 3277083) (lf 3277083))) (node (node (lf 1279038238836817932) (lf 1080990361923141643) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816283967642) (lf 1080966172667314234) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321375) (lf 1103492971191943216) (lf 15101321375) (lf 15101321375)) (lf 3375437))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 8265006128515753967656) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964805) (lf 1035951066443415624) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 666609712812425228) (lf 15906480301) (lf 15906480301))) (node (node (lf 139275) (lf 100062269456395) (lf 139275) (lf 139275)) (node (lf 1062946280693907596) (lf 94566053756972) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 123153356193888) (lf 14027448523) (lf 14027448523)) (node (lf 2023607) (lf 7969849206241004863510) (lf 2023607) (lf 2023607))) (node (node (lf 10537312403) (lf 1008918476045942860) (lf 10537312403) (lf 10537312403)) (node (lf 417829) (lf 1008906378800791606) (lf 417829) (lf 417829)) (node (lf 48934106488855) (lf 1103489670912180246) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211559) (lf 7453367404769078444074) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 774704905868115996) (lf 4228112407) (lf 4228112407)) (node (lf 12953575607) (lf 918839882871832640) (lf 12953575607) (lf 12953575607)) (node (lf 123709958062288) (lf 1103503967650562116) (lf 123709958062288) (lf 123709958062288)) (lf 3408215))) (node (node (node (lf 73735) (lf 864783491727163403) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 1035920280117755944) (lf 128104984289445) (lf 128104984289445)) (node (lf 99739700883462732043010058) (lf 8634031101774372962380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080992568866095278) (lf 6272586616372495335436) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1302667) (lf 102263910334522) (lf 1302667) (lf 1302667)) (node (lf 1433771) (lf 8264979114614571089974) (lf 1433771) (lf 1433771)) (node (lf 62128917192781) (lf 1103463281693196296) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195139) (lf 7674611231267590848538) (lf 3195139) (lf 3195139))) (node (node (lf 10134659209) (lf 116556286296075) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322647) (lf 8043645209526441345082) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 134704133701664) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260721) (lf 7969930285327948841008) (lf 3260721) (lf 3260721))) (node (node (lf 1335331) (lf 864776897073512476) (lf 1335331) (lf 1335331)) (node (lf 12953567408) (lf 1035933474257289280) (lf 12953567408) (lf 12953567408)) (node (lf 195719848296484) (lf 1103503968992739416) (lf 195719848296484) (lf 195719848296484)) (lf 3440993))) (node (node (node (lf 756683911430455428) (lf 94562832187403) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218878664867) (lf 819749695953223724) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058123378647646346) (lf 116554944135252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789224625) (lf 7305676342096147333132) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473609) (lf 981890280943468608) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 918834384642572342) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 1103463281961631756) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3326221) (lf 6494001601647080685604) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 123152013983755) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 918836585276473402) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 1103486373450989606) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277119) (lf 1044957173836922968) (lf 3277119) (lf 3277119))) (node (node (lf 3020234789) (lf 1035913683048103964) (lf 3020234789) (lf 3020234789)) (node (lf 14161633475) (lf 1035933475465379904) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 6125057697579801018376) (lf 15504007367) (lf 15504007367)) (lf 3441003))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 6862963506918730334248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042021443) (lf 981896874993221704) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076843046387410583718) (lf 6494001586253917896712) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 614411) (lf 94567328825388) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 819749698234925100) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 1008922872817385556) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 1044928581433901068) (lf 1007715) (lf 1007715))) (node (node (lf 9731940489) (lf 105562176782400) (lf 9731940489) (lf 9731940489)) (node (lf 97318390276241) (lf 100062269603894) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107603027) (lf 738667312957390860) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 7969759141945038684196) (lf 3293455) (lf 3293455))) (node (node (lf 8043492070650799079562) (lf 123153356161035) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104751532957909034) (lf 954865383637680186) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 134705745018918) (lf 1826911) (lf 1826911)) (lf 3211591))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 127004935774371) (lf 8486322021404397453352) (lf 127004935774371) (lf 127004935774371)) (node (lf 98530627489893313900199942) (lf 123151745466440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307900137643) (lf 7969876220142187741192) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112710479126669) (lf 864791188308672523) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510409228) (lf 94563771940908) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 936861435992506508) (lf 131949449314390) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 738671705165398036) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 116557561364552) (lf 12013723795) (lf 12013723795)) (node (lf 450611) (lf 8855392018564662329398) (lf 450611) (lf 450611)) (node (lf 1531272257522401300) (lf 1103478675661520916) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3440925) (lf 7453340380972290916390) (lf 3440925) (lf 3440925))) (node (node (lf 10537353356) (lf 128651921129578) (lf 10537353356) (lf 10537353356)) (node (lf 96111964126363120197550110) (lf 918839882200711232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018385) (lf 1103489673596534846) (lf 53332690018385) (lf 53332690018385)) (lf 3539277))) (node (node (node (lf 9463472261) (lf 819740903416971292) (lf 9463472261) (lf 9463472261)) (node (lf 3288670245) (lf 918826688061177896) (lf 3288670245) (lf 3288670245)) (node (lf 48933703852101) (lf 128649974808648) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175161519) (lf 7010429357724455305228) (lf 16175161519) (lf 16175161519))) (node (node (lf 385035) (lf 1053942377691824182) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 1035922479141126188) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 126451891093604) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 882790193923620890) (lf 1007675) (lf 1007675))) (node (node (lf 117108525670533) (lf 112159515148364) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309031) (lf 1053942375477182518) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038939215151126) (lf 127553416159254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162411) (lf 8191264189316566958122) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 819740899860201500) (lf 12819095703) (lf 12819095703)) (node (lf 12819325103) (lf 918839885153534016) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 1103500669249847366) (lf 7181492323) (lf 7181492323)) (lf 3440987))) (node (node (node (lf 1237127) (lf 92368305684520) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 8486511172588747358248) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120410416455883) (lf 112158239801420) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317723467824) (lf 1044919785340747788) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695879) (lf 102262634921995) (lf 1695879) (lf 1695879)) (node (lf 62126769446959) (lf 864791188845625398) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298454544) (lf 1103475376321282056) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3482023) (lf 909818389160312864) (lf 3482023) (lf 3482023))) (node (node (lf 14496743572) (lf 128649974693899) (lf 14496743572) (lf 14496743572)) (node (lf 1107986125593821334) (lf 918836583665827898) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 1103478676735262756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 1044946177378304068) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 85767678918684) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8634058116775067467840) (lf 4765294659) (lf 4765294659)) (node (lf 1612353544697692198) (lf 6272523563778688778248) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 94569275629730) (lf 8043555127638289121320) (lf 94569275629730) (lf 94569275629730)) (node (lf 55530236715013) (lf 1053954470104891464) (lf 55530236715013) (lf 55530236715013)) (node (lf 131957033582760) (lf 7969741112153366380552) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1663115) (lf 94564711235595) (lf 1663115) (lf 1663115)) (node (lf 8633913991695816810634) (lf 837764096744439852) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920104460) (lf 1053958869091172436) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811059) (lf 1044931879968833548) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 1035933474257109003) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 100063611781174) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 1103489670241091596) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 7969786163542802956324) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 131950455947364) (lf 1286173) (lf 1286173)) (node (lf 94905178124557991190806554) (lf 8634058113476532584506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12913153249393756454942) (lf 909820591472197674) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342663))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 837761896379007016) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173379) (lf 131948912230472) (lf 127007486173379) (lf 127007486173379)) (node (lf 129207851638955) (lf 1044943974328483848) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552835717) (lf 954863185889493046) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 1080958476085690412) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1080983764853358682) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 7453250299084138692628) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 126450682888203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 100062269718582) (lf 3959840787) (lf 3959840787)) (node (lf 1098997070630109380) (lf 1103492969312894996) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178785) (lf 7969876236634862157862) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 131949449314315) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 1008911876090298432) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457315872) (lf 134705745215550) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375445))) (node (node (node (lf 10000375941) (lf 85770967646236) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824421) (lf 7822338313941447966760) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039095364) (lf 1080990361923141704) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1974479) (lf 7674512144379207122956) (lf 1974479) (lf 1974479))) (node (node (lf 647215) (lf 100064618807350) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 1053936878858616876) (lf 4228243495) (lf 4228243495)) (node (lf 1827023) (lf 1080990362460094566) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 7453223280784909303834) (lf 2023647) (lf 2023647))) (node (node (lf 10256632915856606773254) (lf 1008922874092453972) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 8855491097756464660534) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 909811795379175450) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440941) (lf 7305793455477668479024) (lf 3440941) (lf 3440941))) (node (node (lf 53328528777233) (lf 8633895967397272535068) (lf 53328528777233) (lf 53328528777233)) (node (lf 7084410014100092207262) (lf 8486457142587358347328) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772442819) (lf 127556637384774) (lf 15772442819) (lf 15772442819)) (lf 3162463))) (node (node (node (lf 9740061023700435124228) (lf 92368037412904) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 8855473075661373751336) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 1035940071327170636) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177905) (lf 891789696731185164) (lf 16175177905) (lf 16175177905))) (node (node (lf 7600842271574581133446) (lf 105562444988480) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446953) (lf 8043645207327418089526) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353741) (lf 1103490769484300296) (lf 132506252353741) (lf 132506252353741)) (node (lf 3211529) (lf 891820483057057824) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 119855827943514) (lf 1269787) (lf 1269787)) (node (lf 450601) (lf 1008908577555415098) (lf 450601) (lf 450601)) (node (lf 12765696389844702937114) (lf 891802894427799588) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3391803) (lf 1044957172494745668) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 1035913683047874588) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 8855446067257749012544) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 7969624018563054534664) (lf 128108608643271) (lf 128108608643271)) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 1106053) (lf 1106053)) (node (lf 94569275629700) (lf 6863008542915004121128) (lf 94569275629700) (lf 94569275629700)) (node (lf 116561924366530) (lf 981901273039798344) (lf 116561924366530) (lf 116561924366530)) (node (lf 1925227) (lf 7305703361494888349704) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 1053936880133685292) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 864785692227010604) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 1080987063388209238) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007267) (lf 1044942875085275148) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1080969472745799744) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 8486421108292781178934) (lf 132504104607889) (lf 132504104607889)) (node (lf 981901281160872082) (lf 936825696562053132) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326231) (lf 1044942876695887908) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 8053882891) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454634) (lf 1008908579166224442) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321435) (lf 127554758336554) (lf 15101321435) (lf 15101321435)) (lf 3195211))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 7527136365566029725736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 126457663250566) (lf 1053962166686400584) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906726061) (lf 1044953869933281288) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046280383705464964) (lf 981884783653765174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 918828890037256236) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1080983765390327898) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 1044926383081701398) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509573) (lf 9060679752) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824099) (lf 981884781036519478) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070629994644) (lf 1103472078725873686) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293473) (lf 7969786166841337839658) (lf 3293473) (lf 3293473))) (node (node (lf 2080595991) (lf 756690506016423964) (lf 2080595991) (lf 2080595991)) (node (lf 12953575611) (lf 1080969471201968192) (lf 12953575611) (lf 12953575611)) (node (lf 123709958062288) (lf 1103496271069052996) (lf 123709958062288) (lf 123709958062288)) (lf 3490133))) (node (node (node (lf 13221666949) (lf 819747500218302504) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289447) (lf 954855486690852904) (lf 128104984289447) (lf 128104984289447)) (node (lf 58829174317131) (lf 131949449314376) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925295) (lf 5682272791614206427148) (lf 1925295) (lf 1925295))) (node (node (lf 1302673) (lf 864793387331960843) (lf 1302673) (lf 1302673)) (node (lf 1450159) (lf 7822257256844736544822) (lf 1450159) (lf 1450159)) (node (lf 62128917192783) (lf 134701583917098) (lf 62128917192783) (lf 62128917192783)) (node (lf 16510599358) (lf 7231889373497756303386) (lf 16510599358) (lf 16510599358))) (node (node (lf 12282159251) (lf 1053958868151468043) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 7527136375461634375738) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 134703328296992) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178801) (lf 7674737344151785357360) (lf 3178801) (lf 3178801))) (node (node (lf 10625756967207516225564) (lf 864776895194464284) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356162593) (lf 981890277923536960) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542276) (lf 1103500669920936016) (lf 195719848542276) (lf 195719848542276)) (lf 3342687))) (node (node (node (lf 9740205152083120300038) (lf 837764092583575563) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90067113590792198824411146) (lf 7084369473998944649260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 1053954471044661324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057856721) (lf 7969732107153134878732) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473613) (lf 105558888153095) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 8633941017687197483062) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898670284) (lf 1103503963624030216) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3326217) (lf 936857579513495584) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 119855828107354) (lf 102815008792731) (lf 102815008792731)) (node (lf 532521) (lf 1080966172667084858) (lf 532521) (lf 532521)) (node (lf 122610245066907) (lf 127554355683364) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522875) (lf 1044953874094030918) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 85769960734748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1080969471202197568) (lf 13624729795) (lf 13624729795)) (node (lf 15638257831) (lf 891787497707929608) (lf 15638257831) (lf 15638257831)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 7822239234749645635624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954875284410613892) (lf 1053958868151468104) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630370142498668586) (lf 1044931879700398088) (lf 1630370142498668586) (lf 1630370142498668586))) (node (node (lf 81000834017453136196747268) (lf 94566053412875) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351106279510458404) (lf 8486367059599694495788) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 131948912345174) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 1044953870201716748) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 105562445381696) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 954863182332723254) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531272257522516036) (lf 1103464382010146836) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293467) (lf 1044957170347261988) (lf 3293467) (lf 3293467))) (node (node (lf 1279039888305586188) (lf 126452897874022) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855786745484361882) (lf 102262635266106) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 1103496269726875696) (lf 14967070927) (lf 14967070927)) (lf 3391821))) (node (node (node (lf 1409392645) (lf 100064886702087) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 864783494143279144) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 1053965465221333064) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218401956012) (lf 6051198665889813790732) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 253969) (lf 100064887078966) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 981879284820557868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448519) (lf 1035951067651424352) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 1044939577221431318) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 112156897542155) (lf 14295408787) (lf 14295408787)) (node (lf 417813) (lf 8486511180285328752694) (lf 417813) (lf 417813)) (node (lf 52232641470535) (lf 1103490770423824406) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227943) (lf 7674728333653995716650) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 6863008536317934354460) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 8043699256020504772672) (lf 12953575599) (lf 12953575599)) (node (lf 15101264080) (lf 134705745264708) (lf 15101264080) (lf 15101264080)) (lf 3424599))) (node (node (node (lf 188423) (lf 864783496760524840) (lf 188423) (lf 188423)) (node (lf 128104447385737) (lf 92367030501416) (lf 128104447385737) (lf 128104447385737)) (node (lf 99740291179273090748661770) (lf 8855392030659290234956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 7231817308207136849932) (lf 1974385) (lf 1974385))) (node (node (lf 1433739) (lf 1035930175722176523) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 837769592960401462) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 1103464381204840456) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260675) (lf 1044928582373425178) (lf 3260675) (lf 3260675))) (node (node (lf 14563860629) (lf 116557561659476) (lf 14563860629) (lf 14563860629)) (node (lf 135801968320663) (lf 8265006138411358617658) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 134704670638112) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309873) (lf 1044942878440718398) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 8633941003393546321948) (lf 2617548835) (lf 2617548835)) (node (lf 1581246) (lf 1053947873035206720) (lf 1581246) (lf 1581246)) (node (lf 1892455) (lf 134705745428568) (lf 1892455) (lf 1892455)) (lf 3473761))) (node (node (node (lf 1138699) (lf 918828887084204043) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 8043600165833586163756) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 1053958868151484500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1085497268139327664) (lf 7453250294686092181516) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435957257) (lf 981890277923356683) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783081) (lf 954863182198407222) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898670224) (lf 666609718919331852) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162383) (lf 7453232293481722200100) (lf 3162383) (lf 3162383))) (node (node (lf 120409073885339) (lf 1035951066443415563) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115755) (lf 918836586618650682) (lf 34638576115755) (lf 34638576115755)) (node (lf 122060489244826) (lf 1103489671985922086) (lf 122060489244826) (lf 122060489244826)) (lf 3309887)) (node (node (lf 55528357437477) (lf 85769960849436) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 1053947873974894656) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 6493992579054663139336) (lf 15504007335) (lf 15504007335)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p35862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4c1ef83208e931d2413d4fa9811a3ea2382c5691f55034638280d0a1b7044425f80eea1b314147d5504582221c4626080ee8e07098403e46ff80ba034402e86ff0e0620ac40e86ed0e22411403750d781de435608481aaa1a71e1437647878e321e1a7ecc05d1fb142060349080a107420c0ec407780ba01da868c05d048a01bc002821aa09b413406850cf85964092866c5a903b1432e08890c88f2f20b43cb50c9811a0b44077447b811e11ea863c24500ba034437f882b0dda01cc0029026a18b0c3c07750c380ba430a827c0d1209e05423c4c0d10dfe1c0c415881d0dda1e24861c071000e109a23fc08f08fd430603482d301dd42fe22484e0a17b0d3c00750bb806e02727ecc24305ee3f6481250b7896201741f590b6a173017485bc443085142ce85980d0a16b1ea427150b38e061bc403947098e120342858c05d02a142be0ac8364a15b0e047d54fc18b523f02855c6f10f5542a614b82f0a14f0e147d550a58dfe0342851c541214314fc7d55027a04e0872409c83310261a4a84fc0fd001d427633e8320a137017411f803b00dd42661c183a6a12f1bc43ad501fa03e01da819c0fb04860b1c007474387ae0bda273c5a909cd003e02e905b0faa1d0c10d800f000a40ca82dc05d0dea1c5482d504da09a08823bec8050ef9425633e831ca06b034481a81d8a0770054068903b0db91d2e3ea874aa127079c15e478f8f021e3a848c051055a08360f3820c8e031c040684fc181a2139c7e086fea11f41c40e9508d81ae0c62845c6f10df5422608d814e84ef0e0c13b50878a1216242b65085810a09da3b7c8330edd420e8298732a10317ec21b507f82722f42834c08902120ac48344fd785a608c2374c6e90f6d1f1641987c49047209441147078e0e03423d8c8330f611d1e3a38fd705e141f61148362a0f708ac1b1476d86520e24375c6eb0ed941e626180ee8e77041c39d507784f21d26068903b0e9141d64158746a0e7207439f50718e661bc640e86f0a08301841219040a0df017c068904f02a941b641e876c8df320b437c5021a0420bca7d5c6930d923eac408502d8d2640b43f2506b9f9e176241ac8350d9141a602880b2a0cf20b43a4504da09a1cfa82fc06120bd41962058fd0a09303dc14e82f28e77022402380b28dc3011c02481a88db71cec3a186db0dc21bb43c69048a0c71c0c0685049a09201ca830c81d0f11417e0f1821ca0bb0fac2a1842ca097017c825505b80de000c0a74fc380963f0a82cc09905e21d6637c882d0eb1415e04784bd01dd415682780d0a097412c0685053903a1c42828c10107b2408a827c711209b2074381504b8e0a17bc0a7475f8dc21d7a824c00708511c36415870ca08f017c01d80fb00de407e068901f0dd91c76402871ca08b08e41188345029d40be817873aa08706dc0a75041807201ba81fc3d905e140f6415873a8e3320b438c478590561e1281dc82d0e0140e6030824107b2086c0e9873b10561cba81bc1d301a240d680f872e8313022c0c447138e2620143a05033829e01bc818c70d205f20ac376502d907a204210bc08d042d3f2e0478fcaa057017c0a750298dc21d0a3fdc8330ff5409e3a180d10dc21c1a10bc2db051d083e107801d042d0636045818ca04b078c10d418d824a0632811c2f1204303443ab901f90561bfa406c6630dcf1b9c406501d809a3ee280dc08b031940662af84df0a011d963b2876c83df07bc0f886a88dd31ba441450178d561b3280ac0a70959404e35786c0a02305c40cc500f8d821b94410476390661d8a375c6eb105f20bc364500da01216b2801c6b5084a1512418c6c90b62400c418500b8b5e40263ed86e58dca20c436450078f661482802c5ad0f62400e41987daa003050c0d24765907a1d820f5c6c903d61d9240ac8150d253ffe39387b3904a1eca7fec7cb0fc61dd27fdc7af0f8720f43e14ff98a8a1ebc3ddc83d0f753fde1cc839b066e0a327fac8250ec93fce1f08303862e0c0c0774ff183ea0b741464fef814e069a7f6c6970d993fae16d828a9fd30b641464fe78c6a11bc25245018d8216b441188250fb913de27b80db0a013f962a78fe38a0a147a7f0c01b005e10627efc399073a02340f382db05193f761db83989fb70bcc7ecc73b1faf20ac3ab477990561de27eac4411c5d17e63c585ef900a1c4a219c4330bde17e43544fd381c2039c0194fd18bba3f3e36487e903d7209441a41e983d207ac3544fcd80d613142184fcb898e11fa7e4c67f05ae3f1e26780ee89cb12c427247cf90561f3a7e2c065021a096c03e4fc380ca097c03e4fc190561ea27dfc6bb0c153ede04783f11f6d3ef603583ef08653eee25f84fe9f730194087807c9f6f125425e84769f6b12fc2184fb38d321b327d8c6c508b63ebe2b58fad8d921f0c7d5c83d105d3ea616e828e9f4f07b41454fa58d8a116c30f4fa390421f9e41987e69f430a7c7cfc6c90ea2203c41b4f9d8d323e6e31e86cc9f331a9c34f822b06cd3e5e362845b0ae13e560968186992f154464b4f938a1e14440194f9185da19a27c7c6c706560e8c1c34f8d83da0b6411b4f8b8d8a1624284856a9eff154c26c8f7e9f133e242aa8557175d3e265d5855f17b13e1e7c38b010abe2cb27c3c5550aae2c127c2cbe317e2154c5dc4f8385da0a7a7c0c4db09be31b27bfc425089d) (ReplayFast.packedGroup 6 0x1fdc3d2918f232b18d44cd86c3102d464e41187fca3230c141ee518f9282463626e848ea3170b941f051898da60e628c3c083010246160e8819a9183268435e83711181460e04380850c66262c4cd91818b8a18828bfc6370d9945f628385708e531e8c394517b80c21e34830902920c6002c10e51798bce1fc4385517780a602d21d7c383075d45d623d847f07e212b2745c0ff01e603f474551738852434e869807282ab017c2a1882d0bf205528b8c2c907ae0e9a8b7c03d087e10a48b6d0d300e145ae02380b4a2d30b5c33a9167898619728b2c63d0955458e2bb8f94a12b097484a5161869240aa8a5c10d009a452a8afc3d70366423a8aec1bd069e40aa07cc0f90086122404e515b830a0624096857ca2031bb403950f380ae4402300c5d121e517f62fe86010d5145662e986a8a2af0b5418f43fb87f60fe43545155893a1b323a4c085059a0e0c3a45153869e045c86787132055454612290cea29f12fc21c514d8cea0c7a8a5c26100f9452618f83190ce609a28a3c1df213640bc10d4eaf86823aba84ec111213907ae0f58342a28b019c0e380eea2870ac4107514186820a9a89fc6350c6144f61a5902aa277006403e51038596078c042806120c61c1c839874b220544e616b8673063944de16b80eea26b0d1c867467b8cf61b32899c2b30d9944c631d82be876b0ed4077512f85aa072c8224fc783963f1a896c5c90c6144ae32280eea25318e43665127823e056a892c0590831448e01c806ea1eb071c03390f4a243012c03e511f87e6107288ec6eb070d446e26591089f8f0b8c7e35119899610da88bd0ab09c1445683881d4a227132c21851118696410a887c329070d44360a8910b8bde1b7a884c3ef0861441e018841aa20b150c0aa50b58f2a42d2881c21b04f60d141be83cea20314b420e50ff83d2085287ed02f219d436e3788072a1a313347de50bf87ce10a285dd0cf0e26410a3e0c7c1102142e6083807ca1631bc403b50a58216127c05b509f87de107282ec63705791d1e042829703c21d1a1f9c3f507e61aa282cc2b70d99413603790312085411e01b908ea04f0b1c8134fd581ee010414e8fd4a07340a437a806ea0671e9440c43698482086a1b0c3610d420da237fc0690dfd409e08090388e8f0b143a34fd9803e427a7eac08120b13e160309026907b0184826443380d610ca41dc0fb21a120e61638fd88db7018c36d48378362411a13bc08504ed20ce07f90be89cf12d4273474385921d0a416c4b920b920ae7c48f84829f06c40a7470380d61c0a412c06b21b5206e0d890b0902b06c4819480f896642e2402c08121751ffe2268fd480e70174039406f80ba01ba03ac05d00e901c602e80708c3f1b0c30f46218d86188230ec6c30c39186e361861a8ae71b142b9456f8d8a15ba2b5c6c50ad5086e030821a813b020404e409f8102027a13cc08504f105d604181748853018c21440998102026222fc08708bd109e0318426885b018c216442b80c610aa10fc061043d088e0308222843b018410e422180c208820aac05f02a9054602f815082a7017c0a9445d810e1172230c08708c1026e040809a8ff31374245427b810a09ea231c08708c50e1e36383868ae31b142b8456d8d8a15b21c7c6c7071d0e36363838c87171b1c1c543898d8e0e223fac82510291fa641287f48f7f20943df47e3904a1fa23cfc8330f3d1c9641987248f2b20ac85246d990561b623c1c82b0f2904763c1811c8eef1e0c3bb476b8f061daa3aac7830ea91cb63c1872c8fc31f8c3f047cb8fc61f2a3e0c7e30f811ede3f187b68f4b1f8c3d247938fc61e4a395c7e30e551fde40787fe8fe3203c3fb47a3901e1e8a3f5c80f0fd51b8e41e86e28faf20f43fc47d5907a1fc23c0c7810fad1eb63c087ac8e731f5439c47d3900a1f4a39ac8050e691b7641686dc8d9320ec364481990721b2240bc8370d911a4e40d869290232064349470b902e1a4a371c8110d250476385811c802b1b8c00a46df8dbe005236ec6dd00291b6636c8014a11f03ec02e908ea1f70e0c0dc82cd074d433e03090cea087046c02f9042a10312fc8404fd780d23f5a843c6c5210d3fc60468ff09fd302347f44feb811a3faa7dac06b1f693eee0878fba88ef023c23b40bb811202ea05bc089016d08c6034823088f3023c23c447d811e11f211bc069046d08ce0348232846b01a411a4293811a0a4a145c08d05150a36046828c851f02341474fa7811a3e9a148c08d052114c6355853082b7019c0ad40b5811202d2059c089016502e604480b88a6f1aac29b45338d5614ca297c6ab0a5d14d635585349f2b022c7ca41878116061a0c2c08b0309062e045818a886b01ac21a443780d610da218c06b08613f361fb8fcca1f3043c7e14f8d80d23e3287bc2e3079d43d617190788e8f1d1c13c508fa11e01ba879c5cf006543c631a86cc8ea3203c3a8504181fa4102877c2c902020f5c17850ed8c7a1292844c1b900c20d3c844509f8062085221cc06b08714266121909ea04b414c3bd477f8faa1dfa40ec2cf00c206e484c873f2049003e1a5800e8e7f1cfc40e877a8f371e043cd414f822e053a875c02f00361072874c10d00fb019403e50e7824200ca7e2c04b1f8943961948faa95332afc1bc8a98a1c7133c86050e182ae04ba86fc1e50421437633e810d04aa)) (q (ReplayFast.packedGroup 6 0x5c493f88c704ea1bac347861ca5171b1c364876b065215840b38131117e080c1a1527f811e022401580190c6a49fa75cc45b25163ae2946c4110bad396e72b834b1cb54a2e1a4911ca5132044943c7b70a3d4a0e94183710112022c0d38846a5071b1c9418371115e20bc93387c3116e05c484388b2a50b170c2f252838ab64a0c3db92850d0a1acc28f88bf081a22aa942c55b0d8e403a941c6c7103121d61b88874a503050c0d4526f8c7249ba93fc41d095549f63f58766a4f70224046830d24a549e609881a8a4ef3a9c0c98e3ea4eb1b24396819ca4e71acc35788c2a4e309d4375526f811e022427784a8a4db023c04585970b0149ae22d856aa4d3141c2905267811e022c93052658b8a09d422d8620a4c71dac3dc52618a1a160a92fc03700dd49762c386d68bdb17b4354525b89a2496640b86e70cc139964d8898901c2034c044808b128e13f473246eb8d8e1bac1c65257811200640468029057a0afc1828212a4ab18dc7f68630a4a718ec15e525184ea0e3430e924f8fee1dca732c4dd012e3992926c8170fd6175a406c80d102d492e3fb861ca49317142ec524792e6187288ec6c72239491606e802702b5490e1d086d6a4833f141f1523f90421b0291ec4ff095148ee01380190d56052291cc03700e2422c40252378112022c0d3523589ba4742919c8090cc948c63748520a45f0b943325007a00e20d2916d1c90a3d48ae360882124531f9c37286870bb1489e451837111d1489616c81ed0465488e16981e5049e08ca52bc053016d293e52b8a4f0816292288ec275223907d60f981f50d51488635481f50739487e04282c50e0d48760f282530465486e08884fc8db301840ef86d8a433046c8275217810e12e43ca52158b4e1642909c109055602da908c1c307260612907c4cd086d48369068e1f048a3c92906c241049a3842905c5c50bb5482624284831c9145b63738826a1a745b4213442b8966110c869842aa40f181411b5205a1160262901c08d05b603ba900c117023638ea827c05f209d47fe02c8032a3fb172c35f86a88e7f1cfc1d651fb861618f48fcc0a9057909e616281e1052e09e28fbc0ed01b647d6119801d00f947ce0e0812502b5476626291d8a0ab06c482a8152a3e3070c1c982db079d0c8e15a8109016d0c6e19180d9063547be1d88331072d47b605881aaa3d713ec2dd512f87c644bc2df51e9809201f275ac3491d69479e2e185d8a3cb14142a68520a3c71f543f251e182420612392c7250fb50e2e36487770715477e286852ea3bb18cc36651db821613f28ecc3f70871475e2df85b907c644bc1ef51d58bae1f8c3fe442180ae106a20bc417003e10828e9c4df23a3205c8e7c6e70cd1473608580b6a397126c1f88418a3931edc40c51c78f46123a8e2c50d0a61470e3d887e72383175c346851ea37f143429a51ad810202148d651bd816205fc0d451bb902e1fdc31051b98fae1d328d3c2850739460e2c3857ea18b1a6c3664cd988de15f266bc7db0b5926760bf857e9337401c3e3498b86260f8a4bfc72d0d91051e0a3853492e71f5c417490f8ab6148409881aa912714342be448d891a1f2c449899b11bf1b0c40c48938c86224c36688df12fe262c4b985970d32335c2be4893891a1f343bb87c90fee1d4404080852306267466c899b0c6e224c15182e505da243c8d383dc931712343628fac92cb021c042861e92ab0bf486249418d2a1b32497c4ef0b752306328864f01de210e27a85ba891b262c4aa884311be25fc043808111821344277892f1282102424687a10f663f944b251b78ca203ba460c8df12fe23042dd466d8cda1b324c5c8430d56020404286cd0c76460c4c58893236b200c3aa9198a367050c29851ad85da0a8a8cac635202d26863a887729183020c04385870b2e25cc4b285090ae5210e4ce88df12fe021c0408085235a25cc2cb88c11282335c2c0857d0d321a7c36b89a103860b8c46f897f108601fc0438081010a195407786cd0c4a39fc08585ba99af26744608941232a188c3168cd6a36304e40ce4cd799ae20248d88660a35f1e9c8cfc7550549335e04286e519ae1b328cac99d010e020404289a19336187c40087a52365230646f897f0b2e23042be846f08ce197417186d70d2a1ab48cf89a09183237c4bf85970d3e1b5c17188c108de119c32e48c191be25fc2cb869f0dae0b8c28188c112aa021c04291af1336197430f84c30ffa1fdc2db87b30a96147c2019195094946be34c90f0918323048d7519f91be25fc2cb846f1336467c3fe88230d9a125c2db854b0d8146ce24791b189b624ba8d7c8df12fe165c286857d0d561b5c17184c90cba188c36651ad8106021c2b8850912c946ae18683e2a3530c341f051a5871a41b43914cd98d8620bc3eb919e91bf237c48783791341237e66c88df0d8e020c042918f905e0ca4836838c99b3463c8d289731182021c1db86cd0dae1aac34d895513423f744b2855b0af21ac466c900ea34f020c04283a107160edc46f51a58d8a463c04180871f5a45f480b8954a3470a141cb51a18f461f228cdc3290719463e8c7899d230618cc3eb899b0d8620ba8c7d18f233646744a086351336467e8cb898aa33b021c040918ca337262c3d38755010202148cb899b0c6e224c8ccc2030549465e04380852301463e04380811002) (q (ReplayFast.packedGroup 6 0x27b2961d2d325854c96208840d148d31ce639840b18994c8e646841118e94c8674b8e29240b00dc902531f8bba232c331529d825a4a7298ec1df059e086a8b5c10722d5083612e82a904194c6e286857ea63307148f053178d520fcc98ac5cd00654c4e1f78fb4a623156c915530f87d2120c22e530d8bea10d27f4c1ed1fd14816079920500dd26ee096857b203526de07d806e936726cc0fe8201137526ce4d98203136d0ffe047806706be0d5c0f786a907fe00ca985d30b179615445f8530b8a9a15545ea530983ca08da983c28505754c1634e86970d46095c0f7930385a608ca980c2ab25ff014c059411b8106046c0db903aa5fb007c21852fb864e3eaa97cc5070a3d4bde3d887db0b654b2e0ef92caa5eb1cf410d52f38e7a0872804d0090b654bc62bc8186a43f06c4080904ea10b42143a5921ea5df17e421652ed837e4bae2a18150a5d33d942248f749cdf06f4737409b832e026a973c08503c61b7204dc0f5013537d66fa8df9087637da972c081058e03dc384516da2da1982971c34f1029445688a806e813b0a7404e52e183be086a96fc2751f1d4b7637486c0a5b703f412182c70f2a413c376800300dd4b667b2844b1eed4b5e21f84451ed94b566e284491b654b4e22284431ef14b460f18f84a0bf0b2c82f5147847e451a967ce2f087a38a2966c63b0d994b2e11d92a6a59306c40ec52c7804a005c950c6ab083938c671884871bd93bc60bf92a086d71af41b5467781ce035433b849709f53bbe77784431de14b1688a909aa5873dd42268f76a5831e2c83085ef20c600240a84e1f9c3e384295fc4510f2620a2427c84f03a2246a764c6790c2939be16790bc9cc3398476481951cdd39860cb81911cc14af631e80b109594aee01280170c72106a95ac0e7004a4ad290cc1b724314ae644e820313294ade10185dca56b18e43198478a2e7004c0029172a567120420f52b18b86175a957c505200545be1f3916e9c3f08ec70f4efd82fe0692703c3b707c122360fe820111190dae0348067078a0cc41b54211861a08426fec0691bfa09341258efc9bfb01a40328e07048e37f2956c6b510e91f0635a87c120051f6628290030b5a1eec3ec52ab80d2019c1de8360a553084c15f50c38de61e2c22190c2a2e306cc8b852a7858e3e1236dc6db04394a9635186a703ed4a8e14992a186620e6286dd0db0f5514ce00f8025005600c47c985329fa73f4c21c529f87e211da81bc1b307aa40da94ec57720354a6e2b38174a5330ffc35442238596088a94bc4f10b754a560859293834e4a460d5812120354a3e264862907fe11e2945c8170fee186a941c7750f9615b2940c7f70f9149ce0348233005203ba938c8210fce175a922c5c50b8e31ba913c50f08354756206912d8b8a175a86cc6bd077a1b5a79fc40b0bad3cce2ac8f21881a470a28dc68d0a36176a769c1a7034a013c05b4ec188de12aa75dc5c30bae122c749c7a50fd9399604b8e5b902e1e8c24948e38b8a475430d48dd8b8a1f943eb861a8ff340cc3fc48c38b8e186a45fc63d01620af245bc561238922be02980ba9147023c046912c90db0f7442cc2e50cc50dd6099927b0c1a04cc93d886d026649ec0478089011a228c1ba88590c6e18c443382bd057e170417281f90cc6232c2ec485981c2037c32e437590b20dd44614859a4e621644578375116e22fa465c7e3101522de363823d11673f3c8f348af81be00a4118837510b21b1c047808d01163c847698f33070a22fc2e18705116e499c45790d91165228e469836f10e521b64d888cb06ea21b242cc1331146022404688dd05720c1442c48dd8266238c46e485986de2162471c1f901120064046802904260c1415e863711c613e636185c520d504ce0999226829f404c7d191e6826713e491b814f026622844298e5b1cca228491b8853065605c4749927113553a4e31a901724fd396e92280df011200a40458947012e3a4c13a89ab24da25ec0b88e5b1d73194c11b4e93811202340458e5d02e23996936897a89f3053c1958133248a023c04688a109f2499c4bd8e93128e39944d582751d713996099814f065613e4749926712f62284044808b1cca4a044294e6582e2190c7324e939d2646544d54e93914209d43638817223a1d441d083dd05ca2664101829e89f304cc450814f06561b1c922895f09f23b0475d8f3f135626c44c480e101a613fc0468e9309be24ea885c6b70b8e3eaa79fc08f011a18d431885c10b923eac35b89a29d7704cc27c898912be228449d85590c72023c0468f3f0f6a1fac3fb8ebb135618c44cc85c1081a175a75dc2751d76187279fcec10a3e10344cc4f158272214a760c08f0116140c283858312f513e609988a1029e491427c4ebb8b8e19244d14e93865609d488e83491d7513e64a3895f1312038406f80d3011200ac00c808d005224ec20c84f909b210247608f3f1d2608c414c829b1ea2093c78a4ec189b21024796834b1d81395e0ff85dc9177136c33048758b863eaa423c08f0116160241fc4df24b11bae33884fe88b31374806419b881248b20a7c13311a504de7d690868267491443a9283246e0dc442388bb251604cc93688b6826722bc41f86c7011201fc046808b02e21b24417872d0f861f5c8be86eb115a025c22c8e5d1cae06740cd8273026e04cc885814e8dd7) (ReplayFast.packedGroup 6 0x144027828d05b60b4442ac18f010e020404288e111da235c432885511fe46e246bc6c3010e0214133860911ae123247fc86504062152476c8ed1c06090c78648ed847608fc70c48e19dfe3c9c7568f231dce382c124933481930abc43f884b0d86120405e800d00020324041808701020214263847908f600c400f83f107ee15e410a88951cba3b3476b8ed9016e473419181071dba3b546f9843b049201cc37687850852235e2e391ba912b0b74146488990fe212c240863e90d721fc04380811096223c8cb88010f4a1244205887c909721fc04380810c761f7e4c8919710021f263d28491081624ca394c9a50c762252157c86b0e5222243d187df0f4e1cb44b28083010e161c3e4856f12ea238442588d712ca21fc24080830102137440b82af124a3404769810b1aa123864b2887f010602040ce81310272255c2868531116e152c49588d989ba16b2444c9650106021c2c387c90ade25d4484887e8f93259443f808701021f243d1919d11fd1ca643f80870102021431b89130d8a1ca4444897111b2080c20882a512c61242394c86b122623b431b872912ca21fc2408087010202142bc89251b1e344c47080b923b604244a5c39307c1236631b8081010a22244b8894b040646bc46c49638eaa1e9a492c96510fe05fc2cb91db233a24aa441c4111105244e81988e190fe02040438491091e136c46c896312492366043808110fe123c2688965233a24ac422c5610b7d1ca643f8087010223643948637108a1b2440b87550f4646b49a5484592ca21fc46c88e10e5218dc422892b010e020436288ed1226124420181c522c6165c4b981870822048429a894a92271e9c3aa91ad269121168ce87a70e5a1d548c391ad10891ca647088d912ca21fc42589130d8a25d42cb87289227259443f808701021b2440b872d0f46461c47fc48f125613444b385be91c325942c3887f0106021c04088ff0c6e26041578817105e1e8c3e1919d092215bc4958403082225d44b391df12ad0abe31b80830102021436286c712ea23840bf8d49055e340247fc8d912ca21fc47f8895235a1d4c3a887a526ae24268ce88d691ff23644b2858710fe020c043808111fe46b49a98909102e20bc3d187c3233a12442b7892b0806104444488830ac2477a484c6c50d8e23b4444817f10ed23fe4b2858710fe020c043874f0e9a1d4c3aa87e30f861e94364856f233a1a1c4958597111225c410185d891db020c04380851a9e189c6a448d992ca161c43f8083010e244c31b89090e9a1d4c3e187a50ade467447f88d78b2e24aa435c86b11da4d344b28083010a236448988d70c6e0ca448489a1071923664b2887f010e02048ed919d091e24ac26885b712ce18dc46c51db8f4e1e8c3aa935091b3259443f808701024674248848f125613442db856112c6236444193550ea246b2476c87f010e02048ed935d0922123c26884db0b6e1584476535da6ba021c04287a3102e188c3128d8e921302040428879233224228edd35d12ca197c43f8481125613748ed535d92ca21fc425891326ba1ca6495919d0e52461a9aec5b912cf259443f856112ce255a9a6c87f09024d340bf857f0b021a9c289839d0c4e4d662648478a69b259443f848126b224ac9a6935c91db258c9af88ec92c710444b1535f86f225729aec96526b224ac43f8083010e02044ba86c5102e20643d187cb091e45f4268895726b715842db534da69a18dc03f8083010e020404286230c4a195c32a8f451cfe3b6c8e6810b02ee005c077535992ca197c43f84810b4a13748ce87a326ae476e31291daa6af25d43628816a3b7021c04080850c4619547a291db1cfd4d3e101890890d7259443f934f125646743d087a70f461f8c3aa886aa6a34d549a8863711c14d563638816a6a3205c363887690d7259440b86870d8e21ac9a88877076e1b5c31288db8d420e5a43bc081010a236c8cc8876a6a3020404288e1112a0edc8c582a290d7259431b898111c2250c1db919110d54d3e2dc896510fe15849a7935112c5259e49880870102136c204848f0f421ecc7f2896692c7021c040892d09b6102424787a10f663f944b153539302223a9a8c54b10fe021c040841109221e843d187b30a3e1a2440b534f90fe021c040808512ae18dc441895304060a943a987a5091e4d3626885ba930318dc4c6492b90fe021c0408085130218dc445897d04060a943a987a50922102c495534b891e136c43e53498b2e22229a2c17f2635471e3508fdc92e74d144be461f8c3e1b0c4b9493fa38e205a43fc87f127e18d44c689658d8625cc4b253458b2e25c28dad1b5232d46e615291b9232d4d0e1988362928708042ec487fa686250c31b863510fd250e9a189430c7a4d1444a534785ca0f8a4a1c943268b1b0c4b99196a68702040428203054a1d3c3aa87e30bb21a1c364534189a216fa99fc2d304691e263c48001001a434a99ec6a50c0d4cee07e86daa6730f9c01e8245069601d43768785207a10a40678220a07340e41105031a06201c299bc6a706cd4cd601c915ea667449c0b65331852e43ba8b9c4c905ba18b432e46dba2e61b6a997c1df047a086a111c1e304454cb602a8148a657104490553299332214c4a38139082234aa993c10905620c7a974c44325d14b0e1ce82a91fbd1ffe9618e350ffe38da969cc1b0272)))) (q (q (ReplayFast.packedGroup 6 0x19fa4c8c0e508fe0094160808f04fe02a4077897d879225324a9c37706f229ca13ecff50f8d0396233895301623b6c0d3817904fa03940588de71dd109f6047846b08ce02c476d81a702fa3b6413e8ecf058109f623380b11db6069c0bc827d01ca432408891ed095a04c44be861f84de114c30f497d880605bc13789911dfe2e548cd87710f6625f42ad85269dff0de45b14ee985824a5c8644edda66605aa767c1e705263b3c06c8edc84fb3b6c233846b011e039405891ed04fa069a072c02301ca0a4a76ec05909fe4af213ec17d02f23ba413e82d11dba3b3a774c29301de079c18582c09dcf0de4772c36d119d3b7602a82c09db33b6404784671db602c40bc8d8f0046079c4aa82c09db705fc76ccf9d0afd3b5e21285e49dab10347f2495392a63b32768c54d0272074497b91e49d9f0a4c07280329d9b3ecc2bf4ebb86f22f32757c139200d3ab65fc836d16953a6e748896386f2258a748cbff1d130db45a84e8586f22f6a4c0c37917bd254e4c089529d030de4665491192220de44d34d49940a04e4648498188ce023c4c68d49130224bc6a84e7f990e0de45e54e7d99820de45f64e7b997a39d61bc8bea972b25cc5ca4e7386e22cf2738c371168139ae02f90549cc71b0c8dd4e5d83a2402270cd1932025384e34086e49be715642ad89f09a9f15642ad8c4a94870dec521499192e62e8a0ccc1d10331254e4a98467131a353c4c88d491be613fa705cbf91c070dc45794df38cea0b046f3c1e71b1f0b741494d6183da0b641494d518dae1aec8b94d4f803a006c14980e90309352606c80d7052600b40c24d13991e0dc45924d01824205225c2c1d1180126962ac855b0a9a30c24c8c953095a11ac20e498d872625324a9c4670152023c4c0894c8b4f254c2d385ab1ac1260616d921103860084077497d92e62e124bac6c30b8a46ea4b9c6c7231d25c619491a50339259e48383791329259609c927492c70dc457b495786f22fd24a9cd5f0b5237724a6c6cd0d2a1b5a49fc0fb222924ce0e4815a8e9306e43a44931887e4ce2496c6cb255124ae07f90c2801f0914007492588163aea489c4b5242910ae07f842a9213040481f4155837e05521d7c2cd075d23fe0de915291db0b1c84c483981fa20e244cc4d125d1225631b9306813b010404e488f80c24b92445c06125cd222696b92d890ff06ec94d487d8222425243bc1bd22c109de166827689cf040c273474382021d0a416c0631059083602c820c90d712c4987484b838a4bc204dc109260100fe01f809a900b0b849034703821a1c0a3efc0f310091f260e2929c8f3b17c49824679808e42e223ec1c522c50abe3158ff0851f0b647d3426780b2106a05ec63b0c6618e405e826701b602e405b8883003e11f2133c63b0c6618e405e847b08f2220c00f80ba817b1ca40ea80b68143028431982af132221fc0408087010a18dc44c8203054a1f243a940a1855e19e40508081010e1f7c43f40a1814202f404380811211032623d84790a1a0fc429a40c5899211ec23c803107fa267414840bd855e19e4361887f010e020406280bd09a224fa05ec0a1055e0324435828f01020214742887f09023a04133801f08f2131473e80bd1bce012c0248e730682390a133c0a1055e21ac43f848109921e7205ec0bd0002110c13380728f3b02040428e8108f200c41f883f7042a39ec73e8e73087624b4101887c851f0204042823910ee083c7394267817a020404286f70f5a139c73541d5803a007c14680ed08f1031606282af10d62252062c87f090200c49ac40a1855e032433c887f09021e74425863f018a042c2dd81070212036433c884b10fe12040438081010a075405082671e8e3d1477485a9111646d44be426781b219e47f4828d051e079c13341d5817a00040438085115e02ec00e8051051a3d1c7818f3d1c263d1477488770892436c27340c58cf2212c43f8481016e014402380b9031e1b0c05e8001018a021c040808511123d1c7818e1310ee3ba403786f30e6a07542d4893e9113120405b801d112921560bf85808f3b0abc064867910fe120442a80db021611ec23c8031003e0fc41fe857f10961ca405d81a10a6a21fc24080bb042a1e7242ac87f090221ac52b80b9016e007400f805110aa11f423c80ed097a0a343ce488382fe21e62bf86a707391e7643f80850f3a21e47848f050b763b942d4897d0822253243cc879125a10244a948798406220a43bc20103fa223a3cec083010e020404284911dae1e743d3817f20da1d54432887690d7212c33cc87f010e0204042867890cb020c042919a90ab007c02791bf08f91ca606c80db051a00c423c40c9855e21fc0438081010a032433cc729131a080c15287530f4a1244205893081930abc04080850d86032433c885503f21b248cf886a90ab02140438f03010239fc43f884b0902215405d804f1d5d2156043808501063b6c0408e7f03423aba33cc0c9055e2224425808701023fa443280d9051a0a3c00e81e704ce19e40848e9a84cf020c043808104ce398c73a839310f1099e43f84810106021c08380bb10aa3b4476788ed11fe19ac133485583420e4c42a4865855e212c0648889010e020443289098cd63a6a470c4cf11af0b740774879810e02047488e891ce20f841eb934f10f121967f4887f090202e405b801d008e) (ReplayFast.packedGroup 6 0x4e8e101820114214d6e9ad847ba72211ea9d0cff5273f1a3c1a15363a6c60e5a9cec6bf0b9a1aa2987d30f17e14e6e02781090165039e0738be886e70dcc8075399873a0e6416d828c86e720ac1b98f86a72f0dc41bd8a24a72b050c29a53939f461b02507c203141d4e4605e938f8d5644a29c6c6a5072d4e2e41a91a59fea1f8c1a191a50bb54d6e05e850d0afe06049ad86ab05470a8c36644218a1a10828ebc56123ad0a8e1db82a2a30b025c8c2535ba6fe4d6a9c4c36d150d4d6e9ad84530d8620bc3eb864926fb230c663535b817a4df41bc935b26ff114c8c3535b8d862ec49bf935b17d54dfe41a88230abe404c3248bf2a6fb02f4361850d06f24df4210c52f238a0fc4210537d906a208c2a590130c924aa49be535b89de4d6a861d37f08f200c4012801f0ac2430a9bfc4bd26b5469620181310a6942e635f93169c17152c2984aeb8a1a039602c80550a6902f607280bd2552382c5758bd49c1702f495491a4873f0cc41cf494d86120b0205ec0bd0c924aa40728e0b217225346668b51196a170c35b86c50a0e4bea4a6c0e51c164aa44b140e5817a2534072937ea70f4a1c8965385881a4754943d2870fd911ee327847aa707141c9c0c5051925282610182011411382e05e938101ca253495484531c1525361db88db099219444a6847e81cb18e40725381817a4dfe264847aa6fb0dc457a53619e8a32c29aec41124594d262ac840d0a3d4ad62068d6aa48b141c916518186e22a02731c4112385344e1d88bc184564d2219fc33f1f5527665f4837714c52536018828c8f43156c59e449186f228fa05ec453129a18ec05e92a926f20a8c1db8d130922461c6454491a6ba29ec1b98a94817b253431c863b08a64aa49bc82a3076e031405e936112c631dc66487a1159d02f64a6863b0c7203149bc82a3076e02f45e0863908a627644ff849113e5276631c84531cc62764248c6c30921031606288829cc74aa47014bc18c9218ec2298bc1137a2b34441826f1db52f06954863b0e530de49ba42a38c724ad431d808f11b61324328872901dd067e1379180817b063c4a692a90c9218e405e80a10c76114c151819f248a398c13788db076e4d5c5e042a3a552461c5418371159107561db88da833f025c09c86c325ca114c40b881912ca1d443d1872b02de123c0cf857f10f206bc08183fd04de3fa40ea84791db60a8c1528149095e4b2c720537b86f22a727ebc01d1fad4de60c083c90afe4dde34f86d6a6eb0dc453b537386f2274a74dc7f10bc92536229894d26e64aa474d50b9a55242e29b9d2a91c154dc619386b70dc5382e9b891871c154dc68c383791d594dbe1b88b20a6db1afc1b3457b8af61aa29b5c30307c54da61bc8a76a6cf0b741cb53658d4e0e7a180c315060203ba9b1cfe926854d864e7836d13bd1e8620880970f412f0658a836d17814d7e02880baa6bb4d5c75d535986f22772248c411103220d44ba87a50fc6124414d932aa533141429047a787fa4a623d0c13909221e843d387b30e5a14948d8850302de15fa9abc20309f14d4e20893518b8a1b0c926534f864e0d0a9a6c4c901dd4d2e19883b107314d2635f93429ff73fec99cd19f17a94cd693e83428d231fb43f7876b0f6e1a441a1533385ca0aea488c37912214c3e1b68b42947b0dec51e496786f2259a348c6910a494c1e08580b4a60b1564628530189a216da97bcbc725e30db458e4a4386f2290a974c26d22d60b02973c37714a927661bc89d897870de45e14a3786f628da972c515030615fa492c4d9124925361db894ca5b312f423c52d78ed21dac3db86c90d121492954c3c5253b1af436b529b998e4a2e1bc8bf2a42b0de45e052078aa2157461651c9a392149a8fcc5051d5d476e2829006a377136480451b988223f8a8d7c33123f946b60bf8ecca34b0db41bc8b28a33f0db4594496786ee29a2488c36d13a5039e1b68b3a81cb039448880e7011e236c1e4864f12cd236e46d86d6a32714247d5518fa18a0e728b1c377137125f61cb81c3030d259e17191629223119c072808f08a625f44a683c7076e458c4888967230f1b0c2e2928aa2c725548fc80ee9fff3ffc8f25161892a12f4297850f0a1a11fa8a9cba3140605c465a4a2986e20dec514511588fe12f425650e1827e4382873ce031d59254e4a98bfea187023c297853107e2439a85cce031991051e20a8146a1330dc45a44ee79dce425648d837111493ff67fe838ca0ab0b441494cd78f8a335a81fcc0106ee29d2819c01f04253fee1bc8aeb86e22baa701c3791c053fc61b88aee9e8b0de45f2490f8a0a1fd2073c02501ce11fa30fc8210f62243a072c0e50c3e3d127d3c5251e8f1edc3f64f4589920b74149803108fd325e2ad8c969aa30d940e08125030d2f3e1bc8bce931b0edc6a8461f931a187a793c37917ed187e30f8f269c3338644614f3d89a21982793cd51076e0f1474d4f2383a2067a786c7b70a493c262e1924c9e0b47242924f0389be402277fc7fb1dd320243304edb8b8e398a76cc4df0cc1250e2e2894287870f0c1b2498d89922632767c5550abe30526f3c50722fa3fec28f4b9586b205924c8c05908392636072808f08fe00944c689911bce25524c8c0e5131a2644156847f003e0a04109802504fe023c5ca80ef1bcf0f2436b86a107312e56279811304be)) (q (ReplayFast.packedGroup 6 0x510c6548a87157a2afc35c85090fea1f1c91093cca7633fdc9e093baa44305bc8004e71826e0cc49858ca9921e17143618137064a1a9c9c54b2d8a6a06a424d80c8826f04dc59693b1198247bc7384b2d995204dc48793b123de46041018b2d1f46152c655c14327c132a609b890f244232ac6548c990a12507c5a186b925f5507e8f793b0a5f7171497d4f978d863e5aa06c6a30a1e4eda9d8c13726c62bc298ac5cb26294ebe2e682270c0d4e262098534826f4e2409b93c706e20de49b18af6a71304dc9e39345a6ae4d8c3944fada872421a73fc103216904de9e393631f5a243c09b816f268904de3628565026e4e241018abd0a1239fa09bc68d0b8a04dc65253898d8a159441a941f287a4fba9a2cfad0d8a0e7413793450b8a13e41018a87281a2af29a2cacf275e2d427d6d3451fba0edc7d68396a68b4d8c48780e7244305fc1cc86ab0a1a4d1436992209f5b0e4c1ef4af38c7212b2487d3c71f5a243c1bc837126c62bca7d6c90f197a3324756c6c31d5a3fdc0b7817f19623eb48438ca09d5b33243618cbd10321f2c9c48cb11d5a4eaca098ca0a71305fc9d58eaca6eb40b48f3532ba85a3e0a988c26f248d3fc61bc8ff0a6174e24550519f8dca20bc27c88090fae198c14b9430a10b32dc8948c689d130b148424137a78a39fc2e28137196939fe41a881928761f2c8438b3a921f4f1c4878e7f1d120de46608c99233e4d8c5a1519f8a0a171436186b925f53a265f88a9b17da511c5ec490fa6160de4985919f121e3a242a6836d26c62cd2744d363278a20643db80e70a0e1484098836d2872507a487d30b02fe4eac744919f02fe4eac36185c5106a1f8c9888203157a243c543531182fe4eac985919f26560db458e88d3119e4ec435394290b054c2e8cf930b26c64c449ba53878a0a4e1a988c20326224d5c3598af6a617467c5f18bff2616141436185c5245a206441a84110f9650ec5e38afb06624eac9d8816f210e2fa2a24c64f0b45467ea248379233d4ec60bf93b0a33f320464786c3233e05bc0bf81371909467e9d5919ea8932f545e48a9517a2511e98586b104063e8e3608fa32491507e5a88b35283e2ceaa22c6b9064e2042608c411081a30428d0d1a10915510e0bf8ff6a7a300b49e854418dc61f94924543f815a06aaa14c17f08d650a2a1ec3272876140c8d24a0f8402283a9d7c203064e4ebaa1dc3270d721fd2487c3270d72243aa1cc16f034950de3c987ec8a8b16242a254358a9a46e2a19c4dd201150c62e2861ca85f080c152942da8564922a14d429279548869109398a8571d543f75429828202b40d45427828e104c9e55425919619a2774c7e71dd1508e2069244995b1b143618caca843137c7998ee8a497205c2e2924aa83f421c3e588dea76350749ed9399073a0e6401182db07924ec2a0ec59f08ce1602a0dc4c90f4e11faa0cd2810c35505e2928f472259505610191e6a82705bc843526182fe4982a08c45b230d379e22d848a833f116c20892f91bce1ed40b787f7033e0e72a07c36d163d503619385090d723eaaa03d399073a00b4a03540b8f861f92a04c3fb0871501e018851703e950167a385dca70f10449c353c182ee4f0227ec0eb09f9500e176880ca7d73eb49f554018f8615b2802c40909b2156480292f8a7ff137426c8bb68ccb137433253fd88b6230a9fdc2ed0cc54fe62818582900f1f5440353f787420f7a7fbc3b71fed4fd62638478a5bb0dc458f4fe58d624b747f253f388123f929f8c13103494fbe1b68be2a38f15ac8e38570a7db0de457353eb8a0e15b28f7d1ef1fd21af49874ca98d8a1b0c65453e98d0a48b29f3c26f01220a92641c6c50d86320a9f2c37115fd4f8e5a18559161d4f761bd8371143d288e1b88a22a7af2f2c2af8ba896432c842ae8b04a78728649e1836d06de291250cc37906f60dc450c523d8982119c2524a3986f20dec51c4ecf8112023c06980e1247931ee63d89a51d9e4f5a9ecd3cb072d0a1e01181f7050e03ba63dcc7b27ba4f629f0c1a527bf47cc0b34c7b98f6321c2ab8c18a7bb15442ae8c2682d3019c0328168a7b7022c0149398a7b3310c2a78c98a7af32042a98c2299af421c2c48cd6a38f05bc8e353d587320e6c04693caa38f161c8e353d3811602341cd53d182f64e629e7c0db0b454f3655f908715794f2e19b833900654f26045808903513fde1cd808d1fed471e8e393baa78f0edc1ef53c58d8a1b0c65a4be78d8a1b0c5f353c394560ddc57d5115a22a12aa7fbc3b71fee0b741cd4b2d8d621acc59653c1899e168a9dfc0ed0b454ef61cb82af0d514eee1db86d69f2f20bc3e18f96a773050c0d5507b8d7e41ea987c3b126852bc6987837106f22bc29dbc607276b133421853b382de15c29d8cfef01dd4ebe41a88171fea1d441a182a524f3024493c53ad82de4eae19883c507314ea613793a786620f141cb53a584063f429c8c7b3101549163629244a6c70cc41e286bd26c5430e26e8097091d263695b88cb1f211c9e04b8d0688f70ec41ef41d5931a075205ec0bd08f50a8e362900e817b02f435582a30a1a15fc89490c2854702f4286857f03021aac1518726a6b71a2c1a14727817a4d149ad93910d564aa496686490a1a15fc0b78963199231dc5018bff19822b3c6668b51040646142e18327234a1c9a9c5c2032715) (q (ReplayFast.packedGroup 6 0xedc1f0830b1fed1ba65858af716a22ce459986b10aae2d1c2b08b25118a528c2748b190d821ba49f948c58aae1ac446388c5293a0f041df86c112ae208458c87b127e5528e46388c522d2524ca50c11107c545a68b483da968f2bdc59c88c7118a527c5a383dea93f166c2dc549d8d761b5c1ed865b0b3a41125a3c3c12926043c76e441980ae106259ccb510b7e2ccc358854b0ac22c94585923f0f6216ec2cb8b3925f210345a3549b8ac214c2a4cc6c70dc946de32791b695ef2bdc1bc8b50a92f119c2be549587be524e1e083bf01dd52461df948f85ae0f82a46c5610b71522e2cb85baa9130bfc1ed548783a216baa42c05300ae068aa41c089011e12aaa40c8891c6d51fe2b18166a8fb055c1b3547184a20d9a7a6c6bf04564eda083c107016d3bb6a388bd49dd73bac7a683d91dd951ee11281f6a8f31c6437746038c061aa2a3bc5070a494f8e35f8606960b2c149f154758a1a144480d547382864f220bdc03302f64f52a38cbb90a9e2f8aa37c37906f628d2a36c4d918a151ae13a8972a8d309d414f47c78f8e15442ae8baa9e77050c45b4f37811602341ce4f0f8282016a783c08f1e753a360e583989d073a0c79b8e8d05363c3a741cf07052e0a747414f079cee0a64783546781a6037c18c539982fa4e62a32c2d105154236074908c8523079c14854638386406a79dc3f100652e0e79d8b6f0aba2e0a79dc55b1e752c8608b8150960b2c842af8b04a8c313bc8e6545f8a8648627abce1b1ea210fc7ab545da7ea160a9c0d1ef27023212a2dc1790afd2c1657f8b050ab62c3aa2cc6bf288e1aa2a2bc379146951564998164a8a70ca488e545194be0ddc5f14a3b86f20dec51d4f3b8abe2da2789cf4d1e260a5c79d544f82521aa2a23c333288d429602990a4a89b2ac456285591571512e0e4816aa88f0cd4019544385c208ca96dc06125b5510626c85b2a87b05e40d2542d947a2f52a15c0b1095150a63538362a84f503c1bc836d27c74f8c594540fa7ae2ee45ea855917e14f5e9eb855d0ab62eba775c3d307aa3baa3c4c0630f1128f61bb8a5892cf259c51e8bf0a7cf078c3a453db89b64742988c4d926214ec607780a525254e6628a857ea62310242ac8f68876b0ecc1da52f1814a0c2c15e52078a2611e213ed3c704f932ae2068c5684fb03142a5827d06624f6c09b93a711be4c42232c4a922ea11947e5427d84fa03142a5813719561aac366814327ce14da655ccab0aba15441b88b0099571f1c9788557281d31fe9038c1f0aae31fa3e3cba90aae2f22394c4970d99145e206935084fb03142a5827d113a228428b8cab0e521a9c297451795722af42a78ab084fb031409b854b0f8e4e6428b86a7064a1a6c97d86cd01ce080c25091ef0b72069c0d5858702de04c42b6827d0685145e09b93990a2e4f6c46f8ead12ad4e6609b93458a9616fa3e3ccab0d4e0c94298852f0a2e04c420187290f8e26aa655d3b1273103169a280c526c632aaa0fc37115f950768f981a4a7a309bc9e8540782fe160a9f3c49d0b7d4f462298620a79b080c56653c18406080450a5399826e4f6c46f839726230b749889398a7630f241e383c5026e4f6c28b939992ae16fa9a2c1370ac2031299cc5c50c354c46011828c818b4f1c0629363268a258a748c6b1201d0abe20882ae818b03149e383310d4e04dc97d8e912672039c9ab85070b8a1b0c9228835081a2a9ca1d8a78a5f7165c4ce52f186da2bfa940c20315a14216a00882e9caf50ac1534ca98b8a080c193944091bf0f240bb8398855f10346094287881a395a0cfc411050d03169e382af018a47bc36288df0b8a20d4654819f178e4bc498893a6995347bc3628c8118c250ec7cb93ad1651237e647935d18ed0a1e2068c06818b031424082870d2a42148f793c7018a4f1435e86ad11be2b3c97d8a8691bf03149e2882f0f86120434a90850d7a04dc9ed820311be05bc0bb857108a64a042018ead0a2e32a2940c8170fd648b49058c8e91bf04dc9ed839927320f1c1e486d300460a964ab85ba850f031409b93d127b60a1c15782a5157249142068ab0854b1b1441787c3102e1d448f7813727b6080c152816f02ee15b42c392a90dae0f1c2dd89570a2f3b9448d42a5818a04dc9ed839927320e747f79407078e0f24011826f24061b2c4ab82a50122132425442af818a4f1465a8c85157e324c46f8817040614143db87510a42039c09893a727ce06aa143cff7076e4eec1f08177072e166c7f482d1055e0a34011803103ce0a1c4ab851708fe029c9de86cb095147be2838509190142169e28cb5210a467c55f4ead878e4d9a654c957094e029c2dd859b01dd255e27884e901dd031609b93db02fe165c1cc939926f221541e38023018a3fbca0e80ee8e531a9ca134137826e1ca465e8371167a47bc73a4729826e1ca466493c712ad1ca69e38728965b0dc4597490f86e22cda394d3630e5204dc70147299d5a04de65481370d424ec4394813706622bc2394c1370e52243c9408b2d06621a849d88962a5031ca409b833116a239c69e3836d17fd2cb6353817f16591f1e101933524151ca609b86a10e52510c9d84729921e1f1c2e286c3026e0cc419286a727161ca2654c1370d4e05fc4878b2d933a160c2cf8143165915be30d92810add1f1e48785c50d8604dc19883251ce2) (ReplayFast.packedGroup 6 0x26caa94c04b0426079c10786cb0cf23f1415e55278cfa1852a89c8c707c140b681685d6aa2336fc02c94f8aa0b5414a8883e31f8a0984a935505aa26541435584170a9604c463d95010b7e127c0d55527868235d2a89d5272a2636faa93d51100f63f0c1a095131ad55496611952386f22ea2a90c44b089a36daa8fc1df2a3b0b1c10e551b983204e44f555198bea182aa8bc3411fa15456376806eaa271474a8755118a9604c40b6550f8d565414640550d893e105a8bbc49f22ed542e07f8b24aa131aaca83cc23027227c2a82c6ab2a070de43e355018d56320409c89f6a9ff27ec09c8c86a9fb13d42df54fb8d5631eaa7cc6ab213d3c5609886ab27923c544af456f88b615ba1c6c32904ea0e32a7bc39508fa4ef2a7ac30705812c861728b20a65709d499554f387fa15d423f54f1877a46425e0c3c5178153be2c193190af953b61d08386a9d7470c91f54e985020e72883c01d220d539e02780ba9ea711247a95425a84a177285cc46f10a93a360e28e8c9e4b511c85c4e1f9e4a387c7024f259e4a090c11f8f109e4b3c041248f249be3017402f80631be13f561eb82c91fa9425ea648249212d4386286833103064382a72c3bd07b5140635885890a01538e2b08536820f011c08354e1a3aa15749c954df80ae14ba7fccfe30a0a3fe2935c50924d55376339917282470484091857ea9b713bc25254298d3e50a276fc08501063b7aa6cc62d0519522632e84cf0dad3b1e25f84369cdb524c36b4e5f9cbe06540c88e6c9cbf397c0cb8ec69d4b3a947254ea99d523aae1de83de8773043c7da802b003e03bc03e83b929113aa6a6c83e29d473a8c0c98ea89d4b3aac0c98ea4a9b316fc08785b90392130403394d9004e006c07782ff00f93b2e0cb81951d95536649985b8a9af266410188a0a99300eca6454d5807601c2a69c7350eb9532e015841aa2ab455429685bf0b72130435594caa9a307d414554cf83860e4c8ad54cd8bee08ca84bd09705e1532e24e83e2a9930924037449d8d9a127433d94c3822213ea8aad1552985531e35986b11601531606b80eb09f5530e2b0816ca98304a40ad54bf88a615f2a55c01b295552f6017801b0c6a106aa5dc32b071152e60e28184a95f0d641ed488b8596222a3a3ce451c7e1d1c72154ab805e106a8aad155021a0f8a841c1b1210640aa99dc085058a0a5c81151558ac216fc2dc83e3203a1304355831322aa13ea979d069055607da8bdc10d05a60c82009d17b085200340098f849117222c97952c588de160a95dc5970afd4ae6170823495d30dc41bc8ae88b5f16242d7518b8962138a8a8c0590429441691586830d0241aa465c6611196175a859c40d0aba3bfe9c985dc90b30f6c42c88269dcb0e848c54b218b8a1fac3fb92c50bb1269e77f861a922f0164783490da68e4742483c2c72675233e5a6836d17f9232602e90b2917309440f28230916b0d2c8a848a9837e14ec5904711821e01940e58710914b023416c80ee90af12dc1f58426909f04944254549837e4412071c0e30a924aac467836f10de213c32194b90d56038c2a492ab119e0dbc437884f00d2019400b802310ae098c8bf8214913b1374418485781c626b407185492556233c1b7886f060a0b9445c8995257248a440488570cd1213e4d3884f113a4d5c4ca485789be24da427c9a700d20194182826303f2215a2a4c0e329723b9445c806900ce246c1b688cf06d60d9c47286a7064a1b1ca5a854b126e15244d3884f114a3c0c4d648a591ca1b1c80b863b132a227442dc5c52715215e27c8994909f019c032884e8a9322e42a48643135915261b588e5126e137c363925881c752aca5c8ee511721554358837906e20dec42b88eb01c6245c36084df22d9038e45c8ee5295652e41b8837b10ae0de40348067114a0d9c35386ab01c6050c29a92bb0d99038e45c8ee5295652e41b8837b10ae0de40348067114a0d9c35388eb06c20e841b588d510b615540718021030a22a42a485870b1215fc47e48a980d2019400b802304d209ac40fc3090429152642d86b10c121b04483890d1042209c40f84250b861dbc3f887bb0a9217a4a5490bb221d215e358806900ca005c01192ab295e215c45488b52032232418982632356085245ac0e30042161c2c493bb116a061498d54ab92d252ac1b892ab116152e603380650ac605aaa55d4ab12d152de35a9288a95f019c03294aea96b019c032816aa4bb0e8492e54b381fa01caa55c37911f14626350869f02fe46244ce484fa95e213a772d4ab2966246c35e8ee4a96752ac1bc83710d7a2292a58c62d08f152be0a18164a95b05c484354ab8da20f7aa54c3290711529e0338065294d41c607d81d320e201c2a53c13102c9529621f8f6a930b04e42934903904e1b0242cc6e710b122e64c294a5120622e2a52c3711309528e03480670d4a1a741b3490386f24aac48151018d8e0ca437146d980761b64880549d9d361c2a918d2310d814c762a1881aa58b50c40fc826f05754b0616e81f525450ebe0dc83ae91db0d2c47651498162459204ec0f701393b0631a8ec0a2171b0c88547058d8a1c12869c2d722912d1e07d92c49673017c9604b33868e4c72592c449007a01c258cc7410de624ae03780050439206e49584430bde206c008800321a52bde0419218918f0c2c17d80ee918b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c40f49b384ea492a4d0c235261209b240fc6c50d8e2e3a187c30f1d62121c727430f8912120c72642fd81fe436c8c5411b8ce6046c67c8309061a4f0c18782fd06120c3440f89b31cfe34844d08d5e93674acc40fc309061e0bf434a869b02c20d9c6f88d5506823482187c309061e47a217ec309061a4f0c4d98d3b05fa19d403486950d360d9491c81cb103d48e6355953a9be3012c76f42fd9a76046c0b082fc9a770c241878d3b1be248e473f94fb0cfa377a6f8c5bf136601a496394fb0b7e0c2418693c31be2056440fc4cf103d4b1e69d92b386120c3c91cd1e902cd34ee69d816a9dbf079410949a19342259a69dc067061a0c2408d93c302b2207c67a8e7f258e3b7c67949b39a760c34184830f00ce4f0c0ac881f01c246da4d0c6ab136626842a6942c9cff019c2df85b909da072440f4d3b86120c3473f4d059a76375a08dd54102360c2418694568237550408d95430ce6346a08dcd050612550c08d82a92a9a0a549599239091219cc6df523981fe48e2959c0ff0d5601649594d058ce6551208dd3a32a863414aa080f3052a48e42448d6b09a219cc08d5553809e05228e5c0530d56472a9d1c2e5274635d2a86c6ab2a194ace9599238aaa3091403b554b80ae0522aa1c2b10ce635d28c5c483231555063399540903f0c3c31d89552192022440f82bea8af092ca2b8c4b04022932963c6ab09da31ea76fc5ab12cd39fe34a869b2a9537c66eb85a712cd348e34d836685fb19cc67c411b8c761aac184830f258e105caa782fd083a00c401783f1042650ac0a494f900561204aa0865f023625542578cf91bb203fc27187ab0de2535403880391a45046e31d84a9055650ac1f2802f00561204aa0869b06120c3c186865f2a7e4c3c0c5811b0d2a1b5c1e693c2823706b47e381c91be239fc08d8dd91b2a3b7c6d780ff09660b3485a411b9b8a370c69f8d2d1a9a36a46c68d6d01fe12c401c82cd03c2046a73fccf319de33c46738ceb19c212cc04382cd1cfd0bf63558417258e1a6c18782fd0c76007400c8059015e0afc25484c90c5a03bcaa18d8eaa9f013403e554d8062007c4965541aa825512aa5c3672785551633a8dd8aa830c241879541087611246e68cf900fa007c9da55418612550433c95452a9336fcaa3c05329f15516268952caa8318ec268869b0d560c3c17e8dbf082e550425482bf0c5a4b1c1f884c92192107400e82932a873a3405e55418d56105c02c84a907e21072780d04f167200442134e119e02092c708553f873a070c1cb553d9502080c59e499b8a0e266c2b555378256061251fca09147d5406221843b1c5144c600e8ea7806210724b0c1d1202123c61bc88f090f70de443d494fa262207c753490586f224124a4c9490aa2156c4b04949929215544a754b989ba16ca47ac37911e9506628285510a4144c6044808d2261207e00c8029103e084a93bc45b283215aa929c0e1005610c2762c22b04d53a9e044808d24a520b6a5c882c9d4349dc7504e699cd23b140ca8ea69d4b14242b64e619cc23a92a5cc3b7060a04ca06ec0df01ba04cc1e7533d8d424cf289dc0d3227551c61988f36905b4f4c8c881328f0f20b43c3887ea8a300c4017833aa7ab1b0c284845b28761ff430d53938d62450a987c02f0a2645962c194b90af9450e9c9912c9e2b050c8f64d699a6e0a049ec4d378066060c9ea4b2f882611ac8b2494b88ce16542be489592960af205ac285112a0afc08480b4934315544d9476d8eda0de41a089b328a226cc1a0876d06e23aac8828b2e8edb35a43b683e317c51db63558c8105ca35a41a081310d2a3c543b6824f04b60594a808be3035606941ef8305012205bc8f983a1157a4c3c5c582a7134252a23b6c3411e2a35a4098876d034a54023b6ccd502de34dc5f183df07620e843b68b8a9a6f2cd48f981651a6e09541a58d649e2b3c547e4ca5f06de2cd278acd691e2a0d044d981312a0225a45f181ab034a0f7c1d883bb021205bc1d082d5171603bca5487710f66450c6b98ca10d5630c42b1840d0b76165497c8c929ad304c4a389501034a3f241a08d5507aa35a40e182d513663c544b490d71ae61aac2b193278b3616ea7e4d47102620ddcaa09501035604241e88f150d2a1a6c35586cb1f8a25a452f816d02ca093c12e856302b20d8c2dd82d51f924c9aa38d54106ee0d04a9e9543136654fc09886ab19023284a808a5f186206ac206805128e254dc221954507b2355c84f8d58aa8b1aac6cc909f1b3551c634a869b02c251c2aa1cd6707b23552aa0c36d166954fe6d083d91abd54f66ae83d91b3d54b667c952d1bb154ee2dd8562aa7316a40da81d8aa6f33841ec8ce8aa6b2f5409c89e08fbf422c3ef551188861124a885533888635b2a98c341220954be93d8132aa2354446e6552d88863732a95c36d161d54a63558562a8a344145ed4d7d9476514269dc4431b8d34e669c8d7d069634eaa87c6730c2934e61a483471a71541607f80fd1b3d4e8e6b8867d1acd3aa60ef823f043d26ce2a58131136605b2560d3a3158207f45324df389263a4c2ee49b3826226cc2a581670d56543c7548c7a936754142a581310a3a19e40d58df30b7e40746ab8dbf0a3a152c09886cb0cf254a430a81ab1be616fc80e867d1ad626cc6874df38d5604e46f989fb0aba546a4d9c1970582) (ReplayFast.packedGroup 6 0x30c1a2805d01e2031c72383591c82091403b86f70f5a139c005c7950016086a273c0db01ae035467f82c72196393c40684e6818f06d43bc80c302ae0d1402e80f101ae0f5406385750f2a391416781111c82393c29985a91c9a07641fc87330af642c2063c083018e000471d83a720e20df4246c18f0309001672985f30a72394471e80c300ba03c421f8443084a39247278e5502223914002824d07b2393486f84951c8e0f6c27b857510ba182424645f39ca6030c02e80f10f9e17cc2218e4f022238f441d8e45036a393404392170aea0b1c8c58e468f9f394c3e785a51c7a06d42c8483b8be610fc2218e491c9e395424a867109ed17ce0618e3d036a03c406d80d701aa1e242f98e4f0222432c7228e4107b252bc5d545f38b52309a2bdc239049638fc02c8ede806b01b40b280c30222393c07880db07f2442472590b708861e3c37b807729aa01c411c82451c7e00d476f8e4087f304447278e3d01e2036c06b8e4924122c9422486ed0dee1e0c3d6886b09c215942d285a90b46394a002c06d01e2036c06b8cfd1c8a044c0028e4b1d8e10c401783f902b647f41d68357058e3902002c06d0226134472283d902da017404380f119fe12dc1f5916f1c92395400286ed0de61e143c18735085a10a42ba8e4721be47cc71d8e27035e394c0ec85891cb611722bac1b305921e52002ce45049a01b4089816d01e226dca648035000a38fc2f992a71c82079412982128a670d6472382e106ae0d7c061815702b2019c1a28cfd011e132407780f11c7a15d472181ed0c5a14cca0d92a30bfe15ea2bac3d50366021416680d1206e1df40c790fb074e38ec1be81848a670b840f6862d247245ca1aec085059a418a066c6170e8d030e0ac8067068a12bc1ae8de501863944ab080cd1c9612dc8138e4d1c82023c17080ee819b12bc85e843681870d746f280c3019e12bc1a280cd1c9e12cc2588e4b1c9a44248ec8e490bbe18145928e410dda091481e8220819b0d746f280c3019e12bc0ac806719fa0eb47258533097612dc7298e4d0b6a033404785a31c821af42ba835705c21aa4077928f0c5217fc2799488875b0d1467e91091d8e10c472485df0d7e0fec01e83571c82091481c435d82c20d72066c0cd019e0d142998e471c7a0f541d6877b0de241cc41d50df86b239040ac806702c21b5471e8de51ca6437c25d84b92ab9437e72981b5048a03ec26190cb068a440c86f8e4ca1970b1c1658e452196390a881c087036a03ec03092170e0e1bb4814883aa1bf130c1718345011e03bc0888e45058e437c2ef8e550ce245cc32e8e430c2e4364881453389764c0a1aeccfd2abe393c2998e4706aa0d74ab18e4b05c6436aab1c3fb1f6955860b6810f1c9e557e25984b12abb392c8ffce4d217a4762299c533021e05b2299c53302d9409e06180cf095e111425b8e4d011e03bc16e82d71c8639140f18243103b086c81780768a6738f40ab815900ce0d1406684af1ca20f541dc8e4b096e12ec7268e53011e03bc17082dd05ae39047218e4503c60904813881d031e212c71d43b987723ed498985331ddb1f1c7764e3387e647fa3d5c06919fa53240378e3f006a079401e803307e6392217ac0630962021c08187ab087611047248e51009a452c72294cd27461e5439787572a9a137c1ec82f705ea090412382951c8238cc71f53a38362058471c47ab8206018c25880870f563914a6693a320c6550e0d981b51c8e4c0e36a8e528f57019408695431ca61eac0d981af1c8e38ec0458fc6a3170d6472047abaa86394c8a58e49021a098408183eb00c612c40439303085241843d5906323160b0c32f83212a8b1b541ef530389a2114c8a584a72412043413085df1f8601f45238e3f003a08f49818e40aa87452c9048103096216a427087ab20c255129d1d06110ae4e8caa18e52a7474e8c0d9955aa747533425883eb20c210a42ef810300c6021c3ca87010e5e1d5c3cb955d1c7e3f0caa680d901ae036c2d283d92746168c72085650482117426e82f6aabb0b94839955d07b2091c51a86d507b5557611c82591c822cccaadc6d51c8d55660438e55087639248a58e45299a38f408184b300c606d43ca9558a99b0b0c16282c71c8639040f682592999556671e85a9036a10ec7248e55229639140819554aaaf0b1c2598063020a133c2648e531c9a021c71e81b50b521e54aaac72f2a9b0f640ec554590ae550e2a185391c7255060b08e50aa2b056c71c54578bf639529d1c1e504a208ca86dc4bb21b6394a984c2591ca94b4607f8072a58f0b2472352b385ba1324316917308f200c491cd2cd05193f5e12a8fd700f926ee1a283bb076238f44dd81b1240240aa908d0431c7547a604292d08be7016467e81ad036a06cc0d881af1ca6391c71c8e3b098216d4033808b024a168c8f986d30aee0d540f485f29f0b2c6439a800f03a638e40c790df068e391c7c280850106390c71d812524213e163ca8f850dda00144db50df844220f481e80012a29436e25b84b31c9a393c0478710a17b17d472a4eb1a17a38e2427ce3b0356213a73fccfd0d9938ce12890de9c4f071c222843f088639447248e4f098216d449985a3003600bc094841b092a160a2f9c3f3006517b62f985ec9aab02940d54d3b8a6246cc8f04b8f971e389c2218f68971f10ec21f8e32903f)) (q (ReplayFast.packedGroup 6 0x40a48668a3f1c71433603e8e41038e391c1a3932e947f0e9c6f290f91c7e01f47208061035a42ec90081c3147e391a85dc07d1c8206b489e43a780fa39041d38e47038e070c71c8e3b217617bc88850bb9caa0e9c72381cb1ca6070c71e80fb219a392c3758e3b010601f47208061035a1bcc84d8e3f21760342375c4b90dd6393285dc07d1c8203a416582c7217543361d38e47038638ec0418e3d01f6072c72981c71c72480472a807d1c8206b407484bb0a864bb496d945f0bde391416586f31c86426c43e8e3e874f395403e8e41035a03ac06b82cf219a38e40e081c91c76394c71e808301f60e9c722867d07aa437439781d90b4a13fa86ec07d1c8201840d692170f2a393425d8e4b0dd70fdc98643a79c7a03ec72a807d1c8206b407580d704860f5c1d381d90b4a1baa1d3d0cd1c7238f407d81c11c76020c0e48e5300fa39041678061035a1cbc39a8795163212ec2ef83a71c95433603e8e41059e06b471e80fb001d42ee7218e4510fb0aa443e49718cea13fa1d3c4b921bd01f603e81ad12e2391412a8de5074e438c85d8e471ca61bcc39a8e3d01f60f540ec83a90b4a393c33a80eb01ae13fa4b8c9710e7f040471e43a7a1de1c341d381ad038e070c9088e392402392c0a8873f100925c64b890a987b238f24b8c9710eb61bc486e497185ca0e9c03e9103219a486472589711c7e09b42fd8f8d1c860b148545219a19a43bc386807d2206484472382c905e225c417283a700fa38fc13682971c8617dc7c65211835a071c0e181cb1c7248049758e52a1df1bb486ed0bb1bca4336984807ca17701f472a825704a6391471f904381fa53221d3c07d074e25c61298e54874f01f471f90bb12e2379401d8345220606b407e806f0dda1de438683a7051e391a1d3c1c70386484471c428f81fa0f4c1649097074e0a5414b828e92e301f4115834504aa09440ac8e3d1c7e38e44b88715208638ec0e1920f1c8e074c72549719c8a38fc1a291030efe1d7c1e68e4712e245c4998828f9c860df4147407da19a43bc06b801d00fa43728fac03b1c7d45ee07580d725fa01f2881d10310d608e406b80e923e9440e0748de51caa21ac90e83e8a1df03a488150e3839243763ce8e38a19b03a40ac886b046942ee722909d84ae395283ac083209526ee154831c8f3b052c0b2478ba212392239fc86b006210d48138e4a8e47181421a4711838e056a1f4c24b1c7d0ea607f953886a708e4268825904ae094c2fb8de51c8a3a2c71f803b06a6392c22192d10dda1bcc37a90750ef21e1438687350ebe0ea42678e3d1ca606d41d5c3d921990ea66f28e8b1c8a0b8432e861704f2390c7c69173068a393442b83ab1c720d6472383d305920ea4178837d052a0a3a1d5c0690a86410c7298e3b038a044c4524353807617dc26884cd1f7a0d4c724861708924b4437690750f0609e472191731c9a0c3c25883e908bd0d4e17084cd0cb9054e71e810300ca054c2ef8e5505ea39341a9810d1c8a0b1c1ec932f21ba1d021a9c4c9011e0b8c7e380ef1ca6070c2a18e3b010642ec90c8e43058e5374722415383be38f40d88065043e1d042f790dd02a640ac1ec854324023914729808b021a3f1a18cc31903a6391c71e81b106a639041d587410bde409c0a943ab821e019499790cf05860b1c72184c31c8a39549018261078242721a9d30905be043c71e81b12276407403e87111c92007472983e70466150c2ef83528633074c7238e3d036208e411e8247227639547208e4522960b7c0868fd700fa392486d8345003a0f9c11985df0632393c3888e530a860d4e977815286331e741ad8cfd06a61aa48a58e4907ce0d1416f90db021a38f489d81b100ca0bd421d8e4d08521e2c2f78153205626ec2a1920122f60c6472981c5098e25520e9c73f1c9e018c71e81b10966040c51f8e4106920f5486e90e30e2a414c3bf873306ba074c72181ed0756020c06882c91c8a0954435944287570674391906d23360eaa871ce3d0362018c0a9902b0a8600249008e5301a2022c0e282c91c8a043487150dd9c7a040c0d88cff0bde1cd4821927503a528fe1a481df047a0b3c10d874120e617bc831800920551cfe1a48e3d07aa06c451f8e4103be08f4167873f043525c608082c906920f540fc81b1052a0ae4877826f0eb61d5c3ae90530ef21cd482183a712e2074a51fce3d07aa0e8472a825921ba0f6c722824703f228fc15c85f7244948e61a48e38a3ef4cbc71f510390d608ca86fd1d91c9942f61c18174a16302140f192cb254e38fc11c824322423792838c1b1036640e671c903786b2391a813c54326053b7e1ac815b024e513a10ec1e1059608fc10e4073a05e01ca41bc1111c9e3f04078810d1bca38f476f8e41010a036c06c8cfd206e392c8138233046e08e441b82cd1c8e0d4c1ad9408a06f38f40868de5036201740888e4f01e2110c40d854329aa394c378835d2ab5409e01880db08713f0625884b31c9a47647254edf83620b2c0074e278a865452523c1b51c7921ae2fb8e5490bb12d47e0483b8c2e0a4a3e7c447148d17ce11c8fc300fa38fc00f85f3047a39022f9c5fb23ee10e22bdc065021a03ba273c34506b2410c71c40c7868a0df41e28e4707aa0eaa002ce530be614e472880c7087e110c0028e491c9e15842788416818f394c71e81b5207a) (q (ReplayFast.packedGroup 6 0x8cc11c909d1c8a0b141648e431c8e18ac316835906b61aa47268e391f2604b41f58e3b103637941288e3f09ce1c3c3cb8319083a117c9048e4e9037413401d87879c7e487472a4603a13a08ca2fcc0cb005e1c8a2c7c0cb05860454016858f0986133426784c91c9e392c7298e4d0c0608dc1a287210f0e38e42a185490bf2215a3c3c02d01960b0c301823719fa0494094835f06b2391c960881a8e43110caac8de48c0719642c7c0cb05860084013802d00fa03bc2c782931c860b14722886b0cba0c54119458f804e0b0c010807d01de032c017801b005a33f49e5858f0bfe08dc32e8233062a0f149638e448bff17fc301458f805e009c010801b27960df406582c3022a00b40948515025a38e423f8e3b1c9a163c2ef86051c960e643c393028b1f08dc1e292a3073d032e06082c3022a00bc00d8021004e00b403e8e41059e0b1c1658e471c8a390c065857b1bca163c1be93cb072638ec390828d2586255471f86d50cba394c57b851508fe393484d947910fd2bde67e8a3f8bda3952390ce41059e391c9818e410596390c3168e4d0c2e0b3c723858f072638ec1be80cf022a00bc2b3887f0e421e6c23183eb276a392a2c7ce41058e391403e80270586032c2bd8de5059e391c0108e3d01de28fc72782cb1c86033c060802f005a33f41498feb06160f3c19a86d51192194c7298129086a38e498e8e4a819739042648e4d099e394c0108a3f1c9e0b2c72182cf1c8e033c06582c3022a00b432a829306fa0e4c71d856710fe1c843c0858f0b5238f251fc07d0986432a464c6d10c561aa243ed1731c85217602f8061231638e241ec2d7236e03bc190848d899e4362001ce3d01e239140d8834505c201f412683d920b61dfc0638003205617bc37994c91c7e39542fb921c800706c408a800324021234847481b859a390a3a4c061020609141a390cf20e60d740d98e3c8e8b0b4443e4715848652ca381c4cd00fa0b5c2bd80190e063952389c11104c201f4032913b0cd70b5c83c46138e8a40f43c786ed0852001c03a453980fa177c29c8e4105a6095c26792728a730fdc6f285df0966040c031807d099e0b5c32e86d50c2e391c26990c901de390c04581e30e9238ea269c2cf00ce38e40de800e87ef01f41308e3d22760bd472684c703eb0b5c2bd400b801619cc722400b8bbe002c0fa82471c7d07d67e180d9243a0904720400ba99a197c71e93a30bbe12cc081806303ea38fc7e180d902c248741ec8e391c820bdc1a5875b0eae41cc00541f5a99a0b9432f8e3d05ea3934259810300c6019467e81f909a60fdc72180d9098e19ac31694f30d9e07d4160828c89a7131c04784b30206018c03e80ef1f8e0b747238e4307ae4cea1fbc085052e40821eacb39084d0e9e72a830f8bea44620a9d4571c8101f60d6807d1c820e9c7278103061e38f40a98e530392072c0e28e391c8e38ec90082cf069e020c82584d307a9054e1d38e4f1c7a16a425a810300fa390403081ad02a638e40e381c11c8e38ec167808301a21cd43894153874e393c25a83f71bca054c72580eb0a72070c723881b0c2514e603e8e4107ee379429c82c71c8a3f1471f81df1c76054c72580eb0696444411e87152052087c40dc5df086d14e671d808324020e9c72784b5020601f472081ad0696412a1fbc30f074e393c0a98e4b01d611243c5430f874e393c18784b11c9a054c7e68e4a87ab0f54841430f874e393c08185391c7a0c3c6f283f71c8e071c71c81cb1ca616a40e192011c7601f4720834b2222420c38a83d9205239147e28e3f03be08f410f43f7874e393c0818539061e37941fb8e3d00fa390403081ad059e034439a86131c72072472985a90e270f540ec461380fa39041d38e4f02060fdc0d682cf02a6392c1a7883d047245ea1fbc1531c9603ac0438e4d07ee10c2187c3a71c9e040c03e8e41061e020c00080091c7607040e18e391c8e40c48ae430f9caa38f41d38e4f0206054c725807d1c8203ac2fa8fbd1c92184c16782cb058e391c7218e45039653747298b25061e16a488b4613874e393c081853900fa39040d690c68207040c71e45398bbe054c72580eb086d054e03e8e4102a638e40e38e47059e0e9c7278e3d020614e46f284430966184c36dc2450db5184e1d38e4f02a638e471e81030966070471d8083035a01f47208061038e391c16787950f52072472985a90a72379422184e10902217432f80d10fa603ac2ef8e550b1e184c2b2856704723934464929f007a392229cc1531c7205841d38e4f02a638e471e81c91ca616a472885bd0882074e29c8c2682a70e9c72784b300fa39040d68e3d0206054c2a18e53039607147238e3b24020b3c1a7907482a70e9c7278e3d020612cc0e98e47038638ec57b807d1c820b1c72281d31c8e0e9c7278e3d0966040c40d8de500fa39047e28e3f047a0d2c0a941d3874e393c71e84b30206206c6f280d71caa3f0c0e98e3e874f39541d38de51c7a01f47208cfd147e391416381010e2528fe06b80e904c219f418e8f9b29891c4e03e8e412112394c3758a3f0106002471d81c1038638e472390bb069e1c4a844d089039238e2844c1c51c76072c723807d1c820d3c84487138e264332375c4bb0dd6392a866c07d1c820e9c6f290f923ed28fe1d38de521f238fc03e8e4100c206b406887070bde) (ReplayFast.packedGroup 6 0x38e402f80c1022a00bc0108027005a01f472784c11c7a03bc0d8810f1bca055429e8e510b6a168c2b285791c9a021c1f587010dfe1e5c01e803b08ba392471f848104cd05560688e53001e38ec0a98e4b019638e40608115209e1e24043843f1c9a39242bc8fb6824b0084013807d01e2040c07784c11c9d03460078e3b024a05541a2802d01a2390416f823719fa04b409585fe82ab0344720812505be032c71c81bf02a6392c2a1800f1c7604b409580c1022a00b467e85490e2e1e3c0aa906f010a021c0068e431c9a10b41c985df1ac208dc317835b0d510556016873f02aa06dc722412581a239040168e47024a05d439f8e4505a605540dbc5df0c0505d672381531c9604540658e39024a152438b878f20a6034472081bf0a86003c71d812b00be0304016906f06ba0034721842d05b2177c11b86bd06c903460688e45019638e40df81531c96150c060811505ae163c82780cf801e38ec017802d010a021c72180cf1c9903460658e39037e054c72585430182045439f8e3d209e00b404280871c863934068862d1b1d03460078e3b02a6392c0658e39022a0df41c98e47069e15248129170819f13243168293030611fa007c0cf01a239040658e39036e0304013807d05ae163c0ba857b001e37920bac0cb1c7206dc04181531c96017c06084af0992133c26187091c9a394c727878f07d6150c3908426819f032c71c80d11c820d2c72280cf01a239040a98e4b019638e40ba8e4704ee436c6f288151c7909de72281751c8e1cfc0658e39036e020c0a98e4b01820454813906e82eb033c39f80d11c8209dc0a98e4b019638e4010802700fa12bc25980ef1c9e043c6f292e31c79033e39f80d11c82032c71c81b702a6392c0608115005e03b417182dd1c8e390c1a78383019e09dc0ba84b70aca393432b847e82ab054c72580cb1c720454010802700fa03c408180ef1c9e130425e8e5302aa3932068c02d10d6034439f8e4505a6180a068c083019638e40db80c100be21ac13d80d10bde045401682e1046e0d14815427b82a6392c0658e390042009c016807d095e12ec2598e531c9e0b84822823701de043c0018de484ef032c71c8083036e06e608a80c12095054e13b8153019638e41a581b884ef00bc21c81b9068a032c71c802d01da08dc10dc34b1c8106e60dc84cb1ca6032c71c84af037e12fc7278103022a03042628e4d010e412a0dcc02f086104a6088866a824b032c91c40cf8e3e1dfc3a5871b20e6078c1a7827704360ba487d40cb805e04a438780cb05ae39141708e4104820b8c72382dd1c8644d406582e11c8201840928e3b05c6391c16e8e430706078c16b8e450e7e033c076808301820454017873d20e6419c38c906304f605d425b8617037104a6094812715ed06e62b2847f1c99033e06580d9024a38ec0108027037606e47298fc71c8d032e0658129024e00bc67e8e55019e10cc72540cf9caa0c647238cfd019e390c09381290bda00bc01686d111924562067c02f024a049c09480cb004e008403e80ef19fa033c7208e550bda17f407883191c8e018471d80830182045436886a90daa394c0dd80d10e121c743e9879b069a39343148b24869b06ec67f83eb0ace21fc23183850c32428c2c940cb8632391c0678e4100c2049471d8083018204540138cff01b612bc2c780cb1c86133472590f5099e13247278e531c9a06ec39083eb01a2418c38e906110fe0d3442b83850bc2178c8504351899a392a065c1251c76032c0dd84cf1ca5032e25780cf1c8201840928e3b0106030406887090e3a1e6c065434d895e10a440784412a823792065c4af022a00b426684cf0992392c7298e4d0ace21fc1f580ca8633033c7208061024a38ec04181270182045401683a10372163c2fc871d063212bc26684cf09921c247258e531c9a1e6c2b3887f07d60e0c2738462863304a40938cfd147e009c010807d01de17e438e858f024a38ec0dc83a1019e39040948127022a00bc01685fd1d720d34726883b06323f2c721856521790d360178eb90b1e049471d81b9019e39040938129004e008403e80ef0bfa17e43be871d074204540168cfd0c560c6472186cf07060ebc354817506a20d342e087048c57018467e86170d9e1aa4315875c9d73163c0928e3b010603040dc80cf1c82018401781270252009c010807d01de17f4384879b0bf21c741d08115005a394c75c8e4d0ace21fc1c18e430632185c23183eb0e1d3ae671d883b164b15fc23f483b80c2185c316875da7ce390a2fec5fd1ca612ec387c4351c9517f667e84351c9612cc72785fd096e39322fec83b09e6190c9fa45f98b1e049471d81b9019e390403080830252049c0608cfd01a217e425984b11c9639342fe91d88bf300bc0938129024a38ec0dc80830182033c72080610b1e0344013802100fa12bc077870f1ca61d743a083a1005a33f47279045021e38f47228de507ae090c17b865f0bf2392c25b8e4d1076177c82f8e430c5a0c6241dc65d103718a436786a88bf333f42fc470f99fa12ec72585f98bfa10d22c7c021004e01f4078810301de130c72744e78c2e390c18cc3990525033e0ab8cfd0252049c01685ff046d032e231837d10750306161858f005a032c75c858f0ca60cd41a285f91c96163c30b80cb019e0304161802f00360084013802d19fa)))) (q (q (ReplayFast.packedGroup 6 0xc727831307a200246f28e5504ba38fc01d8239088614e49688e530de61cd41d48e3c825750c42b38462822b0b5c19040fb9caa19cc2ef860f1ca901ce11f81df00764b4410387390de9012e03580ef005610e2009c5df1caa01f412b82d324e6038499f806910790046754803b00e500260048e54801b3b7c723400b852e0bca004ce3d002638e402f81b10006393c081800b0472098412c825f1c8a390471f94cd07b20d2c997874120e640a42f787350eb640ac08a82f70012135c383400b8006393c0818e3d002638e40d8805f00963914a66800b1c9617d48ec830f1c9a394c90b85a92aa9002e0018e4f1c7a0bd472680131c72000400585431ca600340418e3b0356212a006c04b1c8a53340098e3900be38f40d880031c9e040c259906320a61e54397800b0a86394c17a8e4d099201f4aa685a50b4615e436a920110ee391a005ce3d002638e40018e4f0206012c72294cd096606c459c800b1e02487c735843b00220d14724842d2a9e177c06c82350435002e0258e45299a004c71c80031c9e12cc71e81b102062ce407d8e5105ea39342648085001200347218151085a0b7431690530bbe1974399800b0756394a07dc4b30362110429e80fb001a3c0207dc44101f5012e89d80031c9e38f403e87030096392c17a8e4c824b000c72741158e7e5532025c4c903e9004e0b08e51022a000c7258e4f009611040098e530b7a074a009c0031c9e04547258e3d05ea3934092801307ee3912092ce3d036a06bc4278e52822b000403e815b02c2394471e8065074e3f3472981b5022a393c25f83b907b21c4c72241159c9a13440098e4504c2452c0868e49094e48242f987ce8027012ca6682e51c7a040c268800100fa004c72583d902c20e9c0ec8e530b7a1cbc7e6815b1c9a485c42e83db1201004e00984412a81004e009804b9c7a16acaa040139c7a0f6417a8e4d0002004c7248065009a3c1c0ee94cd00fa0454839815b068a058402583691c810456081873303b1004e0b0843b1c7a0bd472684b300c653340818e510b560f6408a81d91c821cdc39782410ebe1e5400982f7010a177c32f887c822b38f417a8e4d0876012a07dc1b10a7a0f52025ce3d07b20b9412c808f00ca000467e80fb048e38fc0f28fc3009600cc06c83fd11720ffc0b340fb87c628d2068c4b3087642fa066ce4b2aae3902065c4c91c9a133c729872107d6021c0ee8063020612bc000807d19fe08640f281ed1c7e390c1628297148e1c1c8318e890e96418413c84270852186471385410a7e150c8bc8e3906fe40da010c4cd018201f40108e54818f39140468225045208ac1ec824d0e7e031c72382c901960a2c14a90970f0d032e83883450e7e00041be833122e21dec3bf86f120b61eac1af8e38818f01b45ca40c18182427499f40c1a44638fc01d8e3d0222393c02e80f120e2092c72a806f04ae1bc49128fc11c860d7441b903880e338e40de8eb0801f0b842fb92728007003c7228e550ce2130c268807101a6035406c810f1c7a37940018e41019a390c0609543058e09341ec873f19fe031c724803d136e1bd43af925905ed031e163873f068a451c71f81e7049a01741ec800100b23c1c0198e4d07de021c72584b720461c1c14a877f018e0a2a060ce451c7a379472080cb1c720b1c126805d07b21cfc00080c0819b003c7228e5500e238f40878de5098619c40018e41019638e4163824d00ba0f6439f8001019a0d14060c9331ca61bac0da80c11f0903360078e4507b2134467f92591071032e1a58814800739141268e3d07b2036439f85f7243a197471f861729921d1c3768f8d0ef20d148388003051e40e2038ce450ce2130c03e80711ca203340b480ef011a390c0658e41019f17dc30540cb8482394433880cf2152032a067c0c120bd032e12082c70e7e032a066c73f05860b8c16e82e11c8e390c720834707a6090486780cba0e640f43ad86ed05e20a5c71f90f91bca01dc22584451c92392c03ac3ef261901c633884c309fe39142da8e531c7a1bac0da83d900ea390403880c18bbe182a03ace450e7e01f403482e10bee49cc45282530cba08e4066407187b21cfc03e8061058e09048588f851c86379404682dd00ca03ba007ce550ce2130c67e8111001e177c38985f70bea37947208e4b09f613fc0388e510b6a394c71e86eb01f645bc24e8e4880e3091422280711c92125472684b707d610a4309878f20be1bdc72180750e8a47d2038c03d07ce01f4122893100ea38e437680670f0a04a400384288043095c939400f9caa19c43054007800200a400c802b011e393472a84b71c9617d47e9400199fa00bc0a98e4b001e38ec095812d000212bc25d84b71ca639342bc881b08fd00060688e5300021cfc09282d71c8900060658e3901a2394c0ba80cb1c720004720834b019638e40608115000e033c8254007800e021416e8e42800f032c0dc8e3880030b840008de5001e38ec096802f00360084013802d19fa4c24118823300e25162000c1531c96032c71c815501a2394c09280c1022a00b4000800702eb06f4aad40718be23952000c1531c96110c0688e53001e38ec017807d010e00047268071098e15e423b86f70b4612043d685a509c1001e02f904b0e121bfc1a2878f000e08dc2ef880e82ab03447298125001e38ec0a98e4b0196) (ReplayFast.packedGroup 6 0xb0e71284851c450ace15982c314a1010e01b8041008638020d8c1b1127d0b0e52782b30812292a159d325149d0aa6029911e852f1aec36b428fa1ee1b5a13dc24922bd09e602a8051035109de41a86870bad099e2089416849b18749278386848f18ec80b4233809e4c1a118c3fb0869088e2058102843754ac5dc41f19c22091411e8e048027173c00981f1006508362cc945a840f1a547cd41f58ab6403a0f6ce570bb1074e31b8285057d06ee26e8660837318ec105894c836f143c7a641af82b20cc41e141a38c8e44aa0cac4150a6905d63428681200d05a631e82c082ab0de43588bd70d621acc7558b2a82a72b4456284dd156d0546047806905c24d32007c00f1d1e39e414b8e86825b10942f5412b971e112471641258c7618f427d411d8b86232a081c45b234249aa07dc64f29fa03ba001c0690005036e16591e881ab0ca4101838d04ea46640ca8342819b15448dc40cb860a0f8a063d41d02c9030e31b82850c61030601985d1051201f6237913e80e300cc7c9938880d7042c05940358d8a4faa010c63d2855004e352869d06c5003e0078f3905363c42007c29d05323c2a006c1c30345002616b914c800f014c78340058936295a000c0011c7200243ce400383ca38ca000c001000e0024001811280030034725800100fa056c00380f1001237940888e4f0886003c72383591c82091403b86ed0daa0012007c007001a392c000807d02b6030c1a280f1001237940078e41059e451c71f80130bbe3954339825d0c1d004e00380f10012379416791471c7e38f40d9805d22de392472a820d0256390a007c00700123794000807d02b6017406085df006a14cc726400d800201f40ad80c3000e036c0048de52212003408983f923fd0036000807d02b6001c07880db01aa00246f28cfd02220eb47228fb51d8e432c16485cb0d7e003472040078042392c26680211c9600246f280131c82001c0078e39037a391c03e806b2406390c03886ed207a22d2007c0211c9601ac00780131c8200246f28243000201f40ad834500e21bb481e90cf1c86023446b40718006393c0108e4b0012379400780131c82090c025878a800f001c721808d0042392c035807d11ae00841a840078006393c00380211c96003c0098e41058e00246f282430e7e017404291e920c6177c378804b21a23922025c03d08924b42003c0c71ca6003c0098e41058e1cfc0048de50486012c0388e470042392c03580071f8d031e00780131c820b1c39f80091bca090c02580711c8e0084725806b00fa12d425c8e4f1c9a0b8c82b404b800201f4061815a80430494211800f0026390416380091bca090c39f807d019a110c25980211c86023416e80ef00ce38e406388410095031e0de80cb1c8d0086009800f084603340108e4705c6031c0658e39228a022c71d81bb2605032e0df9302818f004c7208085096600246f28443001e0b1c121873f0097017480f4021802639040f180091bca110c00780131c820b1c121873f103a004c1a38e4080270b840928e550bee004c725800f00fa008411980cb24e500860098e4b001e487471f80091bca092401d80730dea1d7c39f83530cbe002c72180211f19002e162800a8043003c17280091bca031c71e40138bf601f40a8400f801237947228e55001e004c72082d30bf60082009c0091bca0914722800f00d601f408e80131c9a023c89b4013809638fc0818e431c8a004c08e80fb0006393c007806b1caa00246f2807d09621d2472382d501de17d4434411d9c8a1334007410381f6000c7278e45001e01ac72a80091bca01f4864811d041a131432f8e491c9a00f422482fc8097000c7278e45001e01ac00980091bca01f402540fb8006393c722800f00d6004c72a80091bca01f412e82571c7e3904025c04b0dda40f410e8e43099a4322025c0091bca040c84d400f8006003a008cf9b09f5003e0258e4b002601f472780111c9a003c721808d218239040048de5216e1e3c37b844302065542007c0111c9a392c727804b1caa01f407d8e4104ae003a07dc0130012379485b878d2052091482f40119c96393c25980091bca110c081804b002601f404790c11c8203ec0a98011025a390a008c0130012379403e82d121920c7c1908067055208e471c8e3f069600420a9c04b00fa023c8608e411c96040c00980091bca0b5c077802302a6390c3168293076e134c7234153896600246f28443020604b616586da82570d748398222823b0b444dd40fb8ce63952025c0131c96012c0048de501f60474125820f1c7d04760048de51cfe0acc1f440fb8026392c0258e550012379467e80031c9e44e42648e4d216e1e3c37b8073007644cc71f404b9caa08e412e82571c7e012c720407388864b42025c0091bca00ec000807d0006133c7278e53020610ac2218e27068a0042009ce5500123794000807d19fe004c72080fb0472097471f803b0096392c2f185e1025a000c33990d31c9e0a540818443096614e403992d11ca61bb43c2903d0f060cf40a984c91c9a021c1f588570db214fc2a18e270e161a4c1a287f7023a433c095415385ae177c67e917f0cb9012e72a85df0096393c33e860a809713340048de51caa03ec12e8e3f0076004c72082390bbe01f47de8e4908924b44376903d1666391c16a804a82a31334025412d81f6)) (q (ReplayFast.packedGroup 6 0x2dbc2cb85b90a962de436088270dce522c26886c316ea190c10842c38d8e1b0c5ba86430d8e0b0c5aa8b6b16ee2de42aa886b077a2182435c6c705862d543618b750ca62dcc42c901290c718d47d98cd890c30dc456a466986e23aac56a45278b2e16e21b5c597061b152c2dc42f58fb6521a161c6c706f22de2120d45b051d08463308b7683e31b147d741db882614ba071c3790435019608890c0804b0b0c6f440238b8e3b5a00bc0e300ca52d42a581f11042008c1208017060a0094098836b03b622041a6895083b7209c37388210f6250642939269125210340ed41f184824aac43541db84820c4c172898f12de1c743344017802e01940128131296a152c1b5886305ea2182033c6810d1248c2032c8b112b625a4282806500ce09040b28131296a152c9e388e503af1b1c803406988063f42012c06700ca0592011c3e30481005e011824106f624dc11c8025002e26540ed821103ae3b2418690170d9a256c20e888d2569008e11c806900ca005c0118615042607c2458c36b01c521be41386e7037521ae43586c0848b08ec672423da3ba04da0edc0170046084a0ebc23d048a37f205fc1db017e075a424c43f1ded0846120806900ca005c011920d042207c233bc40d0867170c219436b8ac252d2192c6c510690b7e0588168848352d4773806900ce1af41b3832506d6528c2a5824100ca00941bb837910de239436380e30ac225a44ad8505294e19dc7a68269133e07e41a1876b05be265233bc95b294e019c03483610daa0dac47280650cee25dc93487b50f721b9c3b5835d03f2098c2dd82e50ce6134433389ac8cef01a403386bd06ce1a6c271857d0b7619dc366424191d601a40338065123642541b084e30742038c47c86b10aae1b04410876f0f620dac46a94a902de4aec47e81711092109c0b288f3026249a211ec0651bfa08f41208dfe914b0d241a38eb68e731ce479548998a0a4a22445c5511fc521fe31b90c5234d21f63f287ef20da1d543b580d490ef14347ca486b8d621acc45848698b3e4c6a42ec09709b2102c249483d907a38d4a528f74909f311c88e8aaa909718c416e94d09083102c77f483d91325404717435ba3e60d6a41dc1f9220920e6912934289ab135433048378c8604da380c1390e01205640a8ea0903b05c44b9481b86e22c3240ace69032e064472c48138d5631ec6ef480f8eaa51a239fc73f28991f4e7b68f7708763de23e7c985027217e2177c5eb186109461288df085d30ba41778ad08f833e4c29a47ab8822396a097c189025d1e7628a851300651e5e9738bc68f2b29d450a82ed14891e3612589b68f17171c93b47898d8a3c223c3c55109091dfe26480c28efb01ec089477b976e0de462b47798d8e12123b1c28520b91d7626494b08eb31454097474b811a23823a4c1c3072254da076c0d901da47aa3a3c443120d17462e785d10bc11d161db83968e8302f4449473f8aba156c554405f80be018475b473986963afa39bc039136d1cbe4bf81988e431f2498c85308e3f12a497f84a48e3b1344a45471ba2c6278238cc5c31e7d0a0e14185d128f51c4e35e85970dad1c3e2c3930109151c262a985090b121f02383c22504d11c0e93192688e03156c0ba81f4813b02743ac90488dff156c93446f78032532a379c4df1cb91bae04482b88db700bc00f81488db304e44cd4693937e04e456b466f80b2427a335c209041600ca323c10105e2534c0ec462f9fc2552a315c0f324bd187e1b893ec8c3b0e8ca5d461994da0ddc5fc461386f228da307c4ef0cfd180e57492f68bff330c5c28a048bfb4a3c2be45f9a4c60d0a2f9ce8117ed17c65d885ef86f2312a2f6c16f2305049e09387108bd70de45d545e38b12137408145e1827e051401945ab82ae3c92257d0f1095d16a6235930e874f04441d3458f821a3f5a004c111001115de31c94da8ad708f459941c180d222920c6c1c10319152608591768a831b0c8cf453f8b424de229ec333273914e67e693130951039e7f880e68a67017c0de870689cf15e47e544e38d3e4cda095c12b171e1114220843d1c4904ae09584e30896111c71544e39ec21134710412b82563d8a23fc5c30aa211fa270c4110ab653aa26bc835201e1f8c3418f3e89a71f9c79f86870dc913162d6856b09a2114c25244bb8a0a187a173c2e70cc512d6a1b8f7e895f3e6c09b449d8d4e1a7c9dd85771fb9126e18883e2890b1abc807447f87aa3f8a231d00f0d821a1c938445d845a07da219c3d51da910b6a6091270a6110ae89783de8853050c0b644278ac246ca1ffc6bd27560cc41e28d5087fb05c484243fb9f9a43b21fcd22f07c50fde21a8f7687d3170c7e78f3e87ab3d1c2eb43c381521192095c12b1ee50ee602c8ea704290ebe20b841d00a612a21d6c5d924fa0d721d5ca4312a50ea61d48af906f22d4a1d4c36d06e230021d3c4c312e10dfe32a80ef0b4239b2153c0971f3e0a9a1b4c08520ed0d7e14481f686bb0ca41a141e383c6222a1adc10702c90d661d094ba86a72a1c1b78a1486a31b1c1958812869f12cc271434d84061f9c3b1939f0bb10c662ac840d23810bf603e86a325890bde6088c210816317a17ac5050d6248c2179c66f0d990b7e2e186b50d250b662a9858920190b4e286846f29de14d2167c6c323a50b2e2fb92b8831706140c581c50af9) (q (ReplayFast.packedGroup 6 0x303c6018c0b0a0e20bc8368379174e21ac6068359070a1acc7558afc86b3004c9f5858721b20a5c1ac8afc870b17140098fab070a492a2b4c1f30ad2305c60f9411183515a60f9856d0ad21bfc2088717187230dc89687ed0f6e0334612471783e615b42b486ff0a0e10449a884110026315463f922c8dff311c6258c491866116c28380131f2e205c41a8fb102de05c43d187b30b0e27b438b8c3b0dfe49e48c647178cb216eca62929509f515b638b856c8b23164461a471788221e1c9a88c4c8b7b116c471456d9866311c6258c49188a141c22d8e190b8e1e2c4d3854b1a9e161c26885bd187515a65ba8b7116da0e2622d841111c50c361d0838883e7194c0f9816f0ad2301c6098c03181a1abc00993eb201e07d418645698ad215b460d8c23183a1abc60b8013065221d4387c509182915b60f9860b082e1c3c0c684111d861044009856d186a314428388d48adb10440b792b10ada30e42c8c47f184915b63f687b70fca1f0c283917d25f215b429284550a7606fc45487170f02164448985a509ee3daa387cc450717312c009838a8ad32dc45b48b6d08221c920f9c65303e6140c009856918262d9c605886b181915a60f9888d0ad2306c6118c1d0d5e140c009870e8ad307cc28185690822235a46ac8d52459235e0098f09245a314446ac551185522365b888d516d1220e2a5924490d71abc387c32910e90bde26e890c83e707cc22982f7180e304c601870f0d5e194c606470f8a0e004c0fa81f1201e0c36604858706190bde32981f300262234009862d05ee308460d8c1d102e1fac8f381f90e1e080c552470f802618dc999880c85ef18b430584170026141c3878b7718ae313c62482f70d5e170c7708f41070a40b2387c50708a6004c2b484110ff21e1c61e8819248a07c43d2854b0e1d0e0e00b849b29290e06009940283e707cc329801307024954329841700262234009860b0ad221ac2088f4111063b8446a83830daa3d7a46ac41116f222d65b9847f16d51e1e0098f0883e7194c00981f30703304c6018c0d0d5e403c2a88c0483e707cc1c08653082e004c30585690f0e21ae60e8aa50f13205c3f594148f0f104431285668e4b1e245b945698026306c6258c4507171e1c61443818c6e194c30580130702301c6098b671806302c60685070d5e170c3668d53215a36ba1c0c6530026223431b86530c16105c1c586370ca6004c3928b691846307435786cd1aa6374c6d78569070221d2392c6370822159e6df86cc8717182c0098c490d9a374c6df848324b107ce39283a104de004c1c5886b0ca607cc6198c17116a30d20f9c2db051607cc30585669193170c8c945678daa23246a98dd30ace378a435c3a110d60e2a45ac4111e110e2e0098c0716ce05c41c5486b882e45fc32986550c16374c6df84870906346c6ec810b09f51c9616d84170e4a1b2c31b94d10d5a1af435d8fbf0da621ac4f489e513da278c208888290d70694098886b283e304a435c01310d622366198c17186a067c784486b882e220c06093e50a0e104443548839ede3d9c2b38ee090d730a4625855124611c9620b86cd0daa194c3058dd31aa6378c6df85671866067c60b46298d564772313c285271a030a05dc0bb115e013c29a460185ae0e56084831e855f336485c86a301d9084640493fa81db11bc03e94cf0b01004e361801310d62ed436188d48183308c1578c4a802703040098c7b0c86030400986530ac6182c6f040c180262234108859725ca194c954853f00be190c30585270a9603040ad95530292552c99681631a8e3b0468e801d1aee22d40768cfb01e608dc6d8824b1cde36221b4c5970d4618a42be40c190d6223400985970ca60844954805f0d02190c3058d3525a6086c1a0922a80bf21548d686271105004e446850d00be14d420191c50a96499c355886b04220da41ca88db22fe004c32988e10182104c1f888d71dfa224c2c1860113de161c0b78bb3181a521c39291848183005c20d92c50306030246bc88d0a1a017c29a83690ca60e54a4d84130c86235a470caab0c022ab2009c017111a21ac5dc88db06d2143493386ab04220db458788b50d7a0cc487080130d51236e1b4888d00be143429a8211082a2bac02981d311b6304c6258ab10406341c04b89f102fe400246dc88d0a1a017c29a8211080647142a5886b06f22ec41bd83710c0228d45738bc11765235e60584f70c16312426e8dda8c031a1c9389012872b017c446850d293621ac5d7837918850e460f086a886d321ac46b41e1802e180202fc88d00be06f62cb948c80bf2234286886b11ae236c2c18017111a499c43588d70ba20514108818102fe143435586c311b6224c061859f11c21aa419b833107220e54893864300fa13dc32b86530176085430580ef046e351c6ed8d771b2e34746d88dd501e2017c0de84b103c20b3414d836891c3223446d86cf1125236e00b888d24ce051410884750bc24f2c14488b5072d235e3618bb511ab0de462a47998de21e623aec5130eb922d646a8211078a22d246ac211078a21ac57383711771232e9468f47237122e62088ba8916b21ac071488d8d8a223461c48b1840648a4404488d8d8a21ac440c379175921ae9e38210858745b436041d5a7761a5434f83b7052e236c2be86cd03aa18e495942118d021b1c3628b6d0586) (ReplayFast.packedGroup 6 0x4c48f6950680fb308c03e89f105fa149c09c854b02e901f600b859712760a945dc8b0f07460904558807d06d6315203ec59708de0da466c858100fa1a7c8f886d686d7171413a85bc8483165c7cd8f9d0d2a090217ec0170b2e2ee449d8013106a20bc83682fd161e1af436b82e3079a255ca4542fd80260cac30e8f8f02de09bc95d82fd0a0631542e287f4802300541b58c210022165c64b8c2f0d621c92008c80b06d630841ac81f30712005400990d9161a1acc00881f51881004600b90d9161a0cac49a92970a3217bc627948b0b8613a473680110d3e2abc95d8cd902de4944629480b86d60de45db436b83e60dac4058c7b10d60e2a405c36b03e631ec435952486d7005c0f9801506b2165c936836b252e522c2748f3d1cda2024405869f0d5a1fec4118cd90afa1b04229933918fd0daea91801506d607cc435c01310d51c7638e866090d7441480786850682401a1acc86b1842300c1ac8c1909ba004c92c435990d6308c1ac80150026165c29390d90a962bfc359900e90d7105c42c84f710d6304c62b80c118861374436c56318f63da2435c85903e631ec009900f106a1a0c35887e3251a301242cc01506b2149c2a5859721b207cc42c8c130182004c91688350d1a1f8c9464859802620d480787e30d061acc9468afc8e1f1044387838486b30d64a92485787b247423eac787175d0d660f983590fa9203e1bc8ba686b3004c1bc8ba708224d4478483588fab004c0608f09106a31443f18653225a31522f7c0170d76196473642a58d7a1b5c1e583cd054907ce2f78bb11836312c0f98eab160e1acc392478b901206ea1c4cb69002a004c5bc83890f161e3c5b7864916e61abc0fa478f8b2e24ba3c5cb7107122d9c5b4841116f2192445a478788221384387c6830d0a4a1c2eb438996f200545bb838906e22b541de90d90b2e2e0c5b586b110b21b0228cc0170d2a1a642cb894b252e39b21e1c4dd1ed10e16731923e865b005c93784ef0c72167432183c3236d00561968385002a308c1b8837b15fe1c5c5244015802a0cb428c870f18f51cfe27785be8e4b004c80747178626539228cc3850a3230e41b88eab1605146600a832d070a146438b8c430a0e18e400986e5103249143ed87cb080613142c48c308e2f141c28c86390026206441a92450f961f84411840320260dc437f84c50b0e192486c8b088dff192461e4519a4de146228ec5071d5d146600b84ef0c9e16ec2ce86d51fe50e16a928519002a0cb41c487250dfe004c1c2873f06521c5c10186c90ed60d0c28e8fd08e2f353c61d438580260e145dc883510461c5a3c0c64917650e16283863900260de45588c4306524914417881901c6100c3e187e10d7a13142c386d70c860e841c247258dfe005428c8c7b0e491d967cd811b05be22fc0f386431b1d1c9628380130eca4914417900708061f0c09887252a0d1d96283801306f24914417900708061f0c098813913ae1c9605891490352114c9d947178c92404c5d946ff865a005428c84ef268a004c28384ef0c7248b420184a508a61bfc0f8470f89de4d1237fc5870b75186e277863901620084264864322e915b61bc8bb086b315b45da419f833e4922196c359065a308c1c5ceab27c90e1688e8c54865b0d6400a832d070a0e2c61c861b15620f7c7558b0f0406004c1d086ff0d921dac3bb835d295204c4a1c46ff93e2541c0b8835d0eca52ea30dcc3900263e6c34a86c90eee186c9f5925d2951186e0b7817113e202c40d345bd865609321c5c01506b20cb41c2838b06e23aac586438b8026205c373838b080f0ef4436438b80261b243b588170fd60e2c1b88a7904064adc882851d06b90e2e1b8863d0026205c2de86af0716101c58545bd8026403c2a88b00870b2de41c286b116d50e160098384865b312c19686b118510d66a9283590a33220461c4359802a0d641c485f10a32315c5dc8c5509f207e42de45918c7a02c415f4519802a0d642f8801306f22edc5da881726ae2a4431e84078dce2c84331438996f20de45aa435986b20e242038c390a32194c61a4519802616443578f090a32403a2c8c01310d5101e00a83590b22101c1bc856c8b23004c1c488170fd6479c0fc859118ae2ee42dec01310321cac40b86e72806198c55882e505be05a44f8809102e246c22c8c5c30a0e004c35790e48adb194c5d944078ca631421c5c65316110e265bc83890ca62dca1c4c0130d5e0e16807855116d50d661c5865318890cbe05881a8865b004c80781f38aa230a20cfc80f0fdd00560f9819f1806301c5b386491826141c60589231242004c60685c30d5e190c60784f926a220644178875070a403c02284070f961f54197832d0aa200542b885e50f1e215a0cfc1f3071215b4324861b06b2305c61c819f0b210d6630d86430b7a308c60e86af183e171422d93390ffa1c3c009835924ed186e6198c1b0c86311c30d86491889186e2838c4b0b8e1abc22d801324ee186c2c387fd21b21fd41958b068adb07cc2b68c33182e067c3219351186d15b60f9856d0dfe549432485bd882216f40098f0918991bfe32181f28adb0e240f980131836312c2838643188e116c7cb8649188a1abc2e390a71db50e260f98b7116d22db4321838916e915a610084f886b31fd42c3832b21b22bfa0f9c1f3002615a46038c1316ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236e3bd801310ae47b44638bb928062ac246bc1430a6a100c8d9854b0d56004c42b81472712187435485c1249923561bc86c10d622eaa42bc013118e2ee462b8c131886137442b9432918f004c1bc88c19d222eaa45ac0110a1e050c454c41b111b014c0d5437390f2004c10d94c706e5220616b831e801b0a3c00686d690f312bc00841b78d4606da2bdc2650af609a2435c20315611f562dd80ef021606aa3e0c1c3034912be21381430ac216e43e481a4852316741484359876e0d648d483e1095e07143218ff6895f4eec34a82f286b30edc9e9829187c20c5c38041d581b213ea062c47d030e0ce49de401180224f1c06240e38b2e0752062d52506b2038c009940f018a275c09c91db1755031606280e300220d645d88bb9281e1f545d384af0d36237c1c58290802f005c3e0474b802e1d2a42cc01729291e7600b879c8ba3005c2e8466b802e19aa2f0c0170bc116ae00b85aa8857005c215437f802e0dfa180c0170601215600b931481f7005c07d41a3802e068a003c017000d213e00b8e329023005c48b4129802e04a2038c01700e1203e00b95129017005c6b447f5802e51623f9c0171a6d1f1e00b90d68f57005c7364781802e4f623aec017118d1c9600b94928e03005c8db417b802e05ea37fc0171e0d0ed600b83b48db3005c4ab461d802e511a30dc017276117ae00b936a8b7b005c9e54577802e4c5a28ec017240511fe00b91d68787005c4aa43a3802e2302195c0171f8d0c0e00b904485eb005c18140ef802e03ba019c01700650bbe00b8f9281c70d64062801106560bbc63d80e306f2310c4f8950723ca0e8c3d8858705e9038e257869b11be0e2c071432b86b231ec2f8832b180a10442de432b8a0a0cac1bc8c12865731ec195438b878a4aa47789448870b1fec3f94359818a0044009835917622ee41c289d70f8e0dc457392a90b2e14745d6438591de2ee41c58ba708222eac23f878086b3031400885f106b20de44f89507186214141c283a30b0e165c61c832d15620f0c20185250f6a1fac95b43c389de15dc22993450db10e8e954952a870b004460980c10a0a14943d787c306da2c3c95486430b0e165c62a926b18710dae2a886b107090d662f880c5002248dc1ac838b06f24e0c60980c100260dac91681310a9606ac2df809109a21eaa1c5c3590c36190c13e436b802603047824359802e165c29f88c0818b0314a92429186e22b9a062c0c518f617c41ac80c5052231ec009850506d6541c803436b871617c2148c0c518f617c4148835990d630c2148c505018a0a4400885f118f621ac62b8bb900261b248038755026247b4558829f84060bb41b6829f27522c3a148c5f10ac631ec148835906d50a4627b841718ae304c06083c31885031600885f1018a0a4417785050746004c1c58c550b8a20d4a83943b200e2c3c2a586bd06620f149d585271aa10e8e31a86cd07460bba28cc59719b10e8e282801307162ee4a8490070a960db429383ff161d0e2e2a8886a852317c4148838b180a4d4c616438b8e4a15441ac436b8e1e3012062c0170be200441b583890d321b2c34d8f3711be3ab44ab85bf0a960e2c06285bb01624bec232438b802e255c2dd859b01de405405381ab095211b487943899f3643c413e436b80220dac2cb817f25f621543ae887886d70bbc2f8829106b2152c2a885bf0b7230e460980c118aa13442c3810286b30e8c282832b80264d72148c653082e17c4009860b06b236fc366863710323f443db82030a3107d60fc84f8802b165c95d92070b0100460088c2306f20e2c5d44011802a00441b582910c860cac3c78389002617ac0fa8c31188631544f885050b8a0ca409c91e50f6a1ebc3dc875120da1b8c3b580d50d722ac458783bd235107d630e81f500261c044f3461d8026309c61f85050d621714194951b10221edca0c45eb802a00441b5878f18f6202c148c01506d6004419586390d9a190c3b2878f071231ec2b185eb0c3a315455882750406364c1488d728c3b004c41a882320261bfc0fa8c2d26ae2a9a2f5c32927ee213a195c01500220dac30e878f0c72004c63d832b1862141480395090d990cae2f5832a8c3b00541c4836b00221d943c786430be218745dc8ab118aa09d41949355040644743a883d3053d187630e85eb8bd607d600986b103e918761bc8bae86d7004400a836b2a4a187400b89270fe918766118013182a31ec748436b90b20dac0088c7b0c39202e0098c290a0a4b4c803461d901618746098c31270e315230ec013106a208c324861c9017004c6258e9118511fd6a4584f509da524c33a83da8e4b03049a88c548c3b404c6068787187916f60098835245a1ecc28285eb182630c4a1a8c428a332ac455180cd154d0e8e4078c128703005c35e86d7079a23021b5c64300210d660608411101d0cae0098c2723f227aa17ec5c30d6a4dd2152c3e305ca198c373935483e7456c2c0407d802e16ec09483e280230e2400a801303e60d640088c2300fa0a942c38597188631ec61885050dca401c91687db080616b42688fe718aa0bf44d98ab085fb04c47cd91ed2a110a9662b90d9161e0cac6118013054a3e6c5588c310a0a1ae443a8c510a82194c62a42a58d3233642be8241a6fe315203ecc57177201f4621824107022ac2120cc310026308c41a87b323ca) (ReplayFast.packedGroup 6 0x1aec1db8ff701c64eec0e280c493c7050c4ebc1ab06b70d6c0d249bf82e20e324ddc5610e7d26ce1b88a1a915322a40bc8597051d24d649a85be935b1a2428f49a786f22bb24cfc69b2599266e2ab855d18f9265607493be81f7194442b856101f517f635185970bf9263e08381aa92ff0c1c4bbc07b04d925c61e690ae80ab014402a81aa92df1b1c3618b628f3b1e742be496985de254a4adc587297d255e07480d70639255690d83e292a71784a4d45998b3216ea4a8c4f509da45124a6c55b0aa2318a1ddc3bb1225252e0e89440927f0de454844eb89e613ac07748578d7a0f3442b49378d56050c2b085370b7e4b3449ad0a5035524ce1bc8bb292630de45fd4929a54a005a493c01b016d1f5e36387d6898f4c6c26389228093059c0b580491f71248e28694ee92430bbc354491b8d56143435449178d560bbc3fa491382b20d82486c6cb0cfd241e48385310a5e104c2f049078a1e0bbc2f084150a6d24062e686a30b96178429848fd895215f4051879c9087210c07740c98576032415e42a9894a0aa425448f99852154460d48f382364232472d4df0a6121e60a1887890b7143442d48e3839603ba2cac33528f911c62ca857d129616ec238847325b123861e28ef08eb305f43ac48d7899e203a430c65b0cb203ba42dc6ab15d643fa3ebc6c3173509361d0824c8bf3141409c85f90a411dc61b88b048cd301a4297460f8c72183a215d23706b310ac2dc418d834a06340b342f384ea2382064c05104250046064801110360bcc1ac462186de29321acc35911ad121e2e287710ee61f8c3a887f70bb64664243862086b3206c334835901910bce35583b705e519a640d87d70cd22394064801111c621841b88013160629e4321850d0652216c58546698cd2206c3ebc0c9077a004435582f385e60f72334c66911c62394064801106e21aac0098a7923ba4e3c4178b0b15fa1f5c93248eb8c921842334c66910350a461de829121b123964728b7085eb436432785a105ea5392472c8e315560ca406480110d56004c36691dd0c72311c605827512e605bc3248c450d5e3b6c2e3845308b63eac9fc8c3291c70324123801091c3116c28481711ffa15c240dc8e11036312c5dc80c900260db4587864318aa4ea492548e19036235e62580c90022091c5588b790652004c618864918a2170c95685032715206e1bc88d71035231e12388c691af23bc06480110ac221ae415886a918f1aac11e486b8ca203ea415c59d0b71206e41588c6880f05c456a424186220bfc07740c98192315c40d8eab04810326008824111ae004c40b87eb105e41b4064840713e23aac587893b10d6479c1b78c5107062932455c65910b121ae49d886b040229348c8849b07420edc3928b79297605bc0b888691871101e1b88011048203244708013102e1b9c1bd8407002620bc8368a1b09360f7c45583a1076e1c9456a94a902de05c44348b0291c30dc475589c291b71f943eb943091af3124625824100260dc458383bd11ab0f6c460c2e5101909064608bb9176e090400986e51042235446b882a918317c406488c10482004410d837900260ddc5268bc118a23c2420191df07fd235e9a09258918323045aa8bb911ae5264410882b11a9235e4608b550192275c12080130a4e2eac5d6850902e20ff4417858720da086ca5486bd2485230606482410022004c2f8837916f227c44608c4310321f2c10d88d7187252b461848d78d56004c28691c523be04fc0a2840322ca3c2437f853d18a123065bc80130a4e30c461c850907fa161c2dc42418a96004c12088c11771090600888d70192152c00985f111b60de462b8c4318620744a19900b1826161c2c48c390a1a3364120889291b7004c4f88e9113cd235e2b080108c3f0654019433b85f20c1c077421b8c3e086a064c33b278e0322012c0251c62120c2448dea8677004419d85e38286178a418c8310dad03761de80dd0e4922a6a31901b10af167436b47c98b3621622f1c6ab0d9a178c34f850d0a221f240d245e38a6a128c0d5433b8192004435586cd0bc618fc0a186ab0d9a06ac19d869f0a6a014c19186d107c10cee0d2833b0a1a14443e4433b83564f2435586cd0a6a441ca5e805303c20c8c35483e1077a0cea2f1c0110286178a3e4d4630f921b5a418c89328c5178e06480110d561b340d582b507c50e0e32c8382853f1d741f140c98022004c06481a9053e315c6178c4106e71554748429f80220dcc2f180c9035204dc45a8143053e2ee45d5882b175e2eb435886c110421f147d6429f81920dcc00985f106f22ac43648755053d178e00881430bc6152c8d985370a1e22a23bdc5891061178e064801110ae06a60a18561035616fc852853681931dec0088373024a050c2f18baf10562ee45d586b10d8220843e280c9016246f40d49413175903265d380c927fe14045d645e38022050c8f6801106e604940a193c90d56032446b854b236614dc34f86a70a22143c20191070836213c02981d306f2304c6218c391862178c62a48d78022049400983791826310c61c8c3110ff162422c40c982fe4984434887f019104960a186ab0d9a15842dc85bf1aaa166c09248b588de49821b9c37311de0de449d4879828e01c21b9c5f10022050c1b986bd10f2004c46b88db0a9620ac29b8379080622d48f6886b1fa1)) (q (ReplayFast.packedGroup 6 0x4f3a508cf09199922260088889229e304400842e985d230041748b589417282c50981bb1421236e46d9248806b162401a41e983d24562706cb97170e15345c54b498cae19540774b3d96922cf40dd8b1496bf00442ac8b6896b30bac55044e196ae2d645af84e116c1382641a900f0f661a1435886b30a422c7a702cabd25be2f8a52dca6506e6296a6fecdfd18d92bb69f9801095a72bb4a568ad2890b121465c4e019c022cd435a8b4c9c031adc35c8ca28bd70f7c1e0864f0bd537fe55e809718cd37f62a68c6695171b143638a8a9beb0bbca4d4df3878206126f8c58903e137ae07480eb0cb937a69368b390ca62d8a6f2cb7907b221226eac4df05b1365e20685dc98331ad46cb4b799eae30645bc4db18db212a24b8c6bd12e136be206801095ef136c57b4d97884a17926c4cc81191a109461140c1985603026b4cca11916479465e4d5190ae193c18080ef09ea1df261fcc3f19912d7636286c716b9353e6518c8d0a9a32fa5fdc417002231ec2b184f717f5351e72f8ea3000134ee26d8df2846f0b8411b4233846616fa69bc6c70d862e8a683cacf26a22b2267fc50718a533f62d0945a99f702d402781d298e71b0441087e70bba3e8c8f38c72995300646314c9b862a1c7a64bc8570e0131fe444801098d70d9c0ae826898c700ac20e948298bf1af41e5907c98b71ac43578c9a8a331704145436980d61292076c59706d214640769376884310844f34c5997fe280c3978cc098ab476488c8892909337d477784491091314e2088fa72519089e2e68226989f08340774c4d897e530a24bc6cd0b6a125c2be4043808639dc01d8dee989314c434f940c988f3bcc77d84491bf52fee5fd8c2b1ed13116a258edc98831a042314c3f973e09d45644c3d82b6059261dc07904c530e60d580b701ae406a2f2c5c30bca478c2ec4b71991e2dc45c34b778d4e2dda28dc817239248b43f5851a986f01ec0b64c35802230ce095825f0fa530c603d816a985f153c64547d38fa630bc7b584411ec930be223843d1ee9301e603826c985b470c4044c2b985630b4645428b851644fa616c409081a31c2615c40b081a3182607cf81181d05d60338174924710844914bb79dd62edc57d4475805e11d48b24c27a3ce3332612c6c50d8e2e425c6c6c50d8e2e32610ccd109f2332a4a4c94912be26242a6896c983f4ce49be4c1d88da44fa559c40b081a2aca601cf8118f213646614bd198062f425efcbdf183a112c2268f50983b386c2238e1497bf2f7c70e467b8b7e16e4088867b1837130427d48899112520260cc44908863d3a608cc111832112c2238e34983338a42268f6a982f12948ec883c982b38747ae84431eb1304e05384fe98233db47bc84491c6d303e62b8c1309ba310a606d38f0835302e3929168981318d42554c078bee098a602c26104aa4cf2601cc031c1a112c7964c03889a111c7044bfb9f0231e464893111985293e5278b1485170b741454bed80ae10725efcf531eb92f467078f2f08923cd25dcc0f520692ede5db834b068e3af25dbceb51e512ea69078400972b27ac8074b8f9eda38dca4084491d8e3de2495c0fd058e0bc43ad86f120e624aa5c2c6cd0db218fa5c1c83d00212dee0e383de91bb23749244b799c2a10ec70b488991124b3a5bbc6a508012dd652a845b14c52dce13a8ae096e309d455c4b6f89b231e25b6c2d70cb92dae20694051da92da640b87eb081a2d9e2eb868d24592d8e42b8b450b2e07cc2648479002a2d560178184968b0f143894b3990ae196c599c6d929152c062868b0107e2160a598c3310b5218723fad1fd10aa1fd2595c6af0d622f720bac175201d258e36391d08437258c1b886c30dca20844d386b10d82155c10d43d387a651a23d0c7a116452c9641088230fce09da590c5d711731a3429242bf811a022415f45ed881622e20f1cc5b0aaa316208cc11903c50666a4385ed0331266e284937091f3266c47c4b0d8aae0042585c403237d037e06980df063d1d263a486a8865b0cb44974b09a44e14da583c1430ac24f82582c58909892c06286945d26352be6201935094ff0afc82a82c080434af437f802094f729ec9348a7e95ef137c6354af5814a03ba3c6c561085510a62b0842881bb0edc06e47878ab61e1a196c597065914062aa85008e931a843a4435580761e32093c355024d2bae287938895cf0e4ca7b43fd8d8e0ff2570c6c3248d0b6636282d895ab1b0c6544aafa4764ca213dc03b04f52ab6361924a8aeb04042ba4aaba8ea34ea3f9d3d30fe502d631b80b49553155c9c948cf93de233a405d3d310151e069e9878080471ad40114aa78b224f448a44aa597da2f448f28bde954715742ab8b1e952318f405494f4898f248c23c80eb23c2131a53cc2f904c9295e0e185808e931a9c3a492ba88331aa41f9852b0831293e2068b10948710342058b7a815b02b402d481f8a4e207a113c2271485292e36186e894930f7c1f1865906220372523c6c70d862b820e3cedd038e05aa521c28103ed28fe1db8296946f04e4a0c487790ee0e7251ac6b30d5e2d120dcc0ab037128c60c08a1b0b021a9c7464a1b8302160a4d0c9a104d527c636386c3146127ae35789ea93df0dc41bc8af493db1a342ed49eb8d621acc59849e982de06724f3c9232389279631e90168e93165c3a486d6818b) (q (ReplayFast.packedGroup 6 0x1e7c3d887e106620f143218a3723462fdc5e68a9d11b214344ad90c28d670de41ba81bb016a2f6c35886b3201e1b143638be5168a2d82359cbdb0aae2ec21bac0b50376380a05ac37903760dd4359868117ce2ef435886c11042403c88294990d86080c5ab8bc5016a2a4a359c1bb06ea1acc00883790ac2149c5de8bbf0d62155c15146b383760dd4340c37917762ef45278ba68b470cf483544d798f6248a1bac37503762f9c26b881a86eb0de40dd86b30376168c3bc86bd0d0215841ba8bc116ba004441a84850b721f8c4ed8bd716b6161c79f868d07f90dd640d848517ae0dd45ee47798376540c491474990ae2d2238bc4110a491ace51d848528dd1abe5d99415127d1a06355850d0bfa1d222d1c1bb0c060ec400884858aae135a1d8c371134d0dd636283e883770dec0dd83b106ea2994528848514d6137492c86c7278e28ba242c3b10376219c242837514b61b1417a8a60890b0ec40dd93968843157c26b41bb9d560ec41ba81bb07760dec9e384210d8e0dc450b44219452288c372878a8377192475581bb07620dd451183bb2356183451484dd24b2376c261895487770dec1b88a1c83770ec41ba93c706f60eec210860d03761b1c6bb8203140d06ee41a86e50fc620245059415037510869e3864313e220d41b987e308410eee1bd93c707762ad45164421941a505452e43bb9582479c1bd8a668763121432d83b10c924f1c210822b077a12341dd83db0ca60b9418887d7101a264c0774421946a12141d883750c921084709880908421acc59e448586ea0ec42d193c7090a1c5c34085550d5e1b1c5c446af877a1b9440483dd05ca198c64f4681a78e0ef465d8b930d8e2352242d3c70e2e121435786c70d022e745be886f0d811abe80786e50d5e20244be4485890a1b1c5c945a387620dd43bc85a2946b0ec41ba87798022157c73945a3876228d42d184218d82403c41386c70dce108470382e50cc642622d1c3b10626381c51a900f0d8e10861b88ade87630dd43bc854b07622a24689822b077a43642468361039231ec21085a295131de41ba8e1887632a248d583b095131de449e8eab06ea4f1c8c0820306e22cfc5448adc951b170c1018a8c956b1fac9aa4a8d8d8e41aa544c6c7116524f62af80108ef3032c3bc93c7220a080c4918a890d8e0dcc55a477986ea1de432d8b1b04560ef424683bb07b60c44077892312791de61ba93c717022b0c3bc8a8c963744141b8953c8e4f080c39343b18c160c1458d826d04ca0f748b582b91f1a0ec46b04b818406441226bc4d70816310258dc3050c6e4ba20bac13902e92c5610182a69247389459280110d821a0426b43759d560dd245bc561124622da527c40d1c41287e28483fc86eb32e45258375136b0dec1b88a1d136a287a1baccb906ea292e2b08845291a1304203ccc518890dd61b88375164626d458a437586e232e406583751636194c3748011080e292c9a884d7149d2c9e96b935b1fa12c6e5938b1b13a22a1420881390406289e34892b6936b38740084375970226d423f83df076e0dd2512c203012e39e24dacb8106f60dc450f8a1d144e28944da8c1b8822170c09c8f090d12314a5c0cb811972182c422948d19f6306a5c0cb810022155c2ae92dc970327ac5c08e1129152e069e380110d82403c41086c50d8e2e347908b809c2332e43058cfb098613ea67dc07b062209b2662c10f09f520b618882ff105a03ba65cd1ab0c9e0f8c18b8c1d81ba0f7a113c209044d11d628684748e8f090c3a3445d8b9a11722e7c5cf1839076e28781da949328fc52448438116210a637c6c52109203e069880e91fb034c47e47098d8a1c22243c203090d01f691b807c8f2f1b1c78442af8daa0aba3a3c4b30e8d184e3098796989f02341da8216925314d402d892896ab2d5496c4a6f834e06ac090946294a71974a4484c9099e1a7c2be41bb94ce29bc0dd8a5292fb32e466281bb18dd11de284927688e348dc2388c4e816b0a1405a8e1119f6006c00f91bf08ee1a944be91a688ef030c3bf84769c4f1aac8bf4e2588160042711d4510f4d38862ae8fe49c3b157420489ac9c372f9c5818b11201d1e7637f879c815702ac7874c83a2ce16ea5dac71329160f2c8b34bada4da165c1d1488d828222325d5cb03201d25be1bc896e903f131c40f8b111906205c3fb86e706f22eac2ab8bb5174e2ecc9fe8bac97572f845de88bb1755320e40f900e94830dec5204be786f23e2242fc37906f6217a5b9c6bd06620f149b3948890170f1440583fe965717848df435f844a0d7a41cc6bd078a20e49d349ad935a2084360868127d126b63d889ac954b141488049dfa01e1b0436188210f620de44ef907f15492c461bc8b2a96070de45f34aff8b8e2dca263c9e7238a477c1f884c6924f249c9494afd8ac605b222ec33308b92b6e0b1898e8b831b143638ada86a317041a84a2386f6288a203c54b0a4e101c1b88b110aba2bf2203cc8300260dc441786e916062bfc4e187c308b6141c7cb91c7080d320e2ae84db1906496270cc3711f0d385e06e83da9c2b167407747df8fbe18aa708c0b500a6074a61cc1c501dd26b64d686e4911f06b444744fd81ae13f23cac1a50356014461c42e985d21e52613c4f9184d07de0fb86a89c1f1b642df41f783ee0bba5acc5b50db20f2c36b4a1381ae) (ReplayFast.packedGroup 6 0x1a162f586090d071e0431e84d48c3f08ac83d94290666254a26ac22b00220f3432984d50ac2196c707948308060de448a8aa911f513563298ecf09a916a6355850d0b5214f42f0861e89ab2f9c5e0896f00221aac40b9105201e1fac0e786830a1a16a42eb853d08062caa0e7c37912de08e440b8bab0dce1a143588bd917c2276c47b8b5b17ae137c78184d502e20ff48e881b5039e4cec4b94781816a07e400884f9220a155c32989808ee302d4375c1f9015f2f9c882405b815e051420a805a88db104c2368ba88d670bbc35580330722104c236920f16ed0f361e689128bd7091c30544bb86f22fbc5e984bb17c1138658885af0d822084a4c837909c22c44360882311c24e9c1428b031069178e1e293428b5f0de49eb43bf811a1baa10bc08b0056085ca4143bb8c6a12a489f80a70e95085ea42841c82fb11b4019414782c647b2066c6ab0c6a143445a846f028e4b1466c817d03c21b3c425407d8c6a3ecc2d740578092015c066923707c60c1423f807d13690336066804900ae0f8c065821727720ad480b40cd80ae012403ec0b1034e022c1ef93c707823e741f18a6f0ede1d7202bc049019a015c1ef83e3246e278c4da849b1da6070c12083df0386166c03e434d906a4e8483540cd8092015c4f1877107c60f7c1e08057042e20b432a80cc842f288c9ee8787077503369e383df042e0f8c02b80110ac603341308b7a80af015c35580490712178a033c50d0edd015e02b804900ce0a2e9e381330515019e2f5806707c60c5c4c585632a9e2dea033c04907be0f041df83e3026e04cc1a686b31f661dbc41687c70262019a3b7c59f292d1ace02483e305ca0f7c1e083a1026e17ac25181ab034e04c40b7877100ce20b432c89eb0d822084413876f0dce0dc4a54866315c50d3602483df026e29bc05386b30ee204c40248137026622ac1a645eb809217ac31a9483051511a631a846909861292145c635278e0f7c1f18fed1f660b541e087810f1e00b409e828b08d21f1a3c0cfef169117ae0248137026617ac02487810d671acc0d2478180220f7c1e083e30f0220b45148a2328424f723c0c0110cb21334261860b0fa6058c41e434d93d60d3491f4067a7ba1e040338e08869b1ec41b8834d14f51e2e3058c1686070694a3a8534824318f492b89411f361a6c3c58f9d016247b40d381210f1e0c0c1f0478fa8c61b5466c478b876e237c46b93ba8d6747cca3f430392821b5c0e282d70606406c2bc84a882830504a1f45af88de501a28cc46f02f2160202bc04900ae09f424285970b36167494980a71839015e91b863521e21a54232859d1692036405384f1202a06ac6d8805708da1072242d2370b764a5c2f784e91815119691b85bb252e13a43d542fb88ca225417d86d885a700c481941d3a5e20ed2003d1072956001a0bdc48502f5053e76989272035033620b8f6d1e962acc7128a43081a09d462e404980920b4c578893d06e20334359804905a6086c0e9814f15e2086c1d886b10d82208441487c50fc21464286864319b20ea40088587203114661d88ff10a3216bc0e8937283a701245c09368829f194c0e988cf03f2053a2e7c6e70b9d1ace0248ffb0d2736bc4d642d380920b4c58683b085a70334024821b01da0ec435882a31fe101261b893c700923e1c16945c188de279a169c0cd0d261aac7cd82d30b82441480786b1040629f2169c0490d261aac0668f9b00220b4c3c586b3148e205c41a86c90ea23fd43bb883f15c627445a780d515091e2e5a08add139654f41118a8085a7033416986530fd627ac48146938d26291ca988e088d6754bc2f546938ca627ac5ca86c70d121a4c9188ad680934f1c066878f0dd2012400885570d661aac7cd935714f90126066878b0d5652342b08845098213c47cd859d026601223c5c78f0dd21e2c2e08011201e145c3588b1e8f1f03343c791950d650126433842d0091219e2ce872510191e3e3c585c10ca62e523c5c0cd0f161e3c3bcc5610ef11e3e3c586e90f1e03349ee859724da004494b85ef13d653823c7c78b019a032c09985970f1e522c94b84e90bde1c946f5880d905a0f6a3c5c0ed0199168e2d188748f034f742ad8a228ef3279c8b088448d672a8c008462784063e822e7cf3d1fcd074e14281d3015e02a42e780890b7a54fc5a4451995de2b4c4e0448585121e021bac63d24fe1b3434d869706e90b4e286846f05a64594201802d0a32175a04dd0f10d2a1a6c31a83b71fba1d1475693bb038a18b436c8db1094a026c1f044218dca48a41018a8a855f11bc157862686eb0a148d1877f23f60ed2066c0cd15d203341ba83bb06e222b41c14375819a02d40fc8371162e479c3f5882720262c34589422390fa4922066c3790446033410d83750c6e194c4f78c1b202e3fea1bac0cd016a0dc4111842104364d7c53b8653012e0dd2210c64304350dd60fc89ef0b8641ac3058d1c84470dc405a81f9278e004420585dd0fd612149aa8ad88377441c8a840cd819a0dc411181bb1395088e1ba948d108a271c4e785870b2e134400882231391033605a81f906e2271420885dd138e03343f64375a91a21142b0859b188a190c66240cd8f6e03320ddc421138502d60dd80b5242a02d40dd86b306ea0de44ee8bdb17d61ac42aa83730d821b1436386c3104220a45f28b6117ea)))) (q (q (ReplayFast.packedGroup 6 0x50c35f820f10b608ac2ca8bc10f2908b60128b110c162f9c3c7822d03f20b6c125c143049601e456d8b092365092e134826d0452435418f422d8d8220843f3825f097506e612587de804b3aac0124141844a082413240af8f6e4d22012c1411476217c057802504a251bc14981b90d7e15840ed8901276e08b44834293a8de155c358861306d6210451c81f9024a02d2128c141147651bc0dc814114761ac44b3855528de088478a814114761ac44b385550d8220843f3885f015e09441168293003600bc09f80170806245c89685c907550a4e0578251045a05043558a3b0d62259c2aa946f04421b0441087e710be194c1d5912d08062eac28685a9235e2caa128c14114761ac44b3855528de088442f80af0d7e16543298bab0bc616a2110c6c11042134c3094141815e192405786bf04561654012822104a248dc0928293028221549f18fcd213e4522149c22104a202bc91b8125082e063c11c8025052a215c430848f00f60e2a128c221015e1e0431e86831159088605786bf04561654012822104a218f40588ecf0526158c4098f9a85271afc0db939510f214e49d7425184422f9c05780250526158c20b848f1ed9088605786bf045616540128be70442158c41d82691e3a01e40a483411d650886110863d09aa02ba110c781015f0adc2f58a3b015e0944588802528de483c2ab84251eee15841108a38856f02bc128863b004a0c2433f84f5056e48dc64b42b7815e009412883090c1e02d40fc8787015e009412883090c1e158407d801111e21bdc26b855708163db2128c0af04a20adc51d946f024a06e215bc0af04a20adc09ed1ed027a02c40d384e1246e1af419a874918be2ed4a448b7328c50ade01280af04a2049420b848f1b7e48dc42b86cd22fe2ed45b99293056e0cb4641859b0c350be611482f904d5094658880af004a094451d946f0aae1b0441087b1080217ac21283f71472103444543f78ac2076c1fb45eb86f22902200c0b503f2097a128cb11015e009414a82390802120431e82510112023c65494830952158420184d109ae00442ab8e9f0d821f7c95f44d786f223ea25dd1e7126509460578401004a215c128832d112a1b649934251815e100400886bd0976540c588802503f2135c2d7825108063bfa128c63d182e12b40b082511a4641622d7c8570d7a2d62270c4f101520c1c3be44d7880212eca81863d004a377c366405b8416016a25dc025015e10be2b081db10ae16e42cd889518be0cb4105861c880302bc05a8209041610bc2b084010056034c07086f7087213ec61a442f816a07e45889503091e3bfa200c0af0ac20bbc6fa89690a5e0fd435586bd08320cc48bf881e8717029499043358d363e6a196c22914f102be58880af0052023400c802701120cb4a39894f0b5e13843608021117e209c25d84d105ca473a196c32d129e02ba196c0af17ce1e3c31e8ece815f2c4405789671476155436088210f620cb451c953123c904be01982ef025d0cb60578b1112ce28ec2aa89e505b7184c360882109a651ba021c6bd008502be0578b11004a16bc36088210dca158c6f040af815e050c7138b1117ce1b0441087e71c3646fc2019143256224c212fc6c110421f9c8f38841178502be1238be7004a1af40578333044a08241b3826902ba058475983411e3902be01286eb12fe02d402d80af039f019c5988c5f12e203ba057c6eb016a016c17780af00221af45f383ff025e1acc0e7405b80f2016a097c33502ae04fc4b8812e8443538410fc6430755085ea378a3b0373293c51c40258372192401286108373009430a41af805200641094025a9e20094342863d1e2a085ca81809f065a04ae455860a813f3c5404f80b1090208e414a85631f3634643ef8cf4813f098412f82de80871d940d7838a804b032c3428025024a105ca81923703721afc115859500222f041e686590cb6186c077833b0a4e17f403d8d550ca617d4131815f03f219ac271840108a623744c083790d623bfc206840b1775009611082db0ac6105c0dc860909ee2f9c35f822b0b2a1a140c78011079a135c130812b1f9a02ac929822b082e2f440958239052a0cec21784170bbe0d1401981dd08ba087c909873d00861be4012809f1bde3a742248e94804b389401292051d29135e13183bf10cd088616d8563082e06e430484f717ce097412f8220891f1a041bc85ec844308ac2ef8239052a0d140088bdf17a20b1c11090730eb6242462342db83721a14149d473039708ac0e081ca84b308ac0e5c3cd10c107060a18d5483731a14305863b061206e42f584d712820b6c12982590452089415d82c1012202940e58293035e07042769326839718ec36686970d3243144a08417129e191421b81c102b221bc1b2813d039600cc2dd840109a2114ca818b110d8220843cf848f0d010b6e31d90c51282253c18486430f8e07e413182bb06ce0d8c0b082db12a216fa3e3d503162231ca26bc5eb09ae1a02342d4f10d0a212c43e87c70c7a22b665488ab84560f3432c865b112b1b64077833b01521df243ec84b0c121dc431e8ecf109608ac1e686bf0b2a2f0434287710c7a194ca81883b10ce2bf40a49553003a29fa433c07b10c1212e342860b10ce212a437c15902c9219e321832d1622540c4ef484b8d0a1f1ea81878f907602d23c3d5032209) (ReplayFast.packedGroup 6 0x2f0435e8595079a0614118801104be2f0411586bd0b2a0f340c28231184a20643f088170fd6004420583030a96219c0b64303a56e082a12fcc6718f231b46348c0f05b1092e03d8258846346fc3298b0084434d447e88f0904062b2a012c1b7004a205c3f581b723ce080c55b840b156102b662880ad197d082e4de8aa1158a2adc4a58ab0836f4e947848acc80ab351c9a88a02802f1afc355850d202e18fc2e486a90662188c8b2400780aa279402a81c102861aac002800703f20824105801705de100ca5591b30d7a091c427833104b2182c2ee87eb02f606dc6128816836f50f43ce859f01dd05ee1e5822904960be2003c05502861aac35e8247002213dc0e5860b000e0cc41e2823106ca05ec29b8161107905ee1f9888d0835001e02a86bd048e072c305832d02f6050c0db94ab0356001c0d2901b038a20c20dbc143272a1a9c2888971203606920bdc1c1028650f4077859f0992224a02aceab00a902b66598c751946136416c40718c72131202ac00500e21af40088055158a02b455f885b019902b655e85530d8a14242c482d9106a137c3df8ad1200606dc5664055828601c45758005015a088413e83c500aa05ea110c14300e21af400280ad04421a9c4b88303000a216c61281f900d10886355819521fd02b60a18aeb015a088413e83c502f508860a180ad04be4e5429b8017044a4a942718fa902c206ac321822084bf03346128403274903360a18aeb015a187462f89710d7a1aac8df850d00ce033448d825f0aee03bc2e9807b044a098c13483150c1502b60a18079082a02b212fc1570eb1092e0b0836080e300140388aa1158a2af455b825f157e1b142c485091032205c7d887e10dce2b3c3218ac5156e054c568824b0b61097e0028ab70d7a050c355885b238a46fc28688e10022441c2a58a8f09b20a4c363935520122b44373824b87b21992038c005085201c40fc824b118e309432184f91fa2389463b424b8d7a050c35581bb002213dc9ca86a70496182c118898f1079092e0fc84f9178230947e88653081631da038c24b118e3094038424b84be182c12544298d7a050c355885b237e143488384030526097c30593a51aee0d0469a44219a6e4e92149ccfd0d7a1944324864f01de0c0403d816504c60d5c1f986a90c86174a038c8170fd64e9410191e705260096628840b18e900167558025000a006401482150842118c47a80710aba10a2038c8f510f6135c21486b1081a01c2231c0890ac221ec0469237016a49bc06f8e8309ae155c214c37911dd10860028905084223d42ad800508421a4c47a4421800a24149338421104224f436086b109ad1086012800528e21082213c22b26d9078e4a681e2880315842e0877887ef0ef4246885704820f821cac3bd0e25085e101834c800b3aac0024155822203bc276831c800b05540028216844318041314155800a0094a81815516221b04200882082ab0e5400295030442009459c801117820de421088210d821ac40aa942317910e560028025072a0fda200c01106f21f9c790840087ef540c58886c110421ec43f3801106f20fdc18c8401979e505454a43f797962a6c5d7820321650e56a8180111782194c4b783791d222da45e440718d8220843f392b6800b00149c78220800b001451d802500e100161108005031b1584483833310ae317c0c6438b84ca09a41b5807b0a62455ca14436b84ca09a40ae807b22ae0d821afc561120e089419981db0c3e4db41718159031b1b64422400597ce001458886c11042182c012822106f244140fc818d06d6051409f86bd1756108435985d106620d7a1b5c02517ce2c4436088210fce1abc62a8203153e2a5c54d84251b9e0dca002cbe7004a001411086bf04561654116837917022a5c54d8a990d8a0dca16dc22b0d7e1aac29a85370d4e3e64a14816105c6098c18f8109022224a425684a70c4a506a116c6ab0a1a16a411691af0a7a1782116c6ab0a1a16a40ca83310fe900161108025000a08b416d4335884a3c6216dc93717ce28ec88286b10d8220a43f088210f8a24dc4b386390286118c2019395237e140c5828a0e845b0884002893717ce050c01281b706f244140c6cbe716221b0441087e70d5e080c54f85c325622c2c0c641b782862bac35f822b0c1206dc7a685950b9a21e2002c025000a28ec038d46f0aae1ac436088210fce0de45048fa30756479c32985ea800b0884012800517ce44140388b110d8220843f38025044200140a183790d5e08b420185d5237e0636101833d153e2a5c54d8709153101c60128221107601c2002c1430ac2109c2148f3b120e14dc351807b031a06ac002827d051244fa116c221004a07e40388b110d8220843f392b106f2080c54f407182861afc116822b082a1654038845d0ca609f47d442218442540c491868084430884012823d016a0ade2b081bb0a5e14dc28785e103ca138c0ae80fb0a5e143c15b860b11110ade80b86530c7d08f60a1898f085108861108be7107608f2128c275090e0e3211ec64916222f9c01280b502861aac11e82508527050c304822b04d22b6c62442518d8220845928b0b084108b61158143272a14dc7cc942902c20b8c0d5839504c50886012822d17ce1dc4128825f147651bc358822084bf08ac12f826302864354440425f8286263a128c0250ee2)) (q (ReplayFast.packedGroup 6 0x3b042348c131fcd05ee35a82030bc9004e0bd8013000e0962134c5c30b4509965c58315194901ae5b2831517fd0146028806a84bf141419f91da84b3001412c860b080636bc63d8563190e308c6408c8d084a137c5c78f771f763de20bdc013080605ec003800504b236bc63d8bd5190e308c64084df05b2321412f8ab904ca27d45e086f30d8e2e1a132c6bf045616548a4809f08d608a6335822884bf308c64384df11623e4212cccab1921092e28294b684633f3429c84aa84530994134807910aa4edc30383a707de0fea105c20305da4c7a0fbc51b0d0e1a2494385da815b170c2eb8f090fda1a247864013800e00140fb82290c1608c40098cbf1886158c63d820b1931004e00980ad1e124c12118c005190e308c64684df023908a60038005045208c462185170ca63302118c013102e1fac4d28b6680271a1c344801307aa4d22114d351044f194c64741f7800e00146618c9118ae07dc1048cce84173db421290d11eed08262ac81f5256202be34480af0fd907de0028cc318ae001c648855903d207d68e483410a3507a63638bc117490636403802282f713dc0038417000a0304097886c815b205c41a87eb0f664ac48e08c8c802f1af42f14007800e0fdc00380fb000e005c056812b825610ba056c0070d7a15842dc859b10ae005c3558065028a02b411282290bc20bbc077852f18620fd41ab8418815b001c2b085b90b36005c0a08857067602b4305826a828333142df40ad800e005c0328145000a158429388570b72166c19d865b178203bc612807b04c607e410482ef0cd1019642b85610b72166c19d949b0d4e14442878c5f00ca19ac077822b0c1625fa032c561293614dc287866b1876106a00bc007031a001c00b81450ac2215c2dc859b00aa0044305911900ca02b41128229042a25dc07740ad86d609ac0dd8cc518650196008860b223202b41b5806504aa1ffa056c1bb04b631fa02ac5610b72166c42b86ab0456196c077807b056e19ec13140178ac2526c35388570b72317c2cd8c3701dd001e75580ad271e005c02a8141015a05ec31e81450262001c00286bd0022182c0e793c5069a07e40f481db02c609b41ff93c505b6100c1d3878a83d305142f0861d044a31aa0e7c1cf03d202a4597417b8ba205ec287846c815b005c1238005000e005c02a8141015a13dc008860b025e082c6ed9351102e102c373866118f104be6078cc316de315a056c17b00220c5423a80ad025e30941f4417b827e05142f0866b0c3a0a0a0a0c005000e015409f81f7045a005c0a28855028208ac098919502f6076c0b18227046207d41314231860e0962113cc2522a631620fbc649000e001400b8055028a04fc42a81410456194c69b88170fd61b9c0088227025e102c2ee81f9049607da113c13f079a0614263931b02be1b541b041418d7e1aac19882271241015600b824700a904be6338c6d13e62dfc6348589143d01560038005002e015431e8aeb00b618748ca817b0c16202c69b81e905b604bc2018225028214d488a86a325e507a602d861d0d7a1aac28681cf03d225fa0bdc05b0c3a1af41158bc120f6165469b83a10cd600cc22e826f105e41b4556910f174501560038005002213dc0bd80550c16082c9a88403081646fc12f420b98ee39f45018ca517fe334426c85531bb61bca02ac17b000a001c00886bd04562f041e685951a6e061440b82310fd61b9c105825f081617740fc81f722d601520bdc0050022005c329860b062a05ec8df80ad184a0fa412f431586620f148d1417b8806005c3298007000a05ec61282da82f752ac28691c508ea45940bd841b0cd611cc03c897f10de03ba16dc8190e563c24a8b8a01197e2ff45d089611965082e00280070456005c3558403220e17740fc81f700f245ac20d82ef235e0fbc8fe8c051b1e0ae20fbc26305ca4d4463b8e7d0cca334200bc017271e005c003800505b604c419681f70c160c549e2834d041606da18ac13f028a1af435585d10d6600c4199822506ce1aa40af815d0a5622220fbc32d027e051409886bd0d5608ac5e088550ca630947d488170dce0c5419e86a703ee07e41a6433d8456051400886bd0d5643fc297815f02c60d8413183cb05ca4e6c18f8111094e3f3442486630bfd0c560a286ab082614ac30e8314865b04fc0a280110d7a1aac033885b1662073c116940912e2317c03d860b0af609b411280650bc2104c41e42db800a005c003832d232a4f1440b87eb05b606dc613820b8baa082a16dc005000e005c8ca832d15d6004435e86ab04562f047d4859505b6187442a833d03ed0b6e0028007002e46541968011082a0b6c19ec1f9184213e473e8ca51baa32d2196caeb0d7a1aac286885b237e065459881cf123601ec8ca83150c161c1c2e943158b56109a181c3690955082e1018ac515622af455f8acd067a1c2200bc007000a004400b83150416190c9e280248417004400b83150416539c09f8145004a1af442d850d0d561b0c18183310722280c567872718ed0c0e3218d36802f082c3248bc1002e004412f840b0ca610846834017827e005a105c30300220c5435e80250416190c9e2420b804a1a1c8e291bf10b6152c20188af21a2175c3f687e10416080c6b7832d0e4e27dc2128a00865b319c2128c74862b13dc30580251806376a181c6490456) (q (ReplayFast.packedGroup 6 0x8bc4d5406b9276262407080d31362185427f84df1e3500d6a73816c802700d40098eab10ae001c002806b024a50b4081864f0ca20a0c5d6861a8207001c6be85050022153c2068005207e089c40492450e3a2762035c0131d5600d40038d7d002200149e081a916d650b2009c011006a001c0028eab0e36004c07d8643285a0eac1058d7c8027066400280071d560044009942d0272103459382010a2e0adc1d586c7062a28ca009c005000e00d47558561037a16e46be89d90b0e1424009837707fa31bc9d68a328027001400380351d5635f40de89d90a1215842dc8587207e0044522820113ca184c20584db0bba040c3f2801300d506660028007006a3aac00893c10382066407d942d027210345134199a782083c1334035843e001c7558035000a0a0c0cc82470eca184c16f8377147a088c51942df96ca2f54111c6c704450a0e32488388333001c75580350c860eac3618967000a1c6c6be828313b213e49a886e50d920bbc100834108061f6c396850d148a477c2a5819885071624284828306ee0ff45194283948a2d9410094ad28164922117c27511b5087e01a80071d5600149e084f9043d070650a8377154101a66468139140100d614180691d560c641be8005006a08041bb84f900d500d60e08007000a259c52c88e12756298c0b780351af907060e08007000a20e418a88e1002e4e9c1d5822f04de13e4190897503f2080416f8b7486333aac003800512ce0c6c27c83ab065a0ddc5b286c720d6170c18c432d94661b1c83585c30ca629c218dd03f040228cc186d49910123b6400840698506001c0028eab12ce1c6c034830d062a4eac1d5816f0d8613e410083410e5e2912186c007000a0c6c177c00712ce00141778817106a08043f587b3061901a60038eab12ce0a0c0348839062a4eac1ff83ab030600449a8822d0816184a034c005000e1c6c034831b8d8e28cc1bb8b6480d3001c00288170fd601a410083771286479c1d583198ca62ff2034c6c90e5a1b943ed8007000a2914519831914c60c6c098834100d246fa18dc50d0d561cbc0cc816f0a96160c8ef91c511ca0fc4201813f0c3a1e5c3fa8a70863320643e58171210e35f2186ca5906322932177c34d2a6a28f41bb813913710ba609c8a58859f2ae409c89bc85070014003820f27823aac133c31b05d21854788426584ea0ca488e8ee50c4d088e20882b6842302a4089420982e252a20f4d33523cd06de20181b6830f0f64781417b881a0cb20acc40b096a1c62009c1712801001e0038005002605640bd926f128e268c070802b087225b449d86f7084a102c6da8f0882f7004c003800502b251c44748329134625b435a802b01c210e42e1808f0116182c49d84251dc63dc4936870512f505664b6947111d224ec044808b0d8e0ca40ac895f0a0a153c75781a710a505663639267246e25ec429850907fa05c4417858720da0c3414b4013800e001400989a328e223a44b686b50b861b1c194815912f6499c4af894904bd056635a88c8802719244c489b11276194c4d582cf09f20b940fc83bf29ad001e00983f7000d055e1018222800f004c003800502b20cc435e83c51782005c62f836502ae05ec42b8b4506620f141cb92a90b3603bc11286431aa20a341cc80a5030d05ee00883c50d7a522418a817b081a0a0c0f492b10cee1f9c5f18211157907a665193cd16d505ee6468ab902f632020acc013000e00140f4815904120c2442b80110c8619443278d510e022254085807b014a105c907948b1bca4e045ea8bc72a6a099c5ff424b8a9e092a104c15903d2001c0028345002209941044283881a329c2198cce84cb00442068005000e004c28b826509c21d2469b8a1084cb182c20b8dc1056d08265ea8c8d192225644ae8b8719021b1c2128f09080a103c141415983d208ac13283090412192c326807b01de05644cf936c84cb08ac00981e9000e001442b88ab0022196432d80c1067603bc03d826303f217743f687e70fc61edc40482ef0a2e20d476a86c704c90bbe64888bb18c10ade7e8883506821f8c3d98b20844f1f9c3d885dd0682148a0f4c013000e00140f48857002219443278d51060203bc048807b0c860824113840d1a6e06da113cab916e250bc647420b8a0a153c9c241e9802207a400380050416001411386c7174219dc5c54227881a00140db420b991a2ae45468b8683d3004c0088005000e089c0f48005056e1b1c10542b7881a2d945c58a8f0a9e263492284d129162e42105c40d000a082c9d28abc8417103400285050a9e4d7492282b704162a6459c8ab6856f2fa459c8bc683d3004420681e9194e14142a7935d248a31e459c8cb6844f2f546488ab9170e080c995822684ef136ca1240139d56004a134c5c3075908263048ec4802708246d780070026001410480c118f632045ea8c87056e19240218643191a27d464786b50d8613e436486e504d20d0439687db0a0606649c04209800e004c63d800505de19240088209197e0cb464c4209841209da196c4250d6a3f8c3da87f1250909de0028ca31fc61ed43d987eb04ed0bbe9a88643191d0b6e058809f04623dda057c0af0bad0ade0028c811572308c101864918323232141c6b50b861b1c9aa826920d61fc4373850b03f617a417386dd0e7a4cba0bdc42502f506360c68ed884b3) (ReplayFast.packedGroup 6 0x19243218701025a105c94d843709ea01ec9f984091bca2de4424948b084a1ed47fc8bf517ca06d432387f7058a3e9202dc003002e010c2708c968087009c00b8003000a3aac0668e7b0d62155436088210f62010c90a824715da04b2021c027000a000c75580cd0d6239ec2aa86c110421ec400b804326b24e3c0d740278006005c013800518960c2402a8bf910ae194432780fb0c921c0421b889509ea01ec20b8de480ab032c00b40278006001465080171d56009c638805519921b0c40c87b710364fcc1238c8a80ab190c0014027800a000c6508017197a3aac3248cc70d6a010c32185f113fe332421285c7271e04b409c91e51d361ed2001c017004e016c0658003000a033409685050be2027c02a92150812388202ac055033631c2001c00500b6005c06585f3004e1aac2b08857037a01942dc8125027e166c11981410676000c32d8bc101de2e3492d81128007215c2cd833b0d7a182c88c826b05f209b463f80ef00060d5c618405b80b6009c0388016825b3aec6454071800a13dc63d8bfb0ac601c435886c1002220843d894f11d764fcc90a4071882e325463e8c292622319202dc00500b63aac2f9405b804e005c02d84f7000a032c2f88e7b15ee072c038412b8d8a1dea02dc005004e13dc75585f10be6033473d8af70aa6016c038c0cd0be2182c94d84251eea476488c88931ef616249b04027802e009c03888ab027901c600b8027019601c445580050be2033404f929b0d6a04ac9ac8ebb0a0a04e4918412b800a17c4066809f13fe322c02a91f8813f23e46174071802e04ac013c005002e009c755863d016208c42f88e7b019a154c04f80710ac604b435f822b0c0e16542e58228825b00140668e7b0be2154c31e82db084a4a6a038c9e5002d009e0028eab0be239ec06685530be6137c013856300e2016e5e086530fae3a4402d40718aa6182c0388f79084a3b1c7bb4027800a3aac73d85f1019a154c26f86bd004e2f04329822b0fae1654116812d00b727fc72e8bf8804f001475585f11cf6137c00b805b019a182c8ca8027039e04b62808f44819b3a14650407199122fcc76889fc804f32f46508c4b198e0634664401780e2009c00280cd025a01c40138017000a15b40cc9215038224dc0eb41c1804e005c05a935f0ca235420ccc005004e01c4742812d002e155c358864303322eaa096c071004e005c002856d025a070490a823d03af387475d41c1802e009c00280711d0a1ac42b6855703320a8c7a2412d800a009c0388f271d0a1ac42b685570d82209c373882326f6005c09692151c3a136c1928ebb1f2206f45f2412d800a009c03893591d0a1ac436088210f6204b40d7ca371d7504b6013800500e23a143588f270d82209c373937b002e15841af81db2516182c21a8f77084a4fec5d84071802e0a44002812d004e01c400b847b072a0ef45c688d482db0434aa74027804e3aac0028618804f04b400b802702da001465081c1035e322c625854f0d6a109442b86510c9e0e046a880ef0b0e029c0608ff883830014564800519962fe402a94028333149c2d7948a80ab1b14363805482db005c0d48027800a009c65089ff189605b46458199035f192466341998a9e04e428285210f5e1eec83690030b0e4a74954864307422e7c61f910e82db03ec00b4027800a005c0138ca113fe312c64585050272153c8ed81d70d8a01565cf8b451961009e00b802706be0152013c017000a04b42b08ccb15922fe41768c4b13fe3284663860b084a05b46388027012e34749ed416d84720d140ed8907086a08947ad8f310716096c83481e71c5e3a647a190fd0c5504b61fb8016806b1b1443f40278e7600d200bc011002e066401341039d56033200bc0050206009c7558f270abe192462d928b0d82209c3f8816d002e190c10c812d0bce171c64e416d804e157c3608821000a040c7558f270c8625bc37240cd86f61242038c37b14d5009e0028cbd004e00141bb8eab17f1009e038800514da06bc066864f0c9210dc2b18c7b000a32846638c8b084a1ad46e48643004e3322066c50d0d561af4002885b1942154c17a862919921b0c0b68143272a03348838292835f040c0028cca80e3040c0028cb1199601c42a98ca080e300140d78c8b0a0e19246508cc70b121ad49578425200a1ef43df8ff918e21f143ee840300e106be0028eab0d8a05b44638b9f0c92328466385890a12400ca4c87bc82db00145fc89ff271e07448dd8c708207040c1bd8005197a040c00284df0472197c30a820f159207f41758d7723a1040e081816d033306640028e748333001464a86b10aae403c36393c7172505b608180051979040e0818eab02da28ec0c3c55f09be1ac4161416d8206001453641039d5605b4002855f02062f04329896f06e6061c5ed41038abe137c32f860b2516040c5889013201e20a46ed87e11d8e16cc6e783d9084a2f6a0b6ceab09be05b20c3c4df030e47420b6c00517f22b2417681031782258c5cf41038cbe182c8e88ddb1b4a01ae0888880804f171c12f401389d62bca003c6ff0951001600380050026022c00c8027011221cc0d7820106ee247c9a588e900d648dc4298815026205241ae9267291a1d844bd85870f8605c4752896c80d70014003801310e60ddc48f808b269623a44398201035e01ac93d88a10c86))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec2c18301030600cc36781ef04c506de1018b4a81e32ffc9a88bf880e73ecc2be401b803611bc016c639005a3b34366869b0daa0e62016c5790179006e31c86cd011a18e434c869b1436006c01684a880371a6450d869b011a006c016cead09d5006e34c94070d56160c0c1955300261cec1c9808d0c72197c2b284810e3e129406c80f10212028c33f80750036185c320828900660f943088239005a01cc0db805d0e6e349c6978d291a6234b422182c9010e12c40d990b4836f33cc6748ceb19e233bc04384b100c60a0a039c6ed0dea1e0c3af84611b3a1d0c6d5402d9a4233846ad8d5d1ab200e4039879908c1006e3558ea70519004e31c82af002628c4366811b00360b0415d80a90e95006e00986390d9a253c51882af003609fc15681b68037046c34d894f0c720af41cb80a90655004e15786390af2119c00986cd0d36046c7468399073a147405484f30501004e157846b08ce15e40478639005a006c19c87f31d1a0e7428e83c304fe02a4160801300360ada157c2af0afa1a6489442af855e02f2140c639057a0b04579828110210bae0568b3a85bf1a7c23842db800628a204dc09b0587000c1d442b7981a2642151cc8700064dba148c59705c61b5a066c0cd14d10a0e3a185750ead0196a8590ab00c909f614e87de83ef422c07c41eb9a661b320dbc4eb0951067e0018057272d04b61948203249209d40cf87e505ca41b4a7683dc8137000c02b40698a9e08ca012c13d004a000c5a680cb03ed009604d802500d24e3c63a4069998e06dc0348cbf28da04b20dbc0250d86190c666412d84fa2b340968e65140100960db8cc7004a1b1c9e38ba0836f01a404d86ab197e000c5a68cc7036e1b0c8788ccc836f0c9c9e68ccf036e20d47fa8343026246fc6518cb31baa314204dcc8d025a28040348003169a0c9c6518d4f0bf24f346634069825a000c5a68327198e4f3404d8ccd0d8607ac034427d881631420f5c9a308fd026e66393cd00062d34193812d013607ac63a827d050622dc6594283825a28040018b4d064e331c9e681eb18ea09f404d8ba1291a328c2c38a1e83d7026c5d08cc7279a000c5a68327025a28040f58291196605c415182830a12328a151ca0102622114a46856129c626ec2a487210c163b2c733429183d6026c096840085070d0c3b087690f861cac2b8819d22aa114c0488c0883d7026c5d086c7198e4f340018b4d064e04b4034c06903d5026e09689a30506026c63a4283998e4f340018b4d064e04b44d1847f04fb1204646806926460d0c34887690bb61edc45c4265853646c20fbc36f14e104b60fb89a304ca331c9e6812d0ec241b413e82830356029c1ef87c1169109f65668ccd04fa0a445d0412d80062d3419389a3025a0d0c538813107be0f8c3e082ff2a8a1b642dd426583ee10ac6518265191a331c9e68c7500062d34193854b23721ee43b583430262275a132c78d03ef331c1518c8d04ca32fc9e69323260a07da151c2650527000c4f1426584ca000c1454265959a333409b8ba10d860994663412d86de04b2148c32904ea4fdc1c3428382420a0a096c00302590a0e66393cd02620a0c5d0835d0ece1fac8ca8c8d1b2e3142141ccc7279a4654646800300fa2d34659832706861da43db9477081a314213ec27d198d09ae0018ffa84cf000c301425f93a604e4594425982722c9a123c5970d321a542bf86d703860b8c599423d8006380a11dc37114bd08ce00183b127de2cd2116c4c111c508ae40280310e4508a6114822b1bf211046fd422b8886111477d42299dee37dc2268ef8844f229439c4225841e07f46ba4223841e26e45368a15144a29520fed3c114da07f4564421f843e08660018218843f0dec00189b28433188458741e1800628620ebc00302b5073e6fe8c608397000c9e141c1858e08ec970405b8dfa1eb437d906101a2016c2ef865f0c1906f602b821a835f022404784a8827b000c467412d825a04f431a894108c904f6242812d835e0a2c469812d014e1f22096c12d035e069c0e2813d252506be0968b0711a618f405881a7035e0714949837505f506be1038464825b165c096419ba6a213e440b840303f21fdc55340ad815a190c5a940ad8cbe02b44e9807d15ca1b1c0cd84031696194c7848b4c8337197c05689d304b22d2c237865f015a274c8a48a8704063f9c2688b0716522c3c2068ee90bb902b60cd8b4316a62d2c32981af169a2cd42868b29027202b48f284030b9e1ed20d7c18f16a606bc2018cd9258a11bc31a88d30ca62d3436781bd227e2d2c784811d0d8e134457284a90306014c0f041bd835e100c0de8ae50d8e3c245a541bd835e100c66c92c5050a0a245438ae722a22d2c1018cd51e1106be9628cd9038a18d4469923d1fce3b04085865701dd066e0c780ec8187469c35280c283331a6c1ce41419f9a3b1c86884a4827b09f45a5412d90c61212081c203065209d490587e50fde41b43aa83d3070d03ee0a194e2819b0dbc5a1409f81b2035c1e740718bea483a032c4b1090620ca02dc43b069d015607480d70641010e3d392d8800b00b400d821480073aac001800512160de44cc40278b0e116200bc4df0fb1000e0018005020600140018eab0c31000e00b800300861694013830904720a540028055019a17c4358855700b6485442b864f01f6) (ReplayFast.packedGroup 6 0x4849e388e68243021c041812112f20b2c4ae917d0f9a1ddc43242cb8142405a164c00311a1061e4b988e68243020c0408987030e239c43287750e56048442891b1014206f680b895c8243061c47388650ee61fdc3d18751010202144cb9199232e227c4d481210c8625148ce89ae830f0edc24e896b030e21440bf9407133a33f41cd874b0c5a23120c3c0830102028480b895d02723ffc8d840d981b2000c02b8011046606f40c3809a837b000c32181bc829f0f7c00683c1029d0ae684982c0806700cc2de94e882fb023c0be41c181fa0b1c7ed81c0856f2af402b8aba855f1b144cd4169882e10740298168849736ec12542a98a9e4a6214bcb0d052d0a7e622901d0a6e05147dc4297800606f4596429189e22112147c5c311950a06012800300ae04f213fca8300ae2a1a07bce8b020a03dc6f6427780060dec59a424789be3ccc9194235881609da113d20509250836001937283e7000c1d841e180062ba20eac00321cd067e0cf81e0838727ac700417983925302073c00301cd05460408bb88247000ca13410f848624aa085c0d7101d03c6001909881db0b6c53a40e980062bc206cc00300ae2bc202fd18724b2120c926405180060dbc5a94043a722198a00acb9700060dc456e400d802a014432d8597052e49b400692bb03862cca006c01500a2196c936800d0a7e2cca006c699001a036400a859700a20a5c35d8de929160a3c3948a56802b0034021859700a20a5c32d86530cb21aec06c926d002a2d8c0e180ef051e4b9438880ed2915003602180510d7649b477e948b0a4e03642cb805f01d216bc24c800c81d30144021865b0b2e194c14b865924da00540e187d480bf010c02886bb1dfa165c9cc80d900be1602021c0030b2e048c028865b0ca60a5c29386590d76192406c926d0ac2522c02185810afa070c8f8869901de0a3c094810b02fe4cb415c8b8480870144a45865300061aec07486990d4e1ca402140e980a2196c2cb8653052e149c35d80d924da4aec0e1828f0db24bec0ea405f800622a2028d48b0986165c02880e900be531432e8519053d017ea4584c30c8605e410686950cd90146a45926d00a249b4a45805f01b2165c087869f0d7a1b442be92bb23e6182c078410fa4da522c02f84c301b2165c36b829101de043c00183cf25ca30f2078c45302ca043c5a48151043603c400840ed821e0592071cdff13ed017e071805f2916089c07685970c86048c29385610c5e4cb4a6280b503e6182c06086230acd038e113865729160364321852702c649b45a2853f0252038a113d48b0a4e165c113892f09d208d434f8695092d08d6148865c844f017ca4582270986083400a4227a916149c2cb869f0afa07560ea92d8841b165c36b82910386210c32e41d58ac21b6a02fc5272916165c02f869f0d2a15f424b89410c46522c2cb869f0afa12f4106926d0da20e8c0ea8a52844733e404fcdcd087e36fa02fc5970dae036402f81c302fe000c147405fa916130c14885970dae03640bc8c8300be088c001809e8447165c2c082912916130c0bc8c8308de47aa0bcc5970c8624bc00a40f1844e00943748b3500460e1460f40e38c1626840e540d984fe522c12380e30b2e0aa406b929701b2194c078801481b3165c13f82a901b2522c27a92970216043c140817921b2182c4d08235041e02d470f822285530a0412381791c2d0a7e2cb80ed125e1972140c27f2916091c2cb926d0cea044409485ef1bd603b427d427fa916165c13f83e10dae0b5c08882de84ff522c123817929420372123c4c3291505e62cb80e304fe05e4140857d048e12f4a4542478b2e038c13f8179050215f49368247055245fc34a829106fe18b4185948b021641720bcc27f0b2e49b42dd817909860a7a123c2471f350aa62cb80e304fe0a042be8479005e061406b85990bde302a140c69f0a2a37cc36b427f8b2e4aec2c086990a263e74264917f08f108a61ae800315c906de0db8a8683df142417e41af89b2124c7498718830313dc68b40f196aa456a016c003005a29ca05ec409002101f6193824a80e7000c099405189ea1c02016c36f16a1006e1b6800316a1004e009801b0c7200b40bf807d00e500b6321801b0c72004c7ec8051005a139c039c6cd0d363f7a016c013003618e47ec90170c7200b44c884a480a318e405e8072805b18e44c880510955006e31c801b0c8600b405e846b09ce463a016c01b03de03c401684f301d206040d7822d0b0107be31c8228805b03c4275801b0c8600b431c80670766072a078c01b0c8600b431c801301e212a438f81090cfe07bc9d382ca83df004c31c801b01e21c7c0f786d500cd07be2be92a511f9019e366869b072d00b600d80130c7200b407880670ca214fc0f784eb045300649338c6283df18e464d867e835f06049b28a1a80cf18e400d80670d9a1a6c3a24067803600b40d7821b00cd06be31c80f1066206bc29f83c50ca21af494e9471073e13ac154847d03061c0425484a50826028c01981ef06c506be19886990afa1b541cb40f182fe463a033c639005a19c425484a500a6100c0d780130c12006c29f801121a2019c20e90eb0062144c3ce94070ede165c39d83010ac631ec0788d070452305436a83d71e25019e31c802d0ce2129429f84a900a606bc00986ab0e82498428680670826)) (q (ReplayFast.packedGroup 6 0x5c08e81e305de092c66886c30331092e08e86952251078e17786bb004a1a542e3912919a106660ac8327002e04741778c7b0d5a066465288991b5e33220ccc159002e04740f186bb004a1a54193910b0d9214143bb8ca700262e2c7cd898b1c09056600b811d0aca31ec35e8b2905d61aec01285c70d861af459a85050d5a0b7c8c490e515c9047663d86bd023a2ca458e8b4b0d7a2cd435d828f0049047635d802518f604741518c9918da0a3c65e411d8332047435d8c61004a308c0ac8c8a8333047419386bb004a31ec0cc85c30ac6105c00880c10495066608e8bfb064e1aec3218505004a442c664418d991e0634611411d802e31ec6408c67017a319c35d8025033232941288ca709ba047465042518d76009434a869f05fe27dc8c48b8b19420be4229858302de09449668abc85f30be401242ff930a1ed43f58ca105fb1c6400841998332190c65342f9924a00420cccc670d3e066428f868908b2256c3fc41998d7600943da87eb2562328200bc6bb004a1af4356801705f206641518cbd1982082c62142f9a7020be20ccc6bb004a005c17d81990d7a2ca45a58b5104162c3a17dc5c30b8e33220ccc327002e4f149c086bb004a51143db80110e12321476a8cb0802f005c35d80250d7a190c6618b53194e332c65b83270b86066200bc6bb004a1af400b82a319022ca464283271916170c3848c22802f4e0435d80250d7a1ab400b82f9966a324c36282f51941005e35d802505f232f435d802505f232c435d802518f6162400b801085f319dc00842f5864e21d2177c69f0d9e336213bc27703950bae1758b5085bf2cd48fc89d283c7078c10fc0ad14d9078e35d802518f61ab42e181e3064e02b40e58277024203b452c86c70a0a4a24206821e83c71af40568a2a839f078c0e7426999962e949408268830b080c5cf40f18d7a16ec2cd880c800b0b7c00281850006015c656819f13160f8c46080f083773fbc0539290830b061400193c7026606ec5a442df87820f7a0b4c99102d1042e32c865b076e28fc9e9810b1c290b6e32c86bb07c605d63ae830b02e90b5e32c865b0d7613c436c81758b3a1eaa002c0050b42167c001819f105a0f8a002c175000a06ec32a88470f561a7c67e8b488377126c0cf4005a1b205d49e380050dae19541e08863016a0614099820f04820f8a0c2c0cb033d00163688005232206f2002c1750da24f1c34f8cd9016a190c00686531fb210d4002931b05ad0016002820f030a13f41ed825d04b606ec5c142d7a24a00442b1860b09ee1f4a0bad0d900ae003416b816f263605d442382da82eb0dc44e687a102ea2c8a16bd3c721b2015c16f869f0d5a1aec14b86c110421fec2be845329320b5a16fd3c721b2015c36b83a10fae1b243bb837129522b7a16dc57f0b021a7c28984c90dae11e47f7872485b30edc8c8827685af2e644618b9a850f1ad45524283850e4bd203fc07f05050b5603f910c859701fc29942c980fe15d2150c07f20750a7e03f86de850f01fc36e422d80fe408210cc07f20a1068e63b8ab704ea2dfa0aac1390e060d0a056c239033e08e40568155039502b611c800303960dbc0d18219169608042b48b51015a419458e41a38d8e09dc076415586de08e409081550472000c0cf82190346154c2a780cd045a2ca20d1c23902aa067c0018b4b0402234c1508b29034608b6a46829f1089068e0aa8239033e08641438003019a16240d18f7d1e3a265450982d3037a4484889822d0ffd068e11c81a2854308e40cf8003169608045b5821882ab08e40aa81a391d618520aac239033e0a848d581fd0432000c1b78b4b05920a841b780030472067c06688d3235607f410782870242162478f8a13037a0f041db81a315ca3ea45a881551e150a8614380110472067c028836f0472067c0018b4b04020a8406682c98ac22ca45b58120854308e426f82d902410a1e1b7800306f62cea057c40d0d0e02ba142c0cb030d09de1db81bc8477137c00841ff833e28aa0c3c18714c506f61ef81ca83331c24008418780060dbc59d415584ea0d4a076c00315ca0dbc519405180a203b2090c12106de08ea090c00304ee2882063c1d5081a09aa050c4c11871021e0068cbc80ff021c1bc807e810f021c001807f00ae0dc445e408780fe000c1b888a680ff0b2403f836d1239021624c91cc81070a141cd83c9169102060018f8c80ff265c050807f1352465c40080c7037901fe050807f113e1b3404080850d5625744cb80c70ea6466203fc07f10a202040428e270c6e2574063877510ca239c14280830d9a066468581832aa604e4692408390a2020c043808112f245f43e6872d2361031e03f88510106020439591b080ff01fc041808507be031c09089a922fe1a5c0c3877f02a9074e3e080ee82ab18dc14281d282430f7c4cb919710061ddc43283b711cd031e06389a9113e265c04080852369031e44f83df024201fc0408085132e0554438800311a2466410183270e9e1d347fa906d0686219409888e706b2126caa280c7076a16ec2748ada82ab0f8c4cb889f03fe020404282e505421d3c3f181550c6624e480b828712b905560428081113e07fc17282a10e9a41b43e1874f0fc60f7c16a82390742048403f8083010e255c18e8155021217642dd81a70d1a1a3c2c3838f0ae6239c0bf89788243) (q (ReplayFast.packedGroup 6 0x35742dd8b4728aa01ae0c786da809f004421f8445088608e4022825d003a006417286ab0cfa04a4a6284810fbe002418281d5058609ac6168666808b01b400e80110d56027c20b84812a5a127c3ef8d1a8053127c3ef8d10803b004434b86950d560a5400e8fd9041e3f144c8825d049e4edc21a8222803b0a5400e8029009e0114004806100e233e2030c0091f6a007c989811104720044355803d00e2011c6ef85630b6a346c6f18d63016651840da818f00d60f448474047889636fa01ec03d007635aa004c04500320044023867d0012182a023cd1b214a088a022c26104aa02bc0228d1b008e0212022c0110d561b2c6ba8d1b1b0e37346e990a500c2077c1f58dbf087a011408b40af80323b1c004c3830011013e01480af009e09846ec404f815e0074014803f052a00440278cf31b8a11146ec8dd704ae0302057c01d005200fc14a8011015e013ca968029052a007401f80af04ae02dc060c6ab0ac600a414a801d007e04242dd954521a502de0018b7b0b7e31142d380e8809f04243658fcd2a8e129405b801f009e444c35585bb15f902be3658107015e3f3405ad547094902be12a82610d2e1a543038dcd04c2004435586cb0882377c2b181630b7607acaa2876d009b109409e403f80221aac3658d15007e343c20b8231095234441f88443083a013466d403f8022112468d826119b500a600e80290057543c0088dd91a3619e4a968cf92a8e02ba014c2950055007614a801d005200aea93802a8053007401482950d5600fc30a8611016a0a5400e80190d56067c0fe8d7303960d6463d40b58ac6072c2dd83df062e19042678c4e807f0a5400e802b833e089200ec029052a0074048802b007e05646e6403f85a2006436582311f6a20947638031298a1904146402b803a024400886ab0d9600ac6ec8dcd0462105c6df84490182111c67c80b515b6377a015c01d0122004435586cb04ae098401584ad007e33cc6768447091233d413385632a8a16ea01fc01100e24b52015c0910d561b2c20b8481046212a46778d6d1b020fc4079909b17da1bbc69686f9007e356200ec2d10122004435586cb01a610fc221802b003a36da015c2d10032044408e802b1b7d034e031809100221aac36580e101a601040ac8cf9005609546df8d87087a0f9c0ef81179bbe158c0b185b502c207ac6f18d631a8a06d408b854305a9056608882d10032047633e831f0706182a070c2d100221aac365800704c233cc21d8ced003b105c25483f1083a0074a6c400780221aac3658dd919f210ec6df841721d644c402680068057044400c86ab226251940c68009076a0f7a014c6cb01221aac0158417046200a400880e102da04742218159053635d4a938d7082b33654a938d90823b339c14d8ce281c31b2c04886ab0056105c118802900320044070854b18f60d64034826a81c30474001840300220b9435580e104d608cc21280250c920564006924501cd038635590eb082e006434d86cb0d320c4442c874507be1dbc3888a6f0986552c254816507e201e420e402b81221b2c0708073046200ac01440738d560662015c0e101220044365843f005612b4069829b1b2a01cc67340d39aea338c039c2612a4d00ae008843d087e0a5435580c1016a00ac14d8d7315b6338a015cd9315b6339a014cd6d0536363200cc6ab0052023400c802b01121074039821501a607840708d0e83c31aac3658ca90333001406040e19ad60a6c6c540d380e61aac365808d0d2e023c31880111122225c443820b110901ce070802b086201cc35586cb1952034c008811b057e13ec12e825b2a5901ce00c808d00520224496869b1e6e01cca334115844a046c08a418d81d604a20bbc34915f5056635581d5058609ac12380e880ab23cc02a411d8d560012061cdd919f2030c00840f1833e07f2061d52d21a202be2248dbe80bf171402f40a585ce0a0a045c40d0ab202bc0fa4083811a023c89f407d814a1d8c183807d0186023c041407d814a1d8c183808b00f9029604480a5010601f60bb8b48800b000c002811d0ca60044135823d04660a04a81817a8047001411e401780fa1a548788017000a008c07880170046001411e870f03c103c62a881f2802f01f432180170d7600940088fbf084a03c40608417241e3d92078c07d0d2a43c200bc017001a4e0435d802500fa008c35e86ad0d2a2cd46498ca1064e1b142e186e30fca4a348788c6680fb063435d801700fa081c07884e909e203748b440f1802e063403e82070d761af408e81591f7e00446f580250b761b4c88c80f103fa083c19a8fc882b3005c03e86cf125d01f635e811d00221aec01282fb002e00349e2938100461ab40608159169601f4650418d8d761af400b8023001a04749c0802505f64f14356801103aa10340acd02d064e1ba41058b34823b001410d4023802e003435e86bb004600946428c811652322c2e182af190a1b144174023800a09aa00bc017000a036411e40178d761ab40128017023a0bbc0ac8327033206340f18cc90d86171c1258c990a0a1c2c62187f10045092e361883f0021078e0c6819902b2005c08e82ef0d76009435681e3194a141417a8e711a6d078e36186bb004a1ab434a82f50a8214147cd8abc831b066400b811d05de1aec01282a3031a32020ccc11d0d2a06648948c908333) (ReplayFast.packedGroup 6 0x54ec67a404780221aaca9d8d04807b36cc6db844319d900ee0039505020a33a2014c54b0b6e53ea010c011007600f400382630d56012c0278ced21d6105c023802919e6041401e8ce5007608e4365899100b200c41f783f11fb233bc2548021055a12ccaa98ce719f2337430585df00061db406d81ad02b6515466f854319ed013e014804b19e610ec677951919f1012e014804f009636dc21f8dc52a323762025c029007a013c6c180072a0a00ec11c86ab0d96105c8758dd90c16177c025899100b200c41f88fd909520084156954b1b2234c482f902f2245013e01e84490886013c6c38d7f00ea3602027c443008e00ec11c80290096544430585df009e17d496a404f8d561b2c20b90eb13220164337803107e23f642548021055a1b6c6c68d2d20be40bc820404b809e00ea023c029000e367c67480110892110c6cc8d9b00ea368a01dc00700de02b40238061007a00a401d8065009618546ec404b800e5414365820f0192077414a85df0096072c1e880770dda1bd481e875f2a3a0bc41628d7880971854a8840478052001c04281e7042601640238d9f19d236642248010808f012c01e80650486011a025c085212200a40f3821300b2083c14a8061007a001c04880f7009633cc66d8ced01f2122467c805b0bea33ba025c6cb095a1aac02582b31b6d012e2ef804b1b7e35fc3a385f51b65012e2ef804b0dda1bbc3c286f901a203e468d85f51a2102460038d9f19d234346cc81f700950216003803b00df18546d1403b8076019630a8cf8807700f401d80478c2a361a01dc061007a01b4037803b0bbe00a4a8f903d0dda1c5403286151bb2011c025954880df177c01e802919c635946b887471ada17d46ba406d80da01bc67182431ac901be124824480db001c6748d67047e35ea030c0290c1a030a01ec0070d960184036860d244a00f46ba82bb01e100f600386cb03ca00f2036c00700da0184305826c80db000c0f28061046d01aea998d7080d3026c940406580521854a9640618c0a00a42fb952d002101563168fe8808f35d400386cb058203c2014c0110052001c02380550c2a368c6ba8d63049200ec030809f1d8e26dc2ef80071b461bb481e951f0c0a361a030c0071b4609243558417093e120413e8d1a80ab00a4027c00704da033c1314047805233e430a80470c1501360038d9b1b5235647ea8d10808f001c6034045800e33a42258d98808712fc0089109008d00f6064820e805307e4268802b007a00a467680430846007400886ab03aa09ac2ee87ed0f2601a422740438022001c6cc80fd015a1aac04f8db304a6182c2228d7f0bbe36e41638b1907c6355c39a82c303aa09ac1ec942101d207642da81b51b7900a6355805929f2010c67780451fb20a5420b80ad090200a2021c04d00b2010c67883eb096e001c674803d03f21aac3658011082e26442408ca9093e3f6415e8cdb04de33e41298ce5003a0b7416181d504d6508446d80e908be1b643cd888e809b1aac20b803d008a3f6414a80ad000e120424f87df1a1a346c129860b1a12177c68183d9021d011602c92a080871aac1f88495083d00fe02c80070d561b2c10782d30426107c24f82b8807b00740e5402b803a1aac0ea8daf04d5007600383e280330f8c004c6ab03aa09ac2088266800f001c00482572a1d00260038009005633e2003c01d0022001c00c920f007a3734001803f060a0adc2128281158d00fe008804d046500f6339860a8033001c004801d00321aac01e825d04c218246718ce5000600fc182831104fe0d2c1a38cdf19d643d40e3832b2a7500fe00882e50d560b0c0ea826b04661414206854f0682010c291403d800e004434b86950d56181c9db8d87005e0fbc6df803d007e0c14063403f8006002467c810d003a220413f834b07be1c446a2403d8006007408d83130c82086c985400780121a5c34a80072a1e4edc67c801f21d1001e00480190d2a483c3088dcd19f219e400381290cea130c1d3805502ea255a015c0030b1d002600486cb1f9a00ac1189547094a3ed40178699008a452400c84bf007e0cec34d82ab2a7e062c158803d0d56007c0a483e50282177c11c80710c0a361c0f58d5302323652022c0090d963f3401582312a8e12947da8091007e3f64030402b801201c4355841700123f3400880471bbe158c2d28045189a00aa022c0090c92483a01fc009007e044425f80450cea13ea022c009007e549c35580112626011c6ef85631d8e044400c819f05ae045201fc0091f9a1b2c01f80b5046100fea8780091f9a01b400886ab082e30442b185a50057374c6ec80651b7d0026004802b2a1e3732015c03f0012007400886ab088610fc6ec8db70c2a105c08d8481041e00ac0dc8d70807f0024a9380ad0089002600e80190472011412e8257007e35b46c0804f0cfa182c2ef8129298a12046ac87df06aa002468886ed055640f410e8d8c809f08e4022825d007e35b412b8d81000600ec00e80110d561b2c6e292d501fe105c875806f09021bb43ef870d207a34442b58341239636a469683af0e221b6c0d08d3f2222353201fc239008a095c12e801d00221aac3658443088a10fc0278d711b6e360c6eb803b082e43ac001856309021f7c2d2803f23960ebc042815b1a8201b43558d5d02ca01ac0d840858b4a000c03686ab035a)))) (q (q (ReplayFast.packedGroup 6 0x666588abf040600646348cb70056004411a82e51c0e039a015ccb1157e00646348c25106a1f8c008840b256d0066015800700323e6c55f401999622e4400c82950006039c145812d196900ae0038019071232c2014c4db0021008600391288033039c0018018803b001c7cd401980220064658801d00522afc0158019157e008465889f9232a32d49e38157172100ae10189f918d2102c04b8d3a8053006459d836f0196298a00ec01d196e01246574021803232c44fc8c85050a2afc1018daf04b1007e20889ed0e2d007600580198092243a005c98b030d00262b0882b05222d22003c6ab000a0024003800b07c6072c03d86ab04d600440258003003a007c010816302ba16fc2dc832b003254340d382330142153c1708bb68043002c00f86ab000e0f8c135801d0012072c03d8011009606ac0108161005216ec261950d00320b8c0e94029801200840b0800b003e06940d586ab000e0f8c135801d039601ec0ea80110096000c34b86cb099e16d419581c5003203bc3a5841723960b840338147077634e4572930b16a2040c57d4021803e069400193de803f1aac00383e30006007ca9a836d04bd007e3558009000e002c1f181cb00f2008420e83e521d6552c84f801f000609ac0ea8011009616946938d211a5a04041ec806315f6278419380290a9605843e782331a3e08140fd814d25921cd414f4029800e334c00583e30b7e1cfc26892590585008600586ab000e0f8c135801d0012072c03d8011009636646ab83d92a6a34ac0b1815d0b720cac00c401f80121aac008804b082e45ac6878d57000e366400481cb00f21aac1ec953513c234ac0c98d011a95007635586cb195248dc37b8aae8033000c0038d991aae34f46d383d902ed002e3558011003a03a40ea808b04d5002600480210cbe00440058019089600ac26580290076010c0e4911b223210c484080450c121904018802f003e35fc109829702b6090c6b58a6d068a080c0e0402b8056002c0088019088a112c2268021007213bc6e2403b8016152c0b54029800e00a2015d4fb001500a648680752a4100660058021003200a427794fa8053002c008800900421aac20b8ced087a30ac67791190c820a5a00cc00b00220084003890d19e611042238cef00ea33b2005c0110042006467a803f19de002c676843b19f219c4679400b8032002435590eb0016337c0e481d680171aac20b801919ea00fc6778063000e33a40158029007a011c24f8053239633cc20e803b009a002c16382c519ca0204673400b99c633c42588239000e33a400480210cbe013c02a8ce700161b543af82cb19d50156018802105ba190c146404f84720024010865f000e1b2c14a8a91057608b40d6874a809b1aac029841d0d96105c0148239195243ac0048fd904a602a405882ad19ca0cacaa58ce719d623fc66e4047807a006401580290472336c35584170902001c67480210cbe1b2c33884a907e226440b48ce3013a0b1c1628ce500aa339a01ec01919f100a63088cf88033002400386ab0052132c01e803f1b4236e420b954707de3ef42408d191322006413e8d72807f002401080072a5216d4038890c807b00a401e802100e613bca9486711bbd00f60048021000e0c3c4864029802200843558029082e027c01c8449087e00fa01cc0110d56105c01c4029802200a401e843f0042027c224803f8ce2371201ec0110073027c0108671007900a624080070d5600a46e38d9b0072127c688803f0fbe0a5414e83b91ad900fe0038d9b0472092401f8d6c80731aac2b180070d96366c3558ca9002200246ac80391b860fc48e58bed1322044c6888d2d00d60cac0cb8249009900e60048d590b4a371401080071b3603f4240805d0cbe12c427287a905921b546d440298d561b2c654805d00220084221802909de00e41d78dd100620f9425b804f008e35c2027c0311aba001c6cf80090042197c16991510472084403f832b1b59011e6ae80071b3e5414240805d0012008432f8249208601fc37686f51b5a1e0c3af832b05c6117c00582110c2e0a346c840399aba001c6cf80090d560fc48e58bed132234540898d311ae20cac0cb827b1b5900a635580110886158c014402b8c920082014cdd71bbe19c40104019849201b42fd8d74801300743558019001200ac0148417000e36646de86ab1aae06d41ec80391a56057c2dc81231b7100e60ea80ad00061aac01c908f031e011a014c0210052001c35584ef0246013c2b18da0809f1aac014802109de048c00c8009005602b4027811f02be36e46ee8d5f093e552c0da83d91a32063c823404f8052008427786ab15f9012e35580c68013006401480210012012c6ee804f1b961aac0088563087e13bc20b8dbc809f000c00386ab097e4c4c21b80110ac636f432084ef07c6086c615404b80120064014805b1b964c4c0278dbc80130064014804b0012016469f805b888a004202cd3131a7a013e22580108013012c00c802900421aac6a180090022158c21f84ef082e34f2025c0190052008400381bf009614ec2a18003001236846e388ed04563612004c6ab0ac6001c35584ef09da0f8c20b80091b66192421b404b803a08ca00cc6ab003233d42dc8c7a803300a401080070d56158c2778417003233b2023c0492a6900a60148021000e24343558071008e) (q (ReplayFast.packedGroup 6 0x16740d1412d802e16ec94b86d709d20372060c167006e02b409680c0806f000c09881ab2a8a16ec01b803109420d6a0b3d48d0b3a04c40018561085a059a0d8c09d1f16039a0d7c0570a6106b6712924c8353389401541a38e4a068636b948d002d001e35d80410cb2001a008c44f0021067e2028010831b103c0084189884a00420c3c553002106162b28188801715fc00541838b02002a0bfc583001505ee2c2800a82ef11bc00541758b3e002a0b6c183001505ae0bf800a82d3144c005410b800607fa066c0030199010e085804282c702b410c40438ca6010a0b0c1d11139057e09c826a82b74f1c133414d9fea0d0c01dc203005500b61b6820c804305641a1401381660744050400d802600340ad803b106d004e0b0815f000600840a68013197200ec00680a101b201dc0638097002200b40154161801a000c010814d0026057c65c803b005600440b087190fda1e94074836d00962174106416186da03420afc649004905769a8801a829b002c01d80030c9200343218025003600ac0a684f9002200ac0948203064e029c384806e82b7000c010c0210c86006a010c15b131600820adc153007619240128aff009505661948327010d054e043836d01b501ce12686d6804300840a980f0804302b40158649004a170c2ec87eb26aa01ca006c02102b600ac321801b02b2003400580cf0192000c28480d10d722b520adc159235600841334159801a002c01586490c86009400d845b26721ff43f182fc82af244403b41558406033a0a9d1ab0395053e1b68086800b0014a7f403f800a00fa025c005009500ae002802a80470014011414d800a0bea0a4c00504d1051e00282ea827b00140c2412f800a068a076c00501d904b600282e880a300140284129800a06da092c0050451038e00280e2819b00140664123800a097a012c0050049047e0028d88823b0014167411b800a352208cc0051c19045e002812e822b001469b4113800a054a088c0052a69043e00294d6821b00148f74109800a2332083c0051099041600288528207001444d4101800a260a07fc005131103f6002896c81f700144af40f9800a26c207bc005123103ce002891e81cf001465340e5800a2e2a070c0051931036e0028b6481b300145f840d3800a3002068c0051639033e0028ab68193001463340c7800a2f1a062c00518f1030e0028c6c818300144dc40bf800a27ca05bc00513f502d60028a04816700144de40b1800a2bea057c00510e502ae0028ab88153001456840a7800a2b12050c0051541027e00288a0813b0014661409b800a2dfa048c005151d022e0028ba4810f00145724085800a2e1a040c00511d101fe0028a8680f300145a94077800a278203ac00513a901ce0028a3280e3001452a406f800a2af2036c00514bd01ae00289f680cf00144e94065800a2962031c00513e9018637094850155001e003847880bb05bc0b88869001500b620581ae8037001400d8d37000600b45a8836d17fe032caa28acf149200943c4802a80b700340189293014e18fa00dc005278e006c5ff4059a732002a02bc50d001500160018004809f46fc00540418afa002a01cd31b001500de3c680cb003a00dc05682b2806f1e3400e84170196169414a818f07a200ec30a8ef5017e00c439987310de21be401c8e9701ea026402080371e2e490471440398cf200e415a8e291e2e410c7aa403f805602b401f804f08561e3400e80470196152c52a8a7314b24e1c52f404f807e013c092826a809f00fc01d82c300560a54056818f009e152c1198011081a007413391b909b6398c3da87910f46089c228404f807e000c01d882b003a16fca4f8cc51db9012e001930a807f000c0159237009600349e381a9001600fc1358267009e21ac2dc85bf293e101a027c4111105012e027802b095e09ac025882b00ae08ca025c02b0006013c257826b001a08cc94980570b7e3b74025810680af152c008840d02f63b5414087b50ca61fac2ee820323aa2b3a027d23707c60f7c006804f00ae053a029c54f002101362a5894b002100ae0ea899900b24f1c5cf8053005627fc02d803d187e013c65e804d244225ca027c03d090a166c2ce9491037603ba015cca1278e2e7c0278087001605c41948059159200ac64581390022153c15481550f5e1ee4836872d04ca466a015c04f010e002c28493c7173e05c465e818f00a601644cc8009291a00ac2c39282809f014c9e38b9f0d8e0164564804f1996013440c87cb0022137c65094ad0aa6002c806850d0b0e336498d8cc902de51aa02dc05b00a632f402c804d202e14349dc84a32729016e2d2808680a7014c02cc0cb043d015e0848a6e80a707544cc83d100062d2c029836f14da01561ef849b07822d22029cbf9006218fc027c98b043d013602789ff009a2e7c564800303aa0f7c14583a128a63322027cc8b0272169402788350f6635a2027c6c7173e01369e381d4809712840184049801a002a003c0071c45011e003917e808b001c1c84043800e031201fc007071100f600390f08077001c9664039800e4162018c0070d9900be00386a8805733244ff8b9f137e2b22011c9d30d7227da002c005004601240a1802301b201242b080fb024a24d200cc00701ca43fa005c00b0006039c1b88057166d002e005828501cd002e00c800b01cd) (ReplayFast.packedGroup 6 0x49c0018233030e00d4a19845900ae0f642c3858d0b1603dc05880410072114c0b7918d295225cc14c83a502c500460c480108053002c00f85a5024e003408b80290036099c13586c7105e41b441a87b3102e1e8c04a89a5017a50cc22c91c9130a1fe42498fe3245a06d407a85870276114c22b85930a061f440bd86f902de0e3404c4029803e1694006811709ee105c0cc8f6b0ca6182a00fc00d003e031404e804900160ca4073804d015200fc05a807905e600a400d403f801a007c01f809c809b003400f82c3001a007c0658050803f007c00d804d00f2002c01580ad0102030c363805e8103032c03180af05b501e600f80e9003600ac13394110091013600f800d0c7e00c200fc01f008e0134001800b06fa01e4099838300c501e601580490d8e012c32980250652080c0f78232809b072c014c65300c5007e07480cd01fe0152005c02900f201249e380e900524f1c093801f00f2012401493c70016018440b875110321edc3d2872b010200340258233005a025c861804d08a6021c02b802713d205fa043c26b02224792040c15b0051009e40c87e10262009a03cc079005202049e3802c81030184014407980060204005801f001a01e404381270136029c05080cf01ba01ba053c8190f9608cc09590870056064410b409b8b4a044c26e82ed018d021e040812701de063c0058081003e049c40c87cb010e038c0958193210d021e00f80810016205c3a888190e56021c067804d018d021e0c78233025600ac58a801280f30204005801f001a021c068807f016201e41768129054d021e04080e9003e20643db808104ce021c086836d01f5021e04080ed003e099c40b87f70ac220ac216836d186203cc0534081a78e00a609a809b0102003404580ed0006021c1b680db023e005401180e5149600a42848085017a14943da87a31bce015400d411f803e026c006811f011504d604d800d0116007c0248015023f205c26e86e70006021c1b683f901b5013617691411e45007e00f8125003e0204361801b00aa03b200fd3c70d8a01240748061005a002c025800b024e056c030802b0406007c04b868705da07b200fc02b012e1b14024868b001a034c00f84dd00ae02ec0c04027804e047a005c0470016026c00d802b1c4a4d42005d3c7003604dc0268003024e08cc00586c302ae205c3fb814b06da034409a804901d21cbc0b0816f0b0e00e20a5c6c3018e052c024805701d2053c22980410b0e061c22c414f8d8606a43fc414b8d86205c3fb8134809b04dc00d813100161b0c00688190f961f84133814b009a053c119404d816a0274069804d035e116c0d8414f80161b0c40c826702961f2c006814f004e116c2848f8b1f2e064405b402790321e940988057035e14d42a58403022e396c245819708a602dc0138040829f1b0c40c87e104ce052c09880e9023f1374a5c812b023d052e098800b0092116c015897504de1584a4d882b0d4e21da09bc003003604dc361800b009203a440c87b70296057c016414b9ff647941194137803600aca088266826b116c99c802a824f0034161412581b6000c0a740ed84ee03b203dc11700f5047e02b8e0a803f0284088826b040610441a186910ed21edc00f411b82da05fa085c02b00d24d3c03c40f981f20b0c02a8050820f140c6f88056820b171c01240fb84d63bb405e851e81e3018c16b884481df137413340dd8b120582060c07502720212016c02d00ed025605e8094817303a42c48232814f21845a4802527fa006a047c65300490186005803f026e194c012802b00c2080c3c486c50d1605ac9f881e880c34f1c030407d814e08ec054407b830e335a030c00b009501663c480a6806703647c582328017000c00e80b9076e00fc00583c9078e01f400680c102d605d40d3808915e9002e01f80b9076e01f400680c102d6002c03d805902d2023c019827900c10306015826701d2116c16186c31c4a1fe205cc2d9005601f405c85c504de2b8205cc3970d420e6c0b5816f005601f42e280310c7a1b5c2c3856f0c0501f600d807d04ed02564d2924480f705ac0c14067891a0ef45b683da80c7018c00e807b0056009406580670406043c2e18049278e0fdc362806f02b2070c28481892939019e2e1802323ce0eb43f287ef0ed601249e380e5055e0492031c095004a008c01580cb0172032c01585c3000600fc060812900fe019c031934703d9030606585c300460c9c35b81e9040601243628e2500de142481640b982aa000c0f4832701a10256015807b015a00942e1802300e2012404a8cff00c902560248e27003601b423b93d50b0e43640ff407b804a00ac01180f123ce1fbc3b580ad01e20d0c193810a80a7014c8ed406380fe025c06840379b5e00aa011c0c1006e059c09880cb00c6012400b93c70a0e04e4082807500d60fdc06b80530246008c04a85870b3609041f080dd00f605940a58179024e151c01783510f7902560608167006e018c09c810507ee008c0358053278e01d41948107027604d402486c5001a046c065811d025a068405f83a1005202f497c88990f6a1ebc3d1906d0916124ca54910f08aa0fb404a817304e209cc150406381820f8c188803702ce018c07d80cb026201249e380d7030a09042cd84cd0cb204b408f80b91cc103ae2cd8725291e03ba06bc0eb01ae))) (q (ReplayFast.packedGroup 6 0x20d43cb836d102e41ac7d587e9033e063408486e703f6142c05285e88027001c00581248023002c0038125001e0094015800b151a012a007c039001600ac329801b26ae012a004c00b01a6036c18680d8800f000400e800b00020014015800f0d3a1ab435d80250022020c00480130a96001c3628233105e01640c485090f761512003c6cf000d004e00080050d76009434f852f08063c2436786c5000d0046015800f000a1a7c00d801115f214ba007c005001e00542b085290056005c00d800500c22ab41378012802f00040068635002e00642298c09094a028c32a84fe8033001402b800b0a0602e40f8401780020184002800b00ae1b1411986350606194c2298025020e016200ac005001e015c36286a3001a002c00080150c6a020c0048907051220bc31887c308a600cc0d89403002d0056002800f00c200ac009826f155a006a009c6a72a7e21da007c001000a00ac009853103b614bc472813f080605740028001003200340058635002a023404480df1146027c305800e802b16f40224013801a000403080050056158400886351d9e004c5758535032a16f4201802f008a17240128f090d8a05dc08d40138c6a14b409f8145008a0c0c19b817c8023002c00285610a960034030802b00361b0c9a886e5106a100c3ed8ff50a6a04c49b180e9021608ec2d993570025002e0158001000a0074006801100d2043c078820300020074006800b00361b0c00b40118016006c27c802a8017194c00693c70022000400e806300361b0c012802b00ce0054201800b0262052400b8025040605640f4401780fa496200ac01b0d860882005c0050022000403381c300560074012804f02b2002a008c0310c6a0002005c6c500162324037400b8d8a1e22003c17700ae0102002c007000a002c01c8090800f001c005d3c70021001e0038005001601d40428015002e1a2c07281190bf1005e002800b018220d47fa800300410056002813c800f004401180050016001c024808501ca1b140294005802e005400580110046001200ac00100161b1c40b87eb06fa00440018027005200740868133025a035c2c3859b07fa007c05983a1002900a600586c710321cac417906d0f86005c00883d10546040405b8507202220740b8820918de15c40d982cd12ca12e40a840278d8e005c02482a300a6038200fc003101a06f200bc001003a1b1c40c87b7003e00ac00b8035004d007e00580ab023a479403740178d8e205c3f5882f282a170c055828700dd0056194911d007e006a005c01700220a94008800100c2002c00f8014801700747558133007a121406b800a803f00040308085007a04545af802a802f003400893c701160004008802b002e0074054803d0652006c2e282752a8a01ca008c029003e09ac03b81110022028400180b1064e00dc0a68834806f1b14024823301b2153401d85f88023011c008402984d6007c00886170002000c1b68123028e1b1441a87b3006e51da008c26b003e0044119801b0d86014a00fc00300c200341d480010052007c00e80a0803f054c014801f00361b1c40b87eb007f00aca0a808e803f007c050802b006b080c117402982a61b1c40b87510052007c1b6807f04ea00d47c1401f803e00aa01ac295025100a636386c90ed6205c3a8800100360db4014826f12e605bc01a812900730074000403586ba3e0c098832f00fd00a600086c70ca6009401488b3005500a60fc85910251007e2e286c703360002008c1390059002e00e800d007a48dc02d80ea800f010c0314001803e00042d2802900160df400680071d5604cc00881cf015a01c402a84f7022e158c7d4812f1e910046014800b0d8e007c17b8010800f00a4065801f000e000400586c7106a1ecc056807100ca50d40154011806a006c005800d065200a402880cb015209d40084035801a03e2008c0290016000400b95451492041403940078016007c014800d0192039c26e949910120fe2000c00b0d8e00049aa8835105e1fac3a88ff520da001c035801100de00aca0a80d5004f0094329801a8023000409080290002001c035800b0d8e20bc83680fd0936464439283a100ba52a2003c00100520a4c05680cb00d9000601480012772001c0a1804f202e223419183e2800f000400f800d028606940b785a500f500060008509003e1624005800d07fa02d401a80be8003015c00080290056011c00d85c500160ca43638835234a080406581ad00e10006005802907a2007c2d286c7001a000441a8ff5000e033c05980a90206009c1ae80ad0126526440486c7030e50cc22c81cd0326162c4b9933b0cc9001e00586c7001a007c2d28001106a3fd4a4c87db000e02fc008835d0262065c0d7854b022e16ca008c00b0d8e20bc83694990fb6007c2d2800d0536466c0b781930072161c08b85b0800f002c363800d003e169400088351fea025c05a802700760d72000c0570016007c2d2837d001a52643c887db000202fc01f8131035e013c2a58403022e00442d680250006161c329800680031b1c9aa87a300ae02ec2d2837d000202d401f8131009e100c08b8492807f1b1c364872d0b4a06740b780390b0e045c0c3900c8003015c2d28027231a0004229813f031605fa01ac187006900a600f812704ce002c36392350016007c3638267105e41b49aa87a30052) (q (ReplayFast.packedGroup 1 0x182c0088013000a000431e8141004a002c0068003058608cc0e181891e2a00b400a800900921584415817115563b8a00ac329031202b400186c70b86) (ReplayFast.packedGroup 0 0xac0068007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35862 : (runProg 6 (evenMask 217) (s35862,get4 s35862 0) p35862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h52 h54 h64 h76 h80 h90 h94 h100 h107 h110 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35862 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z879 26),(R Z5049 u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1706,(R Z5650 u124 124),Z1706,Z1706⟩,⟨(R u119 Z2656 119),Z6798,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4214,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z5215,Z1054,Z1054⟩,⟨Z1924,(R (R Z5759 u107 107) u124 124),Z1924,Z1924⟩,⟨(R u57 Z2938 57),Z6977,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4441,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1215,(R (R Z5445 u100 100) u107 107),Z1215,Z1215⟩,⟨(R Z2082 u100 100),Z6039,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3384,(R Z7499 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z641,Z4659,Z641,Z641⟩,⟨Z1459,Z5543,Z1459,Z1459⟩,⟨(R (R Z2345 u110 110) u125 125),Z6422,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R Z5093 u107 107),Z942,Z942⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5669 u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2744 u54 54),Z6856,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z284,(R Z4248 u124 124),Z284,Z284⟩,⟨(R Z1099 u54 54),(R Z5245 u124 124),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1966,(R (R (R Z5805 u107 107) u114 114) u124 124),Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z7054,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4469 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1233,Z5466,Z1233,Z1233⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6110 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3449,(R Z7576 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z683,(R Z4703 u124 124),Z683,Z683⟩,⟨Z1553,(R Z5579 u124 124),Z1553,Z1553⟩,⟨(R u127 Z2443 127),Z6518,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3927 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z975 28),Z5122,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1823,(R Z5690 u100 100),Z1823,Z1823⟩,⟨(R u119 Z2852 119),Z6888,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u7 Z305 7),Z4351,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R Z5292 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5848 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7267,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),Z4535,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z5490,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2206,Z6214,Z2206,Z2206⟩,⟨Z3503,(R Z7665 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),Z4953,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1589 127),(R Z5602 u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2507,(R Z6623 u52 52),Z2507,Z2507⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4150,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1015,(R Z5166 u114 114),Z1015,Z1015⟩,⟨Z1896,(R Z5715 u124 124),Z1896,Z1896⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6925,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4407,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5427,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2052,(R Z5970 u80 80),Z2052,Z2052⟩,⟨Z3326,(R Z7375 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z581 76),(R Z4596 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1388 u92 92),(R Z5515 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2281 76),(R Z6338 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3563,Z7798,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),(R Z4989 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5622 u107 107),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2629,(R Z6695 u52 52),Z2629,Z2629⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z891,Z5060,Z891,Z891⟩,⟨Z1723,(R Z5656 u100 100),Z1723,Z1723⟩,⟨Z2699,Z6810,Z2699,Z2699⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4223,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,Z5224,Z1067,Z1067⟩,⟨Z1937,(R Z5774 u114 114),Z1937,Z1937⟩,⟨(R u57 Z2943 57),Z6986,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4447 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1221,(R Z5449 u100 100),Z1221,Z1221⟩,⟨(R u57 Z2095 57),Z6050,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,Z7509,Z3390,Z3390⟩⟩,⟨⟨Z649,(R Z4668 u124 124),Z649,Z649⟩,⟨(R Z1470 u30 30),(R (R Z5553 u107 107) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2402,(R Z6443 u52 52),Z2402,Z2402⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z948,Z5099,Z948,Z948⟩,⟨Z1788,(R (R (R Z5674 u100 100) u107 107) u114 114),Z1788,Z1788⟩,⟨(R u119 Z2757 119),(R Z6861 u52 52),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z289,(R Z4322 u100 100),Z289,Z289⟩,⟨Z1103,(R Z5251 u100 100),Z1103,Z1103⟩,⟨(R Z1974 u110 110),Z5819,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7074 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4478 u100 100) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5471 u124 124),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2164,Z6134,Z2164,Z2164⟩,⟨Z3455,Z7601,Z3455,Z3455⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4715 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1575 u63 63),(R Z5588 u100 100),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2463,Z6574,Z2463,Z2463⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R Z5128 u100 100),Z982,Z982⟩,⟨Z1831,(R (R Z5695 u100 100) u114 114),Z1831,Z1831⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6893,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u7 Z310 7),Z4358,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R (R Z5301 u114 114) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5858 u114 114) u124 124),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z7300 u80 80),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4556 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u28 Z1347 28),(R Z5496 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2214,Z6247,Z2214,Z2214⟩,⟨Z3519,Z7678,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),Z4958,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1595 127),(R Z5608 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2544 121),Z6639,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4172,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1020 u92 92),(R Z5176 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1900,(R Z5730 u124 124),Z1900,Z1900⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6932 u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4416 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,Z5432,Z1193,Z1193⟩,⟨Z2058,Z5986,Z2058,Z2058⟩,⟨Z3337,(R Z7428 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4614 u107 107) u124 124),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1392 u92 92),(R Z5522 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2313,Z6366,Z2313,Z2313⟩,⟨Z3569,Z7808,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z845 65),(R Z4994 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R Z5630 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2637 u52 52),Z6723,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u114 114),Z5066,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1729,(R Z5660 u100 100),Z1729,Z1729⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z6816 u52 52),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z247,(R Z4232 u114 114),Z247,Z247⟩,⟨Z1074,(R Z5235 u100 100),Z1074,Z1074⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5786 u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z7003,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4454,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1225,Z5454,Z1225,Z1225⟩,⟨(R u121 Z2119 121),Z6074,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R Z7520 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z653,(R Z4683 u114 114),Z653,Z653⟩,⟨Z1485,(R Z5564 u124 124),Z1485,Z1485⟩,⟨(R Z2426 u63 63),Z6474,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z5111,Z964,Z964⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5678 u100 100) u107 107) u124 124),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2770 u125 125),Z6869,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z293,(R Z4334 u107 107),Z293,Z293⟩,⟨Z1114,(R (R Z5256 u100 100) u124 124),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R (R Z5826 u114 114) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z7158,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R Z4499 u100 100),Z440,Z440⟩,⟨(R u121 Z1274 121),(R Z5476 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u110 110),Z6150,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3470,(R Z7616 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R Z4724 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1580,(R (R Z5592 u100 100) u114 114),Z1580,Z1580⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6595 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4115 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,(R Z5142 u114 114),Z999,Z999⟩,⟨(R Z1844 u52 52),(R (R Z5700 u100 100) u124 124),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6897,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4363 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5310 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5869 u124 124),Z2030,Z2030⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7326,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4566 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1359,(R Z5504 u124 124),Z1359,Z1359⟩,⟨Z2245,Z6275,Z2245,Z2245⟩,⟨Z3531,Z7707,Z3531,Z3531⟩⟩,⟨⟨Z774,Z4963,Z774,Z774⟩,⟨Z1606,Z5613,Z1606,Z1606⟩,⟨(R u121 Z2551 121),Z6654,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3752⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4183 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1025,(R Z5185 u124 124),Z1025,Z1025⟩,⟨Z1908,(R (R Z5741 u114 114) u124 124),Z1908,Z1908⟩,⟨(R u119 Z2910 119),(R Z6940 u80 80),(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z334,Z4428,Z334,Z334⟩,⟨Z1203,Z5436,Z1203,Z1203⟩,⟨Z2071,Z6006,Z2071,Z2071⟩,⟨Z3353,(R Z7463 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4627 u114 114),Z609,Z609⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z5526 u100 100) u114 114),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R Z2320 u46 46),Z6382,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3593,(R Z7821 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5000 u100 100) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z5636 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,Z6757,Z2643,Z2643⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5089,Z917,Z917⟩,⟨(R Z1760 u100 100),(R Z5665 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2738,Z6833,Z2738,Z2738⟩⟩,⟨⟨Z268,Z4243,Z268,Z268⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨Z1954,(R (R Z5800 u107 107) u124 124),Z1954,Z1954⟩,⟨(R u121 Z2952 121),(R Z7020 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4461 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1229,Z5460,Z1229,Z1229⟩,⟨Z2138,Z6086,Z2138,Z2138⟩,⟨Z3443,(R Z7550 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4688 u114 114) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5572 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2431,Z6502,Z2431,Z2431⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z5117,Z970,Z970⟩,⟨(R Z1817 u107 107),(R (R Z5685 u100 100) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2812 126),Z6884,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z297,Z4342,Z297,Z297⟩,⟨(R Z1123 u94 94),(R Z5275 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5838 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z7232,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4507 u100 100) u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u121 Z1280 121),Z5484,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6182,Z2194,Z2194⟩,⟨Z3495,(R Z7641 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z719 7),(R Z4919 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,(R (R Z5596 u100 100) u124 124),Z1584,Z1584⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6614,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1006,(R Z5155 u124 124),Z1006,Z1006⟩,⟨Z1876,(R Z5708 u107 107),Z1876,Z1876⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6918,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4383,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5422 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z5931,Z2041,Z2041⟩,⟨Z3317,Z7336,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z525 76),(R Z4581 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1384,Z5511,Z1384,Z1384⟩,⟨Z2253,(R Z6322 u80 80),Z2253,Z2253⟩,⟨Z3546,Z7714,Z3546,Z3546⟩⟩,⟨⟨(R Z783 u12 12),Z4980,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u28 Z1623 28),(R Z5618 u107 107),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6682 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3758⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4203,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1046,(R Z5210 u100 100),Z1046,Z1046⟩,⟨Z1920,(R Z5750 u124 124),Z1920,Z1920⟩,⟨Z2917,(R Z6957 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z338 7),(R Z4434 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1209,Z5440,Z1209,Z1209⟩,⟨(R Z2078 u100 100),(R Z6022 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3373,(R Z7470 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z629,(R Z4643 u124 124),Z629,Z629⟩,⟨(R u28 (R u26 Z1407 26) 28),(R (R Z5530 u100 100) u124 124),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨Z2336,Z6402,Z2336,Z2336⟩,⟨Z3606,(R Z7844 u52 52),Z3606,Z3606⟩⟩,⟨⟨Z864,(R Z5034 u124 124),Z864,Z864⟩,⟨(R u65 Z1700 65),(R (R Z5641 u114 114) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,(R Z6788 u80 80),Z2647,Z2647⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z882 26),(R Z5052 u124 124),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1712,(R Z5653 u100 100),Z1712,Z1712⟩,⟨(R u119 Z2657 119),Z6800,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4215,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z5216 u114 114),Z1056,Z1056⟩,⟨Z1925,Z5764,Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z6978,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4442,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1217,(R Z5446 u100 100),Z1217,Z1217⟩,⟨Z2083,(R Z6042 u80 80),Z2083,Z2083⟩,⟨Z3385,Z7506,Z3385,Z3385⟩⟩,⟨⟨Z644,(R Z4665 u124 124),Z644,Z644⟩,⟨Z1461,Z5544,Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z6430,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5095,Z943,Z943⟩,⟨Z1765,(R (R Z5670 u100 100) u124 124),Z1765,Z1765⟩,⟨(R u119 Z2748 119),Z6857,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨Z286,Z4316,Z286,Z286⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5247 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,(R (R Z5809 u107 107) u124 124),Z1969,Z1969⟩,⟨(R u121 Z2961 121),Z7060,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4471 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1234,(R Z5467 u114 114),Z1234,Z1234⟩,⟨(R Z2160 u58 58),Z6114,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3451,Z7582,Z3451,Z3451⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4704 u124 124),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1554,(R Z5582 u124 124),Z1554,Z1554⟩,⟨(R Z2449 u107 107),(R Z6526 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3955,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,Z5123,Z976,Z976⟩,⟨Z1825,(R (R Z5691 u100 100) u124 124),Z1825,Z1825⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6889,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4352,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z5293,Z1129,Z1129⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5850 u124 124),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7270 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4539,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5492 u124 124),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2207,Z6218,Z2207,Z2207⟩,⟨Z3505,(R Z7671 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R Z4954 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,Z5603,Z1591,Z1591⟩,⟨(R u57 Z2509 57),Z6630,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4154 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5170 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1897,(R Z5718 u107 107),Z1897,Z1897⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6926,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4408,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5428,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2053,Z5974,Z2053,Z2053⟩,⟨Z3327,(R Z7381 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4599 u107 107) u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1389 u92 92),Z5517,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R Z6342 u52 52) u80 80),(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3564,Z7799,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),(R Z4991 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5623 u107 107) u124 124),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2633,(R Z6702 u52 52),Z2633,Z2633⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z902,Z5062,Z902,Z902⟩,⟨Z1724,(R (R Z5657 u100 100) u114 114),Z1724,Z1724⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6812,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4227,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5227,Z1070,Z1070⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5777 u114 114) u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2944 57),Z6987,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4448 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z5450 u100 100),Z1222,Z1222⟩,⟨(R u57 Z2099 57),Z6054,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3410,(R Z7510 u52 52),Z3410,Z3410⟩⟩,⟨⟨Z650,(R Z4675 u114 114),Z650,Z650⟩,⟨(R Z1471 u30 30),(R (R Z5557 u107 107) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2406,Z6462,Z2406,Z2406⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z952,(R Z5100 u124 124),Z952,Z952⟩,⟨Z1790,(R (R Z5675 u100 100) u107 107),Z1790,Z1790⟩,⟨(R u119 Z2758 119),Z6864,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z290,(R Z4324 u100 100),Z290,Z290⟩,⟨Z1105,(R (R Z5252 u100 100) u114 114),Z1105,Z1105⟩,⟨(R Z1975 u110 110),(R Z5821 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7075 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4487 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z5473 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z6138,Z2171,Z2171⟩,⟨Z3456,(R Z7603 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z4716 u124 124),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1576 u63 63),(R (R Z5589 u100 100) u107 107),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2472,Z6578,Z2472,Z2472⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4107,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z984 28),(R (R Z5132 u100 100) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1833,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1833,Z1833⟩,⟨(R u119 Z2857 119),Z6894,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u7 Z314 7),Z4360,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5303,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R (R Z5860 u114 114) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),(R (R Z7305 u52 52) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,Z4559,Z493,Z493⟩,⟨(R u28 Z1349 28),(R (R Z5497 u114 114) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2242,Z6262,Z2242,Z2242⟩,⟨Z3524,(R Z7683 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),Z4959,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1597 127),Z5610,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2547 121),Z6642,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4175,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1021 u92 92),(R Z5180 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1902,(R Z5732 u114 114),Z1902,Z1902⟩,⟨(R u119 Z2905 119),(R Z6934 u80 80),(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4422 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,Z5433,Z1195,Z1195⟩,⟨Z2059,Z5994,Z2059,Z2059⟩,⟨Z3341,(R Z7440 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z4615 u107 107) u124 124),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1393,(R (R Z5523 u100 100) u107 107),Z1393,Z1393⟩,⟨(R Z2316 u46 46),Z6370,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3570,(R Z7810 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z847 65),(R Z4995 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R Z5632 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2638 u52 52) u55 55),Z6725,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u90 90) u114 114),Z5070,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1743,(R (R Z5661 u100 100) u124 124),Z1743,Z1743⟩,⟨(R (R Z2717 u100 100) u124 124),Z6823,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z262,Z4235,Z262,Z262⟩,⟨Z1075,Z5236,Z1075,Z1075⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5794 u107 107) u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7011,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z386 u80 80),Z4455,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1226,(R Z5455 u107 107),Z1226,Z1226⟩,⟨(R u121 Z2126 121),Z6079,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,Z7535,Z3427,Z3427⟩⟩,⟨⟨Z654,(R Z4684 u114 114),Z654,Z654⟩,⟨Z1487,(R Z5566 u114 114),Z1487,Z1487⟩,⟨(R Z2427 u63 63),Z6478,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R Z5113 u124 124),Z966,Z966⟩,⟨(R Z1814 u100 100),(R (R Z5681 u100 100) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2800 126),Z6874,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z294,(R Z4336 u107 107),Z294,Z294⟩,⟨Z1115,Z5258,Z1115,Z1115⟩,⟨(R u7 Z1984 7),(R Z5830 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z7168 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z447,(R Z4503 u100 100),Z447,Z447⟩,⟨(R u121 Z1276 121),(R Z5477 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,(R Z6162 u52 52),Z2186,Z2186⟩,⟨Z3471,(R Z7621 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),Z4904,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1581,(R Z5593 u100 100),Z1581,Z1581⟩,⟨(R (R Z2480 u46 46) u64 64),Z6602,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4116 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,Z5143,Z1000,Z1000⟩,⟨Z1871,(R Z5702 u100 100),Z1871,Z1871⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6898,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4364 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5418,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z5883,Z2035,Z2035⟩,⟨(R u127 Z3256 127),(R Z7330 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4567 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1378,(R Z5506 u124 124),Z1378,Z1378⟩,⟨Z2247,(R Z6286 u52 52),Z2247,Z2247⟩,⟨Z3533,Z7708,Z3533,Z3533⟩⟩,⟨⟨(R Z779 u12 12),(R Z4964 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u28 Z1611 28),Z5614,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2556 u114 114),(R Z6666 u52 52),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3754⟩⟩,⟨⟨⟨Z164,(R Z4184 u124 124),Z164,Z164⟩,⟨Z1028,(R Z5188 u124 124),Z1028,Z1028⟩,⟨Z1911,Z5743,Z1911,Z1911⟩,⟨(R u119 Z2911 119),Z6947,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u7 Z335 7),Z4430,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1205,(R Z5437 u114 114),Z1205,Z1205⟩,⟨Z2072,Z6010,Z2072,Z2072⟩,⟨Z3355,(R Z7464 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z615,Z4631,Z615,Z615⟩,⟨(R u28 Z1401 28),(R Z5527 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2321,Z6386,Z2321,Z2321⟩,⟨Z3594,Z7823,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),(R Z5010 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5638 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2644 119),Z6767,(R u119 Z2644 119),(R u119 Z2644 119)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R Z5090 u100 100),Z938,Z938⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5666 u100 100) u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2740 u54 54) u55 55),Z6834,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩⟩,⟨⟨Z269,(R Z4245 u124 124),Z269,Z269⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨Z1957,(R (R Z5802 u107 107) u114 114),Z1957,Z1957⟩,⟨(R u121 Z2953 121),(R Z7025 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4462 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1230,Z5461,Z1230,Z1230⟩,⟨Z2145,(R Z6094 u52 52),Z2145,Z2145⟩,⟨Z3445,(R Z7559 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4695,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5573 u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 Z2435 127),Z6506,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R Z5118 u107 107),Z971,Z971⟩,⟨Z1819,(R (R Z5687 u100 100) u114 114),Z1819,Z1819⟩,⟨(R u126 Z2813 126),Z6885,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z298,Z4344,Z298,Z298⟩,⟨(R Z1124 u94 94),(R (R Z5279 u107 107) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5840 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7233,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4508 u100 100) u124 124),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1282 u90 90),(R Z5486 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2196,Z6198,Z2196,Z2196⟩,⟨Z3498,Z7656,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z4931 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,Z5598,Z1585,Z1585⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6615,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3716⟩⟩,⟨⟨⟨Z87,Z4138,Z87,Z87⟩,⟨Z1008,(R (R Z5159 u107 107) u114 114),Z1008,Z1008⟩,⟨Z1879,Z5710,Z1879,Z1879⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6919,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4399 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5423,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z5954,Z2042,Z2042⟩,⟨Z3318,Z7337,Z3318,Z3318⟩⟩,⟨⟨(R Z545 u107 107),(R Z4582 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1385,(R Z5512 u107 107),Z1385,Z1385⟩,⟨Z2254,(R Z6326 u80 80),Z2254,Z2254⟩,⟨Z3547,(R Z7716 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R Z784 u12 12),(R Z4982 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5619 u107 107) u114 114),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6683 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3759⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4204,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1049,Z5212,Z1049,Z1049⟩,⟨Z1921,(R Z5754 u107 107),Z1921,Z1921⟩,⟨Z2920,Z6974,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z339 7),(R Z4436 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,(R Z5441 u124 124),Z1210,Z1210⟩,⟨(R Z2079 u100 100),(R Z6023 u52 52),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3375,(R Z7479 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z631,(R Z4644 u124 124),Z631,Z631⟩,⟨(R u28 (R u26 Z1409 26) 28),Z5532,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨Z3609,(R Z7846 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u26 Z873 26),(R Z5040 u124 124),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u65 Z1701 65),Z5643,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,(R Z6789 u80 80),Z2649,Z2649⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z884 26),(R Z5054 u124 124),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1715,(R (R Z5654 u100 100) u107 107),Z1715,Z1715⟩,⟨(R u119 Z2658 119),(R Z6804 u52 52),(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4216,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z5219,Z1058,Z1058⟩,⟨Z1928,(R Z5766 u124 124),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6979,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4444,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1219,(R Z5447 u100 100),Z1219,Z1219⟩,⟨(R u57 Z2086 57),Z6046,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,Z7507,Z3386,Z3386⟩⟩,⟨⟨Z646,(R Z4666 u124 124),Z646,Z646⟩,⟨Z1464,Z5547,Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z6434,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,(R Z5096 u114 114),Z945,Z945⟩,⟨Z1773,(R (R Z5672 u100 100) u107 107),Z1773,Z1773⟩,⟨(R u119 Z2749 119),Z6858,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨Z287,Z4318,Z287,Z287⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5248 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1971 u110 110),(R (R Z5812 u107 107) u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2962 121),Z7061,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4475 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5469,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z6122,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3452,(R Z7586 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z4711,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1564,(R Z5584 u124 124),Z1564,Z1564⟩,⟨Z2454,(R Z6527 u52 52),Z2454,Z2454⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z978 28),(R Z5125 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1827,(R (R Z5693 u100 100) u114 114),Z1827,Z1827⟩,⟨(R u119 Z2854 119),Z6890,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u7 Z308 7),Z4354,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R Z5296 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z5854 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7293 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4547 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1341,(R Z5494 u114 114),Z1341,Z1341⟩,⟨Z2210,(R Z6226 u52 52),Z2210,Z2210⟩,⟨Z3506,Z7673,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),Z4956,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1592 127),Z5604,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2512 57),Z6634,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4167 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1018 u92 92),(R Z5172 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1898,(R (R Z5719 u107 107) u114 114),Z1898,Z1898⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6927,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4414 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z5429 u124 124),Z1182,Z1182⟩,⟨Z2054,Z5978,Z2054,Z2054⟩,⟨Z3331,(R Z7399 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z4603 u107 107),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R Z1390 u92 92),(R Z5519 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨Z3566,(R Z7801 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R Z4992 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5626 u114 114),Z1659,Z1659⟩,⟨(R (R Z2634 u52 52) u55 55),Z6713,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z911 u90 90),(R Z5064 u107 107),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1726,(R Z5658 u100 100),Z1726,Z1726⟩,⟨(R (R Z2714 u114 114) u124 124),Z6813,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4230 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,Z5228,Z1072,Z1072⟩,⟨(R Z1946 u46 46),(R Z5781 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2945 57),Z6988,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4450,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,(R Z5451 u100 100),Z1223,Z1223⟩,⟨(R u121 Z2115 121),Z6058,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,Z7516,Z3422,Z3422⟩⟩,⟨⟨Z651,(R Z4679 u114 114),Z651,Z651⟩,⟨(R Z1472 u30 30),(R Z5560 u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2408,Z6466,Z2408,Z2408⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z5108,Z958,Z958⟩,⟨Z1791,(R (R Z5676 u100 100) u107 107),Z1791,Z1791⟩,⟨(R u119 Z2761 119),Z6865,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z291,Z4328,Z291,Z291⟩,⟨Z1108,(R Z5253 u100 100),Z1108,Z1108⟩,⟨(R Z1976 u110 110),(R Z5824 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3018,Z7101,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4491 u100 100) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z5474 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2177,Z6142,Z2177,Z2177⟩,⟨Z3458,Z7607,Z3458,Z3458⟩⟩,⟨⟨Z705,(R Z4722 u124 124),Z705,Z705⟩,⟨(R Z1578 u63 63),(R Z5590 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6582,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4113 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z987 28),(R (R Z5136 u100 100) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1836,(R Z5698 u100 100),Z1836,Z1836⟩,⟨(R u119 Z2858 119),Z6895,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4361 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5305 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5864 u124 124),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7308,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z509,Z4563,Z509,Z509⟩,⟨Z1352,(R Z5501 u124 124),Z1352,Z1352⟩,⟨Z2243,Z6266,Z2243,Z2243⟩,⟨Z3527,Z7701,Z3527,Z3527⟩⟩,⟨⟨Z762,(R Z4960 u114 114),Z762,Z762⟩,⟨(R u127 Z1598 127),(R Z5611 u114 114),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2548 121),(R Z6646 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3741⟩⟩,⟨⟨⟨Z141,Z4180,Z141,Z141⟩,⟨(R Z1022 u92 92),(R (R Z5181 u114 114) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1903,(R Z5736 u124 124),Z1903,Z1903⟩,⟨(R u119 Z2907 119),(R Z6938 u80 80),(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4423 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,(R Z5434 u107 107),Z1197,Z1197⟩,⟨Z2064,Z5998,Z2064,Z2064⟩,⟨Z3351,(R Z7457 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R (R Z4616 u107 107) u124 124),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u28 (R u26 Z1395 26) 28),(R Z5524 u100 100),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨(R Z2318 u46 46),Z6374,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3589,(R Z7813 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4996 u100 100) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1678 1),Z5634,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u119 Z2640 119),Z6726,(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5071 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1756,(R (R Z5663 u100 100) u107 107),Z1756,Z1756⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6831,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z263,Z4239,Z263,Z263⟩,⟨Z1076,Z5237,Z1076,Z1076⟩,⟨Z1951,(R (R Z5796 u107 107) u114 114),Z1951,Z1951⟩,⟨(R u121 Z2949 121),Z7012,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,Z4456,Z387,Z387⟩,⟨Z1227,(R Z5458 u114 114),Z1227,Z1227⟩,⟨(R u121 Z2128 121),Z6082,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z7541,Z3428,Z3428⟩⟩,⟨⟨Z657,(R (R Z4686 u114 114) u124 124),Z657,Z657⟩,⟨Z1490,Z5568,Z1490,Z1490⟩,⟨Z2429,(R Z6486 u52 52),Z2429,Z2429⟩,Z3661⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z968,(R Z5115 u100 100),Z968,Z968⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5682 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2806 126),(R Z6876 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z295,Z4338,Z295,Z295⟩,⟨Z1118,(R Z5259 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R Z5833 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z7223,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4504 u100 100),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u121 Z1277 121),(R (R Z5479 u107 107) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2187 u110 110),(R Z6163 u52 52),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3472,Z7623,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),Z4906,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,(R Z5594 u100 100),Z1582,Z1582⟩,⟨Z2485,Z6603,Z2485,Z2485⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R Z5146 u124 124),Z1002,Z1002⟩,⟨Z1873,(R (R Z5703 u100 100) u124 124),Z1873,Z1873⟩,⟨(R u127 (R u119 Z2865 119) 127),(R Z6899 u52 52),(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4370,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5419 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z5899,Z2036,Z2036⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7332,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z519,Z4571,Z519,Z519⟩,⟨Z1379,(R Z5509 u100 100),Z1379,Z1379⟩,⟨Z2248,(R Z6294 u80 80),Z2248,Z2248⟩,⟨Z3534,(R Z7710 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R Z780 u12 12),(R Z4977 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u28 Z1612 28),(R Z5615 u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2570,(R Z6667 u52 52),Z2570,Z2570⟩,Z3756⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4196,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1032,(R Z5190 u124 124),Z1032,Z1032⟩,⟨Z1914,(R Z5745 u124 124),Z1914,Z1914⟩,⟨(R u119 Z2914 119),Z6953,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u7 Z336 7),Z4432,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1206,Z5438,Z1206,Z1206⟩,⟨Z2076,Z6014,Z2076,Z2076⟩,⟨Z3357,(R (R Z7466 u52 52) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z625,Z4635,Z625,Z625⟩,⟨(R u28 Z1403 28),(R Z5528 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2332,(R Z6394 u52 52),Z2332,Z2332⟩,⟨Z3595,(R Z7825 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z856 65),(R Z5019 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5639 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 Z2645 119),(R Z6785 u80 80),(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5091,Z940,Z940⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5667 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2741 u54 54) u55 55),Z6835,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩⟩,⟨⟨Z270,(R Z4246 u124 124),Z270,Z270⟩,⟨Z1088,(R Z5241 u114 114),Z1088,Z1088⟩,⟨Z1962,(R (R Z5803 u107 107) u114 114),Z1962,Z1962⟩,⟨(R u121 Z2955 121),Z7027,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z410,(R Z4463 u124 124),Z410,Z410⟩,⟨Z1231,(R Z5462 u124 124),Z1231,Z1231⟩,⟨Z2151,(R Z6095 u52 52),Z2151,Z2151⟩,⟨Z3446,(R Z7562 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4699,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5574 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 Z2437 127),Z6510,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z972 28),Z5120,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1820,(R Z5688 u100 100),Z1820,Z1820⟩,⟨(R u126 Z2818 126),(R Z6886 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4347 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),(R (R Z5283 u107 107) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2007 71),(R (R Z5841 u114 114) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7261,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z467 76),Z4528,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5488 u114 114),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨Z3500,Z7661,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4935 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1586 127),(R Z5599 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6618,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1009,(R Z5160 u107 107),Z1009,Z1009⟩,⟨Z1893,Z5713,Z1893,Z1893⟩,⟨(R u119 Z2874 119),Z6920,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4400 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5424,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2044,Z5958,Z2044,Z2044⟩,⟨Z3319,Z7338,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z574 76),(R Z4583 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1386,Z5513,Z1386,Z1386⟩,⟨Z2256,(R Z6330 u80 80),Z2256,Z2256⟩,⟨Z3548,Z7723,Z3548,Z3548⟩⟩,⟨⟨Z811,(R Z4985 u114 114),Z811,Z811⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5620 u107 107),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6690,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3760⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4207 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1050,(R Z5213 u107 107),Z1050,Z1050⟩,⟨Z1922,(R (R Z5755 u107 107) u114 114),Z1922,Z1922⟩,⟨Z2923,Z6975,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z340 7),Z4438,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,(R Z5443 u100 100),Z1212,Z1212⟩,⟨Z2080,Z6030,Z2080,Z2080⟩,⟨Z3380,Z7490,Z3380,Z3380⟩⟩,⟨⟨Z632,(R Z4651 u114 114),Z632,Z632⟩,⟨Z1447,(R Z5536 u114 114),Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),Z6414,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3610,(R Z7849 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u26 Z875 26),(R Z5042 u114 114),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u65 Z1703 65),(R Z5645 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u119 Z2651 119),Z6793,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,Z5059,Z887,Z887⟩,⟨Z1720,(R Z5655 u100 100),Z1720,Z1720⟩,⟨Z2663,Z6807,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4220 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R Z5220 u124 124),Z1060,Z1060⟩,⟨Z1931,(R Z5772 u124 124),Z1931,Z1931⟩,⟨(R u57 Z2942 57),(R Z6980 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4446 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1220,(R (R Z5448 u100 100) u114 114),Z1220,Z1220⟩,⟨(R u57 Z2089 57),Z6047,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,Z7508,Z3388,Z3388⟩⟩,⟨⟨Z647,(R Z4667 u124 124),Z647,Z647⟩,⟨(R Z1469 u30 30),(R Z5549 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,(R Z6442 u52 52),Z2401,Z2401⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z947,Z5097,Z947,Z947⟩,⟨Z1787,(R (R Z5673 u100 100) u107 107),Z1787,Z1787⟩,⟨Z2755,Z6859,Z2755,Z2755⟩⟩,⟨⟨Z288,Z4319,Z288,Z288⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5249 u100 100) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1972 u110 110),(R (R Z5814 u107 107) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2963 121),(R Z7068 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4476 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5470,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6126,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3454,Z7599,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z4714 u124 124),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1574,(R Z5587 u100 100),Z1574,Z1574⟩,⟨Z2459,Z6570,Z2459,Z2459⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4064,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z981 28),(R Z5127 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1829,(R (R Z5694 u100 100) u114 114),Z1829,Z1829⟩,⟨(R u119 Z2855 119),Z6892,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u7 Z309 7),Z4356,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R Z5298 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R (R Z5855 u114 114) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7299 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z484,(R Z4548 u124 124),Z484,Z484⟩,⟨(R u28 Z1346 28),(R Z5495 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2212,(R Z6227 u52 52),Z2212,Z2212⟩,⟨Z3517,Z7675,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),(R Z4957 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1594 127),(R Z5606 u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2518 57),Z6638,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4168 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1019,Z5173,Z1019,Z1019⟩,⟨Z1899,(R (R Z5723 u107 107) u124 124),Z1899,Z1899⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),(R Z6930 u52 52),(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4415 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1191,(R Z5431 u100 100),Z1191,Z1191⟩,⟨Z2055,Z5982,Z2055,Z2055⟩,⟨Z3335,(R Z7417 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z4607 u107 107),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R Z1391 u92 92),(R Z5521 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,Z6358,Z2310,Z2310⟩,⟨Z3568,(R Z7806 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4993 u100 100) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5628,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6719,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u90 90) u114 114),Z5065,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1728,(R Z5659 u100 100),Z1728,Z1728⟩,⟨(R (R Z2715 u100 100) u114 114),Z6814,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4231 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,(R Z5233 u124 124),Z1073,Z1073⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5784 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z6990 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4451,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R (R Z5452 u100 100) u124 124),Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z6070,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,Z7518,Z3424,Z3424⟩⟩,⟨⟨Z652,(R Z4682 u114 114),Z652,Z652⟩,⟨Z1473,Z5562,Z1473,Z1473⟩,⟨(R Z2425 u63 63),Z6471,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R Z5109 u114 114),Z961,Z961⟩,⟨Z1803,(R (R Z5677 u100 100) u107 107),Z1803,Z1803⟩,⟨Z2764,(R Z6867 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z292,Z4332,Z292,Z292⟩,⟨Z1112,(R Z5255 u100 100),Z1112,Z1112⟩,⟨Z1977,(R Z5825 u114 114),Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z7112,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,(R Z4495 u100 100),Z436,Z436⟩,⟨(R u57 Z1254 57),(R (R Z5475 u107 107) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2183 u110 110),Z6146,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3469,Z7608,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R Z4723 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1579 u63 63),(R Z5591 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6594 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4114 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,Z5138,Z997,Z997⟩,⟨(R Z1839 u52 52),(R Z5699 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6896,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4362 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5308 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5866 u124 124),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7314,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4564,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z5503,Z1358,Z1358⟩,⟨Z2244,Z6271,Z2244,Z2244⟩,⟨Z3530,Z7705,Z3530,Z3530⟩⟩,⟨⟨Z773,Z4962,Z773,Z773⟩,⟨Z1600,Z5612,Z1600,Z1600⟩,⟨(R u121 Z2550 121),(R Z6647 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3750⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4182 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1023,Z5184,Z1023,Z1023⟩,⟨Z1905,(R Z5738 u114 114),Z1905,Z1905⟩,⟨(R u119 Z2908 119),(R Z6939 u80 80),(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4424 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1200,Z5435,Z1200,Z1200⟩,⟨Z2070,Z6002,Z2070,Z2070⟩,⟨Z3352,(R Z7461 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z599,(R Z4626 u114 114),Z599,Z599⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5525 u100 100),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R Z2319 u46 46),Z6375,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3591,(R Z7815 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R Z4997 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5635,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,Z6727,Z2642,Z2642⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u90 90) u114 114),Z5088,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5664 u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2719,Z6832,Z2719,Z2719⟩⟩,⟨⟨Z267,Z4240,Z267,Z267⟩,⟨Z1077,(R Z5238 u107 107),Z1077,Z1077⟩,⟨Z1953,(R Z5799 u107 107),Z1953,Z1953⟩,⟨(R u121 Z2951 121),(R Z7014 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4458,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,Z5459,Z1228,Z1228⟩,⟨(R Z2131 u107 107),Z6083,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3430,(R Z7544 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z663,(R (R Z4687 u114 114) u124 124),Z663,Z663⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5570 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2430 127),(R Z6487 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5116,Z969,Z969⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5683 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2807 126),(R Z6879 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z296,Z4340,Z296,Z296⟩,⟨Z1121,(R Z5266 u124 124),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z5835 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R Z7225 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z458,(R (R Z4506 u100 100) u124 124),Z458,Z458⟩,⟨(R u121 Z1279 121),(R Z5482 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u110 110),Z6178,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3473,Z7639,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z716 7),(R Z4915 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1583 127),(R Z5595 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6610,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,(R Z5151 u114 114),Z1003,Z1003⟩,⟨Z1874,(R (R Z5705 u100 100) u124 124),Z1874,Z1874⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6901,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4371,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5421,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2038,Z5907,Z2038,Z2038⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7335,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4575,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1381,Z5510,Z1381,Z1381⟩,⟨Z2250,(R Z6318 u80 80),Z2250,Z2250⟩,⟨Z3545,Z7713,Z3545,Z3545⟩⟩,⟨⟨(R Z781 u12 12),(R Z4979 u100 100),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1614,(R Z5617 u107 107),Z1614,Z1614⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6674,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4199,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1044,Z5209,Z1044,Z1044⟩,⟨Z1919,(R Z5748 u124 124),Z1919,Z1919⟩,⟨Z2916,Z6955,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z337 7),(R Z4433 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,Z5439,Z1207,Z1207⟩,⟨(R Z2077 u100 100),Z6018,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3359,(R Z7469 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z628,(R Z4642 u124 124),Z628,Z628⟩,⟨(R u28 (R u26 Z1405 26) 28),(R Z5529 u100 100),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨Z2334,(R Z6395 u52 52),Z2334,Z2334⟩,⟨Z3596,(R Z7828 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z859,(R (R Z5027 u107 107) u124 124),Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5640 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u119 Z2646 119),(R Z6786 u80 80),(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,Z5092,Z941,Z941⟩,⟨(R Z1763 u114 114),(R Z5668 u100 100),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2743 u54 54) u55 55),(R Z6837 u52 52),(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩⟩,⟨⟨Z272,(R Z4247 u124 124),Z272,Z272⟩,⟨(R (R Z1098 u30 30) u54 54),Z5242,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,(R (R Z5804 u107 107) u114 114),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z7032 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4464 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,(R Z5464 u107 107),Z1232,Z1232⟩,⟨(R (R Z2157 u46 46) u58 58),Z6102,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3447,(R Z7564 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4702 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R (R Z5575 u114 114) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2441 127),Z6514,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3914,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R Z5121 u114 114),Z973,Z973⟩,⟨Z1822,(R Z5689 u100 100),Z1822,Z1822⟩,⟨(R Z2821 u114 114),Z6887,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4348 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),(R Z5290 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2010 71),(R Z5845 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),(R Z7263 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4531 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z5489,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2200,Z6206,Z2200,Z2200⟩,⟨Z3501,Z7662,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),Z4952,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1588 127),Z5600,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z6622 u52 52),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1012,(R (R Z5163 u107 107) u124 124),Z1012,Z1012⟩,⟨Z1894,Z5714,Z1894,Z1894⟩,⟨Z2878,Z6924,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z325 71),Z4403,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z5425 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z5962,Z2047,Z2047⟩,⟨Z3323,(R Z7341 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z576 76),(R Z4584 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1387,Z5514,Z1387,Z1387⟩,⟨Z2259,(R Z6334 u80 80),Z2259,Z2259⟩,⟨Z3550,(R Z7774 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),Z4987,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5621 u107 107),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2613,(R Z6694 u52 52),Z2613,Z2613⟩,Z3761⟩⟩,⟨⟨⟨Z194,Z4211,Z194,Z194⟩,⟨Z1051,Z5214,Z1051,Z1051⟩,⟨Z1923,(R Z5757 u107 107),Z1923,Z1923⟩,⟨(R Z2930 u128 128),Z6976,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4439,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1213,(R Z5444 u100 100),Z1213,Z1213⟩,⟨(R Z2081 u100 100),Z6031,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩,⟨⟨Z635,Z4655,Z635,Z635⟩,⟨Z1458,(R Z5540 u124 124),Z1458,Z1458⟩,⟨(R (R Z2344 u110 110) u125 125),Z6418,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3611⟩,⟨⟨Z877,(R (R Z5045 u114 114) u124 124),Z877,Z877⟩,⟨(R u65 Z1704 65),(R Z5648 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 Z2652 119),Z6795,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35862 ok35862)
