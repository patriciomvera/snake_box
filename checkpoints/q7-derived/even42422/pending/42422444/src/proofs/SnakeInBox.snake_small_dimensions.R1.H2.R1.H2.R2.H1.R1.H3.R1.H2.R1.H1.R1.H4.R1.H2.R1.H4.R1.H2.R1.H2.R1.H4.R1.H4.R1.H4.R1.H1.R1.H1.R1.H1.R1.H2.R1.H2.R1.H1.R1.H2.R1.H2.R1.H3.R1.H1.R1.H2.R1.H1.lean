import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s31456 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 100064618266676) (lf 286725) (lf 286725)) (node (lf 58826892337187) (lf 109964048269376) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 1130517867491098672) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 8560181045397803286550) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 1035937874518523976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716796102272647188) (lf 918844282260521032) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023623) (lf 1071938082556772360) (lf 2023623) (lf 2023623)) (node (lf 17249018049) (lf 999900283486847014) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670533) (lf 10469851164) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197744801) (lf 137999715434504) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709890896033) (lf 127555697704968) (lf 123709890896033) (lf 123709890896033)) (lf 3473717)) (node (node (lf 14966595743) (lf 954863182198259764) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 1130493676758532122) (lf 44535120437257) (lf 44535120437257)) (node (lf 860233) (lf 792721505279934484) (lf 860233) (lf 860233)) (lf 3391851))) (node (node (node (lf 1335431) (lf 8456142859) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 13422805064) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1130512370872401982) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 1044926383753330726) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 1035944471588290644) (lf 647185) (lf 647185)) (node (lf 101717107859607) (lf 954875278302806092) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 90170691190792) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 909828291610361904) (lf 3195149) (lf 3195149))) (node (node (lf 18790645768) (lf 918820094346887196) (lf 18790645768) (lf 18790645768)) (node (lf 5033730115) (lf 138004682096648) (lf 5033730115) (lf 5033730115)) (node (lf 15906660549) (lf 1071965570347876360) (lf 15906660549) (lf 15906660549)) (lf 3178821)) (node (node (lf 1008911880453079196) (lf 105561572507700) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 50033081294923) (lf 138000119103530) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288176132714901618730) (lf 7305658332095684329492) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 13690830859) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 14630600794) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 941365585509941392) (lf 1130531063375659082) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956300009) (lf 828753601907441700) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 16644513974) (lf 1035944469642133588) (lf 16644513974) (lf 16644513974)) (node (lf 14832853149) (lf 882795691481792520) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 1071965575314260038) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 918828887084269612) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953832472922519257092) (lf 1130534357749841932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 65428391780423) (lf 7010429357724455305228) (lf 65428391780423) (lf 65428391780423)) (lf 3342667)) (node (node (lf 15235080355) (lf 116556688949300) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 1130512369127571492) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 7674737328758622568468) (lf 69826438324327) (lf 69826438324327)) (lf 3441023))) (node (node (node (lf 73733) (lf 16644104312) (lf 73733) (lf 73733)) (node (lf 4362477613) (lf 8486403099391829803072) (lf 4362477613) (lf 4362477613)) (node (lf 1531287650685304900) (lf 909804095508938760) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056413) (lf 8781695104366632828964) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 864776894657495068) (lf 10403094675) (lf 10403094675)) (node (lf 12886466742) (lf 137998105485324) (lf 12886466742) (lf 12886466742)) (node (lf 15101321435) (lf 101166478606344) (lf 15101321435) (lf 15101321435)) (lf 3260711)) (node (node (lf 6936696433977169445004) (lf 11543756844) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 1130488178931875862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 7305658327697637818380) (lf 135805189808295) (lf 135805189808295)) (lf 3440987)) (node (node (lf 1035927981061849222) (lf 8486403093894271664182) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 1130500274902138922) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047094321) (lf 7674584207470803320854) (lf 7047094321) (lf 7047094321)) (lf 1035913685531148316)))) (node (node (node (node (lf 286731) (lf 105562176487476) (lf 286731) (lf 286731)) (node (lf 10994736874783047434250) (lf 123158187999296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 104465953628222) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 891800697484918810) (lf 2056419) (lf 2056419))) (node (node (lf 112710479126669) (lf 1117002667811340360) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307680279) (lf 8486457146985404858440) (lf 34638307680279) (lf 34638307680279)) (node (lf 14966907031) (lf 792716001010696200) (lf 14966907031) (lf 14966907031)) (node (lf 3219847) (lf 7453376409769309945894) (lf 3219847) (lf 3219847))) (node (node (lf 116558232961156) (lf 8043645193033766928412) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288670369) (lf 12348989448) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345375905) (lf 999903577189629960) (lf 141302345375905) (lf 141302345375905)) (lf 3424567)) (node (node (lf 12819095703) (lf 13422362676) (lf 12819095703) (lf 12819095703)) (node (lf 12101532530700077006856) (lf 101165405528090) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835915977) (lf 891800697082265620) (lf 136904835915977) (lf 136904835915977)) (lf 3285391))) (node (node (node (lf 1597579) (lf 900819990092513334) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 126457528238156) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465225) (lf 1130531062570352702) (lf 5436465225) (lf 5436465225)) (node (lf 7986798647) (lf 111063023747146) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 1117009263874179083) (lf 1302673) (lf 1302673)) (node (lf 100617327796375) (lf 8486511192379956658252) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 104464342564872) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 8781695110963702595632) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 954848890023739420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 137999447851020) (lf 13356277955) (lf 13356277955)) (node (lf 15637979301) (lf 1044949469739221000) (lf 15637979301) (lf 15637979301)) (lf 3211591)) (node (node (lf 1335331) (lf 1035937872303685684) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 138001863934020) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742765) (lf 8560036929110215540756) (lf 7315742765) (lf 7315742765)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 14227767307) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 15033253984) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1130534362313244752) (lf 1728595) (lf 1728595)) (node (lf 141303956185273) (lf 6494019616045590200356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456909) (lf 1117019160754192486) (lf 11879456909) (lf 11879456909)) (node (lf 12953559197) (lf 1035947768177016922) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 1071946878649925640) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 1044949475108126800) (lf 3522841) (lf 3522841))) (node (node (lf 156132597465100) (lf 94566456131628) (lf 156132597465100) (lf 156132597465100)) (node (lf 14295802051) (lf 137999447916564) (lf 14295802051) (lf 14295802051)) (node (lf 128108608643271) (lf 7674512144379207122956) (lf 128108608643271) (lf 128108608643271)) (lf 3490125)) (node (node (lf 1351717) (lf 8456585268) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 1130534359360454692) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040902862) (lf 8191291198819703324692) (lf 16040902862) (lf 16040902862)) (lf 1138695))) (node (node (node (lf 598025) (lf 1032203) (lf 598025) (lf 598025)) (node (lf 105564995944592) (lf 954868681233039424) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916693) (lf 87970862497800) (lf 14295916693) (lf 14295916693)) (node (lf 2105533) (lf 8781415882289246978086) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 1035913683047710748) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 138001997799494) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 101166881308680) (lf 1843297) (lf 1843297)) (lf 3522857)) (node (node (lf 8117414155484147122316) (lf 918828889097732140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503794375) (lf 1130496975025029142) (lf 15503794375) (lf 15503794375)) (node (lf 9076843046387410583718) (lf 909828289194442764) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277151)) (node (node (lf 2617548809) (lf 8265060179407863906358) (lf 2617548809) (lf 2617548809)) (node (lf 130306155323533) (lf 1130511270018580522) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 828759098526138390) (lf 958563) (lf 958563)) (lf 94561490010123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 12885934144) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 114361558327376) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 1044936278955327514) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835717) (lf 1008918475777507404) (lf 112711552835717) (lf 112711552835717)) (node (lf 65425170161687) (lf 981894678385999944) (lf 65425170161687) (lf 65425170161687)) (node (lf 2040021) (lf 936831191234035720) (lf 2040021) (lf 2040021)) (node (lf 3293443) (lf 8560226090190170095654) (lf 3293443) (lf 3293443))) (node (node (lf 3691175955) (lf 8043681221830785957916) (lf 3691175955) (lf 3691175955)) (node (lf 7121298999747529801888) (lf 138001863180296) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892579) (lf 909834881834975240) (lf 1892579) (lf 1892579)) (lf 3309887)) (node (node (lf 106113677910173) (lf 15033172020) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027399367) (lf 1130512368456482842) (lf 14027399367) (lf 14027399367)) (node (lf 59930564976683) (lf 6125057704176870785044) (lf 59930564976683) (lf 59930564976683)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 1035927978913873974) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 119860995244116) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223433) (lf 1130525565414785092) (lf 6510223433) (lf 6510223433)) (node (lf 2023655) (lf 891820489096872004) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 1117012563415990362) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925158) (lf 1035940071595622476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 114359947362312) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 936853188446388286) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 981870487788011548) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 1130500272888872972) (lf 13624729795) (lf 13624729795)) (node (lf 127558517031076) (lf 5534689831825006821388) (lf 127558517031076) (lf 127558517031076)) (lf 3342663)) (node (node (lf 3422904355) (lf 981896874993221684) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 138003608764510) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941709) (lf 909828289731313684) (lf 1941709) (lf 1941709)) (lf 3416479))) (node (node (node (lf 1105927) (lf 14630871130) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 87970325561352) (lf 14295916739) (lf 14295916739)) (node (lf 2056315) (lf 7305703376888051138596) (lf 2056315) (lf 2056315))) (node (node (lf 14027202705) (lf 136347495776267) (lf 14027202705) (lf 14027202705)) (node (lf 69823350956079) (lf 1117012562812010586) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 882796790993436680) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 7674737355146901635140) (lf 3293467) (lf 3293467))) (node (node (lf 121506840682651) (lf 819749697295401004) (lf 121506840682651) (lf 121506840682651)) (node (lf 13490495621) (lf 1130500273425743892) (lf 13490495621) (lf 13490495621)) (node (lf 135805324288199) (lf 7231799293808627335180) (lf 135805324288199) (lf 135805324288199)) (lf 3342673)) (node (node (lf 94569074278532) (lf 112162400469046) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510062301387) (lf 1130507971215212582) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040902862) (lf 792721505414152214) (lf 16040902862) (lf 16040902862)) (lf 85770967089180))) (node (node (node (lf 352267) (lf 1035933476740448320) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 8486484164185122619456) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 101165002031112) (lf 14295802005) (lf 14295802005)) (node (lf 1153058959399813308) (lf 7674638259462424887334) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 7748434236364146507923) (lf 8043600157037493141532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691421881) (lf 138004682154094) (lf 106115691421881) (lf 106115691421881)) (node (lf 23623114832) (lf 1044931877552914440) (lf 23623114832) (lf 23623114832)) (lf 3260715)) (node (node (lf 4228112411) (lf 954857686116761644) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 1130507970141470742) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 720658413683654676) (lf 8121032807) (lf 8121032807)) (lf 3440993)) (node (node (lf 7046750217) (lf 8043735279319965663286) (lf 7046750217) (lf 7046750217)) (node (lf 8117504253868195217548) (lf 1130525563669954602) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 891813891356016662) (lf 974931) (lf 974931)) (lf 918828891043889196)))) (node (node (node (node (lf 1335429) (lf 7113965579) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 123158724870216) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 138004280049768) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 101166076919844) (lf 958549) (lf 958549))) (node (node (lf 7527046280383705464964) (lf 1117004866834595916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 1035937872572366920) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950549) (lf 101165404733448) (lf 16711950549) (lf 16711950549)) (node (lf 3482023) (lf 8781541985277836836906) (lf 3482023) (lf 3482023))) (node (node (lf 12282224791) (lf 900805695837372444) (lf 12282224791) (lf 12282224791)) (node (lf 9445602264933327044768) (lf 114357061681160) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 1071964470836232200) (lf 15504007331) (lf 15504007331)) (lf 3473729)) (node (node (lf 123705863938193) (lf 900825483422728244) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638012101) (lf 1130531060154433562) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133265261609034) (lf 7674584206371291693076) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 100064014286859) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573325) (lf 1130525565549002822) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 1044943975939375174) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1117004866230616140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 747687700647411720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 936856486981271620) (lf 3211543) (lf 3211543))) (node (node (lf 981871590655615114) (lf 1116978477548781596) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8338874188302428700867) (lf 1130514566540247052) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 6124985642184786214924) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 12013838499) (lf 1008922871206674484) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 1130496975964553252) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960551) (lf 7305793440084505690132) (lf 7449960551) (lf 7449960551)) (lf 3539325))) (node (node (node (lf 581639) (lf 15436177510) (lf 581639) (lf 581639)) (node (lf 3288719405) (lf 16644030584) (lf 3288719405) (lf 3288719405)) (node (lf 1728659) (lf 792710503452475400) (lf 1728659) (lf 1728659)) (node (lf 2056411) (lf 855785095276511268) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608588390430) (lf 1117019159479009382) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913153249393756454942) (lf 999890383049900040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473693) (lf 8560226107782356140102) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682645) (lf 119858310889516) (lf 121506840682645) (lf 121506840682645)) (node (lf 14295801989) (lf 1130514567077117972) (lf 14295801989) (lf 14295801989)) (node (lf 127008828350631) (lf 936836692819181580) (lf 127008828350631) (lf 127008828350631)) (lf 3490133)) (node (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 1130517866820010022) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449747505) (lf 936836693490270230) (lf 7449747505) (lf 7449747505)) (lf 900805696441352220))) (node (node (node (lf 1400971) (lf 918844284475113544) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 1116998269160849472) (lf 12282388627) (lf 12282388627)) (node (lf 1728663) (lf 909808493555515400) (lf 1728663) (lf 1728663)) (node (lf 14093884496544902529118) (lf 882806693175001126) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5704491029) (lf 112160655638556) (lf 5704491029) (lf 5704491029)) (node (lf 106115691389089) (lf 137998641561608) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 108863999754248) (lf 123710025113761) (lf 123710025113761)) (lf 3457325)) (node (node (lf 6375858207) (lf 1116987273641803820) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 1130517865746268182) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032807) (lf 828747003763834900) (lf 8121032807) (lf 8121032807)) (lf 3408231)) (node (node (lf 7046832137) (lf 9150566945342316298294) (lf 7046832137) (lf 7046832137)) (node (lf 8707854109071898083468) (lf 1130507971886301232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 7305793441184017317910) (lf 811091) (lf 811091)) (lf 94567328989228))))) (node (node (node (node (node (lf 548869) (lf 1105972) (lf 548869) (lf 548869)) (node (lf 10994466657705893576714) (lf 112163071557696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 1130525564072607792) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7674755344256643710998) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 1035937874786959432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461588500) (lf 9150503904843137646664) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1630359) (lf 87970996731912) (lf 1630359) (lf 1630359)) (node (lf 17248821441) (lf 1044936279760633894) (lf 17248821441) (lf 17248821441))) (node (node (lf 85771907383428) (lf 136349911810076) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557171377) (lf 137999849668616) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821457) (lf 130854232637448) (lf 17248821457) (lf 17248821457)) (lf 3506485)) (node (node (lf 10671579287) (lf 1035927976698888244) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 1130494776270176282) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 101165808386068) (lf 8121032777) (lf 8121032777)) (lf 3441003))) (node (node (node (lf 1597575) (lf 12214951990) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 116561923440716) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1130514569895690302) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1044931881311469616) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 116555346771979) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669479) (lf 8265123241897275113548) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905947) (lf 91270202834952) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 1044936280431722544) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 8043735265026314502172) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 1130484879725854732) (lf 5033746499) (lf 5033746499)) (node (lf 15235326117) (lf 936859778536783880) (lf 15235326117) (lf 15235326117)) (lf 3227973)) (node (node (lf 8265006124671624773776) (lf 918844280247222324) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 50032947060803) (lf 138000521756720) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941613) (lf 7453232284685629177876) (lf 1941613) (lf 1941613)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 13691347020) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 136354072559706) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 1130534361910591562) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130793) (lf 7305658340891777351716) (lf 16712130793) (lf 16712130793))) (node (node (lf 5435957257) (lf 123154363039840) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 1035944470984310868) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 891802890870751240) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 936859785516154954) (lf 3408153) (lf 3408153))) (node (node (lf 156132597514260) (lf 954857684640104492) (lf 156132597514260) (lf 156132597514260)) (node (lf 13490495683) (lf 1130485979774369812) (lf 13490495683) (lf 13490495683)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 12013887651) (lf 1008926169741606964) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 1130514568150859812) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 8191246162823429537812) (lf 61030076833871) (lf 61030076833871)) (lf 3506559))) (node (node (node (lf 139273) (lf 16643981323) (lf 139273) (lf 139273)) (node (lf 4362477585) (lf 900825485704495168) (lf 4362477585) (lf 4362477585)) (node (lf 1531287650685304852) (lf 936825693675814920) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056381) (lf 6494019617145101828134) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 900805692213329948) (lf 12013707411) (lf 12013707411)) (node (lf 12886466718) (lf 137999716098084) (lf 12886466718) (lf 12886466718)) (node (lf 14967070927) (lf 882798990016725000) (lf 14967070927) (lf 14967070927)) (lf 3309863)) (node (node (lf 8117288054694580748428) (lf 864785693569187884) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106405347334) (lf 137999447932950) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266394310) (lf 8560054939110678544396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755)) (node (node (lf 126456052375686) (lf 900819988146356278) (lf 126456052375686) (lf 126456052375686)) (node (lf 130306155323589) (lf 101166479269930) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385143260479568) (lf 828753600967917590) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 1116978478555529244)))) (node (node (node (node (lf 286739) (lf 109960223064116) (lf 286739) (lf 286739)) (node (lf 11544125578) (lf 126456722931776) (lf 11544125578) (lf 11544125578)) (node (lf 6375989319) (lf 138001461477438) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 936836693758705690) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 1117002668079775816) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 954873079279550536) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568218308758) (lf 101165136265224) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227907) (lf 7674737338654227218470) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 864776897476165660) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197695665) (lf 12349038600) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005126304) (lf 1044939574134423560) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211583)) (node (node (lf 14966579351) (lf 13690830900) (lf 14966579351) (lf 14966579351)) (node (lf 114912455614661) (lf 138001058578458) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016073) (lf 936836693356052500) (lf 16712016073) (lf 16712016073)) (lf 3375473))) (node (node (node (lf 1335443) (lf 954863185621057590) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 13691076684) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750395977) (lf 1130534361105285182) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 114361558630480) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 116557293273172) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 1008918473831350348) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844702937114) (lf 107762877497352) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162383) (lf 882809992917844030) (lf 3162383) (lf 3162383))) (node (node (lf 10404368998033204142090) (lf 9150539909450900865052) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13624713411) (lf 1130493675819008012) (lf 13624713411) (lf 13624713411)) (node (lf 15906414757) (lf 1071971067906097160) (lf 15906414757) (lf 15906414757)) (lf 3227975)) (node (node (lf 2617548835) (lf 1117002666804314164) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 138001998151750) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893005) (lf 7674638249566820237332) (lf 893005) (lf 893005)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 14228217940) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 136354475212896) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1130534363252768862) (lf 6107603027) (lf 6107603027)) (node (lf 17249018041) (lf 8560054952304818077732) (lf 17249018041) (lf 17249018041))) (node (node (lf 14026940557) (lf 126452897923174) (lf 14026940557) (lf 14026940557)) (node (lf 12684992669) (lf 1035947769519194202) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 765703198936973320) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 1071971072872398928) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 100067101294636) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747322053) (lf 1130493676355878932) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726957799) (lf 8191020978444014092300) (lf 135805726957799) (lf 135805726957799)) (lf 3178833)) (node (node (lf 3557138469) (lf 136347898544180) (lf 3557138469) (lf 3557138469)) (node (lf 12249124497688531386436) (lf 1130496976098770982) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958118) (lf 8560226080294565445652) (lf 1958118) (lf 1958118)) (lf 112159246352395))) (node (node (node (lf 1138699) (lf 1138814) (lf 1138699) (lf 1138699)) (node (lf 12886352044) (lf 9150539929242110165056) (lf 12886352044) (lf 12886352044)) (node (lf 121510330785989) (lf 738671705165299720) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941725) (lf 828759099599880230) (lf 1941725) (lf 1941725))) (node (node (lf 14161207443) (lf 1116978477548339228) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028272) (lf 138002266234954) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 882802288551657480) (lf 193520556818512) (lf 193520556818512)) (lf 3162411)) (node (node (lf 8117414157133615890572) (lf 9150503889449974857772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503777987) (lf 1130500273559961622) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266164902) (lf 936849886958714892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)) (node (node (lf 7046750245) (lf 918834386655871030) (lf 7046750245) (lf 7046750245)) (node (lf 121509793800333) (lf 1130512369530224682) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 7674638250666331865110) (lf 958547) (lf 958547)) (lf 11543085067)))) (node (node (node (node (lf 1106053) (lf 116557561364532) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 112163608428616) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 138002669437008) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7305793443383040573466) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 1035940073810214988) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 8486511190180933402696) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843401) (lf 999881586956746760) (lf 1843401) (lf 1843401)) (node (lf 3326211) (lf 8781695105466144456742) (lf 3326211) (lf 3326211))) (node (node (lf 3691241495) (lf 8486403079600620503068) (lf 3691241495) (lf 3691241495)) (node (lf 9445602264933595545776) (lf 138001997414408) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859779) (lf 936856480001851400) (lf 1859779) (lf 1859779)) (lf 3350935)) (node (node (lf 123705863954589) (lf 868404) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035271) (lf 1130514567479771162) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076801067) (lf 6493992585651732906004) (lf 61030076801067) (lf 61030076801067)) (lf 3506545))) (node (node (node (lf 872488965) (lf 1035927979182309430) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 123159530176596) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750363153) (lf 1130534361507938372) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 936856485370658884) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 1117012562409111563) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 1035940072937799756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 122056528871432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 1044939579503476798) (lf 3293455) (lf 3293455))) (node (node (lf 120407194820755) (lf 9150566931048665137180) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 138001058463756) (lf 14161600707) (lf 14161600707)) (node (lf 129757540286628) (lf 5682263784414951669772) (lf 129757540286628) (lf 129757540286628)) (lf 3457353)) (node (node (lf 6644129827) (lf 1117004865827602484) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 138004279853160) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941677) (lf 936849887495585812) (lf 1941677) (lf 1941677)) (lf 3441021))) (node (node (node (lf 73735) (lf 15033524320) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 15436071014) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 738667307118723080) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 7453277329477995986980) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 8456585227) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 1035951068054077536) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701915) (lf 891803990382395400) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 8560181070686570725444) (lf 3326235) (lf 3326235))) (node (node (lf 86322065875085) (lf 105564659515436) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295867589) (lf 138001058529300) (lf 14295867589) (lf 14295867589)) (node (lf 128108608413863) (lf 7453160222693544607756) (lf 128108608413863) (lf 128108608413863)) (lf 3375445)) (node (node (lf 3691307043) (lf 116560447045686) (lf 3691307043) (lf 3691307043)) (node (lf 130306155323595) (lf 1130511269750145062) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902862) (lf 101165808402454) (lf 16040902862) (lf 16040902862)) (lf 85771235524636))) (node (node (node (lf 614411) (lf 1116998269764829248) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 981890278997311552) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 855765297221763080) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975227967) (lf 8560081975002093977638) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1220629) (lf 819740901202378780) (lf 1220629) (lf 1220629)) (node (lf 106115691421873) (lf 137998104625160) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212065) (lf 1071953475719790600) (lf 123710025212065) (lf 123710025212065)) (lf 3309867)) (node (node (lf 6375596059) (lf 981879283881033772) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 1130511268676403222) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274569) (lf 6051207677487115059220) (lf 7047274569) (lf 7047274569)) (lf 3490145)) (node (node (lf 3288637449) (lf 954863183674900534) (lf 3288637449) (lf 3288637449)) (node (lf 8707800064226900869260) (lf 1130531061228175402) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 909828289865531414) (lf 974899) (lf 974899)) (lf 981879286095626284)))) (node (node (node (node (lf 1597573) (lf 136348502523956) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 126457259802696) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 130854232694894) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 792724804620124198) (lf 958517) (lf 958517))) (node (node (lf 7527046286980976582794) (lf 112158642372619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107957911) (lf 1035937873914544200) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711852233) (lf 891797393312530440) (lf 16711852233) (lf 16711852233)) (node (lf 3514795) (lf 855785096081817648) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 7822338307344378200092) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9445602263833815416992) (lf 138002668584968) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906709731) (lf 936857579513495560) (lf 15906709731) (lf 15906709731)) (lf 3506497)) (node (node (lf 123708011454621) (lf 954868679756480564) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638077641) (lf 1130534358689366042) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133265261609002) (lf 8560027921910960783380) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481))) (node (node (node (lf 2483134469) (lf 12885426187) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 14228111444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724066449) (lf 1130534361642156102) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583272) (lf 1044949473497514064) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1140957193) (lf 1035951068926492768) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184567) (lf 8486484175180238897236) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 765702099425329160) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 1044942878038360132) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 85770363551772) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1613893) (lf 936825696159399948) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 6272559594774731063308) (lf 61029942616103) (lf 61029942616103)) (lf 3244363)) (node (node (lf 15235063971) (lf 1035944469373550644) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 1130500274499485732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735147) (lf 7453367392674450538516) (lf 8523735147) (lf 8523735147)) (lf 3359103))) (node (node (node (lf 1237127) (lf 1106026) (lf 1237127) (lf 1237127)) (node (lf 4362477613) (lf 7527172407557188288576) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 101164465094664) (lf 14698569923) (lf 14698569923)) (node (lf 208915397509228) (lf 891813892295540772) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 3422773267) (lf 7822194192156302082076) (lf 3422773267) (lf 3422773267)) (node (lf 11732696719070564040734) (lf 1117019159881777254) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105785658228184424664121374) (lf 1044926379994693640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 8560226109981379395658) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638221) (lf 123156845821996) (lf 103914654638221) (lf 103914654638221)) (node (lf 7822338331541218279556) (lf 936830094608564244) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941383) (lf 6493992581253686394892) (lf 135805726941383) (lf 135805726941383)) (lf 3539285)) (node (node (lf 127005875298467) (lf 12214681654) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 1130525563401519142) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726417) (lf 999887088273571862) (lf 7315726417) (lf 7315726417)) (lf 900805696709787676))) (node (node (node (lf 1663115) (lf 954873081225707592) (lf 1663115) (lf 1663115)) (node (lf 100067571941522) (lf 7822338331533634011208) (lf 100067571941522) (lf 100067571941522)) (node (lf 1827015) (lf 936830091722391560) (lf 1827015) (lf 1827015)) (node (lf 14093884496544902529086) (lf 891813892429758502) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5704687637) (lf 116558702215196) (lf 5704687637) (lf 5704687637)) (node (lf 141300197744825) (lf 137998775795720) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490593) (lf 111063023042568) (lf 141302345490593) (lf 141302345490593)) (lf 3375413)) (node (node (lf 10805829787) (lf 94566456573996) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 1130525562327777302) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274569) (lf 738678309751390228) (lf 7047274569) (lf 7047274569)) (lf 3424615)) (node (node (lf 1333122667527847972) (lf 981884782781349942) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1695823) (lf 1130511270421233712) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7453367393773962166294) (lf 811059) (lf 811059)) (lf 1116987273641295883))))) (node (node (node (node (node (lf 548871) (lf 425995) (lf 548871) (lf 548871)) (node (lf 90068884478223274941366282) (lf 116561118134336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1130531061630828592) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 8560226081394077073430) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 109960223342664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 918844283602698312) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 738672804676943880) (lf 2023575) (lf 2023575)) (node (lf 141303889002688) (lf 1071957877524906022) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 954848892909928580) (lf 10470015004) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171361) (lf 138000118136840) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101206689) (lf 891817184522125320) (lf 15101206689) (lf 15101206689)) (lf 3522869)) (node (node (lf 12819095707) (lf 100064014286900) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 1130496975293464602) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 855771900063236116) (lf 16712016103) (lf 16712016103)) (lf 3457387))) (node (node (node (lf 1204363) (lf 864791193073483830) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 119860458373196) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 1130517868430622782) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 107764488863812) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 116557561544788) (lf 1187979) (lf 1187979)) (node (lf 105015642841255) (lf 981896876067078220) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 96767761055752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 1071957878195994672) (lf 3260685) (lf 3260685))) (node (node (lf 50029725442067) (lf 8265096193911231774748) (lf 50029725442067) (lf 50029725442067)) (node (lf 5570617411) (lf 1130485979237498892) (lf 5570617411) (lf 5570617411)) (node (lf 15906709701) (lf 1044946171204288520) (lf 15906709701) (lf 15906709701)) (lf 3342661)) (node (node (lf 1008911880453079184) (lf 954873077803057204) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979623499) (lf 16845832352) (lf 58829979623499) (lf 58829979623499)) (node (lf 893035) (lf 7674593213570546450452) (lf 893035) (lf 893035)) (lf 3506553))) (node (node (node (lf 10000375941) (lf 14227767303) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 14630764634) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 1130525566220091472) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130745) (lf 8560036937906308562980) (lf 16712130745) (lf 16712130745))) (node (node (lf 5436219409) (lf 126453166194790) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 116556689129556) (lf 16644571321) (lf 16644571321)) (node (lf 15101305037) (lf 936838887815544840) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 1044946176573243466) (lf 3424537) (lf 3424537))) (node (node (lf 156132597514252) (lf 981879282806980652) (lf 156132597514252) (lf 156132597514252)) (node (lf 117111747289283) (lf 1130488178797658132) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 7305577262904345001996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440973)) (node (node (lf 15235113123) (lf 1117012562409111604) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 1130517866685792292) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 8560181044298291658772) (lf 69826438324303) (lf 69826438324303)) (lf 3539327))) (node (node (node (lf 4899086345) (lf 16644137080) (lf 4899086345) (lf 4899086345)) (node (lf 532529) (lf 9150485886046581620800) (lf 532529) (lf 532529)) (node (lf 1531287650685190164) (lf 1044912086343319560) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105581) (lf 828755801064947750) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 981870486713958428) (lf 14161191059) (lf 14161191059)) (node (lf 105565935550622) (lf 137999850315814) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967070879) (lf 891806189405683720) (lf 14967070879) (lf 14967070879)) (lf 3408169)) (node (node (lf 8117414157133615939732) (lf 8486403088396713525292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106338197510) (lf 1130493676490096662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394278) (lf 8560081960708442816524) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139)) (node (node (lf 1035927981061849222) (lf 9150485880549023481910) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 138001058709546) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479536) (lf 7674593214670058078230) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 1116978477548142603)))) (node (node (node (node (lf 548883) (lf 109960491499572) (lf 548883) (lf 548883)) (node (lf 94569476931722) (lf 12885770304) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 138001998348358) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 6493992588950267789338) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 109960223506504) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638307581975) (lf 8486484168583169130568) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843413) (lf 882787994900283400) (lf 1843413) (lf 1843413)) (node (lf 3252619) (lf 8781541983078813581350) (lf 3252619) (lf 3252619))) (node (node (lf 116558702747780) (lf 9150449837458353291292) (lf 116558702747780) (lf 116558702747780)) (node (lf 141300197695649) (lf 16845832200) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859683) (lf 1071961172301299720) (lf 1859683) (lf 1859683)) (lf 3244351)) (node (node (lf 14966841503) (lf 14227767348) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 1130507970409906202) (lf 13490512069) (lf 13490512069)) (node (lf 136355080093896) (lf 999887088139354132) (lf 136355080093896) (lf 136355080093896)) (lf 3408241))) (node (node (node (lf 1597587) (lf 981884783385329718) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 136353133035596) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448841) (lf 1130512371275055172) (lf 5436448841) (lf 5436448841)) (node (lf 2040055) (lf 130854233047150) (lf 2040055) (lf 2040055))) (node (node (lf 1302667) (lf 1035947770391609434) (lf 1302667) (lf 1302667)) (node (lf 135802505322647) (lf 9150593979034708475980) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696388194831515674) (lf 108862389141512) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 891817192172601406) (lf 3211535) (lf 3211535))) (node (node (lf 10404368998033136959498) (lf 954848891365916700) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 1130494775330652172) (lf 14161584323) (lf 14161584323)) (node (lf 129757943185604) (lf 1044957166320730120) (lf 129757943185604) (lf 129757943185604)) (lf 3260743)) (node (node (lf 2885984291) (lf 109959619084340) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 138002266587210) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 892973) (lf 855785094202769428) (lf 892973) (lf 892973)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 14630838362) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 15033417824) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 666609712007053320) (lf 1745107) (lf 1745107)) (node (lf 16712016057) (lf 828759099465662500) (lf 16712016057) (lf 16712016057))) (node (node (lf 11879587985) (lf 126452293746699) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 1117012562409242714) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 792724797103849480) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 1071984267011932264) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 7822239236948668891180) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758963909) (lf 1130494775867523092) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 8559955859918876213260) (lf 131407277777095) (lf 131407277777095)) (lf 3211601)) (node (node (lf 11611185315) (lf 105565330604086) (lf 11611185315) (lf 11611185315)) (node (lf 12249124497688531386380) (lf 1130500274633703462) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040902862) (lf 8560289130689348747284) (lf 16040902862) (lf 16040902862)) (lf 123154362793995))) (node (node (node (lf 106507) (lf 900825487650652224) (lf 106507) (lf 106507)) (node (lf 11879678096) (lf 954868682575216704) (lf 11879678096) (lf 11879678096)) (node (lf 14832804037) (lf 747678904554258440) (lf 14832804037) (lf 14832804037)) (node (lf 1941693) (lf 7305703377987562766374) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 85770363109404) (lf 12013756563) (lf 12013756563)) (node (lf 21475369022) (lf 138002668888144) (lf 21475369022) (lf 21475369022)) (node (lf 23623114846) (lf 891809487940616200) (lf 23623114846) (lf 23623114846)) (lf 3195179)) (node (node (lf 1302559) (lf 918828890439909420) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 101165137092630) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 1044936278015803404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687)) (node (node (lf 3288653833) (lf 9150503894947532996662) (lf 3288653833) (lf 3288653833)) (node (lf 130305886822541) (lf 1130514568553513002) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007735) (lf 855785094336987158) (lf 1007735) (lf 1007735)) (lf 11543863340)))) (node (node (node (node (lf 1138821) (lf 119855827861556) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 116561655005256) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 138003608961118) (lf 14966989007) (lf 14966989007)) (node (lf 1126035161941164210) (lf 747687708834709540) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 6346382602072256233604) (lf 112157300195339) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 1008916274808094792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040033) (lf 1044917583901540360) (lf 2040033) (lf 2040033)) (node (lf 3350935) (lf 8560081977201117233194) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856606773254) (lf 900805694495195164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9445602264933595545760) (lf 111058526748680) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859747) (lf 999906875724562440) (lf 1859747) (lf 1859747)) (lf 3408193)) (node (node (lf 123708011454623) (lf 16643981364) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638012103) (lf 1130517866014703642) (lf 15638012103) (lf 15638012103)) (node (lf 61030076604459) (lf 7010501419716539875348) (lf 61030076604459) (lf 61030076604459)) (lf 3539313))) (node (node (node (lf 2483101701) (lf 1116992772206690358) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 126458065109076) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416017) (lf 1130514570432561222) (lf 5436416017) (lf 5436416017)) (node (lf 2023607) (lf 1044942876427747396) (lf 2023607) (lf 2023607))) (node (node (lf 1695903) (lf 119855828156506) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 1117004865827848268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 127554087092232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 891820490707484740) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 9150593952646429409308) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235342531) (lf 1130507969470382092) (lf 15235342531) (lf 15235342531)) (node (lf 129757942939812) (lf 720657313635139596) (lf 129757942939812) (lf 129757942939812)) (lf 3490121)) (node (node (lf 11208532131) (lf 112158642372660) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 138004682506350) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 1044936278552674324) (lf 15906480301) (lf 15906480301)) (lf 3473789))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 16643981418) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 747674506507681800) (lf 1794259) (lf 1794259)) (node (lf 1007723) (lf 8560081973902582349860) (lf 1007723) (lf 1007723))) (node (node (lf 1543675923) (lf 136347898544139) (lf 1543675923) (lf 1543675923)) (node (lf 11732417495893667069982) (lf 123153758896224) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825498701855) (lf 909818389160312840) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391773) (lf 8560226106682844512324) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 109962706092076) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 1130507970007253012) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 7674521151578461880332) (lf 131407143526599) (lf 131407143526599)) (lf 3391829)) (node (node (lf 3691372583) (lf 119858981978166) (lf 3691372583) (lf 3691372583)) (node (lf 114912724082829) (lf 1130512369261789222) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944145) (lf 882793497961725974) (lf 7449944145) (lf 7449944145)) (lf 10469212171))) (node (node (node (lf 1155211) (lf 105562176995392) (lf 1155211) (lf 1155211)) (node (lf 3557187603) (lf 9150620994035402981440) (lf 3557187603) (lf 3557187603)) (node (lf 1827027) (lf 882786895388639240) (lf 1827027) (lf 1827027)) (node (lf 69826975096895) (lf 8781442903887011250214) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115691421857) (lf 81371712356360) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321425) (lf 104465953177608) (lf 15101321425) (lf 15101321425)) (lf 3375405)) (node (node (lf 4228112407) (lf 9150566939844758159404) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 1130512368188047382) (lf 57729259987013) (lf 57729259987013)) (node (lf 860263) (lf 828744804740546580) (lf 860263) (lf 860263)) (lf 3514795)) (node (node (lf 7046832165) (lf 954863185017077814) (lf 7046832165) (lf 7046832165)) (node (lf 8707854109071898132620) (lf 1130534359763107882) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007699) (lf 936849887629803542) (lf 1007699) (lf 1007699)) (lf 1008900883591462956)))) (node (node (node (node (lf 1138823) (lf 136347495333899) (lf 1138823) (lf 1138823)) (node (lf 11068532859376786292748) (lf 13422641224) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714443) (lf 138004682702958) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 101166211137574) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 981901276059746388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 109959619362888) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950537) (lf 999883785980035080) (lf 16711950537) (lf 16711950537)) (node (lf 3383707) (lf 882806693846089776) (lf 3383707) (lf 3383707))) (node (node (lf 1543675913) (lf 918820093004709916) (lf 1543675913) (lf 1543675913)) (node (lf 1597507) (lf 138003608223752) (lf 1597507) (lf 1597507)) (node (lf 15638225093) (lf 999907975236206600) (lf 15638225093) (lf 15638225093)) (lf 3522881)) (node (node (lf 864779649745649808) (lf 981890277923356724) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1044949476249747652) (lf 137999716450340) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 109412288176133265261412394) (lf 6494001592850987663380) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 13422878792) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 123159932829786) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322191048) (lf 1130517869235929162) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307161204) (lf 1071984265401319528) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473613) (lf 123154362876000) (lf 3288473613) (lf 3288473613)) (node (lf 12886417590) (lf 981901274113589332) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 792723697592205320) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 936857586492899398) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 1116978477951549468) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412161093) (lf 1130517865075179532) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 6493920523659648335884) (lf 57731273252903) (lf 57731273252903)) (lf 3260747)) (node (node (lf 11476983971) (lf 116555346772020) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 138001058660388) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960527) (lf 7674728321559367811092) (lf 7449960527) (lf 7449960527)) (lf 3383707))) (node (node (node (lf 1368199) (lf 868363) (lf 1368199) (lf 1368199)) (node (lf 3288702993) (lf 8043681241621995257920) (lf 3288702993) (lf 3288702993)) (node (lf 14698569875) (lf 882782497342062600) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 1044936279626416164) (lf 2105595) (lf 2105595))) (node (node (lf 5570256915) (lf 819740897712701468) (lf 5570256915) (lf 5570256915)) (node (lf 106115691372703) (lf 136347898544234) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357932668928030) (lf 1071947978161569800) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522845) (lf 8781695128555888640080) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 11543593004) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 1130517865612050452) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 8560027917512914272268) (lf 135805726941351) (lf 135805726941351)) (lf 3359067)) (node (node (lf 100066766635142) (lf 136351656640566) (lf 100066766635142) (lf 100066766635142)) (node (lf 121509793849485) (lf 1071947978631921702) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315726385) (lf 1044923084547358742) (lf 7315726385) (lf 7315726385)) (lf 954848891969896476))) (node (node (node (lf 1155085) (lf 981894678989979720) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703204) (lf 8043699260418551283784) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2023647) (lf 999880487445102600) (lf 2023647) (lf 2023647)) (node (lf 14093884496544902398014) (lf 909828290939273254) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46732801187861) (lf 119857237147676) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691323553) (lf 137999044263944) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305041) (lf 114361557975048) (lf 15101305041) (lf 15101305041)) (lf 3391797)) (node (node (lf 10805829783) (lf 12214255668) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 1130534358420930582) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 747685509006147604) (lf 8121032777) (lf 8121032777)) (lf 3457383)) (node (node (lf 1333122667527831560) (lf 1035927978309894198) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5436465227) (lf 1130512369932877872) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7674728322658879438870) (lf 679987) (lf 679987)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 155659) (lf 1138740) (lf 155659) (lf 155659)) (node (lf 10994736874783114616842) (lf 119859653066816) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989323) (lf 1130534360165761072) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 8560289131788860375062) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 109958276907019) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307680295) (lf 8043735289215570313288) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967005383) (lf 747680004065902600) (lf 14967005383) (lf 14967005383)) (node (lf 3195139) (lf 7305793449980110340134) (lf 3195139) (lf 3195139))) (node (node (lf 116558702747794) (lf 7822284264148849655836) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115557105825) (lf 138000520839176) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248821409) (lf 936853181466918920) (lf 17248821409) (lf 17248821409)) (lf 3359031)) (node (node (lf 14966579355) (lf 12885426228) (lf 14966579355) (lf 14966579355)) (node (lf 12101532530700077023300) (lf 1130500273828397082) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257865) (lf 882793497827508244) (lf 15638257865) (lf 15638257865)) (lf 3506539))) (node (node (node (lf 1335435) (lf 864791188308672523) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 123158993305676) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1130525565012131902) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 108864000491590) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 1117009264881107028) (lf 1187975) (lf 1187975)) (node (lf 105015642841239) (lf 9150566957436944203852) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 12349341704) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 7305793455477668479024) (lf 3293453) (lf 3293453))) (node (node (lf 10404098780955983101962) (lf 8486457122796149047324) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 6644359235) (lf 1130488178260787212) (lf 6644359235) (lf 6644359235)) (node (lf 15906709669) (lf 999913472794427400) (lf 15906709669) (lf 15906709669)) (lf 3162439)) (node (node (lf 1008911880453062800) (lf 981894675969933364) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979639883) (lf 138001461280830) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 8191102047635353419796) (lf 7315742797) (lf 7315742797)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 14228185172) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 1071971068376105040) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018089) (lf 8781397866791225835556) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805715085) (lf 1117019160485757030) (lf 10805715085) (lf 10805715085)) (node (lf 12953559213) (lf 1008926170412744794) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1044925280483049480) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 999913478834339920) (lf 3490073) (lf 3490073))) (node (node (lf 1279038238836817932) (lf 1116987273641361452) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758931139) (lf 87970863341588) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777123) (lf 7453151215494289850380) (lf 131407277777123) (lf 131407277777123)) (lf 3457357)) (node (node (lf 8338730055520019054755) (lf 126452293746740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1130525563267301412) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 7674755343157132083220) (lf 69826438291535) (lf 69826438291535)) (lf 94567060045835))) (node (node (node (lf 4899086345) (lf 1106046) (lf 4899086345) (lf 4899086345)) (node (lf 106114751766673) (lf 918839884214009920) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916741) (lf 675621309442588680) (lf 14295916741) (lf 14295916741)) (node (lf 2105565) (lf 7305676356389798494246) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 1008892084880834588) (lf 10403111059) (lf 10403111059)) (node (lf 12819284126) (lf 138000521404464) (lf 12819284126) (lf 12819284126)) (node (lf 1008928926708908190) (lf 1044928579017981960) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457321)) (node (node (lf 8117414157133615939724) (lf 900814490588217388) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13893181639) (lf 1130494776001740822) (lf 13893181639) (lf 13893181639)) (node (lf 8781695141208057757862) (lf 882806691430170636) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211615)) (node (node (lf 3288653861) (lf 8043699250522946633782) (lf 3288653861) (lf 3288653861)) (node (lf 121510062301325) (lf 1130507971483648042) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657384043480219696) (lf 8191102048734865047574) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 1116978478823964700)))) (node (node (node (node (lf 548899) (lf 112159246352436) (lf 548899) (lf 548899)) (node (lf 11476942986) (lf 136352327729216) (lf 11476942986) (lf 11476942986)) (node (lf 7449862223) (lf 138002266783818) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 828753601236353050) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 954875280248963148) (lf 112710479093893) (lf 112710479093893)) (node (lf 65425170161703) (lf 981894677043822664) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745097) (lf 891795194289242120) (lf 1745097) (lf 1745097)) (node (lf 3285391) (lf 8781559997477323096102) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 7822320292945868685340) (lf 1237015) (lf 1237015)) (node (lf 141300197630113) (lf 138001460477960) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181492323) (lf 891820483057057800) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 8191210140627843104918) (lf 14630469684) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147973) (lf 1130511268944838682) (lf 128106595147973) (lf 128106595147973)) (node (lf 61030211084331) (lf 1044923084413141012) (lf 61030211084331) (lf 61030211084331)) (lf 3457393))) (node (node (node (lf 1597603) (lf 1008906381149601846) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 13691240524) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223437) (lf 1130517868833275972) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 1044939577892864062) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 119856096428122) (lf 1695883) (lf 1695883)) (node (lf 7010591510958326464662) (lf 1008918475173527628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 111061412429832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 909831590682116158) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 8486484144393913319452) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 1130496974353940492) (lf 15235326147) (lf 15235326147)) (node (lf 129757943185572) (lf 1071984262045827080) (lf 129757943185572) (lf 129757943185572)) (lf 3293511)) (node (node (lf 2886000675) (lf 954875276826345524) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 138002669240400) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315497005) (lf 891813891221798932) (lf 7315497005) (lf 7315497005)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 14630469643) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 15435907174) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 693631310173929480) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315186360) (lf 7010555471708161441828) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14027071633) (lf 126453166358630) (lf 14027071633) (lf 14027071633)) (node (lf 69823350956087) (lf 119855224012890) (lf 69823350956087) (lf 69823350956087)) (node (lf 8265136760400524181660) (lf 101166210138120) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277083) (lf 7305793463174249873470) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638235) (lf 8043600165833586163756) (lf 103914654638235) (lf 103914654638235)) (node (lf 14295834821) (lf 1130496974890811412) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777063) (lf 8781316788803793485836) (lf 131407277777063) (lf 131407277777063)) (lf 3244369)) (node (node (lf 11611185285) (lf 109963377180726) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082885) (lf 138001058676774) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958094) (lf 747685509140365334) (lf 1958094) (lf 1958094)) (lf 774704907143184412))) (node (node (node (lf 221195) (lf 1035933476472012864) (lf 221195) (lf 221195)) (node (lf 12886352016) (lf 8265123235300205346880) (lf 12886352016) (lf 12886352016)) (node (lf 14832803989) (lf 792714901499052040) (lf 14832803989) (lf 14832803989)) (node (lf 1810621) (lf 7453277330577507614758) (lf 1810621) (lf 1810621))) (node (node (lf 14161240211) (lf 7822239228152575868956) (lf 14161240211) (lf 14161240211)) (node (lf 21475369008) (lf 138003608412254) (lf 21475369008) (lf 21475369008)) (node (lf 193520556818512) (lf 936845484885409800) (lf 193520556818512) (lf 193520556818512)) (lf 3244331)) (node (node (lf 2080595991) (lf 8043735273822407524396) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 138001058545686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 7674728317161321299980) (lf 1908841) (lf 1908841)) (lf 3408225)) (node (node (lf 7046832167) (lf 918834387998048310) (lf 7046832167) (lf 7046832167)) (node (lf 8707854109071898132676) (lf 1130517867088445482) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 882806692101259286) (lf 974947) (lf 974947)) (lf 900814492802809900)))) (node (node (node (node (lf 1204357) (lf 126452897726516) (lf 1204357) (lf 1204357)) (node (lf 59926672416811) (lf 119860189937736) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040730831) (lf 127555697860712) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 792723705108496420) (lf 991349) (lf 991349))) (node (node (lf 7526974222789667537028) (lf 112159515033676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091763) (lf 9150593976835685220424) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040009) (lf 87971265200136) (lf 2040009) (lf 2040009)) (node (lf 3449251) (lf 1044936280029069354) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 9150485866255372320796) (lf 12282159251) (lf 12282159251)) (node (lf 9445602264933595480224) (lf 138002265882632) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 1044942872669356040) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 106113677893777) (lf 1032244) (lf 106113677893777) (lf 106113677893777)) (node (lf 14027399365) (lf 1130525562596212762) (lf 14027399365) (lf 14027399365)) (node (lf 58830516477995) (lf 7305649324896429572116) (lf 58830516477995) (lf 58830516477995)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 100064618856502) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 14227947604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553310987325458780586000) (lf 1130517868967493702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 936857584882286662) (lf 2039929) (lf 2039929))) (node (node (lf 927828394321723526) (lf 119856096591962) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9076653869361651826838) (lf 112158642618444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 130852622024712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 909834889216999492) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 1035913683316555804) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 1130512367516958732) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 11476967587) (lf 981901273039798324) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 1130494776941264932) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 8191210134026410508308) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 319495) (lf 15435874315) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 1032298) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 765688905285599240) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 8781442902787499622436) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 774704901304713244) (lf 1812111379) (lf 1812111379)) (node (lf 11732696719620923834398) (lf 1117015861346893920) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825364451407) (lf 936839987327189000) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 8781560015069509140550) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638229) (lf 112161729380396) (lf 103914654638229) (lf 103914654638229)) (node (lf 13758931077) (lf 1130512368053829652) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526567) (lf 891800696545394700) (lf 131407143526567) (lf 131407143526567)) (lf 3424597)) (node (node (lf 6912663591) (lf 123157516910646) (lf 6912663591) (lf 6912663591)) (node (lf 121509793849541) (lf 1130514568285077542) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449944113) (lf 891800697216483350) (lf 7449944113) (lf 7449944113)) (lf 10470121500))) (node (node (node (lf 1269899) (lf 918844284206678088) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 1116998268758081600) (lf 12282388643) (lf 12282388643)) (node (lf 1728711) (lf 891794094777597960) (lf 1728711) (lf 1728711)) (node (lf 69826438225983) (lf 855785095410728998) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3557007381) (lf 109961632350236) (lf 3557007381) (lf 3557007381)) (node (lf 106115691389105) (lf 81372115009544) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321377) (lf 107764488110088) (lf 15101321377) (lf 15101321377)) (lf 3391789)) (node (node (lf 6375596055) (lf 9150593961442522431532) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 1130514567211335702) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 8191029990041315360788) (lf 66527500755017) (lf 66527500755017)) (lf 3359079)) (node (node (lf 7046733833) (lf 981884781439172662) (lf 7046733833) (lf 7046733833)) (node (lf 8707854107422429315212) (lf 138001058758704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007667) (lf 1044936278686892054) (lf 1007667) (lf 1007667)) (lf 1035922481624170540)))) (node (node (node (node (lf 1204359) (lf 9060728884) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 136352864600136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 1130511271360757822) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 936839992696242214) (lf 8523817079) (lf 8523817079))) (node (node (lf 385041) (lf 981901276328181844) (lf 385041) (lf 385041)) (node (lf 105015777091735) (lf 1117002667207360584) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354475966664) (lf 1044919782924828680) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178765) (lf 891813893100847152) (lf 3178765) (lf 3178765))) (node (node (lf 18790662164) (lf 9150503880653881835548) (lf 18790662164) (lf 18790662164)) (node (lf 4765294659) (lf 138004279394312) (lf 4765294659) (lf 4765294659)) (node (lf 15638225061) (lf 1044943972181000200) (lf 15638225061) (lf 15638225061)) (lf 3547567)) (node (node (lf 1008894837821505680) (lf 1116998268757737524) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1663051) (lf 137999850668070) (lf 1663051) (lf 1663051)) (node (lf 109412288167125515646877738) (lf 828753600833699860) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 13422911560) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 126458467762266) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8265082710607389065360) (lf 1130525565817438282) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307144808) (lf 6494001601647080685604) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 5435957261) (lf 123152416636939) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 9150566961834990714964) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 101166075904008) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 1044943977549987910) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 900814488306352172) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 1130525561656688652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 828743704692031500) (lf 56631493189671) (lf 56631493189671)) (lf 3293515)) (node (node (lf 12013854883) (lf 1117009263874179124) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 1130507971080994852) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 8560172037099036901396) (lf 8523735143) (lf 8523735143)) (lf 3408255))) (node (node (node (lf 1630343) (lf 1138794) (lf 1630343) (lf 1630343)) (node (lf 401453) (lf 8265042170506912530496) (lf 401453) (lf 401453)) (node (lf 1744981) (lf 891789696731021320) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 1071957877390688292) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 10469408796) (lf 10134659219) (lf 10134659219)) (node (lf 105565935550622) (lf 16845283336) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913288357382577569822) (lf 792726996127137800) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227943)) (node (node (lf 121506572181645) (lf 136350985551916) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027628456416746422278) (lf 1130534358286712852) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 828753600296828940) (lf 131407143297191) (lf 131407143297191)) (lf 3391835)) (node (node (lf 126455045701766) (lf 12214845494) (lf 126455045701766) (lf 126455045701766)) (node (lf 130305886871693) (lf 1130534359494672422) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315529777) (lf 6493992586751244533782) (lf 7315529777) (lf 7315529777)) (lf 954848892238331932))) (node (node (node (lf 42334217805837) (lf 1008916276754251848) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387172460461703188) (lf 8486421118188385828936) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826967) (lf 1044916484389896200) (lf 1826967) (lf 1826967)) (node (lf 17249018081) (lf 936849888703545382) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108525670547) (lf 123155772080156) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197744817) (lf 16845635592) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101304993) (lf 122058139484168) (lf 15101304993) (lf 15101304993)) (lf 3424565)) (node (node (lf 12819112095) (lf 900819985864507444) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874309) (lf 137999447965722) (lf 57729796874309) (lf 57729796874309)) (node (lf 991337) (lf 765699907515662356) (lf 991337) (lf 991337)) (lf 3359083)) (node (node (lf 1400875) (lf 100064014712886) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1130514568956166192) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 7674737329858134196246) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94566456066059))))))
set_option maxRecDepth 524288 in
private def p31456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30405e8af29fc7079c0f68b009fc3196458b8f1716253e3e7c78fd383120a7c1734f8f8ff23e3c7f08f690cb22d9c7e98177173e2f6c77b85d917b13e3e035806f00e22e0c5e581851f1d3f860608b029fa71fe45b38fd31ed23f6c1248b9f05f20b847efc2850d193f762ca8bd69fb71964204840d17ae3c5c5ea468d80aa1a327e9c0d301b23f4a7ecc0c501453f5e0678fd58a0a06927e9cf6517053f4605a82e69f9f196403d8f1707722cdc1ea8c369f9b030457f4fcb8c3609f479a863a9f9305bc5bf4fc78c1a18040bf8f67056a0b9a7e2cbd70a8630d27e1c7ab0d413f0632c8b831726150c78b8b909dd717fc32d8eeb0f2d3efe61b848918893ef62dc8ace9f77011c04a4fb983360c6a7dbc6ab0f521a7a7daca530b76293a7afc4111ebd3ece204840d18691a5639880a30d2a1ad27d8c6af01453ebe05183610d5e3eb63cc872a8e5f1b8c3b5872e9f57015c02c8bd49f53150c7d14f5f80ea19647af4fa782aa06727d2c6630cba183430082b506360b827d1c32306c93e3e79e8f6f8056083a7aac6590812103460ccbff1e2e2ff25fbc0771ea92ef678b8c388ff330647be8f611ed23dbc3fc8be496671964201840f17de3bdc5f847f99ed230647b78ba517ee3da460c8f6f1efa05fc173828505562ccc5b7805d177a05bc06c8055017a085412780710ff23e3c05b83fb0d193e3e06785d918251fe603d87f90b2a303a5decb8b1e7a005c01581d117792fde7b48c191ede2fda7c6c07b082202da7b7cf7d1ec2017432c829d1ece0b9c0ee80ad016a06340c2802f036a0ef45d18ba1175a3e3410982151655306602e8f6f036a3e3c60c817f17493e7e7cf80a28d771e6435d4f9f8d761e643574c199e823dbc0da80751f0e01747b486630cba0b8c17380b706360a141558f811f2e077c7cf8b8b17ee18243008fa30ac6104c7d081f918313e8e12483fb0aa62dbc02a80d91f460304346c0a30d5e1a3435d81149f47182c3008fa1082a122a7d0c5d916353e7e5b7816f17153e762ec8b949f3705bc0b98b7a9f3316545bb4f9780de01c45c24f8b808e07427b7cf6f1f153e565c3816f16d53e2603a81551ea51ade3d486b69edf05fc5ce817f17463da403a8f871ede3e240bf8185031a02d4331865f047201741098f8f00ea19642ec8c131f1a3d7c6074f9380ba3e3e14e81dc9f1301740ee829d17c93dbe331865f00ea3e1c11c8f690cb200640178f8b015202d40b6818d02fe026404a83bd077e04fc5d0802b1eca198c32f8f87047201c47c48b9d1f1e2e1c6018bff01b2103c2528595075e3dbc0944f918f121b3a7c7c1f304262c5c7c6c6590b2a25cc5bf84a517613e2e173829d177b2ef45fb81f316193e26331865f1f0e08e47c482e7053a0aac5b74f8980563d940178659016a06340c483bd16d62d945b08b7716f6084c2ca84a512e53d06331865d0152031c7a04f87837a083a7c2c53706c93e0e17b829d05c13e060a68f6c9eff1eac3664f7d8cc6197c7bdc23d04823dde03c8f769ef309047bbc1b7041d3bee1df86591e2e0f6c1ea8c3b1866312402c83ff063e0dcc7ba8c4b0836139c2748efa9eeb0ffc02c81731ee7028c357873d8d1a1cac1af468f8d9a1a263d586ac800b04a436686cf0d121a3c356873d014600141d54f7182fe0bf41714f699ed230727b7c6cf0f121cf27b6c6591ed701dc09c4f4d8c1a180402d805d056a3d327b4cbb51ecf05fc17c82e29ecb061479e4f6381be046a7b0c07904153d7e1ea83b89ebb3c5c2454f5b8f7e1e063d887809eb303241364f558cb23d527abc0771eab039c09e4f53808a02527a8c6590816101c7a7cc3b1e2e310a7a6c0b105cd3d2e7a38bc89e9302a41734f47836a07727a2c47102113d0e02e81b503bd1e3e2f286998d321e3a7a0c31b05c53b9e30f867b1dce18e279fc01b0f7700bc0e8469d8cf61eec34e87ad8f5a196a79ec6591e7701dc09e4f39816a0b8a78ec4310afa3c7279bc1bf0382185231ec4630eb218f434dc69b0f493cd63ce86fd8f621bf234bc79f0d2e1c5c1754f339e1600c233ec6270cf91c1e3de87068dff1bfc17686970e2d3cc63dd87bd0df53cbe13f8f0d8cb63c3437f4f2d8c2e18f2795c27303ae0a523abc7a10ead1b1e34d86c69e531d4c3aec7bd0eb93c9e36b8f258f421bfa777c6091ddd3c8e16486709e4313242d8835307dd3c7e32986790bc61eec3de878a9e3b18e427584478f3e1e843b8443d887a02ac2234f1b802e00b41ad44878912121c0784f1981c6040a78bc07b08320cc41de4f15858e19c2789c0ab016a067a788c72d0d7b1e2435e455186de15262a485510c293c3e05780b300613c363d087b29e1706e40dd86149e1301ec58e841b07793c1e326849e9e0b108c05b4f03898a0fd20d3c4c507f106860d380a903413c0620a84449dff033477ec30904dd3bee1af84370e4e1ea43a545098a1214043384ef9962e129458e44f3830206740cf868309e619c277ac07b06563bd21c5c41300be0e2c194836e9def060427c841509cd3bd61e7841107693bce32d82eb0f5e1ec438a4ef1899a0b2c3384eef859213343384eed8952196c3ae8eeb8f7a1eb237cc65b0df21e443da4ee9898a19c2773c79b1dcb1ef43dd4ee38c2e188c31e4ee188a2114c01843cb8b560f2a31cc6170c713b7e21684311559) (ReplayFast.packedGroup 6 0x41d6174826ea0e702d42a785d28b87170c0bd81ed174541a608e8b48a0cf103c7a845c38152170c1374bb98cb22752359cbad1e2e2eaa2e1c17b03d240b4834818702da02d4056805305d2419c12885c320e62ee45e3905d041e2cac0d485cf00da1acc5e4867705b141ce0c3905117e241440b680b5015209b42e7822d17ea2cbc207867700da028c16c86b10f121c3a838cba120a22e72816c0a901762e748168b288b8709448348123027205ec0c3816d016a014c2e187890e1e0b645d8867720df173c5da5069a0d205ec5fb8b62a0db0ba41088268a0d71964203840b16ee3c5c5ba506982f606141468ba6a0cf06140bd8ba68b87092c0d780710d621b8405181d90a6e170c2e99066a08b02e405d8b7f164e0c2482250679ea2312a344c01101461a2434346f38ed61bca5ddcbbb1eee2f82832c1af05aa1ace38687110f321dac36f86b303b2028c29b840f0ba23d42828c1b720a11b460b8806f0da11c8e3cc8722a0c70c5c16250618e261cc282fc2f704dd417603a822304151b4616a81270e221dac368505b9f6e028a113c047044e06dc0e850598d5a028a347c0a30d1e049a82bc0791f0d415681f82eea0a301e4110820ca05f04745b14f93836a3e4a5a9c11d16a53fb602e8f468d4f01c4101413990b62d1409c86a717ee01dc331860d0c02197c0bd8f811efa3fb41594bb38c2e40ba5a5cf3d01c205aa09ccb4517ee2ecc8288b650d4e01dc32c817b0272052c08e8b4aa0a32d1442d8ffd03a22fdc3068601005606d47b282b8a09f096c1774ffd80ee198c3308659002e012c023813b027a05ec0b54fed85723e1c77f823c976707245a280770d4e05ec79e8f810056264c0e5895d0cc6197c107823e8d4f2d145fb807710b60a14306860117660ba482780b502da06140c382b91f0e018c7fe88d300a62fdc03b865916c62e9c5d88ba1023a09345a482d901c21c4409d876b027e1acc35380a30802101c2058fed17593ff65fb8185030e02d4300860b174e2ec433b8bb51ffa174a827d00f1689410e3c486f0a01f198c03b86590272198479e80e102d601f45fb900f16c540f62c2864e97672d145fb885b0c1a18045d982b3203706141714bb3968a2ecc5fb80770cb22e8c5b1811d1692038409e9019815209ba5d9c1f920a62eca5a2cb7f15fa216c5a28b871716410c5c681ed170607e45cc901b0a9e172a5a2cafd209e4064827885b0c1a18045a282b306122dfa5a2d04f207a2d1406f885b0cc61984306860120a20ac45c1830903d22e04025810302ce032481650538c9a0b12828c85b05422e2a827cb7f209b0334137504b8ea2412638986a8a08f2e040649045845a09a2821c29d1ee240ea820c61f09a63c727ddc075019208b47dd503d971640f457e503f8f3e1c5a81ed03d10b60b1408e8b61054219345c181f1173140f657e885b171604745b08b7f05420c2481dcb8303da2e1a81bc0f701f624a2819c377171d1a4637980110ed61a42816c22d04d918ee31d90298cb61e743d887aea0431c04373c7910dcd3fbe24882c090b73fbc32c8a571482216c814902d16c2408406f811b02fa062c5cb867709a62e6c8198a48a04340a48168b61206e408281cc48d146d40de8168b450cb2290452b8fef202e2834268867709a62e6c5249033091a066c81aca3701f22402819c6610cba4034285502d97ee40a452b8fef205a038479e80b5030e2dec33b90318b9e2df2816d029205a12441608b6ea05b28dc5fb9029168603ec4c9463d8c2e112c31e469b8d361d62815c44709d940a64ed8fef051a216c80b8a0d059a40a45c58b8316fe0c245c381dd15fa06d40f98b80a053217c32c8a4114ae198c32e902901c204ec79e814b030e0c541608497092a2874524806909a62c72814d029169a2d2442d885f0cb205ec09e802b03b940a64c9811d01f628dc24890289fdf3fbc5c68c0b057a40b44c986630cba197c5fc8317205605ec7c08bbf0482072c4ae4fef93260b847f790130cc619845c58b4505f2059407b89009fdf3fec5c590311fde2e1a818c2f705c140be30f863aa05b0c245d3502b80ee198c32c865d0cbe095c18b817b027a3e04015801703a2083c11e4f8f9f1e2f323afc7b10ebd40a61608b0ca04f1614297479f8f421e7a812c6b30145408e5c68bf716e1408623f8b96a03f12441624f7d9ee23df25b7cb6f203b2fdc5c547558f621d5280bd01714ad406e5cd8b870cb2295c33b8b971dee3e7280cc2f71715405e16789da8b9314dc2e4501580ee082a809c18505cd2fde0c18bf6a02301dc32c80e102a604ea7c4c0c71f11403e08e8b491f022c8a806c4170b9d402e5c2859517253e9612b8fa50ff23fbc8054fa59fde3e94805cbcf03da2c3277ccef915f93e967d282e70556172c300860b0abe402624590078846173a7d2cfef04ae180430580b5031206340bf85d31ffa3e92802c417016d400e12182451795400621184e69fdf3fbc7b39001053a2e7a800cfef04ae3e3c7ffcff905cd3ff62af848a9ff703847b24f53815202b47a94ff9816a173a7fbc3fb0b9d3f267e48b629fe3095c7f845c780ae1ac437080a30b8e0762375c7a90dd53fd627a84e69fe719645f68f1717d53fc67c78fef9ece07b457f4fed8cb20ee47e783bf0066020a7f5c1af0a8607627f4c7990dbd3f9e06c868c9fcb)) (q (ReplayFast.packedGroup 6 0xddc619421780a6170c08787f920ae1acc1478f9702da02d40568659042e2ccc2c785950b263ff405186af0f321cac5b28f5d17263c5c1de8b91202f0c74195903306bd2d967fe80b5015a014c32c86770b822d940c08bad1e2e0ef45d5831d06560d841bb8ba896cb02d405680530cb230fc78b83bd18720c741958b649ffb19640c7840f20593d7632c8a450b86043c82b8f9702da014c30086510c16028c35786b10f321e24395870f05b60a147fe902f02fa060480b828909463d7461f502fa0ae198c32f907d173a08e41098960a02f043c83d8b7685130a441448eea9ffb02d405686590c12197c575907d07720ef41a3853296673e5c0b686590c02182c5d08b85166605f40c080a317e21ac43c48769104e3ff210bcf9702da2d1480b8285042e2e84599817d177b3f9c5b4421782da02a4056865914ae19cc33b8217177a1bb43d586ad0146063c816c40d03022dca7d9cf17187d2ef612d8206842f196452086510812129c05186ad0f561b3437687390412081c007800b036606c41088215042e0eb40938eeb077e04fc04d8ae0851f415c7cb816d03cb20e45d38b8d184e05f41478b710146036435687ab0d9a0794252812c83cb05b414780a30d5e1e643958fdf03c92eee7d98c3b080a310a5dcc6ab01452d867af8c228d67422c1238be6821f02d42e7810e851f1964203840b18463c5c610410f821e062414785c78b8e094c12a8bd08b8f2f7c1288c2a851f043c0be8bb50d66171c32c828f17b62d84204840d16e72ef461f4b6196c22fc40d785c3172e01bc0b680b5015a014c32c80a30d5a1abc3d587990dda1cac1048595187e3c5c1de8c39063a0cac2a18b65a0f230c25b0c0ad041e0cfe0db81e9178d0a3e087817d067e0a3c5cf81ed168707a45dd428f821e05f42e1828f16fd0cfe20786b30b8605b405a80ad00a6196419f813917062d0c7cb8b852016028c2ca8f17077a1abc7e08b91063a0cac3cc8b8f0e5641e25a1c5c3164b41440f48b80867f103c359810f02fa06240b6805300de028c35786b10f321e243958769051e0cfc5d38bad104f19dc25284de867f02d405680530cb20e7c1de802f063a0cac1078be917960cfc7f9428f881e1acc0b6805300de028c35887890e1e1abc3cc872b021e05f40c480b5015a19641478f17077a0c741958053173e2eac5d4833f8a8641e2147c16d0cb20a3c19f8c22851f19643288677148a0b6c52b84a50946164c2c78bd715d60a1e14782871dd50e2e32c838a8e1b165452046b3821e05f42e385c30cb2030405d80c316fe2ec45da8ba316522ebc82e8f5f17420e2e5d6833f8b2a1294520410f821e02b45b3833f16d2083c0db81e916c90cfe08780b52062043c5b3824b0b8e2dec83585c316c2196419f8b77094a1654567867716e23f1c5b1433f8716170c5b0806f02da02d405680530cb23c5c1dc83bd16ea0efc016801b063a0cac2a18b73006e0ddc1b087270e521cac3d487ab0f321c8434386af067e0044051845f01ae02ec5a18b63164a055408245c7821e062c0c08b62871702b40d481af041e2da20c7c65908121034359410fa05e063c846810f0c1a180416682b9051a09442e1816d016a014c0f681e90b8e2dfc1c58b8b170e2e041849051208a209c8328b848b8f07a40f6828d04a205b405a805300de2ee45d1902d20e206bc4ef82d50e1a1c3c3cc87890dbe171c0ec85c917692ee60f6828d04a206048408bb9182a0c24601508da05e423c5d381ed18162fe4184908ca12316545f3508f821e40bc7e380a903da2e9482f8ba2907306040c68ba6831f063c174902f021e02a40f6908d1f8e20e2846c0a904de2fe24f7c64d057d1b8e371876b0d7e04520c7c2e9205e043c3068601059a0ae40c789ef177302a40f6826f18052e660d78b498422080a4f7c181015207b441cc26f17450e2e5cb818116fd063e80b828d1772094416682e9021e170c05a86010c1613440c79081071619dc2698b9b13ae174c245854d06d214145cc89cf070a2e521c5c83909a2043c2e1816d00a6198432c86010cbe182c2458f171726101c1d289ef211a028c34686af00161e6436f81d9169214dc1fb838b07e942362e180b50152030c5ca90898a0a0e44222508197720364037816d13be135c269868d13ae124c03289cea0ff19645dc82cf148940be05a902f2101411e32c8a06a05f2e7c0c08bdb021e3f1c5e886010b862e0c32c860b0cee29142528f5d17ad27de02581028b7b16f44fb501197ea41445e44b498b8607b40f49047170d170e0bd85c3173e061c5fb80b520ae4224808907f1691404632c86010c1601c40398ffd9eba2fb25a4cb4902f63e1682b8ba0969305ec0c28bf702da02b402986591f0a40bc5d390111692093401980e1014604ec355813f0f521a7c040821104323ff45ce4f8581763e12845c24d04862fe2808cb2920222d227c2c123027205ec05a80c3175e2ca47af8f8517593ff60da8ffd03a142260bd81871761421e05a8405081230e462590858abe174a841c595187d42062e78bdea0ff103c2e78f50a0df09545fa4f858b2a41ba0f2c0b5016202b432c8c231e2e0ef4610802f063a3e140f2507d81623d1a7a5c28501623d2a83dc0b5016202b402986591e2e0ef45ba802f063a0cac0f28b730a6e41e61bb8360a0ef14dc0ef42d985b2) (ReplayFast.packedGroup 6 0xc7419583f900fa07942e1820f0315170e03780c306f63dd20f2c247016e083c0648be0821f083c5eb81b703d22f0a04fc0b50b86079405d80c3013e2c9c5ca8f5f0b9e411204fc1e5018602ec05a8659013e06042e28fcf104e173c0878b2f187e1c346254b2f821e209c0f280bb018602d42e28fcf013e05fc32c8a41148a2cbc33b906e965f209c05a81e5018617142e78c49187619641c88065142d043e05a810f03ca030c2e285cf20ae2fd404f817f17ce06045f8867717de2fac41386590722019454848278b8a027c05a81e50176030c7e78b2f187a209c61a4b2f8b8a027c0c084a5187207940618181188a02d4413c0a921111a4628284448b8b2ccc04f438b967e3d7c622428f96823d7c6244289984e309459a84a516c1062e5f88b2f17de12947af8bec813f079405d8b2901862ebc7af8bad021e415c5d08ff9176a165432c809f064229045d483a307ca28aa04fc1e501762ca40618baf1ebe2eb4087905717423fe45da859501822e8c04f85c31f2e0e2c5d8818b16c603641448b9d036a08b47c5428980a600d40d686910411079608785c3016a196414781e517223c5c842904483cb0a3c2e1810f20ae3e5c0b680b500a60a240f2817d02fe06047cc907b01461ab435887ab0f121b3437687390ed2171484286590b8a3c5c41390811ea22df2413cbe71fe62fc44138bf48b8b3d445ba41e59ff20a2432c81e5148a29042e28bb483cb3d4c7fc80b5021e0a3c0f2818d1f32062c14485c320ae3e5c0b680530cb2028c35687ab0d9a1bb439c8bb517563c5c840cbc71ea303640964bc796e22ddc1d483b096cb3e0c5f241e59ff2043c0f2828f0512415c7a58ba1176a2e9c32c8bab148a290478b88398cee420a35ac6b501450a2614785c3021e415c7cb816d016a02c405680530cb220e40be817f030241e47cc907120f6028c35686b10f561e2436686ed0e721c3c7fc8b651e2e2f1c83e865115de30fc57584a30cee295c14482da95df19442ca84a5094e0ea452b820704120eb457786731ea141f65bd84a516ed2f1e62584a51e9d2d9632c8c3b1872129433b8c3505b60ef41428b6490730a3c08780b5210206347cc883920fa42145e3508796fa10245bb4f999f3209341278c21210a30aa7ccd05717ce2fac842902e907320e4840818b051e170c08790571f2e05b405a80530cb2028c35687ab0d9a1bb48438f17210a3d4c093800b01b208247cc8b7ca10f2dd406c8126907320e47fc8bc7978e2ed2345c7990d1520e6840818d021e415c8438839169340bc5a44839a102421c09f828f0b86043c82b8f9702da02a405680530cb2028c35687ab0d9a1bb439c8f5317563c5c5da8839175a0ea42ca83ad040e0efc03f821101362ca2843c28f021e02d48428baaa1032ec432c84a520fa3c5c5d6507d851e2eaa83dc0b50cb2173c8338c39210e3eca7a7c6591e9d41e632c8c21184e3c5c2528c22a0e33fcc2528bf0a0df16546114b4997ce093c615428f86ba1804305828f169207940878f4b9f062e925a4cb49174d137e33b84de9693043c7fc85c320ae3e5c7a5816d00a640bc051906f16662d22837cf4b1ff2043c2e180b5016202b432c9045077a3d541958b8e9693043c82b8ba11692170c08790571f2e3d2c0b680531ff240bc05186ad0f561bb436681e50152049c0058203042209b2834c471093d3e161df83b89ea73e1408742898b1e164c1444b49821e415c2e18f971ff240bc7a5816d00a6028c35687ab0dda079435887890e1e41bc83c813f20e2062c5a4906916c52d262e1810f20ae3e5c5948ba1173a3d4c0d68b48a0f32e845ce81ad0432080a838c10f20ae3fe48178f4b03ca170c7cb816d016a02a405880ad0cb22ed45d08bb120ca0e2c5d4832b077941be0879057205e05b405480b1036a0774142907505a941b6054826ca0d7078c134828505d20b52832c05301461ac43c4870f0d5e1e6439586ad0f561bb41bb831f06c214dc0ef81e303520a14101906d05a9411608790570b8640ce09c9031a0162e6a1d8c595076140be126906ea05b13447fec35d1ebb1804305848a9eab1abc3cc872b063a00bc029837720ee0d827a5cff9081a102c625818117692b9e7c18c1483cb07945738bf902fe2e8a573c1e5016a2b9c7aa85cf180d2b9e087905703ca2f8412685c3170e2b9c7cb816d016a014c32c865101461ab43d586cd0dda1ce47a58bfd1e2e2ffc1d49085180e165452b8a410412081c1d68673094e3d460d981b10b5e3baa1d4c24d001a003c09683a904113d2e0f28b3317452d9601781dc96670d74300860b051f05f40c0848a83cb02d42e781e4842f1a541b141e58b86043c82b8f9702da014c3fc86b303ca085c08790570ff21acc2e18f9702da014c331865d051e2f1c0518b330d5e2e8418b879914222834395859516c92f1e2048ffc9667060408787f920ae1acc10b828f0b863e5c0b6805301461ac43c4870f166619dc16a828520fa07cc5e34b338b86043c82b8f970ff21acc0b6805301461ac43c4870f042e0b5a147c5c3021e415c7cb816d00a62ed40c08c4b1ea2028c35887890e1e0b540f98f4a842f043c82b87f90d66170c7cb816d016a02b40298659042e2e6c5da817d03022df462580d91ea2028c35686af0f561e64366872b025a12946218f17077a30ec18e832b06be))) (q (q (ReplayFast.packedGroup 6 0x2cc413282d6851f01ec32c828f18923d1e10a84111df73e142514ba9a0ce014c05186b10f121c3c5d4867705b60b5c14282e900ba198c32f826f01923d1c11f826a9753027c83a906700a6028c35887890e1e1abc3cc872b0d561ea43a5805d0cb23c5c61d8c4916620b6c1428ba90a6e078a5d4c05301461abc3cc872b20890b66087809f1df62ea406080bb01860a2416c9081a0ea3dc45d74ba98316079477d8721049e19640878f1700f6419c0b9806f013e014c05186af0f321b7c84690932132420477a8411077a008c18e80b71752033c2a18b9ea133419c03781730e42093c02980a30d5e1e6439590990a86411284ccbd11f1f3e3c5e7509397aa423e0f68bfca11b0794833806f02e6062c77d8721049e014c05186af0f321b7c32c810f1e2e027c83a909300de05cc12780530146423484750978cb23c5c04f8b31212b308417182f71819424e8408c36a11b42347aa508f813e2e765e88b9d05c5423635787990e56150c7e95089850a0b9a83ac07b0cb241d2840c24f013e014c5ec8c25035e150c173828503b13d566108f7117553bee0f286010cb2043c78b86090ada062c0b9806f1df63d5283bc32b01920fe27aacf550176030c1474f5597be093430086591e2e18242b6906700a6028c35586af0d621ea43cc87890e961cac38782870cb23c5c61d807b20ce027c7aa8b31189241d620880d11eeb3dd41de4b3180a60dec5984f5594a6075c16d4b3180f61964269835f086e0c741df83ba831719640878f17013e1804305818b1662415c5f38c2b85ce0aac2454b3183ca062c3908b31021d2e7617b8bce966319643008f170c1215b45ce85bf1f691c867b48c2a8b871ea4390834085b32cc47af8c00850f2f7c0f68c068317043c03d81e520ce05cc03780530cb2062c143805d20ae41c481780a305b23bd42088be91eaa0ef216cd057205e01ec32c8bef05b202ac2e1506fa0ae40bc83a82d685b3415c5f7906700de05cc029902f01461ac43c4870f0d5e1e643958bf50cee3f4c29b82d90bb22f8216cc05d03c60a1416c418b80f6027c05c80c10176030c0c5820f004202dc2088c0120ba2cf2143c1e5059a171c3008659021e3c5c304856d20ce05cc037805301461aac3d4869f050e3bee33b8b9d94ae16e452944a380660212143c07b00de027c32c8bf50416083c108802f036e0eec5e483bf1df600d40428b40821f043c0f284a51886128c833817300de027c029907717da093c844906f18462e7405186ad0d621eac3c486ed0e1e42041434b9d81822e745d6506f8cee21ac433906f016d42260f284a5188641dc5f6824f20ce05cc03780530156422405180c1175a2ffc1378309181d42260f284a520ee2fb4087809f1faa308c171907b21022f5a7eac6b10f121c3c0558c43049e05cc33b82d705d23f545d65083815609ba83bc4a50b89043e2528c3d0186079462184a320ce05cc037809f00a6043c2e28bed049e028c35686b10f561e24376870f050e017483b8c2321031fe483ccf71175941de61e8c430cee21ac05b8bad019a164e2ec8bfe850f027c5eb8287184641ec171428797ae06bc1278aeb02e601bc32886770406082416d85a90b260a1a087c4a5187a030c0f28c4320ce05cc037809f00a602ac212835d021e2fb412780a30d621e24387907720f20b9c171907b17ae0a74607507b83da303c17b8bfea0ef1294621824f187a05cc33b82d705d217641378bfe821f02bc252810e83cb3d4480681e50b9d3d4e1fe805306463d4a7c5c0531ea70dec1b041e583ca30fc62280af084230e483b8c27067e2fc47c58f531f353e2e1bd81e5187e0c8c1fe805320f63e2a83ec2f7182941ee61f83fd018601bc029872b0f321abc051824318063dc45d8507783ca108461c837b064602bc1fe80c300de014c0b8833f17e2093405186af0f321cac7c5c36117a714dc2e54b31818202ec5984ba980a61cac1b0837717a607b45fd45c3877a0c742e141e58b9e079425286010c16108420e8ba909152e767b88bfe83cb40340f24b3380f2083c0108b9c83cb3d440f2824d1f1612940b9806f00a641f461e80d90186100405186ab0d5a1abc3d487ab0f321d2c36686ed0e561b7c0938b330ba614dc8228c35210a2f5c14681af03b12cce61e8401018602bc05980ab084230d41bd8b391666080a0f2c4a50cb2209c0f2807b083a008c1de4f8ba01a3e2a837c0cf17592e76331865f00f2082c10780b7036e2e727c5c05b03ca09347a884a502e601bc0298c3d0186100405186af0f321cac7c585d30a6e411461a90850a9a2f5c0f88c40a08b10047e9c0531f330dec1b14f8b80de129461e80c302e6014c20080a30d5e1e6439586ad0f561bb436686ab0f521d2c02d80af0156108461a837b1672080c5998127001a0d7a59cc0530352003c0d7836120ee2f5a599c13f0cc2197c1088b33012a026c02483ee966730f420086610cbe0fd459c807f145e134c21b41e5894a209c5b08ff3166607927bac023016d3d4e7e98c14867f3e1c107833f17b53d4620e85ce9e8303247a04ba998463f4c6074b9d819609025b0c079041e00bc32c841d07792cce252809f0cc2196432f882700f610741dc83bd06560fe4597c0c7016d209e5f685c580f2043e7c3810e83cb4034252809f0cc2196432f8bad00f610741dc83bd005e) (ReplayFast.packedGroup 6 0x300459e832320ba2fbc0d887ab0e52019c1af41b18d9a1bb439c81b083170d74304860117522f62092c10f0cb2129c1cf8f17083604940c58eed080640462e78f4e8317049408784a7081a0ffc0c58f558836173a0c5c6591eaa043a092c659021e027c253841b09ce13a403d83bd06560c741dc83bf1e2e0494126817100de014c05186ab0d5e1ea43cc869f0e961cac0c58c2d006e2b8c5fe8ff51f9e08540424ff5870210da571c07b0cb20ef419580230772197c83a80b70192069a570c28908fe2dd20c5c05303160d7c1bb84f5185d129e08784a715c62ce408784a715c60fec2048ae09ddb196461b8ef717552b8e32c809f07f6139c20283ff0b1d129e092824d02e2043c037805301461ab43d586cd0dda1ce42538ae303622ce623d8c3495c7129c571810e95d73efc5bc428982e201bc1444ae38a822b862e7867388f630ea2a0c41f084630ea253c125049a01bc0b8805301461abc3cc872b0d5a1eac39c86ed0d9a043c268809f0cb219447fa81b115d6129c27385930a820d7a2c9c37b0b1f13d461e45418dda01bc00783250412163c77644a7824a0934037817100a6028c35687ab0d9a1bb439c8ff50362150402e86af0f321cac0878415187a0dec59c82030422164c0d9c0ab04d906c6126817100de194425383a90b2a0eb4104885f040e295c1df85af001606b40d981b1042219cc093813f00fe3bac5708ae3008e02722a0cff50b6e0d74092824d00de05c402980a30d5a1eac39c86ed0d9a1824300856d0a822b967e28fb48a8316dc300835d0c1215b4126817100de194425383a90b2a0eb41048a4f040e16bc0d781b3036215045728eea9feb043c7fa900718853fd6092824d00de05c402980a30d5e1e6439586ad0f561bb4366810f0752062c7d4c09f00a619645e184e706ca14dc2e98c3189ea31225e1c415084631220c5c053031504960b8810f00de1964092807b08360ef40178bc3041e0e7c7f9840d1ea22fd25e1c659083601ec1de802f041e196420d807b077a0c741cf80531fe62f0c39587990d5e028c7a8902e824b043c32c8c31024a100c2048c3d1dee2eb2092cc3104aa05c4087806f00a6028c35787990e56049482b8bed15ce3e6623d8bea95cf415c029832315ce2f0e04f80530cb2139c1af837b067d2b9e20a8bef03170dec1af4125986209540b8810f15ce04940c5810f17863e1623d8bd4978711ec847418b84aa05c40c58b2b97ae07b45ff418b80de062c5958bcc976f13d45ec4b2b80f2083c0db82d783e62eda0c5c32300a6028c35787990e560b5a092c07900de014c051810f20a24174105820f042206a4092847b186a1ab43d586870d561ea434f806f00a62f0459b803503150496037805301461ab43d586870d561ea434f8b2b006a07a45eb8b2d06460492595c6ad0f561a1c35587a90d3e01bc0298bc316560c8c0198125824a0202573c25500de05c402980a30d5e1e643958bed17963e145f5848915cd3e160298fa89863043c8038659188630c41fe8f5598923d1e77b8bb498632fd403c8f8717be0b342e3817100de014c05186af0f321cac6188c3b09120a245be4c31813e19641918c3106f6312477dc4151fe930c6029835e982b2fd403c8f8717be07a48084bb1976230d41fe900d186d2ec620283ff201a30f2598c24704a22f32573c28916d10cfe27a8bee851303640f2c28d0d19043e0f2810f05120cfc1c58c2705b30b64573438b871601bc0b88b30871702ec061838a9663312c12786591e2e30e4206807b00a6028c35587a90d3e2ec460185d9188a3d7c2088b31167d2ec632c8f171762312c61c840d049e014c05186af0f321cac60a805d0d621e2438786ad0f561bb404f9075188a30c47c5853703be078c0d482850412170416d4c31849e01ec32c831d001e0ef410480ab0b7641ba60acc4b187210340298bdb0a860d8a19fc10f05120cfc5f84bb18cb23c5c61c837706f630c477a8c44867f01ec19f4289821e0a240608bb118063bfc60a4ba98ada2bbe2a18a4e851307940878c3f0512309c5778ae797b62b9c3fc4aef821e0b66147809f20fa0b8a144c1e5021e312c204806f00a605c412a80a30d5a1eac36686ed0e720a2482b8aef17e10a260f2810f18961024037817100a6095405186ad0f561bb45ed828917e216540d782088513043c5ed81e518961024037817100a609540518289051d0b5e2a18364851f07b4601428980f21ab43d586870d561ea434f810f00de014c82e820b041e2cfc10881a90066062e2518081074604960928010821f079404f810f03160b6414782d70176030c14490810ff10b5e0c581e5021e0b641478721049e01ec833817300de014c32c80a30d561ea434f82d70ff22fe42ec8c251e8e0a22598c2151df50b5e0f2906700de05cc0c5810f05b20a3c390824f00a6028c35787990e561aac3d4874b013e41d416b86591e2e425c52b8f55087716e47e942d7984a3e0c609428f82e601bc031824d00ba07fc32c8f1700f6419c04f80530cc6197c05186af0d621e643c4872b0e1e2ea4147867705ae2cc47c28f5f1dea104411e83b9016e258421d826117f628841bb8bfc9f0b09946004b3194ae196478b906700a616e42ec8f9917f90a3e833824d00a6028c35887890e1e1abc3cc872b0d561ea43a5869f0cb23c5c61d8c07051e)) (q (ReplayFast.packedGroup 6 0x1eac39c86cd02e2019c0378fb509b62914095813f0b8a0ec47c145c5813e2ed45d48c1c89b7196478b86b10f121da435687ab0e7205c4033806f182a2cfc33b84db15222fa42e2842f07552fa67f983ab071a0f045f44fb58d5a1eac366810e975303345d44c298cb218243008c39187615b433b8fbd15952cde066819e8143085c033806f00a619641fd8b37184e30840b98f170842308c2e3872101461ab43d586cd0e72028460fc3b107562f9c1e1905d16692efe32c8f1718460c8460f81f103d230a42948bbe9f0719dc61f4b3f987e2fc41d5905d07862cfa59bc21700a6019c59b83fb00de05c42e380a317822e7c35887890ed23e0c0b883fb0512137c2418b7a97831ab43d586ed0d9a05c40378f4f182a0ea45e04f8382e20fec616cbdb09be2f7a5e0c6ad0f561ce4366817107f602ac057806700de3d3c1d583bf07820f0c0958c33168204fc024809697530c240ce4b9f80ce196461c8c3b173319dc5224b3782e20fec057806f083a108461a8bd504a2028c35586ad0f521eac34f86cd0dda1ce451483ab00060ea4596cbeb20ba082c59b8211010928a612880ab015e01bc1df83c1078630b459b905d00922fac5cc8098904f05c403783a917d607a48288bc0842f01bc02983ff06f6085c2e785c71452309c0b988269453085c2e785c706f60ffc037805302e2209e05186af0f321cac253c35d06be0d8c18e8323208a3f14621421786f60ffc0378053094e309c5e88173104e1c842e38543042d209e1ff806700de014c20e8c230646209c5e98f52904f1ca439587ab0f321ce435783ab01460f0c1258b3520ba2f9a253c3ff00de014c0b884a70b8e028c35787990e561ab43d586cd02e20dec1ff873180ce01bc029858f81420d7a253c41d02e202bc1bd83ff00de014c0d880a3049a09444138bcb06464174105835f165a084439883c32092128a0d8c0530d5a1abc3d587990d9a1cac1af810f82e2019c03780a1801a04b2033c09f021e019c05080b9018202ec061874b0362129c7b882e300ea2ebc17b84151f050286514858f0cb2043c04f80a109ce13d423d8c369653173c3904a2981422ca42e78b9f0ff228a25cfc0670142043c04f858f1652173c390840320ae01bc51482e71ee20a141558fc908f62fac5ba824f1fcd2ca62c7810f013e019c594872114522e7c23d8c0e973f183430082e305ce0bdc23f82b49453163c08780670e7b11ec610458f821e196404f80a109ce019c2c7873d173e173c3fc8a28973f1cf42c78067021e1964594872103622ea477b81ed173d2ea6300835d0c1215b45ec85431f691d2e32c874a965302842e74a2989ea30923a5cc251dee2e9a39ec58f0142019c39e85cf16521c8239ec58f0142019c2e787210c020d743048a288b1f0d7432c810f013e0284273806700de014c39e8ae30e9641bc2e7872117760cfc1278fc90146163c2ca8ba89f93048c7e48ba7185f0aac1734ba98646017404f80530d5a1abc3d587990e721cac1d6835f06ca0efc1b883770a6e077c00c8027005e2e8c0688c2f091a0d6a19fd0570cb20cfc273474b813e196408780a109ce2b8c0338ba900a602840878659013e139c274837b07fe0c8c1af87270f521d2c21b83a509262872837c6591dee3dc46124bb7881a0d7432c809f09ce014c5db831d064641147e2859306c5411632c8fbf80f60ef27c1cf4d016d2ede2068659013e139c02983650a862eda39ec0670142173c390873d0a862f447b88b9e8e7b0284033835d0b9e1c8430086090ada3ed2050c067021e107c21187210142062c39e8c0f8bb22ff239ec09f00ce043c20f90950143019c0878423082a0284612873d18021fe45b2c1ed17b11cf604f8067021e10540508c2505c60bdc60940a180ce043c211872101421cf4594c7f9149f17645fc473d821e108c0508b288ddf1abc3cc872b03530dec0298b648143019c087841b149e02846118f83181d02865278067021e108c39080a1049e0dec1fd80ab016601bc02983230b2a3efc0ef81a904121cf43774fbf8a6e3d4c394826d0f5608443768206975341e46114b9d81461abc3cc872b06f62d96191835e949f019c08780a10836027c5278c2305c60bdc6074a4f821e108c300841f0c1215b40338721013e1654527854317390286087842300ce02845b290570ff22f9a5b2c10f08460284594c0670e42107c3048601145315b47da85430bb22f32092c24904a62f32050c0670142415c5b28be68143019c08784230e42106c20f84150c1218042b68ae50142049482e8be71ee22e82092c067166a3dc459440a18cc2197c03e83c307ea28ac51785c11451019e087809f0cb2183430082cd024a02e406080bb018606c405084a700ea019c0c58ba31f9e2ea477b8bad17562e7c24485cf05722d8c5da8eed851a16544ed4ba983160b34268860d0c0230f47df8aeb17b20ae414685cf13b61654624418b882a107c61b4067821e049405d80c3094e01d406081b1014202e404f865900ce139c5d1818b1ebe13dc5d74ba380ba02da033c10f0836019a253c659167a3bdc594418b86ba196430486010b9e15b40c58ef7175a2ed45cf859515dd062e61e8c490b2a062a0d8c65917463bdc60040a18cb2028477b8ba120ba2ca2050cb3d20ba2fba033c125018602ec06080a1021e014c20a8bc3187a) (ReplayFast.packedGroup 6 0x36c2e7805d00ce027c1a5c659148a214433b80b701a2312206dc2170142415c037805301b60d2c5a480a30b2e309420a8c268b2f1ab43d58739042e0d2c050905700ce01bc573838b082a106c5e1873b18790d2e21184171889036e10b80a120ae019c037809f00a60d2c5a480a30d5a1eac39c80db01bb2f9c612872120ea1cec61140db80de014c05186ad0f561bb436680ab042e028402e8067013e19643288a9114822914832812d0cee19d4619800b01ba036c5788c491dea080c7ea85a90b2e3baa1a5c06f0cb2194420e8417187a3094576873d17dd085e050805d00ce027c32c834b042e05c45d48fc8842f085c5cf80a0842f0d2c0508217116e173c339d05700ce027c32c870d09ce19cc5718f991482165459c470d8cb230e45f88c4b1e2e1c3461f48b78142085c82b80670cb22e945d388b6842f0d2c050905700de014c1bd85cf1692085a398c6af0f321cac35687ab0d9a1cc21c5c06700de312c5f8838b0e7630fa5d3c34b01420174033809f0cb22e9c5d4c0cd10a202da5d3c0670cb22e645da4ba58b9e0d2e050834b173f3dc47a54aeb8842303239dc32307610ea6211848a86970d2c1d481710a7e107c61043a98696028482b83a900ce196439d88b797ce30843908f170e1a308a39dc0a120ae0ea45a4806f00a6028c1a580670cb22f04387ca410b7629121a5c3a90142019c037805306f60d2c0b8816f0a7e1c845b8841b18460c8c60f873b0f321cac45b434b8142415c1d48b4900ce01bc02980a306961ab43d587390e1e309c390841b18460c8c60f470f8142415c1d48b4900de014c05186b10f121c3c35787990e561ab43d586ed0d9a0d2c055805d00ce2b9c096800d00163e2c1018537042241aa573d05717e2106c570c6af0f321cac82b8ae717d90d2e1bd83a9014201bc02980a30d5e1e64395834b205a22de45b8c0a869701bc02980a30d5a1eac366842706ba1344212837b015602bc050805d00ce19645488a4520ca285c095812d0cee30cc09f80d301ae0cac5af83bb009a0d2c0824a918d621e243b4806709be305245bc05d0542078c29b83628753028482b806700de014c32c865108461074210853f075230845748beb187230d439ec24d0b23290452280a30b22165c33a86ad0f561b3439e812c8a7f05c40b98c26875301bc029853f01460ea445b824d181522de050905707522f9229fc3a906f606c460543a9883a02ac050905700de014c08780a31dfa2e9c1268ba0821f2f4c35787990e561ab43d586cd1ea63e2c0878c228143027c05082e303530bdc7b88ba4814302840d48c2501a2019c04f86590752173c390853f1842017c78b88b5984602dc2dec65900f24244457453f8e422b845e843a9814206a46128bd100ce196430486010826105c610856d167e1c820d4c0a100ce1964306860103520fec1d485cf0a7e20e478b84890572421c3398fdb051a16f241cc65907f6027c27384f5186d14fe32c83fb013e139c2068c30875319647fb9067189610342048fb3185106a60b880a100de014c0d483a90b9e171c05186af0f321cac29f8bb71f0a06a405083a902e201bc029809f0b9e171c05186af0f321cac29f8bb70cb2139c268828909ea2baa29fc659013e30c427343a980ce19643048601082a107c2118bc303162a445ec41a98142019c04f86590352173c1d48bdb17b22f7c33b80d1116a22dc05b43a982e201bc02980a10352173c2e380a30d621e243b480670cb214fc1ae8f1707522e7c520883914892e7e02f809f173e31145f880d10d552e7e0b88b2d80ce137a1d4c17100de014c05186ad0f561ce437686cd00ce19646248c151e9e03440d783a9075621440958203077e01fc09f821101362d0229fc5c700ce196430486010ada30a459f86ad0f561bb4366817100ce01bc32c865118962bc460a81af148229140968203147e19d406e80db0b5214fc77541a98142019c32c81a90b8e2cb45cf8413188a2e646244b2d82e201bc02980a30d621e243b480670c1218041ae856d185a019c32c8b2d167f150c51f4b2d82e201bc02980a30d5a1eac3668067013e19643288c4b15e2312460a84111faa2904514ca45025a16442cb86750e7b037406d8eea835305c4050806f00a6107420b8421187a2f6461b832304a2028c35787990e562f4c1b240a18b1e06a45e880a100ce28a42e787210e7a2b8632c86090c020d74548c5430ada2b2c2dd8ac89453019c037841f0846106c61087211846150c1918f53183e1ca4413c7ab0e7106a60d4858f87f60ffc20183fd202106a605081a90b9e171c23d858e8d5701e405b458f8b9e01bc0b8805301461abc3cc872b094e2b845ea44db80f60ee2253c05306f6129a0d4c171014201bc029841f0846106c2e380a30d5e1e6439584db17aa06a45eb44db80de05c402980a30d5a1eac39c86ed0d561ea434f841b083e02bc03384db06f6150461a8a29075e0eac2ca80031659136e037817100a6028c35687ab0e721bb4366841f0836019c26d8c351452209c1d544db80de05c4029821781461abc3cc872b0d5a1eac36680670b1d0286033806f00a6196410b80a10b8a136c6138bd1184205cc78b8c230b9e171c39080a30d5a1eac39c8bbf183d171632c840107fa2dca26dc0a1042e019c2e785c7185201bc0b88053014601a432c8f170d5a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ab43d586ed0d9a019c32c8a41148a2144096812b001a002c06b813f0406084410a821305ae0b642e0836485b32d7c5a08bc900960b6216bc659148a29042dd8c48850f07fc06d821700de014c08780a10362415c35980a30d621e243b48be717ca0a1c5fa80671f32137c38642878362415c06d8bef17ce07fc5fa821700de014c08780a10d66028c35887890ed21ab43d5873900ce198c32c865d05ae41fc82383171dee0a1a16bd05700de0a141508bbc850f137c1c541ff81b6085c0378053021e02840d890570d66028c35687ab0dda1b340ff80db00ce01bc32c8851025a04ac00580d7027e080c1088215042640345ae8b3d178a173c02580ab012907fe82b8bef082e174c2a781f917e506c606d8217021e01bc02981b10b8e028c35687ab0d9a1bb414382d700ce036c0ff80dd0b8e085c0378659148204b40058203042a3f3c0f684a79fba2f7a16bc28701b6028404f82d7184a164c5998be685af0a1c06d821700de014c0d885c701461ac43c4876900ce0a3c5ef8f8505ad0a1e0d8835d0c0218242b680a100ce19645208a45147e170414342d98196025216bc4df17b50a3e0f6810e842f05c43a5853e8363403408780db16c9043e06d80a100ce027c32c8c010362085c60387f9179a0a3c5fe810f08262ccc5f0859503e230141c98069151d0a3e3fc82d8842f06c416680db014230042db8417165106c6050806f00a62fe40b881b1180e095405186b10f121da410b8bfd17f2301c0b8806708f6137c601421781422fe40b8806f00a606c4603825501461abc3cc872b0d5a1eac39c80db1802019c04f8659042e415c1478efb0715085e6038c010ce610545db41b18142036c8068c0081b7163c06d418b851a2752087c6591831036e087818b1ed2176406d412583da3e3a06dc0db0142043c0c587f91ed2303c092806f0246014c5e681b1014605cc7ca8489180506c635687ab0e722d0c32c8f1717fe019c037859507620ebc19081f1085a2fec602838f151d062e0c585d9021e06c482b8b4900de014c0c582d702e2028c35687ab0dda1b3410b41b1821e062c16b818b0bb2043c2e380db031606c45ef848305122df210bc21717e906c62ec8c3a8317028408780db17f22ff4603847b180605c4037805304aa028c35887890ed22cb2087c0db013e043c173818b0b9e0a74575410f81b60284033806f00a61964328810f0362415c2e786b308461074210853f15d230d461c8c210b222faa0d8c0db0317043c2e7842103da2f52087c0a117fa10842e740db8142019c32c86090c020d7408780db0ff23da42b685d9167e2f3206dc0a1021e019c0d88597021e036c82b80670142062a06dc0a1021e036c03780530b8e129c0518171149e1c82253c6af0f321cac253467386ba1804304856d0cb22fe45e68c071806171633b85431595043e2e780db8142019c08781b101b6165e0b882d681b7019c05080db20ae043c3fc818b83622d24037805301461ab43d586cd0dda085c0c542d78bb21c8210bc06700de04b4005825f040506c632c870f180d062e5f085d917e9043e06d809f0846043c29f8c2f1f35043e21180db06ba027c300860b18561074050806f00a6043c06d905706f6062a06dc35d0142019c32c86090c02036c2b681b102e205cc39085d9179a300c10b854308362b242ca8b2a8363028406d812500de027c02980a303621abc3cc86df05ae0b9c7b482851fd63e3a16bc0a101b60494037805301460d7430086090ada019c16b82d903da2f6c5ef841b0dde2b9216cc35d0c0218242b68659179a2cfc60342d78142019c14781ed17a20cfc5ef428f97f20cfc60341258b8e04947b441b18142036c10b85d9050d036e050842301b605cc1478bda81b702840d881ff01b6400c1258bcc81b7027c06d82e3083a0b5c83d8bd685af01bc0298b9c836302bc050806f0362083c0db82d90b2e091416b45978142085a16cc41d00a6028c35787990e56085c2e5853703da3d4c5eb421796862f320d8cbe103da2f2a06dc0a101b62f440f68bf881b70dec050806f00a62cc406d410fa116043c051418b814201bc0298be117ce091c06dc1b10145028604f80a120ae036c1fd818b042e173c83380670e1a11ec41c421783160fec1ae84050816085c83a85cf1775085e32c8c45187a2b8c273418b87f619641ff840307fa17147a784e7210a2b8c61a40db8142027c10b80db02e23f247b8906f0a7d036e10b80a120ae0174033809f0cb2036c0c58f7105b2173c7b48ba1175e034483a80b7115e0d2e2ca8bac85b32ebc2098baa8317036c10b80a120ae0174033809f01ba173c0c5834b0ce5062e612872101a241d445a40dd8316037416c8593067e1c322c9cc250826308219fc65917310b6606e8c49082630ea06ec417084230da06dc217014201bc04f80db05ce0a1415580dd0b9e3da42cb80d9205a0b6419f824f0d19037606d80a1013e0b9c155821720ae019c037805301ba3da481682d9082a106c5f78c3d049e164a1d4c3a90145165e06d80a1013e0b9c155821720ae019c037805316f22da483a824f16ee164e051873b0753209c35640dd86ba180430583a881b7085c050905700ce01bc04f80530cb2036c2e78b4901461ab435787ab0f321ce439580dd0b2e1cc41c584e715c62b842c983230e763ea22cbc0a1042e) (ReplayFast.packedGroup 6 0x196478b807b013e180430581ff024a003c02981e483ff003c0298bf703cb2e1c7cb8b9b0182103405186af0f321cac0f29017208907960078b9b170e10447ce418f806e028432c8f1700f6027c300860b042e04e65fb8125827a00b41de841b09150286050812520ae079432c8077013e04f40708bf708760284092905703ca196403b809f027a03845fb800f0272415c0c74125806e085c32c8077013e04f40708bf703fe07b40924217801e40ea0c7c217031e16542c842178b2e2df20ffcb6b023a2d42095c00f013e19640ba810f16c613dc273412596ce04745a640a18142173a06dd08b0d662f82050c037084602845fb86010c16108424540a1801e108c087841703fe10841fd8053170e2e4c5ca8b91048e01cc5ce4037801e027c32c8037171a408c03b8286806f036c04f86610cb2197c092803720ae06c416b81e5084e01ec1dc83bd20ee2e8a01bc125001e027c32c8037014201ec78b83bd172200b409e40a181b6049404f81b1042d00de06d8125001e027c029865901420e7c03d83b9077a0efc016831d06563cf45c78b9b1f8200dc1bb840d06ca170c39340a1824a196404f80a109ce036c10b84f7201d028630080db0c120d742b685c7024a003c04f80530cb2043c050839f00f60ef4016831d06563cf45c78b9b172e3f041bb840d0cee0d84466872b0f321abc05180bb03fe3d7c59340a18c02036c1ae81250c16028409586010c120d742b6800f013e2e545cd8b83172e079406886770a8601e446580b68143036c007810f0b8e049404f81b101860d745dd800f17362e0c5c98543014106c633186610cb206c20f2c00f2065049606d800f024a0e2c08781e520ae40bc05980db20ae0b5c5fb8659015e027c09e802b01a60fec306860103ba0a14159834b20ea07fc5bc8bef00e21a321a5c00f02723bfc5d0834b17690b5e0078139013e2e545cd9075201507960078125071602bc06d809f0cb20b5c1d88bf7027a00ac070820f03ca3c5c83a8c3687632e542098b90871702bc0078139013e196420a8bc308362e5461e813d0b2a00ac1078bee85af18041ae8125001e027c305838b20ea0b5a1c5c0db015e027c32c821717ee04f401580e1041e079210bc00f02722e6c5c18b252015049605980af01b6003c04f86590716049408784a720ae40bc1d88bf7027a00ac07081df042e415c0078427027210942a985410b2616542ea8c408a832fd42ea8bf2894f003c1c58125021e036c2e384a6824b02bc00781390a8211ec20d81250b2a30d2253c0af013e19641d88bf7027a00ac070820f03ca085e78b821716e90796007813903ca164c2ca843a8763030c1fd80af001e04e4029865917222e6c78b900b1726414482e820b00e62e045938211014600d41e18fb701090e2e05980af01b6003c09c809f0cb20e2c5fb813d00560384107902f094e077c29b83b1083616f42c743b181b60ec41c544a7815e196404f813d0056083c0708bf7001e04e41d8841b094e16f60ba8b7d16ee165e2ca8b68894f40bc00781390b1e0ebc25385430b272df42c8c11d16bd163e06183fb014210ee5bb811d16b10ec65fb8ffc875f2fd42a18bca8717030c1fd800f0272014c5cd82550716415c7cb900b0836043c05186af0f321cac21d438b801e2e6c09c8b83075e402c20d838a875f003c592438b801e2e6c5c1854306ba1804304856d04aa030c1fd8053021e2e5c33b88cd01461abc3cc872b1fa5036e06d800f05b3408c5c6865900ee027c143c13d01c204745aa40db8b9e403400786010c16108c210828701b60b5e0958b94850f003c21080af013e19645c88bf7027a2dd40708217823a2d5a06dc00f0846108420e86010c16036c5c9812b97ee122a06dc12b20ae003c211810f07f602cc057900d03fe027c32c80db17ee04f401580e103be14dc050824d03cb063c5b440db8256415c0078423021e0fec80681ff170a093406d412b801e108c087841d07f602bc80681ff013e196410b8bd702562e4c128807103c9085e0078423021e0fec057809f0cb2085c09e802b041e0a1c126828f84a22f2a143c32300e60dec80681ff00a63dca10bc00f0846043c1fd900d03fe2e0c12880da836301dc7b6813d003e03840d880b683ff003c04f80bb01862ebc59e8f81172907965fb813d16ee034c0f241b1819203340b5418f823a2d3a092c00f013e19645c8812517d504ae007809f0cb22e4c5f681259ede04f2087c17502f22dec5fb8b9681b72f4c050c05300e61a547a9400f80c6003a033c21512b1003e007865900ce419c05080db081a10240878ef7031d043e32c8b7281b719647a38c4a8143003c83380db0cb23124622840d081220e478b8c3c80cf3fdc007c0a1021e003c03387f90249019e00780db013e0b9c087806704860a3c806828500de2f641558b7901bb03640b7868c80cf043c06d900d17de01e47c38b64801f043c06d80a100ce01bc0298659042e06c482b86b301461ab43d586cd0dda1ce40ff828707160374612872118423c5c61185bd0b2a0ec41d7800d001e0efc0948205027e084410a8b350196026a06ec0dd0d66085c037865914822144096812b05ae002c06b80d9027e080c108821504263f3c16c8bc7067e1654386848918690e2e14381ff01b6085c0378053021e02840d890570d66028c35787990e56)) (q (ReplayFast.packedGroup 6 0x1ed432d45c78f66196a2e2c7970bfd004634980108b871a1c00845bd80963c621dac07b0769027603a809c813301d404c41dd80ba07721dbc07b076d0eee03d83ba83c301740f041df80ba077a0f1c05d03c5083603c820c896b196425a44b78cb212da25cc659097112ce32c84b286df017c1b7411b80b6046a04bc075012d025603a8094813701d404d413780ee04da09ac077026904ee03b813a8b2f0e7c051420f80f2083a2c9c00f1fc116460078b1c8b1f003c58d4541801e2c4a29fc00f1621135e0078b02894f003c580443b801e2bea212c00f15f10ef60078af28773003c58f43b182fa0d2e02d8f62867f0f942204319861a0c462d8867085b7031c03a8097012a067416d85b5058e08e216dc0c700ea025c04a819f033a16d411986831dd1058e02d817d023505860b1866f02c10b5e2da823885ab16d41f7420980de0822113c68d022a135c35f822705b5098e0c084f7033d096e237810c841304b412d820884bb139c22a84b884b7410c36742278ed61c42105c6670cde0c4a0ffcea103da33ea09ec3190cd20c4209cce7d051a37ca093c7130e81028e050803705ee406417140678d3e1ea4365403780ce00dc00782d9162e2c3c039817b1eda052c09f8f8117ee003c32c8b0715f63f945798af9048e01540ba8039024e020435087ab0d5a0d2c0518b1b080e3bdc58e4127801e084410a90151609019e033805d006e2fdc03b86590c1a180416c817b027a00ac0ee8eff0565019e01b80770cb20b640bd813d0056083c01b82d917ee183430082b9001e2c3c0bd8f810246216c5fb80668143003c5864067801e198432f8b03162e2bec582828d0b2a0b5c590900d07e900de09c825d044e0b6401b9057001e198c32c865f160e049c03381ff140e096c4ac8b0d047206d405041ff801e401c77c4067806e198c32e8313014200640334127801e2c1c32c8b21041607fa033d05700ce031c03a800f160e017433186590cbe02840da8b010472084c04a895903223c1477c40a181420174300860b03ba0a848044067801e2c1c58b86630cc2196432f823d15e6019c10a8ef712ba25641fa812684bb00dc82b809e844f0b64066826f0257003c1848b0c814310848424037831e04e401b80a105b2089c095420384060eba113c217075e1964105cef70407003c7d041ff801e3be419f8b1c8257003c58b80370142003c0958b03042e0ebc02b81ff044e3f8a0ffc409075e2cc40b8806f001e3be458e8fe501461ac43c4876909bd04ae050860d0c0204ac15c81fe82570284095809e831701e4331865f1ef2082a050c03701420ebc03c820f036e036e0078fe3160502867fc800f162e00dc05082d9013e0ebc32c8ef7006e2cc40b8806f001e2c0c0c58ef9163a015c0d7840701b61eac356870b0146080c1318a068407016c0b8806f05d20b54142811b01a604b436787890de209741014067801e196477c806715e50ebe0078b0687171ac405140a1806e02821a5c3fd1fb1049e1d2895681432cc40b8806f001e2c0c58d8b05160e015c06283fd035e028c35687ab0d9a1bb41018211042a084c5798b0100ea011c16c8f89018e2be404a80d7027e049a01bc00f161e00dc050818105b10286306860106960ae405081ff801e19645818afb16423be458e828d03fd0d2e01b817d05b3003c57f42d78cb2276c4ea83a513a1085e0078b20806f00dc0c7c00f15f900de01b8139801e2c3a01bc06f014200dc03c820f0042082c108905d20a205c40c78217001e04e458b421781a2104c05b4139801e2c842048b0300ae04e20c7c06f02e202845dd8fab006e01e410780210416084482e9051042e063c147c0d1050f105405b421781421804304856d001e19645818b2116263be42e28b1c8143003c57e85cf0842003c587806f0142403401b80790416084482e90511f562ec40c741e580221a2c351418f801e2c5c09cc00f16062c6c5808af304a200ec1e180bf021f416c04240378c12180401b80a1027205c40b7853f18462f445f3872116e212242ca856d15de3082050c0a1171a401c08740a1a00e14fa01bc00f031e028409c81e5161e183430082b9006e085c5eb8b771886015c0d780d9051a277c4ed85c10dc6076210bc60d0c020ae40078b0315f63bb459041e5814204e43068601031e0ae45f38bcb16d22fd414681e506ba11ec32c8bf120e207fe33b89fa83cb18243008beb0ada0ebc4ec418b8c1a180415c800f0cb22c0c57d8b0f1df2062a0c7c09f014204aa09cd031168904ae00786590c1218045818b17164216545208ef9091215b45778b128143173c0078afd0846003c09280a1163904960078b16814310847d583fb013e00dc7cb80db0f561ab43948767014612942108fab07f640340078b1b16260c8c05084d881b71bb436684a5001e19643288b03161e2b7c0d78a2904110286219835e813f003c5824037806e09341258bd0806f0a3c5f3400f806e028406d8ffb006e027c173829d16a600dc04f82e7053a003c5b740db806e028404f82e7053a003c5c540a18142027c5fb80371f8e403a050c217006e003c04f860d0c020b8c17382f7203a0ad201bc00f05b200dc007809f0cb202840c7905701b63d44092810f0836139c0958bf7170e2e6c5bf84f91f39049632c8f1700f6003c04f86010c16049409c8b90824b) (ReplayFast.packedGroup 6 0x72c6b98d91051a36525dec27310962eee07d827f176b2eb45db4bab81f62eda3efc4910fbd204e03d8077097a2eaa3efc7d3176a208a3e9c7d301f203dc40947d38fa603ec3ef4bb99afa31a46b8828d03da361417b8d80976b201c139827f0e061b1c5da4bb78896118a5dac12100d2125c41f4bb188c62ebe13f8bad8dd21d6a3bdc075004a005403b877b02c12eae22784b89753005401381d0974f09bc11b45478a8e18525d2c5d50d32178a3c7c78f0ba92e8611e8b9f814a09ba5cec5110c29225e2d285ab112d2dfe3748b7e973311141fa4b9780f601dc5cac45509712e3e01280ad02351a6e34d8462971b02941364b8b8d321752576caed0b8d2e1e32b85fe970319bc18d4b7f8f4e18e25bec1bd03bd2dee024809896f3070c0e2861496ef01c41219024871f0ca41c74b7588120c8c2a1836496e7150c1b14b71876e3efc5b7c4bf15952dae0fc8e8296d302f46284b678c4a19ea5b2c0cd02fe02da5b1c4c507b219c25afc0cd16bb060405b4b5987860f046a14b5396a60b0a130c2611de52d5e2f28b558d321e8a5a9c17f092a06925a8c0cf018e35225a7c0330786020a5a6c4a507552d260258108968b1a7c0404b438dbe19425a0c0d501b234ca59fc0ed1e752cf62d980989673013c0184b1d8a6616c42d9809c8f87103429c83608db7106458e45ef8db61f0c3b186b30b7616642f78678966b1234249835a966708c4598c0c901312cbe7928716965b0c540ac867096571334049816a96531d5c3e04b278d0219c2592c61f0c792c860708134820f043400b8106963f16ec33d4b1d86620dba0a3c6dd028d2c6e2d98670962f175434c85e6962701241ed8b1186560d6a587c6cf0ca12c3626984ec95f3169457c4b07889e11ca582c5ab0b8d2c0e1a984728b3b16a43d686a10b392c0631a848a95ff18d41594afd8baa1acc2cf432d8c1e14bc296804f065a0d6a57dc3530a652be62dd859c95e7066c18a47438d421d0a578c515006112ae26984aa95df01bc03988cd08961d863b08aed8eae118a575c61f1e592ba63ce8f2c95cf12fc1884ae58ede1dc43aa879f08c617c47964ae3885e16ac1e64ae195c209fa3d7c5150f5d2b862f98f2c95bf113c2594acb88aa12d2548d03f05d9293e130821c945303f40a349fb8d6617524fbc2cd05d9275632d85ed1e5927460db820c92af01cc03689568f071e7c3c14959a0523cb24abc42f07990516037806d0289233622584ac919701d459748b7802e074245ac4bf097122be024809690b7136c7df832b034d20e67e18728850f060406782868e2701543898f1102291ade35b869e8f7b131c0b5416381ce058a3dcc4e308aa12ca3dbc18301ce04d23dac5b507ed1ece05585ce8f63060c08d47af8a2600c23d5c4550976138425947a981c205ec0a581348f4302fc01e83c701091e6606687891f4d1e5e0be82fd03491e4628386708e4f0e6c393455b81a209b22aac5550ab618523c4c0cd1f1205540228231012e0434264877e8f0b132c338468f81520b8a19ac335066618520afcf8902aa0114118815e845f01c4126868e82bf057c11785090efe068209cc1391d5d1dfe18783070ce11df6209836e8ef7042426581668eef033417e82688eeb0344137470f85fa38a21c7c38f06dd13e627c81a486071c3c16fc02b02050a7e18186708313062417b829f05bd1dce11886708edb1324338476b831a3c123b4c31f06bd1d9e027835a8ecb062402d9004855b0ab4153861487cf0f1c0414235882610fa119c235046619c20afc0cb02be0f9c04b475985f60b123a8c5370b191d2e17d86708e930ca41ad474789ea11123a0c13f02151cf6194836e8e770c7c1b0423b83120d2a11bc23b0cda08da39cc047018e08cc0ad80948e6f032c1f280988e6b196c37682ec865f0cbc19686148e67011c11a83ed01311cc6067843e8d9b1b3432846e18dc21cbe35e81148e57037c4fb47278c9a163216dc04502aa0b6a15bc63505610abe1578607056d1c9639783608e43036408a422782f2089a002c0730009043e036810e8aa3017c2a8471f81863fd226fc40f09bd0a2612882888e3b01647f54713880e3e8a251c06d09451c460078ef88e1f012c0e8470d8ca63b9a33ec6530cf91c2e32c8f088b4319542d0459d8caa16722cfc6550b3d166e32a859a8b3319542cc44ab8cae12aa254c657095102160368084840b01c4102412980de04a2096c06f02590d8602c8360810301b404043ad80e60eb21afc05906bd0d9602c836486c701641b141d980ae076208ac05502290eae03983aa810701b404143cb885e0f2a140c61b050109fe30d827e8507186c14144658c321192231c61908c509f630d827c8cf3194c33c44ad8cae12b231fc6170c7d118630c84608cf7194c33d420780e2081a384c7a10ef51c163d087088d8b1e8436245ff8f6217fa37bc7b10ded1b563d886d48de31ea45dc46ef8f521cda376c71f0e391ba638f87048dc71c7c37446dd8e3e1b72364c71f0d911b7e3ba87728db71dd43b246cf8eea1d62366c7750e911b2e3ba87348d7f1dd436d46b38f221e12358c7910ef91abe3c887468d5b1e4439945c58f7a1712350c7bd0efd1a4e3de87768d171c4c3b646878e261d4233ac7130e4919ce3c487688b871eac2e1465b8f72196a328c7b70cb517fe3d7865a8bab))) (q (q (ReplayFast.packedGroup 6 0x18c46024dc38c3e19e26dbc5b501260fe26d3c69506c9342617c81a4992f02c417882e4982b1e7437e827c981f31440a08c96977302c405381a5187d1f2e03680730f96316c1ed8cfa893730545dc8d090936193405880a7003e004c0d28c3f181e0dec1b98f4519ed36566498cf8905f10c4417449b9a1219345dc80b1014e007c00981a5187e042424d883c9a132ee460a8497092234226b9c05f19f20de46804d5580be35ca684c0b1014e06946aa8d0919b135ce63f837918ed355600f8013021202c405381a510f6202c07d8c189aa3017c02d8c9506f2323a684c05f070a0dec71c4cd980be32d41bc8cac980f0e046fc4bb98d02305405980b1014e017c02e805b003e004c5dc864d0c86301c15782b51e9a184c2488109092e122c273883d187e067c61b84c10ce214946258cd919ee0dcc67c4cd9870204746f74c4b80be312c1bd83811b71312e02f8c7706e631d2603c491177230546038c4a99270dec1c08eb498972ee43268c4b00ba016c00f80131bc604740848d9e9897017466748399072020a5dccc27092e2ee2613c62f057607ea5dcc681182a2ee46258645180a324c1bc805d06f6309c66d4c9380be01a42c08d1e989718b43274c3d86f60de46964bb99052017402d801f002618b424881fb10f6202c08480fb187a36a463681f91b3a0c245dc4c3d83ae30f2624c0fb08c9311638a8c4384ca0bba603c585180e309e2188c269883017c02e8cd31c8607cc7364c078b0a162c6034c3384ca2092613c82f03ae22e260ac497186612446138c37182a30ac61fc05b186b329c6c1811d1ba5305624b80b31866309c0538c37088a3052370c6e103b130563268c149857007c0098108984f02cc05884e70cb2124423e8c27186a19343258bf315ce017c02e802300260d6c6588e3b1c6e387c615853d187b30144404c278162124423e80a7003e004c0d28bf3184e30f40848db2987b016c67e8c3b823a37d2613c64d0576309a619c491186530de05880a7034a0b240cf4c33892e30cc5f98ec6986b02cc05384451c5530ce316805f00b6122c307805d0c9a15a461a8c33003e004c0848cb3186e30e608e8d8c986b30cc05880a700be007c00981a505f20aec0848c3b1a3a34b461a8c389877017c61b811d1b6e37346e1828d187314f44184c3780b607c47034c3580b6324c1468d089867017402d801f002633646f3811d0212369a618c62d03f530be2df86788f8b0b3c33e82eb85d61bb43e24b2b85962caa616c6fd04fd30ae71983831c7530a629e8c6c984f017c02e8c05184e346c6948cd70a7a16044404c2780ba01a4414888103ae3a440fc8e7106123052612cca303de3292611c0a704dd30860f881f91c35307e42380fb100530762608670983301746c78d7d03e231a260ac05d1962387c0f88e3a981f017c7134c0d83da07a47264c079052075c4404c0580be0174601c5110ad12fce05980a70889019e05f8173028212941f3806717e53006260816a97ff3c3c1b7442188420dba5fec5531e852fee71181ed1c412fe605a80ab03492fde05585d097eb0cac1da4bf381ae05040944bf19e6e0772096c4a502591c860b7872097df115c19b861497db05d408a4beb952218fa3eec6b30ec51f465f587d101f61f725f5c0f901ee20425f4c05d03be009c05b4be78c4218e25f2c44d17c718d430a4bdf8d063c522f8c5f10be62ec25edc4c70a152e3e22a84b30db6122a366c5a509a61b342fc85f10b323d6c33c4b898b963da2366c4d30b4a17bc3664b6d8a222f6a588c52f0a5a013c58846cd89a612a21e5c6cd079523262dc850f0b31227e16585b5012608f242cc34306a200c2425c2cf05d920fe024809c90470c4c12b85e48f93399473e85951d091c3e2ba88c8874f14441b4856882731f7c09c856f0aea15fc42c886503ff18ac0fdc6810c9d04e65b681c91046082416382110fbe227c5c7807b00ea009403c802703ba04e413d880704e616cc42f823d04ae07ec0ea81d710b214440ff8c8b1bee01a42c3883e83ff201c3e48075004a005408986310c2a113422a884b0212214407d8d3f074a0e9c63880bb0066043a0fdcde303f6333c08e86e50dfa0a0209cce7d02721c3c0ff4b6d84120b1c03a80790b6608fa1d1c5ff0bea118a104cbdf10ca1f7c4118623171e2f941668f2d0c46185c3f683a300f201dc3ce879b0e0e17fc32b85f70caa2f8c5b68b89052a092c0d7816f01b208225f2c7df10461fb45c780a5004e097c0ee826d17c337a4735828d1d352f7e41187df0d022f44316864f0b0a21643f680af014a01ec03c826d04be075c7378e6310be17342ca8e7497b7161c2964bd9885a178a5ebcbd71aaa0f046a84bd787860f146fe4bd584961bc25e9c43117492f4601381dc979b2d0c2764bcb9dca19ea5e4c4cd07e92f1e1e383c11ad12efe5df827e978b01d403c85b304792f0e13980f704fd2f06139827e8fe70b2403a80770fe50e8e2d4885e87430e841d18688828f051c32d4bbf8dd21e9c79647df8fbe0b025dec61712b1227e056807b05ce00da3f9c4c70336059a3efcb8f004e07743ef8823100e01ec164877b05f200dc184868100ea01dc3f984cb102619c40b480f30b4609cc30d827f0dd2214432b865a8fe701d4012801500f2009c03b810902d219ac260823d03a22ef444f87f301f6) (ReplayFast.packedGroup 6 0x32b46478c770a0a1e440bb8d1b05b6100462f803d017e0f1c77f8ced048a043c1088215041a339226ecc7b0162016c63384dd18ea323465581770a0a1e446398d1305b6345c62e80bf18fa00ec2938cc089bb361c2828c6906ea137465a457789a215da6c3c31f06e6319c2058c7b016602c40288c4b18f232c40bb879105b6318c77f8cef0f3241841b285371c851e660368245017a1ad216dc7991f1208a416d4d5586320a4c02f8cf919ee329c1b9850519f9320602f805d0c6215a263dc01f002613f426184c7020a312a63cc05b191a0dcc6484c7386f239c2625cc4b18f5319e268805f00b63d722bbc6650cd615dc28547cd96aa178a2e2c31900ba171463643198f9a0e0c18c832509a20dc46398c790a0a017c6c48e2718ce38e263ccde918e71f341c1838106320c94268837100be3af46e08c671db11e466e4879098cf193402f805b003e004c08484690b1a18c424545778166029c2bb4af7843602123e6c319001e0a4c192805f1d6a36e43e68af71c62372427f85070ce2017c02e8e871c4207b47534af780be3b4420080c31122017c02e8e8700b637e405880a7034a067c17c814b1bcd1f361b880b3014e111402f82930632141471844678a2214b218cc31906f60ddc1498af706320ddc14985051b0e171418cc46706f60ddc007829306e2319c3e680b1014e2fcc7198dc91d420c640d24c6786e2017c6f94af78b8a36f23e6cbf31b79137626887cd00be016c318848b08d230aa233c37b06ee0a4c1b884670166029c2208dbc88cf0c9426884dd06f60ddc149837100be016c2338eb90c9a171424f8469091618c43e6c64d15ed119e05980a708cd13761be837b06ee0a4c1b880b3014e36fc76a84678b8a10fa149c3710166029c01180130f9a0a4c1ad847108ce319c1bd837d09ba372a633c3710046004c1ad84710166029c6aa8c7b09bb2cd421f446780260dc401182931b5e19341ad8467064a134402f805b064f122c31a82c08527007c0098f4505260c9c0348c7b0a0a31a221ace2118e50c9e14987cd1b5e0dc4193837d086a10941b88bf309ba36ac7108c6718e7308c14fc30b053d319e2368f0689bb01740f68da4886b02cc0538e08864f02cc053832685270c943e6840b1b5e0dc41bd837918fe0d4c14984e91e0d0a4e26e852918d610d414944dd80da01cc62683db18f10a4e02e8c6d03560a4c02d8c6702ee01447d886b51fd21a2c26e8c8103b2079c1468c6f1dd231ca640c0b30a6e16fc2e88c808f9b017c73187cd1b82017c63b83851b8a01746d0852903d2365a774c2f718453b9e02f805b0c1e180c2454e639bd21f3402f85051b110e1e73183869d8f1ba41414daf9b5e3b1c6154daf9b5e0dc405980a7088a141461f4ec79b5e0dc47634ecf8a0a2fca763c0b3014e12342224daf80be3b1c2388c711b5e0dec6d94ec79d8e1f346d94ec79d9e0dec7634ecf80be1f346d74ec7985631c2757c6130c0e122a750c0b1014e05640cf4e758c723cd413f4e138166008c8228f67006d338e05980a719c5373612b81ed1881372600f801302ae040a6ccc4c506b535de61c83ae9a130084108820d1a12314c1098c569a13085410d8cba99c70f8c2204c7d87fe014463e8ce300e2092c378869f0166029c01180130b6216cc2938099076e330462e8d1104320f0c0424c7d804216cc1064c398166008c82280a289df348c1e28c62864b0c942e284ee95eb008c00985b106b52246718837b1c651f362388c2a8b8b123461545778b621102277c06909de1f3444888b9093623042bb832506e202cc0538c390b8a2bd261cc89109362bde1b8858c9123126c192837120d213bc19287cd15ee01a424d8371093e11bc61c8bf31122344a61cc05f0c621f34034805d06e614442b685b71ce92bde034849b11820dc405980a70b8a15f457acd1706e6111469447cd8f9a126c1b8849e8f9b01a419287cd09de126c02f88c106e215f468f846f0166029c2228d1b112310b444885b1003e004c0108e2903a236dc08147cd9c260c923a8c5f304fd1d1e3ce86fd178117161b89068864b0c9402f806918ed0c961b880b3014e0c941bd837d0b8a372c3a38dcc8b8b0c941b885c517e60ddc1bd8d988b8b0c941bd805b0b8a37246bb85051871171627a84f71b150c96192849509350c9663e84ef06490c9e2228c7a864b11d423e832509ee31a2192cc7106e223046f48c7b1aaa0ffc1bc83270b8a1d443e683251171171605880a7018a31a4637830903490c9e02d8c670162029c0ba8c731a1231a2192cc7105262bdc02e8c6d00b6319c57a842500a23a840068c8104e2151a149c05d18da029c128824518e6417c637400d9f623eb41b2800d064e0c9434682930b893a862a182531f623eb41b2800d064e0c9434682930516171631c85c50f353a462c188c69ceb0dc405980a7088a173c6954e7186ea344a277c069086213bc362c7710d8a0482737c5110a5d398e36587a49c87150c2e88d2a9c53163428885329c43029c2d9826c9c3f12bc2734e1386e2126c8344e09888a372a2b5c6fd0505159e2b586030acd36666cc8dbc9c0f02c405381a49b3301746d2852903d236626f9cbf31d7a37be1bb8eb89bd30dc45f94d579c1205046ab4de79d9e0a247094dd78a4a19c26e9c05f00b6375c08e8d88960711342648b02980b)) (q (ReplayFast.packedGroup 6 0xa3464b8ca8862300441b8804108520a4c05980a7023a00fc1f5849106220d946588353091a10fa1b2c37100ba3b3c66b853d1d210c4608e837107d6035429b83110a56338c1ec8cb11a461014191848d00ba335c70382f906ca341c3968175051a1cba188c0b3014e0c443f885248a570dc408e83eb08da053c33880b3014e123461b8525888a32c21f5cc0501b90c4628185071961053e70982d881bb017401f80dd0a7a335c7678ca281bb228407d8816807f34a47678cb4802310a41bc837b06e2010401f801101ba0b6466c8c5107d610d4652805d194614a40f38ca081bb02c405380230026384c0cf8c370fe203741ad846d0ce214942d9809918c90376709807d899a0c42008c03f08520de41bd837100820a4c66080111c26141c03e80dd18ca34141f6819b1935037629485250c9a384c1ff80b1014e017433883d7060a067464d82cb029e315462c82bf1a12313c0628245050a1f1c06e407d8a0e01041b88cc108520de41bd802300260d6c24c852b00fa3192295ce13014e004c6828099033616cc64d407d8082384c214837b00ba14a4292867107ae0c1464d8c5518a6079c62c40118046004c59a837b18a20f6c02e8011194500fe2148293008200fc2e4848d08da01f47098e07186e1fc4184867106f20dec02e85250a561aee66d8cf103ce331a03ec46d06f60b6466c864d0fea149435d807c8feb109c79045c9852610a4020803f06a60f642e48023016641141498429008200fc236837b09221aec338807d0fe30c34703407d80fa3364294843519420904652821b0fea10ac3f846bb86f6017461b8ca319b214a41eb8b6319410f66059802307b20eda2e4c29308520104246803e87af0a7c162403f817e00e403e837b06e20354059805d0046004c1ad8af5007e41141eb85c917aa193429486bb1946328421a8b6383ce329235dc023016641141df80b1014e141c27b8b63060a067409f814f01060afc35182850d761c8408a817719392f561b8837b15ea008c059807d007e4114009835b07ae17241df80bf00da0de41ff80b1014e0174028802119b2336c28384f716c630f41828177033a04fc1658083041a1a7c5ea8ce68b930dc424f864d0c96336461b8670807f0dc457a802300260d6c21380b1014e00fc78184cd093e067c3268cd8807f008c009835b15ea0fd2008c3ff01aa02cc0288caf19b201cc1918529194200fc0d5801120c22dd41b285c9196d2d0e5a184f096ef13f428186708d4f1a9c3798b7697e734ac1b98d188f2301743c88cd0905f30e405980a70eea38842228bf304d91f2e61c83710166029c3ba8e21088a13f414f473985de13c436f871a83cb184c15c4041852603cc61f842906e2016c0208c8b06f63b3c61d404185260474020829301e630fc214837119ee0dcc7678cfc80830104149811d01e630fc050842906e202c40538ecf19fa0ffc6b981e517720674660850709ee33fc0bb8739077e1f2c6eb813f00ba333c028802102b60b2c62d820d017e020c63e8ce08e73008c0098b3483cb0174149811d199e0dc40798c3f1d9e33f44178cbf035635cc02080230026308c0f2835b08da149439c4c23852604741b880a101e630fc7678cfd105e32fc02e8ccf1982308c3bf81e719d1308e2468af483cb0a4c08e83bf0f9603540798c3f085202c40538051033e04fc266873907da0f6462d8cfb017e020c19181e4905f0a4c08e85291ae51ce602e8293023a333c0798c3f0142016c61b882f0ce1010602e8293023a333c0798c3f01420dc405880a700b600e4020803f18b633dc65f83eb0e720cfc399867119fa141c0d2882f86020abc67a828d105d0cfe05980a7067d0fae011801307d631025f9c4fd17bd10a6149805b00be2fcc6f8811d0851301e81f863e97e70dc46038293085232346118ecf19da14a45f94d058162029c009819d033e025404b84ff07da2f7a676c11d00be016c6ff83851c010c662658318980f10a41498c8d19da047402f805b180e37fa676c3711d9d33ae675838107063b62675ced1070a3b4a611c3091845326e05880a71c0e067427f8507191f056c3384c8d852610a40798dd2988311b41ad4bf39b9a017c62081e91ca110a602f829319f232b402f805b191e03541b88c8d08522fcc68d44299c0e017c02d8c8f05f234140ba805d19a60c246768245051a33ac06284290d1a0a240368c9b029a317a646c05f0a0a016c64784f71a3a05dc6468ceb03360b12675c05d00be334c02d8c8f0162029c00f8263033a067c68e830905f214146768d051a3603142008289026a326a660c0230026130c6cc4c8d80be346c27b8d1d0802141c27f805d19a615041b880b1014e014401180130042193424c8c4b15ea0d6c33883bf060a067409f815b0596317c106806d007202fc0418ce518fb2f5434f40678082019a63dc013004208cc0e84c758a5a0b6e307847285270dc405980a705b61114149432589920c66226847285270c64149805f064a33e467b837319f90c961498319064a312a633c05f18c732ac65883731959312e02f83271a1e346c1bf8d1e864f31cc68b83731a510c9619284d100b60c641498c4b05b60dc402f864d1e0e11a4193479186e6335a2e2cc6306e6317226ecceb06e633ba16dc31905260c94058805f00b6014401085c51aaa31ec26e85411a1e) (q (ReplayFast.packedGroup 6 0x111259acb351e59308e7df841107f1308605a82e4980b0b1c5934bfb886213c25f9c00d11192226006888890db003443649ef859e27ba5f3ce290a692f6e05a811a97ab00ac1074b9b816a2e6a44dc02d003604223eec27305011d7607d827e8bd7187c2f5467f8cfe19c231ed0551e5917ae07d863c866f0cdc7df45e9819e059a2e4c6310ad9167e20e8b9a895b17242f485eb0b3e1f7425645c98f5a226c3ae85c8838b0cdc195852c836f07140db852e9737083c0178fbe937326dc4dc89bc91a715c45aa88d30f812e4e2b88be697230d345b64b858306039c09b4b839e5a2dde3ce87cb8dfa1d543e54b738bfa118a5b4c0cf08891bfe37f8bc096cf03ec23149b9937227023a8c5ff0b8e1e7479287510c712d8e2c2851116a5119e2c2846696c319346534b558c4a30ba4dcc6cd13712d4e3158562967b16fc5604b358ad61e7257bc0fd15ed2cbe22c861488c3112c4668f2908c12c5608b8afd88b203c257bcbc1165e0bba57ac021041d2b0e2788447888e18fa548c5b91585168628785c10b4127ee2dd870c8e8f1d1c77149ef95223b8a4e4c35712af073c29948d38f3e2eca464cf2504fd231e30b8619137d22fe2df8b66914705ec05b48a186ae0fe244dc65515f9225632988878bfe1e745d9482f801a202a40cc6530c3e2ef23ffcaf90b4a27ea3fac265162d1f6600687d88f071e0c57c47f188ca2eb414147e9801a21ea3e5c4630bfa09fa0a3c61901fa051a3e3d0290c7d1ec63db848a8f33194c32a89c8845f05c4117479798422fea389c1770e2510d621384348f2303343cb474580762bda397c37d18e51b362dd86cc825b05cc09645ef8b4a17ba38ec40d16e50f9e05f83e689bf05e426f424f849e1c72149c3fd0525053e0c3814e8e1713346db46f98b4a2322357c2cf0cf91a2e07387b0894702ec251400f801e1c2a1e6c06f0cb201cc5c98f17172201c45c2905717062d845cd86090c020f322fdc659027600b47b580b51f7e061401b45c58042083c00f80b11e7a3e5c02d843b031e036402f8541004619640598fbf024a10146bb805d09ae09140b780371f8e3f347ef82e684530f7c11485c50bf6026233dc4db076e113c19584728bf7006410645c98bf212b22e2c0ab041a00bc1db43cd8a8615b442b421d8b8a17ec10e85c90b46255c1e688be8bf71abc10e861b0b46175432988d2879b08742e485a3091a228c1e68493110d0f36039806d085a0cf41e687450eae31222cec19b17b508762d185c9043a01cc038859d15f216cc3ff459d8b46195430d89fa843b195430d807300e21674039806d00e21be410e85d90baa1abc1e645c98c36168c03980710b62225432a89fb15f2226a2e2c5c50b66097c3f445c5903216cc3f485a300e601b4038821d0dea1a8457c88208aef06d40f0452b8c2215a2281c5e716aa18fa27ec613056913d617c8b52831b063427344dd9d8a3b342ca8e9689b316b44b8443586f633aa214c3eb153616e454e43eb8b7e16ec54c43ab8c6614442b14365889e12d2193c1871641043e05f8403021d0c4628c803085270c841e083aa85171534210414f8836387a06ec6310ac501062df867b0f821c1438482950bf6151201fc19f17be0672006c05b001a10ec020842906e203740a7828b19063b3c3f8803f192235441f58f068517016c21d83710166029c011801306f60df4145843f007e3764702835b0fe20faa145c37106ee0dec14580b1014e016c2668293033e3762149c05b1d9e0f846ea428b86e202cc053844506fa0dec02d843b00ba00fc6f28e050a5210d46f081e71bd5053e06e8c3700b600342148c83186e016c1bd8de91bb1037600680dd029e141402d837100ba373c41781ed1ba1053e06e850500b6003464140dd801a037402d8c911aa210a401f814f0a5232120a7c05b001a03741b88041087610a401f8cc1086a322402e81e7190d0376214800d007e016c1bd837d1c0a016c2948de100b601740f48de4807f016c63c837706f637f2008c4c908e50036149811d00220a4c06a804108520dc40a780dd001a141428184f509fa32cc3e58ee7194a15dc01f8c7b0a6500fe2828310801b10a400882930082037463384f7007e02cc0118327076e003201fcd1506e6349a006c29308520104008832701ba319c27f850718960354246803f029e0a2c00686350fa2066c4f7428b881605dc3c8867107ae0c1426e8c9b048a171415f806d017a3f7a006c429081605dc149801118ce1e4402080dd09d2014477f84dd048a0d942e2806d017a1e64830868b09b2195c292842900221e440bb829301aa102c02080dd0d1a0a2c63384f71dce31cc01f805f00ba01445f9856d0a862dd44638b150019149605985ce86cb029c0098b3c864f037463384ff029e0c9a19fc14d012d0c9e2d885070ce2069c1828c9a862331445b48364807f0dc43268327084e3b3c01f8375195503760798371016602c405380dd093e113423984cb0992067c21f8c6681bb0dc4326849109360c9c26884271dce320406e401180820c44008842905260cfc149811d06e2010418885291d9e004402e8cd7198a3bfc0f38cee87d711b46eb43d98896118219fc64d06e2035405980a7023a32c4671833f105e31446528b6906ca127c1a9843e86cb0174651824500da053c5bb84f5196605dc205868d050a) (ReplayFast.packedGroup 6 0x2d542df88bf02f23ecc28745458b660b6c299450f80a222f42df86210b4a1be4287859b0ae22d5c2038545035e1a9a7d9c57f04be16b45ab46a7818a1a9a7d5c05d00be159c006858710fd3ea61a78b6c9f4f2de41074f798abe077a753c0931d4d1676341859c939316d44e44afb8b622bea3a2c0bd0e893d8e25d8f629cc713047314f5b8b663de2596c6531eb50e8603983a0844f015411343f385922cb21f8c3f30cd60fc2587c619161d3e9613380b69f47013478d81049f4317741774f9d81ee2efa55ac5a50b562ad27cdc20f047d355603b80751aa93e6603a807b07ed3e5e03b807b09713e5636d877d07dd3e3e08b82b49e233c1c7884e9180ee01d405280ad1d213e2e3098afe9f0f181430380f09f0b144c1a4852c8f7313043dc435b8a6a14bc289835a9f073dc401b4f6d8c22180c1594ea189823db22aec55d0c291ef6164819b0f791ee675084b90f72061c05b4f818c6615a2229c44f08a63cea7bcc515039a14ba0dbc1b7041d3dd60bd8f3a9edf09e479d4f6d972e3c640184f679cee07a467a4dd98c6a37627b1c4e115951f1e2c187c69ebb3e941d74f5b8caa295a7a9c65714893d3e1a4845108e52cbe3188b2e9e9b05fc34781a48fdf01a43f74d55814a02b46aa4f3180f63cc27a5c6591e95252e167894a9e973c1c5f14e638262398a5f1c45517c52d2e3388b4b02cd097612e84b68e1b0b343864f47809e14b21f3c03d07cd379e30881b91bcd3d160c28f3a916f00ac45b4f358b8a059c0b580771e5203847fd804d006e3cc61958030912b185c44a4f2f8776144c19585329e5300bc01586591e763d9405a8f1fa08a00da463c61b118d1b4612686d09e33130422e81311e3236fc25c4f1989823a8425a83b702623c3a774c6331e0e1852768ced1141d30367748cbf181a390278ac379070a33e2788c635165d3c1e13b8f069d0f0174743473780921cda784c29b0c293be624284790c293ba677c8ee89e0f09e40184f03858a028275aceb51a553bee21584f09df307cc0f38cce9deb3404751cea303da3a0a779c8591ddb18d422c82790c293bae0498bc89dd339ac6068ce89da701340844ed1859e27723e0c11916011c1638287c08cff131c33f4ecf81c6039430a4ec78b0a18ac2b44e439c8639ac0f88ce8874718641d14eb583020592753c4cd0f693a8626084b28673115c19c4e91834a0582743c05b01620b8c1574e71810e059a731c45d09692c5e2d58b169c8707bc0fc8cce94fb10c42178a7c9c4309943c74e1f858204f2709c5bb1e3d0f4e1e986709bff10746ff4e098ca619545624e07857a193a702c8270e991b4606b86d097b737945ed4e018c621854188c51706210d161a284729797115c28b8c3681bb184406e46a784861a9a3c5cbcb0f1537fe03d8f748ebb09cc3ae4dfd81f62dce2e38d510eae2dca6fcc715209d1abe3578f3118cd37ce28786290b7237c60eb85449bd705940b38045021137a61398bba975f03ec5d74de78a5a013c0e84de58836136a6f0c25f0bc9376622b86149baf104426d45038afe097c2814dd58b762d5a6e9c019005604226e8c43114f5373e02481689b9b216429647bb8f760d6a1a8c3510a61372e13980fb1aa1372607d82829b8b03ec5df44eb8ca6195456e43a389d61dbc3aa83a29b83115430a4dbf88360eda6dcc6550bfd26e628889b89b6f09cc6a849bd8a2214c24dcc36901b926be4d789b7137a0e944dc4daf82ca05a406380989b5716ec2f14ce3803200bc1ad49d58caa338a4acc9d50dd209f42fb85f312b122862d6863a811f13342d8808f1141369626685b10036023c1ab8c2289b3169426c40418c4e01026d0c2730c460a525ccc07500f602940578b9893fb187c311862113f9366621784311345365e2178b429b0f10bc2f14d778c2e1f1a6b9c0a5015a06943bd4d55834a059a6a8c61b1e5d2f6e78b84db17b6122a695c16502d2031c0d24d278cae195456649d58f4e2752611cc2307ed348e19c80309a3b0d4c68cc32b076d25b630f8bbe8d9b0e9436645af8b5e169c2d4896c8b5f25ec2d78ab6998f16946634ad189222b4268ac491157125ce2d285ad12e525e62d2897892d316944b44d098b5a2542683c5cb1d9534160e5827c99db14542888bfe96af2d5c5d945718b7e15c42f14b918b622e423e6c7cd1765339e78581d099c7194c32b8ace99b315f444a4cd78396319a61ec623187933462ff871505dd25e62d68978998f16b44bd4cc586560eea4b4c5ab0b5a25a2660c49115b932de30f862313fd232646485ed0bee2efa36bc61b0dae1b74792865b0bee09fa658c0f70dfd32a631985190c29327603481209193185c464463b8c2e18ea64dd02b1e59232661e85c70be62322559c61f0c422aca64bc4bd089e013c02584728d2f1a5c31c4c8d8dd23232648c1dd0ad132362f9827c991303ec5c14c87818e02525d7cbaf08c93216349879a95e314d4297835715e1320e31982b499031bb48274c7d86fe363a5cec6351739305660a8ee298f71d6c364812098f3187c3298c3c98e7011c04e4c6784e609f2632cec70cb516662ea86b30a1e17042cc4c5181fa2e0a627c00d1051312e0238096970717c45c14c4188aa2c0237fc2cf0dfd30f630d8958961f2c3c2324c3b866210641db4c1584e6305261cc511186f18c430a4c2f8822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x390c77a47978f2e309465a47e181f603e4476476183d607c4664444b88961d8425446bb859e275a0f7c0ed0269042e35d87e1021607bc35d87e1021632f23f6c2cf139d1f8635d81f503ee07ac66641ef83de32e23edc37b06e6345a3ebc44d186d1f3e21784f084c316c4130470f889603e4231449d81ee2322130c4c906a63e6212ec65710a100062bf800110c9009e32c80af015a01ec03b825c800300040148025002a009c130849717fd098613080a5093a0054056870f034a01d403b8161004a124408445cd8cce19a46aa449d8922005401281050e1e02b4052826103461734315807500f2009c2b787d30f9e1f5c32786650cd209bc5cf849c8faf1c3c052826f0e1e0af41308015004a04143e980a5084a02b40d1800108ee2e7414c8c6903e207e46ce449d80ea01e411b8c690fde127466a47cf815a02940d180791afd1c3e2b78c270fbe07fa2e6c3690001127610c82151b25098624a826086c316d477842618e1e00041b48581111508062d68260803b15bc1be8cea800300040528865093a080400e826f1789007600e849d014a09a40fb81f900a601ec03a806b002a01e4013807703a217347268e531c1a39446ad8e4903be0a8414e840506460df405d85371bbe393c1b0816f049a1a52100c01d0c5e12742b786690402193a344c0f71af508060fb81f9015a0294012801504020b2c4038103033a1f5c07b8d81045635ea100c1f703f2014c052807b00ea01ac00a8079004e01dc13481d10b9a38347288d5b1c92394c150829d080a0c8c05d80331bbe393c42f816f01b21fb412682010d11007624e82bd003917360528015004e09a40e8810a803b007405680af014a2f4424e856f014a09bc461449d8ade309c09c410b83e207e40fb8e3e8003233c01381df18a61f840578075004a005403b85cd0e1e042c24e849902121f3c000850502c230a43ed47cf8b02220a085c56f184e02bc2e6802703be02b40528075004a005403c887111263f3426684c90346074408588330f9e1fda449c5b1173121c601381df015e0294221800110e222ec4498265085e33ba000c00118aa33725cccb99069a3e62000c07918ae01ec74480750a7614e40004c5798ae14ec29c8e6698af3a6429e8e6898ab14f46904c53919e31543f04c2980ea01dc6078c2918a53156052856f04de309c38748cf8fc215bc46783aa973f08f40e848cf815e173a3e7c07500f201dc4678b9f0a7a339466187cf18ed2e7e03a807900ee332c65c8c6d0f9f086460787ce8fc304e45cf87e098a7355c6c448cf98be14f462a47e18fc202b4173483380ea01e462b883318a6084c62c4833842a086465e47e190ca337c2b78833119e1f8443848cf804e14443158c90906732ec41987e1815e174c01381e10fc23f72419c0af0ba6233c41988c50b760b3c6864cbb815e173c5b147e18a7a32ea3edc7e10af61f6a66fc07500f208242d982c7047914ae303852a99ab01d403c8d3b1a6e084c69e48ad9176231446788ad0d9a224a65dc0af0ba2009c0f0807b19aa01e465d8cdd0a72231265dcccb0b2a337262bcc571976086c66f4fdd9a4214ec6694af18b622bc27d9c5bb1f653f6e017802d04f53f662d8852c85b713241a982db15f5371632a85a70bfd1aae11f8af50d5522d6016845b116a371425949578b660d644ab4fd5847e3c4606480969d1b14540e68afa9d1719542d28bbc81eb09d407a827e96ff188c5bf8c669be30f944574839817e0c041e18838925724ac07d88ea8c5318a46f84e739d0637dc1468eb28df71a4c37d478585961e12193c32709650276022809c9cdb195c2e34e458b6614ba6b0cf1100611d662118b5e8d771aec3ac81ed03d239523acce4503e639ca000ce8b1d1a39b40008d608c97192c3ac4fd38cb212f43384fcf89a6370a7e6c66b0cde08f27e4cf1f065600da7e3c5b10a69039607080e509693f1626584729daf3ab429e8e76895b19542564e8f8c3217fa744ced71d1214e47474ed78a7a14ec76b4bd197a202da7e0c5b317bd3ef60f181df05463cda7dbc0d902513ed616481669f572de41064ed59d9e040a763c5fb031d3a8e191840506c1376e2088d189b8b061c09a46758cea1aa26c6c511204d32ce0de81dc85d722fc13282ea991f0cac6df4b1f8a2e0dac2b44823859a1e344114571963e0b342b84387870e18e2386c5bb0e1a0c5c12b8b56987b013c79848c39c863a8a375c5430a763afa103c17b0269000e0ae8c8e8003165412484090786081c10a800300020eb410286f30e7d081e1e182150b2a092406280850d3e1bac10348c19e6e0782180c40506460d7a17ac30105ea19c245ec17702290d9625e83649173016c6598d8d023a376a1e5c5ab079521fe1bb8ed4908f132c79148039006211c316848f1111211e31a8803108e003430e848f105209cc43f88b9064a03cc5df48b99006003424788770b56200c31a8847091e003444688290ca630f243fc00d091e2234329863510520d4c61e85ab10ed211e247882e900718b443088030c6a211c644882a908f09cc423861d1b891e0608e8cb48df3017402d86a78c22180c15a469b999e150c67c45258d3618e2287c5250a1d166e288805f00ba3b1a2b8c2570625143e28788c1001a125c43f450f9f5622e446186211e5a1e6c77287a30d321ac43ce87810afe) (ReplayFast.packedGroup 6 0x6fe2a7854a82c706fc6a2828f04ae002c5ac81df02c62fa2147c9531a7903ae22080eb088a090e2da8bde83b33cdc0ef41bd87fe0dcc39d41639a9e10746a384231a96250c191807300b2314c1fd81bd1a76090c7b9816302ee05e461241bf837e1b020c4c11b08f21214784412d9a9a34d4091c0cf082e30a2075c441098a1112004c0d12009001e0968d45024634cc003840b080a0ffc6a58d471a9212bc77b8d34800f00246a781d91a72001c6a5801f004a34d43ac8554801334d40038d4b051e34f40758d3103b234e40c4855d025a35142a18008851f0764144c8db1a7107660ec812d1a8a03ac69880d3005631341bd8bff0a6e0d8c39686bd03ba0a145f686e083b3001c6a5801f004a35241438d348313007c012800b0172314c05b84151a91001e01580071a7207640038d3901d634c40bb855d01a60624346807120ae34ea0c4c02b031214dc0ef400781d634c4003828d051e3502003c12d1a8a0a246a7854301d634c40bb855d01a60624003868c851f236c69e800b050a1222004c00912c23502144c8db1a7a03ac69881770aba034c005848705121a341428672851300ac03884de824700941478d3d003e002c45e8289016e04b46a28123081f0ffc62f412382463504005908900de03ac698816f051e34f445e856082470a3c0918d3c851f0a3c6a7801f004a002c243840f05130a3c6a780eb1a6205bc037812d1a8a01542ae83fb083a105c35a8d471a924184191894306bd048e45e81231a7203ac6988289025a351400f80250016151a147c12d1a8a048c69c854301d634c4005828f083e22f40c48d3d0ce70a346a08489891234fa20fc1231a7215540758d31024634e420f8d3f051a3504147800b0911107e09686731a890a3e0968d45081a048c69c854301d634c40b7806f0aba034c142868d031304b46a280eb1a62034c00f8025001602e462980b71a9210542088d4b0e26351a091c123051e03ac015818903c10a3e015828f11d20772147c0eb02463e1c015828f18a622f46a48d3d03ba1dd413c82b3061234d2147c41f1a9a153c147812d1a8a353c339c40d01d634c4037816f0ac3034c2ae868c883f04b46a2801f004a002c20f854787f60ffc62f80b6883f03ac09681230ade107c2438d3102de01bc02a855d07161af41478720883f3e1c06e85630c1e03c2096c41f025a34e2244c2f705c904b60758d31025a0a346a0812d050a002c173441f851e04b60758d310aba034c09683fb083e10642098d4b1a8e35240bb807318a61a32096c4891a9204b469a8b510d21122661b8c53005a04b41b7853708b203ac698855d01a62c8c0bb84010d1a01bc0038d331a7203b42ac412d989a122469e83950259122600f80250016103e5e880b6851f00ac0ec418984f22bf2096c1f91a9903ae2b08d3901d6350462681ed1a7e062469e40eb81ce34cc069840f051e3e440758423083a352c0968d4681d7103c2b08d3901d603a459184890a8e35340f88c4c8913174420744219f7e0edc25f84b4851f103c24380e71a6605c42b08d3900ae01bc07580e90aba00b41c584211a960a3c1ff84891a890a3e01680e901d6103c0738d3302e201bc2ae85611a72015c243838b004a007c00584211a963524147855591b634f2210cb230802102c6a28555173e1082243c01f004a002c05c8c53016e105c6a4440f81ce34cc2b08d39003e00940058d4f081e02e462980b71a92104c20a84111a8a352c6a384a5090d137e1078d3a890f2dd433984de881f353c0738d3302e2158469c805700de15742078fb11f5a120c6a2871d00d23132207c0e901ce103c2068d4b090e35122b0c92717a915662ac85610c29317e5a88d3497ff00ac0ef4bd5805607722aecbd5005607745ea855d1a9e0954370455d97aa00ac1078d3b049a35040ef8bff1731155e2ab855c97ab34e41258bd51a75316620182551f61254e4a98d3492c325848264c578a6e0d8a005cd35001634e462681ed1a7e3bfc69e4c53818631325a0c3730ed122f60608c4c8dc323a46a046c18aa6077a005cc4d0d8234c43708d4f1a7e002c62946c198ae0a1462686e100d2353c69a8c5302f606040da8f431682352c7bc85371a8a22f420586c098af07740da8c4d0dc2353c629cd3703ee41cc6a646c18d8241841b146738ce61cb261bc47b1a951b8669a8d3f0dc2353405a80a91dfe34f42ec8d4918530e6c34846e18152175c77e8d3c8443088413641d9850a0772005c2a11fd900260ba8055051a001c7d8868d1fd2002c0ec4007800e00243704c259a620aac6a04bff989a153c0fb8d4c97a3033469a416382ee05cc6988d3302c634d25cfc3911a910a9631982a50ab218525cccd3f1f2634da59cc071049a3ec2197c32f16712d662ec8d3c93b307cc626496185ee34fa0dfcb23038206fc45d4953a09a0c2469f494b8bc234f24a1c37b1899249e1508d3e91d30a7469f48db83da3132467c3cf1bb5152e2ec8d4e8a8f152c2a348c394160b3c4ec48bb890211dc30a488b92a6252c4b048839da22962438cf0715fd214642888db01f6235a428c0f701f2250a419cb591b791f0e3e18dc7078a35223e1c3c70782351a392c31f0f85093e206824f0a861c92403c1eb1cba3a0c0f48d0083d7201c0f881eb197d201e72081f7199d140628087308fef249c07d88e88fdf)) (q (ReplayFast.packedGroup 6 0x2c04163897d09be0b14157497d88aa19bc25982cb15961edc580833100be3e5c331866d12fa2e7473789d3839e3c1a4bec4550cde12cc1658acb0f6e2c0420c83310c6a0b1c336836f19420b147b647ed8cde2b2c163901a8523039416582c705211c6e2c28e06852319bc6488291142227343138a05130e23d407e8273020e3e745e08a0f0e06125c24a8a011412068465486bb9b0619346c7429185c20a4435d899711be26344be82cf020e068407c8d848d770b8408381a10fee274c15f84970c9a1aec4ef8a4d14422f046c78ca90e051aee3fb8d851b1e1fb435d8ca90e363e82654c6c70dbe04841c284f093a706846c1429185c2125415f829112fa274c4ee8bbf8fee2e0a148c291132e27bc4ca4291820e09cc3fb8d751b5a0a441678bbf14b115de2d28a4888fb169449d42518b4a264a126c559056908ae128824d1cc90396072866f059612442468c9108e20b1c16581a1058a30d2072c455059619bc239822b0c0611f4072422b8cde123c165849108aa11cc648822b0aee3296165866312ae3b522bbc5110b1908ae16582c708aa198c33685350a5a08ac2de86030a220b144a985770fdd03964ab80e50205328e5d682809943122c1ca838d0a5906160c281ee992311fc3db8aca94fb195c53e8c1098ef181c30686131f4d2efe5df8996826b04d425c43878afa0e1a551c431085a2a8a09bc4cb026d1f6e1bc87da916b0ecc45a44f9830213e2614c02b18512dae0f68b6a98bf034452b4243898a090a5a0c3ff1681145e318851698a705f47eb434589920d1258fc631163d2b7e25e8ade8a030554280418383063d5a626c0cb1be11ee622a87b8986f0b1c7cd49598c362562614c0171e3130963318f348a0716b42814be38cb22f8a607c51319d92ffe13b8ca886670ca4199847297fb031c4574bed8c2e186c4e2433f818e0cfa5f4c04b1e650bce17982ff0ce113f630284fc97ab365475e4bd1869a0fba223c44709d92e7e3c986df09e12e661328cd096eb16fc5d24b5d83be3d0c28a852e96b30e54145478b8b7e1e2a5a8c62b18063fb47374b4d9c7619347154b238b56361a58bc511200e158a0e3c1db038d2bf615d844095e7144457d452581f21492576c5ad0b8d2b760eb8e8495b7161461349998b4a3752232c0fd08c90bae4d4899905d625fa56cc5bb0b7e2b6256bcadb0b722b72568c4bf0b620ecc1a383f694af105c2224a2f81da081a4ecc2b702351e2e3c585e2939730e42c649bb819a06924bbcfdb066925ae2ba8df292c301342388f1b0211254e0ec82b4929716ac6cb49438c322bb2175c2cf05d524f6311863a924f10bc58b4921892e255248cc61b1bf91a4602c869091d30e6c21e48db820211c469148bd85061fde07b80fb11f51f1e2a781e28ec30d347e34673883619ca09ac1350276061c259473b9a260f0c688472597ae37ea38ec7f701f203dc4dd409b818e026a389c3f9097e3efc1f846e1880e2d32360c167008a059235ac04b008e05a20d1c0a5015a068a193c327172914060638045012d04de25e84c90d821b8468a8137074a2b4209bc4c90d82345435a846d08de12f4261849115ae123c54f842b026e3c4c26d85011b8e03dc4e54137953e1c4c09b84da8e272a7c0348cae826f02d40558f1707761044016801b1b1638cc71b8137012e0ddc60746e199821b0652b86b50d821324370848f0b4e12744d646e1891e2a12360c6c1099228ba360c4bd13aa169c30b87c68d6b12f44ea893b0d6a123c48c46b5892224f430b84c91242169c3e342438c02090a34ac6950d6a32940f48e1a8d6b07cc0f38ca28d2b385c65081ed1c291a46392840d0d291a3e3d7853086ab0d547498e6103d234ba1aac76119ba07dc723401186aa00421a8c5110b0e0d4228bc51706d6158a339c32b1f7d15862f68d768abb00b400d81028aab03e407d88e68a97152c49180f7136d152e07c80fb11c9151e4bb842f12d5137e1ca85530db5084e03d841b16b904b60968d651aba084c6b144898cca19b418944879bea36cc08e8cfc890b061c79d44418d060b24579428980ba0a22211c0d11e01107e1398f9c881f16e42b985e287b716cc29943939e1a335a1b1c0cb01290cbe2da8eea8547184430182b0851f10040bc86f0837f041c61a41bd87b633120b1c2c9062d04b60968e9504323952096c21b042a392a005c3db16f5001e69a812d019a34f400382471a82091469c89d91731001e003812d18be002c6a28401186d002e207812c800f001c69f8d3505f21a3c0964007825a002c0038c4d03e607b40b18d37036a34e20b1cc4d03da077469c40079a82058c69c812d000e002e5e88d3c800f001c0388d3b025a317c62681f91a9a06fc5be4007801634c40ba812d017231340298fb11f5a0a3c4a980071a7a350c0fc81f31a9a34dc5fe8f431a8a14dc0de428f98be04b2003cc4d025a029c05280071646254c69e8d3f05320a8c14481f31a6d0a260da832e8493125c162400b825a2f4469e8289000e002c493811a825b04b469c8163989a07b4147412d80ba0a3c45e8c4d00a6002c0b18d491f1a351c03983631a8a101419181f903e604b469b8d3f1a9e3d0c7c98fed0542092429b8d411a6205d46d3436382c6352402e800b082602dc01480011a9a154c1c9877c82c70a3c12b8163129635320b1c28f02c6) (ReplayFast.packedGroup 6 0x1244083854b18d10f2608f8065059619b41e488e7126a3634233849103920cec49285550fe10f26165811f0792107c24b87e70fc617aa20fc2c70596047c47a841f0fda245a20fc2cb0cda0b1c47a841f092210ce3f6890e883f107c3b7875507b20cec233441f89da134c48243c98596047c4818669058e18c438d41438c4639d2099c42f0bcd047e099844b00ca047c00b8a3d0cae107c2478a190afa15dc30b87508267112c032811f083e2e0c519411f8896107c254811f0896107c1638132823f112c20f82c70bba047c3a389cc823f0b2c20f844b058e177446488f504220a142ef8a0b0c422cd4796879d0f4a1b5436386df006b048408f8143029213c406180350e420f2421945df8c6a0b1c1658065083e18dc0d085df058a360a2efc51119491776225841f095312a4177863d0e2a17cc61644a991921774464863f0f4a1b7c2ef444b80ca005c4c8898f09521dc422544a9802e263c20f8757176e12a4247898c8cf3177439c461d8b0e39ba2f5c5870cc619b47ad8b6d0a223bca2efc5df09e1138e2188b4289ab16946bb44a980ca26444c4849d886215f4561444b961a265a20fc2cb058e0b4c2bf8c07188510263768fa085a723d407b898685a3169474742758fc224b407b89c0849b009408142378b7616945d2422790ca089c2d2885e844f000444a886a81eb16946a840e59eb6373205ec4090d1901961658495091a019446f8903177e23ea032c23701ca12542468493002e01944c68995049a263a032c0f7083e32c416882d300ca28e44248a310c3e3cb44b6863d0f3a1e6c3d285fd04ea1b543af8ee50d8e052408f80bd044e1a346e184090951019616982d1196203dc5c185f110c6287c5218bb70ea61d6c77286c90dd2048408f80f500ca089c34686790812112a20fc0f7093a107c1768a430e2a12d63aa8bb6846f123424a8237132e28ec07e8b8314b1127607b8a39083f0bb438a87170dfa1e7c5704237859623b424a82cb091a24b45df890281cb123424a801705960b1c07288f5091a268411b8c5114d908de24a8a7881cb0b1c16580e5046e26744cd899f049b03e45924237941e039407b813397062812072c909120e24342f588e0802f04cc24682cb002e039411b824d01f203dc40c89c0849b1fdc46f423781ca005c4648819132d039616580e50cde04cc24684931ec61edc27082c708aa296411b863516022e3c162824c857f24ac07c80f7137d093608387b7049a28bc61a4237820e0b8415f8ed11b5a1edc6f6811d19e904ce20f82c7002e03940998635103208da20fc2cb132e24140998635058e005c072861d046e107c4ef423794b23b441708237141e194c39a4237857e3022099c13301ca0b2c00b823714b104ce09984d50ca619bc22a84b509a2039400b849c89ab13544c8866f08aa04cc25a84d1002e185c3298bcc89ab005c63c413389aa04cc00b881889ab04cc1658017046f08dc4cb413381ca296409984d101ca005c329849d9496138c4ca413385961edc099848f058e068407282c5037d08de24e8904826719bc16587b7171e04cc22a848b01ca0b1c11b82c5049908de22a82cb0f6e122c33784b3187604cc3318b8f17fe0cc402f8f9703de03b47838c770152024411b8455091619bc2598419088910ce35b8084846f0b1c337866d046d0936331824c846f0fe41378c3d046d04ce22a866f09660b2c3db848b187610cc0bd82c705961edc0728133091e041c15f8c3482670b2c22a8433026619bc25987b709160cc420c80e50cc613542a8827b1d1a127a26ac66f05961edc5c78455086604cc259848b0662017c7cb866d15e214447ad8c3d0a5910ce16382cb0342039415f8b210f6e30d2072c01705960b1c337849701ca124424a8c91165a0684083868911f628ec502898d142a2124519884501ee32c430d8b430dae2f346b8873502861c84200843309aa0b447cf46898342041c30c84e511be26244c880f9168631f458744e58c321fdc5b944e38c362f3226fcd8f18d207e46c040f19b1e1e046ee40e5858e0b2c3378491192212543268107034230d200bc017092e0b2c07285ab01e228b4511898b18a223e2148c5a5154104d630882791b9903c6165866f002e0a4431a8455058e198c3368135069a137c2998611192203c226fc017069a198c33782cb116a137c27186690cda08cc1cd8712826b0b1c165829109be139400b8b910cde1154331866d0d1204d45ca83cf0a5a3244308863501e30b1407841358c6a04d2344c0170cde198c334866d069a1d8411983f8826b1edc0f782c512a5005e26f84e101ca005c24f40f1973a254a00bc66f0596324426f84e101ca1154163866d020e068400b802d0a2622d409a897d1621005e16580e5020e137c27084d1093619bc64882910c6a16ac22a8f970cc619a433680171e0e3d2c3d78b9d12a603c432684af0d1208cc29183f70b4a28aa344c2cb058e16940d08107132640dc48086891b1e07dc63440178cde0b2c64884df052218d422a86630cda005c0e781351b1a274c30889531b7e19341ab8fc693a70b1c26f84e10596068407281070cde3244336852f12fb193461a47ed84ca10c439c44df852218d422a866f1f2e0b2c331866d159612cc3db8b0100be0cc426f8497171e2e744e98d8c89bf1fb422a866f09660a441658acb0f6e))) (q (q (ReplayFast.packedGroup 6 0x124c185c01f002604143e880a70162067c268850f00ba0c2c40d84ed1afa31a43b781e90ad50c2e3e8801f00260414223856f1831053e43084930a1e053c4558aeb0f4a1b7c276814f074622aa0a7c4930a1e21840a7805f00b60eac36a861f193613442698695061620b20f2c24900be017402d81e48dab143c41b869509da2b9407d881e8d2b092402f805d00b613440f2c4fd0c6a2c0417c81e48af3017c02d8c408757124c28788610c46326c43383a38926143c268805f00b6134c426830b88aa200c245404183ae15d4020414f803e004c0a78109058230fa17fc01300421be40e8414f8926007c0098109029e0e6c05980a700ba004c0108443165609b436a414f84920b24009801f0212124c6f588030a1e02cc058805f00ba016c0a78b2b05fe072437c8f3b08aa2c0426885cf07560c2c15c82710d2a21541d185790e1d0e8e4538899156a03ec21783a28e1f18fc3ce86fd183e0a0234ac81b103e234c40b430b8c9630fa17fc249059205ac02e82ff0d2a17143b942ff8492017402d870f06160bfc157470f8cca2bd411c414f84920b24009801f021205ac6f580a7013202c402f805b003e3cec22a8b01029e16c45e846dd80ba1b743878c6d03ce31ba387c1e903e6367237cc249058e171458d46dd80ba364463581ed1b251b5e1bb8e3684d3092415d800d00be016c24d880309a2125c24587e9105220bc22a8de910f90926124905304d11b2625e8b0684d3008400986c900ba029c13486d583a2042a364c05d014e09bc12482c50f2e171405880a7034a0b940ce45b98b661e12270c4e1171d117e2dc8992828709cc0a142ed8596024c2da824085cb0b2c2d9867e84930bb400f80130492117c08484931771092617682e50492123c453424985da0924247805d00b622ac30f8f2d13de1e9c41586ed13ee0aba27ec05f00ba016c27e8b0085db0b944448249001a0bb4364882885db017402d82af0df20b34006805f00ba0bb45f587170ade1e7c7c08f2d0c422202364c82f1dc61e9c3768c1505de072412b86c68d7711c476942e59d0e0b9235bc6b71cb51a362dd888485cb1b2405882e50d1a0924053826f0d762fca364c68d189d1b1e02e8c0c8d1b029c13782490162017402d82e50d8e1a342c480b30ba2029c13786c9106216fc6198ea48d93092405882e5014e09bc35dc2cf0d751b1e41b826517c11aee1328e9a8d1b125c05882e50492003402f805d10522234167859b0d1a3b5c440424990da092424b887284931aec4378249014e017402d826f172630343ce879b03921bf477286c7104a0abc16688bf10e91b1e63388088d77161c12480a700ba09bc3f746b78a86397a346c05d00b639ca2f1c5a50b72178a124c24910d91a260cb8e708cf701346e74435886a34a443f8ed88cf31844303860d0c262fc42b44435886a1f6c68f4651886210bc509463d8b620d4c2648c748bd716ac5ec45df83c2177628a81b50a5d15de1e184a28aab35640a08d8a89cb01dc451446588ca03f465144e387fa0f0c21b904b010912d67708472895337646b0440d80b210347d7445b88ba116c018444b97ae1c946a983c71c0508162388106835f06bc12582048757161c1d5443380f23c1220fc0a9016a11120b0c1611802060a204c11b02fa38aa169c0d1088909fe56c8ad6823f40840fe4065812616d461140358aba19ea00bc065023e00d4525811f002e00d45218409023e00d413f8bab0eaa1dbc5868a5884ff019408f82cb006a0b1c13f81a1058a329c034848f143d09fe08f8a39006b102413f806505960b1c1088491089612a4169865701ee06840838d83057a0a1420f891917561d6c3aa86c90dba1ba43b780351179107e51a8497083e2852169c44b0596124416984b506e210cc20482cb095212d40348bab01f631ea25ac49711ed12a600b8065059609fc2488409058e12a449784b5092e244225ac9230342041c07d841e8953124400b8a31002e0194165827f08120b1c07e84910342041c24b8a17083e28fa225c065059609fc20482c70922291c47f8a3301fa06840838497083e2862169c065058e28241698017058e281a169c2c7023e09fc169844b14d629d432b84090c36123c5328573086212a45d285b914ed12a62d28a7688970b1c169849114090b4e10882c7059610241698bb70eb61d54364876f1bd2195c30d8bab0eb61b3c36e86e90ca203ec141803511e910261638987081201942258990883f15ec35d40ef82763dac5c280ef005a02d41b7848a8813047c4ca427f823e102413f89948793061c7b5427f823e10241638a0f023e10241e4827f13ba1bfc52c427f802e102408f8a4300ca292c20f83c90cc6296413f87030dbe2c3213fc44d04fe09c45ce441f8792047c00b8409148628e425a8c44879303dc1e4440989520f2420f806505960b1c336855501ee138c2c286570922041c51981a109ca2edc3ad84091b1d138e30d8657092e161424881070342363c2718a150e1e1394204875a89c7138c21886788aab0b4c6c684670922072419d87f1140912a603282c71322261c225c4970fda262220fc017058e281c1e48065002e0b2c163844b034203dc20f84970cda3634233849103920cec3f88a86883f01a420f444b9386125c3f689a68793005c16583c9023e24cc24b8911058e019403481a1083f) (ReplayFast.packedGroup 6 0x206e2dd85ea90070d4c36447e38caa169431d47db8b6238a47e346ad8caa169449e46978fee276c35687f70fb615fc31186390f361c1c3ce86fd13261a5c16787e28fb71ab42bf86230c721e7437e87f70fb6242a356c6ad0afe188c31c879d0dfa1fdc4c98cd712b91ab63fb86ad132520061708c0a8d5b18dc2bf86230c721ab43ce86fd0f4e1bb416188028d5b15fc31186390f3a1bf43fb86ad12c6335c4c946ad8fee15fc31186390f461ab43ce86fd13261d745e08c6714d203cc0e484cb0a8a0b6c19d834f14ce200453148178c2e20562d28db8902314443eb480f8a521c2a34bc62318ce1a5c0f38da090174134176480398ce072440148098d0a16e2401c2cb0b660bbc12b8c0d196608e2400c069085a0e223fbc57f09ab195426a47f185b62bec3f6c10101fe0a1a3f4c1ed1d351f9e38581d3065d1f8e5e1893a8bc710c42f147e186ee34023eec0f901f6238a3edcbc313251f6630d8dc48b8b181c2e24689858e1a22088c45102211f462c389b8874f161c1d344f9819e13e23e7c02d18511d463308c2488a3144c3a8434588a20d123dfc15908de041a3dec6630cbe3e6a1d5c46907551ee630b8cd88d8316145a8440f8b4a103a1dbc5b10a5d0c9e19383b7016a2c8436047b786d615b2292c5f50caa3824292893a8ce700dc78b8673091517965968d768ae316ec3c687bf0ae217923d7c6851fa51e5e0cd84c70f7a03847da412f815204ba116c22d16611e0680689b88ee707741d347719186294a3b7c6530caa27fa1d3c631074d15e61a985788e4b1c9411c476b858202823afc0c704791d662da876c8e5f144431e401d803a1cbc687837f1a351d5e78a8cfd06fa3af23a9c5a50b5a259a3a8c3471fb10a462d582908e97011c025816a8c7b0d4c7ec4579899615bc2d8863d1f8e03fc2bc41e597c614540f244b3898e1a0c7914449889212ca3a3c5a50b562ac2072c5b301c91cee291844685e30bc43a547398f66295a29ac5350af315bc7c280010a5a183c30486030af11a3e34780368e6b21442d490348e4b312c11e471b82262f9238bc4d31519169e30885a68a6b00042b785350a5e1c4e1ac82868e1f184438745a78c06169a387cde70a5d169e5ae82b48b33169c1d285988df32de411c46dd897619c236acf8b03b11b061b2841b064d04be0c882c9098204bc36080991f691b1e0c88314864f113c25e83268d3b33d40fb8e588d2b196422786148d1f028c7ae468d80c20bea2e2c6130552122a2cdc017047d14ae15782b1090614aa2bcc3b508e515ae2d58e6c8aa3091c147450f8ca61a7227ec457074113be2178a7e89db0b340b144e5859612d604984cd02cd058e341819b02c500d601a8dbe866b0cd42a844a994b610bc52f449b815602d40ce43c5878a126c1e183c11acd126e75b83c71ad1003600684ef07820f1c63043c59ad63b0c1e28eb88047008c0b444659e763ed202dc2cb00b503d613980f48007000c25a4433800610ca22dc00309c91126001845a888f000c25443b580062fa2072c00301c904d600181348757000c46d43a380061a3a109c00304250c4600183108743000c700430b800630f2004c00300110bfe001887085f7000c774428780061eba134c0031f490926001875883cb000c75041d580061ee20e9c0031e61053e0018f4a8227000c783411180062bc2084c00310b104160018b5e816f000c5b240b38006232a058c003050d029e001876a812f000c05b4031800600c2030c0031dc1017e0288d7680bb16d4602405b8b6a024c11f40518caa194c54e40239eea05aa010c17b02960672009c0d11745003639d8c5c8007000c24a8003092e000c00982490166017402d859b0042008c00686c71102053c17e82af111a1744414868d15b9008e32680028043000c24d84d10026029c02e8ee702163914136401380060144009849104d1004e001859b001a004c24b88808027000c24b80130b8a0084124800300a2074417280a70d020bfc2628097098630ac3e880070166008c25d83b5001a0aec0e4805d105e20a43ec887b10ee09cc0eb8465078a368a028c05100c20724001805f00b61254248862d093613442458449001a21ec414880b01f62d9c031cbad0fb9014600184950006014424d4061892e000a028c4d109f9007e34182c91f71000e006883d0006124c00f80130582123c084805100c2205428780b30162018c40f40618926000c16080510026007c24781090a1e02cc0588061113a22ac031c4e709a6079445c406181f62e0c4304051891e0414249857909820c2a001c49310060414333866b0a1e171405980b1014e017402d80510046007c009848f021230fc0cf81510006133426083b507460bec41a881b114e226445880fb18e2367c6ba8db100c601840ea81d30222044c1d042fb8166008c1da848f07562044400880f05f620521d5c0b300460ed402d8013003e123c084805f07563b8c3ce87a50eaa1b7c27684d1091611245b387cf111d0eae415882d01f62b946d88d79094a13b21d1c0b30162139c27e42fb9dc61e743d287550dbe0f645e384f0829f053c6534105891e04120a7c05d1c3207a470e4105829e0e8c17d801f0026041405384930162067c16087d11b050bee00f8013020a092402f805d00b618d427e8b010c261f4415c82fb05ee0bfc36e43a3829e)) (q (ReplayFast.packedGroup 6 0x21e31b88bd011a017c46f80870a22255c1ed8349113a044c7818810810f017c28888df07b616cc30e808d002e338c7cd80490a16223411c808704dd094e1658834836f216443c40cb8aa61712064c1d30891017e02f808d019206dc46f82cb01960d3c6b9854483cb045c4a941b78192017c04686370d0a06dc46f84cb0b660b2c2c688ca836f18dc064808d0afe017c34288db059620d431f879d0eaa27542d98d770e8e18840db833b17cd06de14883d91d1616ac55240c9891a124c06441b1817e138a0b5c61f0c75032602f857f0c6e236c2d98be70b66032416584c71e363b4c1ad802281930b2c2d984c70f5620d42838be712c22c4c0b5405f8192123c0db808d0afe032402f86370d0a18fc3ce82530c7e1e8c34c85a312d21d1c00b8fd303622adc55785e3150906c62d28aab15024104552405f836e15fc31f87a50dbe16ac02f81e503621eb20f2c6530f5906de24680c88363195477d8ad48313182429940c98afe062406441a98c6a12ec64882f283130a4412887470be218842d58e8b12390236046848f019504be30787ed1f89032e2bf849e819315846bb88950a4902661ac83491061023613382c9011a22f42bf863708d6132c04c85b317ce0d641a480c91e5e032c03a8223022604bc08b8189035220420c4c58d07720a7c2d3412f919200c472281c70b19032e2d9823f056216340db40c98b662f9c1a483590cb21f3c409844f11920bec47040998c6e099c235808d117a032c09780c916f602640808318825f41b40d9812f0312060c2298f6f03622e7431a89528313132c7da819704d904be26582c906123ed40b580ff1e75032e5c680cb03ca0d245f38b33171a06cc09781e5089e0d243e780cb050e132c44083390a6218cc5f386651e9e19647b082c9031214843d484af062a0ab424545219f6a041456541e58196044c0f241898f9e032c143844f0cb2132c184829f1f6a14842988633038e0bec0c4888109fa12bc19c41a9835200da24fcb2d118511ae31b826711be16cc5f38f1b093e16cc16484c7033612cc36e8751037a00dc7b28dea84cf023445e871b0a22237c13383db115e238c158c5b3058e08fc03c851107b618cc4ab8349022630dc82b86951e5e028c5bc846b0561238e46f85b3058e1c6c28883db011a099c457850b047d230e6bb82911912094238dc08d0c6e237c2d982c704ce2f9c2c688af036e08fa046c8bd11861444319871b0592237c2d9823904820f6c5e2808d0a160d240898695198a238c47380a117c9239e18682f9006e16e2471c2d917c91c6e45e88c30a22237c2d982c7047209041ed8bc5115e0124055850b0692347408987b30fae0ebc01b8ff11e81142e671820e864f0c9c364447588ea142a0e3c277038d13f627e80310c260dac24545218cbe0d241ac85210e35230e31b88df0b660b1c461823891c3163472248df8afe236e4b485e4919714bc304867086b716345f3804906b5230e2c687979eb6083a2d3c5a70a5d11960cd84c70f2e1192270c11705e712ec27042b185e60a7c15848bd918620b43b788bc917f169445f454589960f6c3f68544919316cc28a8287011a30da461c623165a2ef474588bf8b5628aa2f8c0fd0be22ddc31c48bd8afe35da416c5a5105904ce2d5813289ab13544c948b98b0e26f245ac5b3048122c64d6842d13690c9e2ae832684a7185c2ff88950caa2ada087c253021d22ae33782408a63163429846dd8d061b72453c5a51a11228e7b38e588bd3021c2f444b18eea12c419741c18382077a44ec07900ea02945d3428d851a342a448c3470fb51ad635a8dae9007291c19bc337149108b6023822c8f1f185c3c7436381e6000a19bcee3190a25aa001c803000501962668064812b308c0228363012a0fbc05583368f5b185c44a863b0c422acc6cb8ad28d271a4c3d647c3887a195c53e8a3c8daf318c44883810dad112e5948bb6801b1f0c006811d08950fde61783f6911f223c2dd8b3c9133196460e488f95222b12446cfd5047121c676f88708f170cc424546dd8cb21b7211dc6250f15063611d8fd1031a122a444c6070c260e54245487980f601d41e28878886b198432c865f006e3f2421a42d383660b4a442c631062215b2440c47b18762b7a43fcbdb005a0eea43ec5cb06a920ce2528d2489fb2cbc27e80308f871f0c4198dba90f70db404b487785f200da43ac181200121ce2148e2c90e32a0c2178a96851b32541468cda90db21b4667486f89862f7a29cc5390a7614f476045399cf614e4742486190c2334c29c8cdc90db39ec1bd8e7e90c314ec62a42199c82357c10c8e64908b10b419e807f1add10d61fc84da803b007421a43738b1e14fc1b9854086ff2114430838506fe33da430cd0107023aea3abc75710c121665ea88591bde33f2433c35308791db62d8876c90c33404764837b1d7d07fe2c281fe90b3324c1b98cf688873c4c067844290ab3b04742853d1d9921367898b68908b3b2467e83831d711b16218806901f213c636284f0907b0c6c18a906d05cd20de5b08cb4906b19642608b1a90630a1c38d40cb86b20404364400385b609841a984c90b623d3c611804700063a3404a80ab01963efc790482f9f4e016a416c5ab13d520ae03c8075174120a616d83531d1a073c001482580f201d411f47738b0e1dca40fc6370b19) (q (ReplayFast.packedGroup 6 0x77202dc5b10c5e196423385110ac2370202bc7dd121e03dc4d2403b8b663d6c0178e6f0f5a00ec0ef85cb0f020d5201dc5b31cde00bc3d68107007616cc7378d9b18fe07a45ae8da8807716042ba8a1a805b044c15b400f8c1216cc00784510a5a0d3432c86090c020ee4347839f1e2e0f3c7df85930b1e10741bc85630852085a007c02d001e0734107400f805a415c01785fb079a198c32c860d0c12180430583bf0b660844393834d068e3b1c25384d700ae016c12083bd014600ec1e7859f001e163c10b8173021d016e82b84d700ae01e432c83bf037a022c1f28223006e04942c783af07fa031412285d9042e0a2c05385410b220c8c3708173075100b630489c90cc6196401785b3005a08fc58e82d7037a028a016c6630cc216cc2948f99005a016c11e87b507f21044068809680b714a432c802f077e08447dd82d900b63d7c77b80370a7e3b1c04f81250b2240343fc83210dc23da426b873f0b2a06ba02dc5b30cc214a41f78131005e016a098cf51042d016e7dd8202805b02d402d802d1e3e05fc16c405b8b6619842948f990cf20b640bf818102fa182c300878b006d00be165809301d600bc59584b501c2016c1b082530b4e3d1479480b5086a083c273405b805e2cac16584b501c201dc075809300b604c432e802f16560b2c25a80e100ee024c0b18679068e2b447538bef17362cfa0b1c02f16560b2c25a80e101d60bb40b182ed059600bc25a81310cba03ac2588fa6826319740178b2b059612d407080770c0a181c30189c9026204441ed8641069a0e842c64163a0323cea098c131005e2cac16584b501c201dc0498679068e2b447538b9b1e7504c60178b2b059612d4070807701d6024c02dc05b113e19e480c8ad11e7500be0988163005e00b400d85050fcd058e0988093059616cc0b184390a123df478f4163812616cc5e48131099a0fd40b182cb01d6420c44f818b0a0e01f20b1c19903260b2c2d9885b113213ec73186790d5504c60758bf902c6024c098868506c23d34822843508a20e643e7413181d62fe40b1816708a204c20b1c32f019e189a098c4cd1126058c0758bf91f7e4114098416781d6162c5b4880f1015058e0758679101504c60758093099a0b2c098845d1cc605a427c818101c618b438589bb0c2a148c17640eb8612059c2948ea70e161044075819b07322da2075c167061214a43858ea7082211ac2668093059616cc59584b501c219e456883991e76060c7a280a9030e0fdc0758243088218340e9859102c60ae20b3c46b099a024c17685450bae0b2c04981670ab9175e16585b30efe182c30086090c1a1ef4794872700563b4c0b44309861211ae03d80a5015e1fcc313430988a20b2c3a383091656038425a4309899a16cc0c88797113e1dfc187830904d211ac30086090772085c7c1864f0832158c2eb4627865e3a9c1a684448b3b1324414455b8b4a189c2698e12829303dc0a48bc282c7131c268829d0d060b240cd81630b3a156c16c8b1a8e4f14cc32f861485bf16942d58a808033006416f45d78afe09fa13ac781057e09d439a857f16ad0dce3a581d083a7028432c87b3117a1edc00d86590c121804016802f0bae028c2cb8f1703a6164c2b683730a7e0dd439345d7917a1edc1d785d7118700dc17082f985f20b622ebc2170cb21824300801b005a00bc78b81d30ada0dcc2eb87278e4e0ee245ec02f03b91ede01781dd0cb21edc3d9cfff1ff21ecc6ff80368f6f182430082170f6e10a2448c6371122021a382c65b191a18ea33ec62b20790a5631382950e0a19f21dbc3b7010d22762d2857f1ba919e60e781cd0061155e0638c4a8a9f3ef42ab854f053219e2446c6651b1922062c28e4487eb01d403d83f490f333ec3f6ccff094a32621c1c7ed06ea0e0c65648358c36319237dc96b0df62f021e0c3c11c0a0a4a35acecf16910f061fe83c10e3d0f4e11986b487a30f441e947ed9c620df465547cf97f22da23dcc05300b233e23d6c3531f8d017e16d805e8f53199c5c0440b9cf6102c740478184ea16fc38e44e78eea227a22bc4570672122c20d84e68abb1c4c2ae45558aaa382a2aec5b31f350c562ae83148ebf183c304851303c91d1e7ad8031039e04420f2c63502260794018472583be152a38dc5b3039e0d645f347138b6614540e6853280c3183c4ab80608e1b1d7c392405d8cb212fc02e454b8c6a152a2a2c3530a891bce13c8b148dbb15cc13746c78b5a1ee2227c44f0d8d1b561a987da8d8f196464b8ce68cf716b42ba85bf0cf51a462d6867b971637822f5c6190c3626922f1c713025d171e28e812e888f14b4297804f088d169e26685b11695166630c861b135d15861a383570225052679381488abb2cdc18943f787ee10f22a9c62f0daa0aba2a5c2791f1d14c608c81811f162c02290c55d0689146626581010cf63f1216ec2c905ba1b1a285c65316e9138e31a831103b613f225bc5bb1325127e03c80750479059e04982cb099a2cac24f8166895f2fdc52b449f81c23b4a235cff900123d44197439987320e6c38541af8de606ba229c6530b8d071e28c81c6889300dc7c18f5c87b319542cc4035883600d21d5c0ff07550d6e2d2870c8633161c3c042f386ea1a42158c13f0a9504d613b8134855b3d2418b426f8b7e17aa133c07700f612da046c2c91131) (ReplayFast.packedGroup 6 0xe4274802d004a39ec1ff8021084e3874667886d018600fc04d8c87077e012421b8e79012e1d3a01fcbcf01023874010802d007206543418233007e08c46064039804a39ec70e8081005a067c0be8de302f6383c037817f1cee05b478981a107fe01640108427179e333c43680c3023a367c3c48e6b0bb2091c7428fb10ba23eb462b402d804a39ec1ff80590042109c70e8081179e04fc0aa814d02ba367c70780d7199e21b4061811d1bc605f401681a5007a00e473c831f08fe3a040268e7706be01bc3948fad1efe31640948e85094a02cc20e8e7c809b057417a87910fde149c606403d82e611fc7404039979e00e43bf80a2807301240408038805b008470e815b02ba02045e785070ce200b473c804900731ccc1f68b33181900b60108e1d029a383c66784f71d02141c274802d1cfa12941e0402d979e3874010815d02b619c466780c302aa367c0a68e0f01ae04fc0128e7b07fe01641ef822907a63994606822f1ee239da012c021084e38740408bcf199e00940168d9f0a0205547c485b504c600e419883dd083200fc0bd8b7080733e2402281550a02096c16a402d805a333a012c0211c3a00946cf802d823a062a012c1550409008670e8021004a378c01e8e79199e04746cf8471018a041c0c8904c804303140128de300aa357c05f8e1d01022f3c667811d1b3e3dc473b802d033a26ec010813f02ae056427b85071c1e19c474080d9007100b670e803d1cf203140128de3199e04746cf8f7108e201340168441021900b60628e1d061e00946f18081199e04746cf8f711cee05d402a8d5f017e2f3c0cf813f02960fcc70780d9005a3a0401cc401045e39941128f60805b02fc036808108f639ec1ff822f1cca10cc1098e851cfa095482d8b4e804b120c6af8e1d02fa00b4062811b004a02a405f8e7b00b238740be834b1b3e1a2c70781410236034c01580391cee08bc042403982fa046c01282fd184202da016cd5f007a39e40628067018e04fc6cf8039017e01b42138e1d199e014c241847908fe39ec4368e81081620e473e807b0656037c7b88e77005a05e4115804f0de208645a240df8c6a2f3c7d340c79b3e152c1428e1d02fa02040ce82e905fa39dc4ec820704ee383c0a086d10109019e01e80671cf1028e05187ee818b00f473c8e6b0bc2028c741406781be1aea01ec1311abe0f1c19d8427007a031470e80a9199e014c1e380bf00da2f3c7b88e77018e08443d086a91f861a1c38f84e9209a0c3c1838067166e05b40be90591bc608ac08e82251b3e1efc33840679c3a0c1c18782110f421a7c73b80a9179e064413480e7045609541128e850ce20fcc124841d02a2367c7408e7d00ce383a073ce77017e01b470e80810de20a3c0ba81711d02378c707841b01ce07547ba40c7810209b2062c07b07e2210a01ecccf1abe39ac0628723199e39ac6af803d018b0f1c35184a30e8a0844087403d9cd6333c1e3803d1f5a2dac5a08e7b0bb23a145ac831d068102e636181208153100c2008e8504923a0204bcfad0ed102161078e648103387408280ab015202cc0668d5f1cd6020410882151cca070c1064081812e1a8c05480ab0166357c66780330102031473f80b90f4215dc0428e791cfa0efc5fa4097818e367c05480ab0166357c66781671d02025c7d6811d1bc6120c73d81870602058a063c0a9015602cc6af8ccf0066033408286070c26025c0628e7f014a2f3c07180c7024a06e41da831d0fde074429482111cf20f1c3d08675068104960668c0c818f03340c24081894202040928e0f018e357c0a08e1d1b3e03340c18185809630320c1c105094202040928e0f018e357c0a08d9f01c6059c1b28740824b020409f8105015207ba040c0c51cfe059c74084010172031c6af806d1c3a03346678e6b00a600cc09281871cf6064c2418de303323edc7078183030a020473b85510d3d0666019805300da3e44352838b04b202020c2cccf020a06140a5811d1b3d064e0b381871cf63a040bb818b8906378a092ce1d019a031c6af8167024a3a020b1c1631cf9060e10882150305059e0b38e79018a39fc667847b1cf62d043948fc3015602a470e80b31abe0f1c0d84183a02a39920b3c47f1bc60414667811d1b3e038c35d4105818e357c0c98e7b02ce02ac0528ccf1c3a04147358199031630340c18e1d018a39fc0d881af0d4506c605280ab020a39ac12f84a2835f3eb45a04199877e059c0638d5f018a39fc1e18e7d078e323c73c419388f6059e0558bcf02ce38740668e6b030e39ec0c58395090211dc19a418b818a39fc2f08e82830f031473f842f015202ac70e80b31abe033473581870422086c087c215021e39020c3c0a90156031473f8e1d0166357c66780cd1cd6128c3518fad16d630345a081838a5239e20b3ce81018e357c70e80cd024b058c0928e7c82c7333c0668e6b018a39fc20080970172058c21b874d181a3f0c2518211042a043a0b1c0c51cfe02ac1df83c71a3239e2063c0c71c39049666780331cd6031473f80970362084410a810f1819025e0628e7f012e3a0c1c28cce812f049406280ab02c6153404b416382c639ac0668e1c82c73a1406285d91cfd04c61c08cce824b0314436410f93a23992062c0cf1c39029e740847f1bc5028e2948c0c812f333c73f886d07020e3c73c408b8bba))))) (q (q (q (ReplayFast.packedGroup 6 0x26442f888ff12b216ac2d68a27005e256a004c007014e28cc50c809d0012256c12f806903fa1b9437e8dc91321002604e80a7146628642d980a90c5616146c68467132201a407d83b9001102a605b8a0913220b1c3408a47013a001c0538a33143201a407d80a90c5e0aec6138a4d0b7e02f412b8313171232fc638851f0d6902f60538a33132203ec50c8069000e07f463886e3020e1e54017826f144d02de04e80071432099403481fd0dce1c64177409d8b022862003ca190b02264400381c9013a291c28881cb12b622040178087149502764c88007014e28cc30c8a190396256c0178a27085a16ac2858a4c800f264400388ff039202dc52580c10179001e0538a3311fe03f450c85b30b62001c4ad8a271f46027421e8844800f23fc0538a33143216cc2d8895b144e10f403f833d085a001c41f8dbc818328646c6857b148d02f60538a3311fe03f450c80bd018201a463f40c191fe02dc52580a7146603f405e864d143202fe0348c70817b029c08340b7814e28cc2bf85f11321029e2488a4b014e072436a8086814f02dc4c88491149628642c180a7148e188431c879d0dfa02f414180f3132212445258a190b06029c52386210c721e7452480030fb2289a05ec02f144e12445258a190b06029c52386210c721e8c34c826f149902de2488a4b1432029c523895b04be160c31086390f461b9c03481fc814f12445258a190b0618fc3ce86fd132212445258a190b0618fc2488a4b0a22026c0e480a70c66185c429879f04fa0a0c2fb827101e61a5451e856b15da289c2ce895a814f12445258a190b06275c31186390f3a1bf405b8a470a22029c04d40b7892202da05dcce90c9a33c205bca4b066e275a054c9d70a6e02a44018a4a8153275c2488a3301f61bec524406381f6018c62440a78392319c4c840a39c7238d41bb8cb481372bec043409785820a5c831408580960c0a041c7bb01033d1c2974079815e174a03ac7e919e901ae0f486b680cf18f41a98261025d016607c80f71301014e2d285bb0f9901360eb800480931a6c681403388ce3634360804f0e9100260048c7e805b119c1c686c08043186c1c94013802600cc0028497074e15fc528853d0a7607c467c8d0306ce1742009c04d0142004c01081bb03723be2010c0490066152c1d380130042073c3af80e4804300cc1d3804d000a34040f687ef182e028400981c9092e074413581b3008e012c2e8848f1b6a09d41648161061e120c03e80210059013601980051a0207b43f783a7002601242a58635092e1a9c15a82af01ca09dc09a81d10eee19ac336804b06e6123c13a8db4809300cc002828500ee01e4035807500f600046b68d011d2e3b1470880bb049601240268df71d9a05bc06c80bc809300cc1d38049000a01342418020809b02bc01983a70ba1012603d8001015e01e446285d109b900ce0098371036a00cc29b83690ee60a143dc804900ee01e403a807b000235b46808e971d8a3afc70880bb1d4610143968fad0d7a1c846fb82ab1d6605c459c40498066144400981b50ee60284776836902120c641ce40339e86004e00988b90ec2125c04380490c620d4428883a70fa20d0c30e865f006611640268369162e173c7fc81b308f2138c173805311060b0c34e8eb280a70b04244403385f62fc2009c761010e125c009865908aa09fc2e5835503c618d40ec40138ec2021c24b827f0026172c02940138ec2021c24b8d2714a20134024906d036617441aa821703c62e8c5ae80130c6a0334332866b03b2123c23a85990aea00ca029c05300b234bc0f98e6080b307e40fa8cc880a73aa467981f71cad013624b87611eb6391428881df010e09fc43e404980f201d401e803f8b66166a01ec00100ea01e45c6812d0ff900e600b88b4806725a45d286910a8d00b6463896914a215fc2ff879d176625644e34025800a008637588548013148c35a4005800a357c66780bb00a601b40108e7f1c3a02042828009033e098c0b6817f1cee00941b8839b07220e5c7418e7b081639e418f835f1f5a3ec4123822b1cd608840f540259c3a02040108e7f0a0a002420f819e801338740108e7f0a0a00146af8ccf006602ec040813f00121f3c222843d07f6104c2088417077e39ec73e808306461a7c37783ad0f9203ac7b04009804239fc1cb8e79072239ec18f839b1d0600041b88e1d000a357c66780bb00da02045b58e6b03d641347b880250442064473b8e0f045600240a58e851b3e0bcc08e8179014d00960008e7b000a357c66780bb00da008473f8e1d209a3dc40c88e77001205c4742853904aa1032002cccf004239fc01683d51cfa0fa41df8e1d004a053470781551b3e035c0ae813f179e04746f18c53007a11fc17a877f1d0239dc7358407094a091c0608004805b00b40108e7f087a008473f839b007208b44034039804239fc1cd87ee805b387401085051cfd00960108e7f1c3a02040128505033d00966678053004239fc6268e791c3a2f3c0b6817b030205fc0be8e0f1d0239dc6f1806f023a367c0af85011cd60efc1ea80c1048e39f4190840707521b82010cccf004a00b470e8081004213fc0cf4021804a00b40108e1d179e05fc0be803f1bc6068408e820b0f12367a012c081005a387401c803f004a067201fce1d02fa378c0168ccf023a367c2468106804b) (ReplayFast.packedGroup 6 0x132c00b803f091e059424880110b6616340508f5b0efe01ea032c483090d009616180a1004900fe0088065007e0b82032c065007f16cc01c8017089a146407f801102720a1c008813908e200fc07f8491089a005c01c8519091e0044389852d006209ec5e5858c80ef004400b844d0c621f5c13d81b90df10196238848d091e132c01c844d007e03cc248801105861a5c4418eab19ea01941c083771d623ab406f82350826120423d897708423a9a032ca65153e279437f89aa807f124401c84cb091e0044226848d08e200fc16186971106200201fc6590c121804344803f031a00dc43f84e500ca06441d88456807f14fc0c78659027e0d74241847b1e2e164c21d87111d4e036411a86d30b1e049c1494039892200e40a980ff020201dc008844d00a60244318831101421f5c13d81b916f200fa048c091012e014c01c814b091e029404c4097891a014c01c814b02a603fc265848f0022005c20f843d012e3cf43ac901302e9029624780910b1a014c1bf40998b9621ca04bc0d1087a16d41fb409188e200e2029c011058100e62268fc5069200a42268fc509220044345807700a600e40e686790a52148c07682c101421f5c03dc1e10fdd00e601c814d2026387a029c4cb0922004416080a10b661dfc61a402980221a5c24882c305c2220c605802589221234404401d85060942008c029091e00742d98017104a004408b809900a5004600b801100522f940128515089a30e431a807b08da2c6c0ef864b057101ee247801d0b66014e2488be6803b00440148be50a46123428f81cf091e00942898515089a30e42d98491002e01ec0298b030d92024433c8f0f181e0294000825d093e10fc00e8257112e287c214878e812318d406386f280f7148c2d984cb025e0f5c24f4053804a124416280110052113461c85b30c6a1cac23782f11e860ae2012c48f002200a45f285130a2a113461c84910c6a005c4a98117004a130c26480530e360792029c5b3002a02940578825181e10fc29181b6804b00a400b8011089a30e45f285150a2616cc248871b004a07947e0882a804b18d4008844d005230e44a9811717ca145428984910b1a1c6c0f280e7181e204c44988ad00f20092014c4910052014c247800f0cb216cc24883bb0b1a0712029c609001e19642488635089a0284014807b07760cc46f284db0f82122c055841d0542055a014c0a1006e0be416240118922123c30880910b6614b44ab8011091a09e430680170b1a00a4415883106d605b43d780a68053024430885b30a66123c296858d12ae15bc0e48011091a00a413c82710c1a005c22680971f8a1dec0798831165a0dac056805310e22ad405982810e021a646d58a5481672ad4438843d132626ac2dd806916322e92029c63f0f3a1bf414080071326366402940ad887a1b5c51040a79bca136c20e80a6812f024430885b3091e14b44ab856f00221234014827904e2005c2268327020604ec2398667012e02b409b40978cce025c3d440ad84ae3c44056863f0c3e1e8c34c800706b604cc4c98f9d11f102b621e88710aaa247c49a89390d9a24ca008c09104f209dc05684c90b6a3e6400883250062040c1988ea6815b0244014827904ee184422684c90b6a3e6400883250062040c19c84e5076605c2048c279002e183424885b30132000424f825710d621944cc885e8023005c22685b5012200440258f9a805300a43088956805312342d98028814f09dc13c803106d6145c06588848053029c30680290f0a0682053c6110b6602b413c860d013214cc00b80290eb216e42ab827700623e142488f7b019a13cc0b780d3014d02b6014860d002e02b405985b30b722cdc24f40b38c1a005c01484c3163500a62468665002e00a4089849f061e05ea014c6670cca183400b80290efe02cc2908c770e1902ce3338f4f0cce199430680290efe18d400b844d02aa3e9c11e402984ee00a40bc866504f218443068017034202cc0b9815502ce04640c0817f055e034c7a141738cce06840bc8665002e11341a2833302e603ac19f81679376059a059c66704ee0684332860d0c6a005c2268f9b105e1404059833302e505ee6b981a282f30c3480f4175827a1a120b9ceb50f8234aa0b8c279090a1f0479d416f82320a9c14d831480d7158439d404980d601220b6c5130671059e63b823c82c7196c37482830396257a0b0cc8909b1057e77c8afe82bb2ad4017897882b7041c00087d31b6905660838b49116e003c1b0414980fe052202cc05911de03ec46e415790f615b20a8c43109dd0506329867a826b194c28785ff1045025629080948263075c4f4412d84e61abc16787c503ce0a52059c0b3029a126a094c8170c3e2ba2092c2bb014104862d68020823f0b1c007876c821f099444e410d8a3a3b3a084c6530bfe1c544254105839203cc16d808681f3021c3d68af3091e1632051c383014503be5da8bc0816705ec059408b8f8e022a075c17f0a61039e28881c081bf0b2c2f440d982de3eda06bc2610b39034e31884fc819316942b840c7879203ba062c2670191030e2d68a4e818316144de40bd84ae249a05bc6170e0902a62bd806919b5029e444858c813b14143e7400984be072c08f8d04800f00245258497000d0026004848f000d00265198c891321001e0538a331432001c0048a4b0afa)) (q (ReplayFast.packedGroup 6 0x12440078a1b008204640108d8d002e009c45b80210232363456d862f01421614233826b1752379c14487ee804f008408c8d8d0082144456d801701423bb45a4867d0cd2199c233804f0b0a009c0e6882b088e01ac08986130e9201c428b85c502e20aa443a8165037d005e01081191b1a0104233804f0b0a2b6c013862f00a21c3c14c801700e220ac2b04051809e144402881db05420a740e880171056111c305867280a3300c58f836d0131009e028805700ba046402080210982009c2338d8d0b0a144402d808280af0174020811900c6196401080510596226432481190042119c288802f01021d241968b630a9e3e02028c05d0232010403182bb0042014408381a100ae02346c685850392363c26f88350bb61dd46c5408d80ba046402085eb00a2001c406894b00b6268a02ec1190082018c15d805c80c70104007811900c62b6c50d406382320104010805d08ce363433e804f0cce009c02d8ce30e923c6c5b19007018901762f5800f14c2003c6218715102a2a62020c989023201040108d8d08ce072419d89cf00c604642488a14808304640208491001e046434089a9001e2a6c4f08a61059e014454486190402259408485ab14fe00bc13280c2808304640078a9313c20144020849113522a24139812112ca01745dd8a8c80bb003c4d4811900a201740a88a7f0b5600a2020c1190922003c54d89e114c20b3c549805115121864100896504ca0bac061812d04a61c5a007c00f011a0464340812f0082047c2f5400f9442003c2e081190a6e01042e585eb093204ea020c12f14421894046800f058e046434088150aea1de4064896b0271003e51089930c3615d400782df1502142c21781271529003e08c808d1326010448a812f058e1a04510800f016e2b9c08f8a95151e2a2c26980fd08962d52046ca1d0b4a262430d80510a6e10a42ba8e21140101064c480410aea14dc214812f00a2186c710802f05bd010602081190a6e04bc51086250b9610a42ba81350576008416582170cfe023421e84a902823b743248898826b046401082cb042e19fc0288c1b005e0b7c21e8ecb1c4212a434081348283298c52e8a5f0d9a296a09dc43d0c360474623408d805e04ba020ca210a6e078c04689cf027601041678a62827728842e081d70a6e01442e585a512d62f74349408d804214dc09781e314420464340808d0276264c4bf89a703ae135c42383610bd60f644d1413b939e186c08c80210d02023429b812f03c601440eb84d7108e0d8409d82df1b9504ee5108a8b14f60f6454341398576273a097c12f0bd604e449f8141135904e629b85750272186c02884290d2104e64908118826f075c026864d1b5100864c480211402186c2d18051173104ce3768c42825f124408c4021825e19b433586650cbe168c58d8051139e26240108954825f16cc5108119184e15bc15d866d0cca168c028867d07d6172c60d8691026a18944b24127892a046208ecd99000d04165bf81050285046650f81190c2e01443a985ff0239046650f861700a21fdc09389e300a61e742ff82df005e24540738118824f264c2bf8051127a2dfc0a182df039203cc01782db122a039c545411d8f3a014a08cc0111515042630d810881db163403340e78afe314426a40df8afe135206cc5ad0b4a2572069c2510bfd0346029879d0eaa15fc0b08d770bea2d9c70440cd917e17fa04ac003010a017e2d88af30136132402f8353012901c628880710e9214b2065c251182a229a037c86100dd02662888569013222ea01fc03f00a5031e6a885fd1285030e4f0891313522a2457b8a60816f13140078fc0816725244a0881b127d02be029879d0afe185c2ff88951ea502b60e480b70bda17dc7e540ab97a628ca01cc0390b8502a632880068027161c00940a78c66173c2b140a59d761f8475f409986ba164c78f8597075e173c7f84097911a19f2049c93118a22af203fc6390f3a1bf4048828306c601fa048c8fd18a228c203fc57f0c721e7452087d9144900262c0800880f7075c14285df015101de07d87ca80e7120c75e40718c62300a037ccdb1a3e150c697406d936623ac03f894680a715fc31f403f8f3a185c5c3403990ba21a401c807300e21e0c575403990d200e40398071028a1b643598af910b900e63ea88630072125401f883b0fd637e403680710dee030a01fc02f000e210442e803f10d100e601c84950072014c037848d1151014e468807300e21e1c029406f80ee1f94037806d0d7e28a440e407791a201dc01c868300de01cc038825302ba12b445940778ff6234440e85a900da01c40e580770dea087a03bc07300e21a84029caf911a900e601c805311aa00e40038053116601bc03984ab09a6234403985ee80a7213c03d821d00de01cc03888cd08c21d8c19d86b300a6264c41085a108ce215a029c0fb15dd00e601c868110d2194c029807700f712444244077900a01bc0368147043a02343ea40538b5a16ac3f5805d108100fe039806d00e22b8c3a18af88073207430d88d50ca601cc03887ff11a1005600a824c8053186c5a140258022124401280290072132c00b803f02d2024c247844d1f8a0594246849100a616cc288843d01421dfc3eb807701d201ec438848680f7021c294857f1a0236d408e8df680a7124402940298922004416080290072) (ReplayFast.packedGroup 6 0x18dc02388910fb60d5c044851d172e053a044c5b1097614bc737860f0c063e5c2708110808f16c432c8637008e12cc16288b7039216c432c857f17661e8c34c879d0dfa115431a87ab1e160744185808f002a109c28f8be304e209f41288dab1325011e22a85b1116e072432c857f17661e7437e86350f563c2c18581d1008e069c21381a9173a09c413e850311ad021e0328083891e000c31a844f00f718dc07c4065891e0044001406198762c0202fc6170bfe22542f6852480b704047e24037806e197c164805b0472415c06d83ae80b704ac16c4037814200bc02d805f05f200da02fc3710cb2197c1cf8dd709b630ec66283bb083a164c1ce8b6d063a085c7bb8f430b160b0404f84d7050a093a02dc057087a02a42c74057898e066c16c8fc0804f19ac4554015801e14b41bf80a50a2614443be4003891a005400189690c6e0b042bf8617087a009c31f8c112051005631b82c101421a5c001805f00ae003c02d843d00f614a42c68859002a009c0324015839a00542de80610a9101ee21e857f004e3b22001c05f00ae18dc00785b106a61324290857f000616f423482c1014230e42c68f950149009e02b81c9023a15fc31f879d0dfa3054013876f105a18ea031cba903a216340dc83a080bf009402f89690afe1a5c03189930c7e1e8c34c80b300f622c4281407b8c7e1e8c34c89991b5627ec12b84ed0239018e02f896900ae15fc056405f80ae072401785790196179202bc08700ae017c04d87ad04c2171a02fc08700ae00bc2bf8b2d1aee05841284057810e015c579881f0f59015e04385b10afe18dc0078be70676015c02f80630caa18fc168879c80c7003c2bf8637010e16c45f3833b00ae017c32a86970c2e018c4fa85a50b763ecc05580b71299018e007857f0c6e021c2d88be70676015c356805f8d2e021c2bf8993196e18e43ce86fd00be27cc5628cd712e202dc519904108623c74004838709a20d745b7863108aa1ec202fc57f196e18e43ce87551891015e2bf86370b1a27f41db850d00ae264c31c87a30f361ac4383805f0be223cc49d89370c523cac33b88d280bf27cc560888f0c51015e2bf89fd0fc5010625f8008804f17cc30f862304fa2612010c021001d008e317864e802f3afc0f88cf88017003c21e87490ead00260048041140d00260058063001e002419e83bf00be10f4011842b00ae01a401385810b0a34a2004c07b00ae12440318017001e27c44db896f04e6002203dc0570922002c0318017001e020c19d833d13e216cc23381e300f62aea041c5b300c6002c1df8057002e1244019802680f70134326807a804f018c00780690016008c215858107121b2c3c98b23148a16fc40d8ac88047017c003400980d20022005c0570d02009c1648083144a133403e802f0b62369430480a10c9a14b44658159116e07440118f290112002c43b8dea803f21640074017804e015c031808d024a0b24340807d05760b7400f843d0f86024c30d80910a6e309c2b7800f1546291411b80168127009c02b8063011a0494164868100fa0244613856f001e26c42d5842d148a08ec36e82cd0f262bf436f8efb000d024602b808d184e161451f401f803e11941728f58811b01040468a7100c62674007805f14de020c502843100ee1e342078a72811b015c020808d140a018c00785810a2216144ce862f00d203ec1dc8c7f1d9e2d2476980c0811b015c031800f0b0216143978499087a2a8c0348d288107124402b407f8ae6003a038c64d0771005e2e58ac9002e3b2a031c49700ad017e24a80579486014c3ce881714810146216800e804f01040138a068083263c52280410b4a2902020c61b0ca62e62013c0270082290c029879d17da2052013c05100ae01045218a450ca6014c3ce897300be009a02bc0570082290c522865300a61e7c5f680b700c62c144d840638082290c02b80b7010e0724522861f0afe01fa02bc05700822fb452180530f3a2054563405f8082290c522861f0afe01fc0e4805f010d015e0288057001e010424e8a4280af010452180530f3a2fb440a848f0082024c52140518082290c522861f0ca615fc128863a8083010415d84970922041c028805700bb02fc00740518922239424a8007092e0144007405781ee03ec49140418082015c4e289f917da01744ba85ad19ae3c942298a4480bb2914020805700ba2a9c2d585b3138a27e4139893317da194c22985d51e4a1c2434c806301fa2afc13e81c9159a25ac5288fa91cde003c2b7881a80c7010402b805d154e16ac32989c51b6e27e202ec04100ae24cc4e2806300ba2912031c0f301fa035c55f405d8ca6010402b89f9138a03d4566405780ae017447280e7136d0176048805780ae291430f86530afe017405b8a450afe2ecc3d286df000e123c5fd800e80bb021c0e4863b0b5626c45bf89e680b716cc3b5886e80af15fc522865300ae16b40208bed110d015e02b8945191225ba02bca4500ae123c00740578c3e194c2be8057020a22844a740578d8e2512020c495000e29142488497001e015c3298497001e010447889230eba09cc07d8077018e2ebc38187790b460cec367846308ce17e4497857b0b7e18a202bc8e500a31b144db40418562327436186fd00ee2f044f840279d1e2af2010c5730afa294200bc5bf159d003e08c84950232))) (q (q (ReplayFast.packedGroup 6 0x41c24b8495109a121a01bc069018234a201ac0030036000c24b8003000200c433680170d0200dc12f8034806f001c06180310b462e7c2f3403596362142018c003002e000434082f1053e2c9c18280110062030404a40318002041c008802780d2030463f40178006125c1dc8031006e009c00b8541018a14fc39b88cf08921d42018c001020e01c421240278006309c30081fb06ba164c1cf88c2804b000c0f18bf10c1e2d4a00bc0d7077100260048cf90012005c75f402181f601dc05c401d8006006e24b80c08033000c315864f0cca14440098467071a15a40458b52802f032c75e4015800a005c3f787750011004624b8003800201ec0088003008e0244063401181f6011a007c2c9015a19c2006c5b30c1e02bc072832c80130024064800f19f900260668d008007169401f40018922002416084910006123c000848d1606026421e8ec9090e33f406480728007124400482c109220004001844d08e61474247848d1606026421e80091826121c77c80e90811000e248848f000212345818099087a002400185290582121c2418086800719ac2b78491091e00340018be6801b00042468b03092202ac24780990012017c01f40038ade004400a833b091a001c248848f000202ac32b84cb091a2c0c04c843d000601ec013861b0179000e32b800300190056248848f0cd62f9c000866f0996199c581800906b22ff44578f1105590046248848f0002132c2468b03013210f4004801a801b037c1e540018922123c00480010b620d4c006801105820052008c001001a0d4c2478fd909220362006c019001a16f4248848f0012113416080a11395003600084910032012c2478009089a009407f806705820232000c491003211bc247803101fe11c400880010a6a178c32f800d00410046248848f091a026421e844d006203fc00e8019009600447648c1300c500c600c8085003b124400c848f001211342d980250b7a0b040508c390136163403f84710029006624784910daa006200dc2c3034238aa00cc48d091e1244226843d013200446098019187200c200cc01b00320024071827a80371244012803f003a006c32a805300f5006e08080ff004a00241048491091e0a1c24687f1087a026423880110a661994164883d1f12006a018c0931a0d00460048fee801b0024226863110223b3c0364009892211340068009091a0d4c1a4834f01a602642c780110a222ffc113868c8023026404d858d00fe01a469440098062123400686350022113401e804500ae19ac2d8848f08e6040c76a811701c2144401a80610011015e22680110c6a0034018803d091e2f9a022c65f031100f645b81d102063c2c33084728063024400e844d1f8a03cc0068031039220d403d4031891a0044247844d1f8a03fc31a8be70fb6197c21e80991f5600f428d858d0c2a071c1138031008a0dac043829b05323abc7aa85c8808b03fc018836b075500f601e83a2801b11341ac805b091e0d64006804b0fb61234008808f01e6011401f8655087a0264001809f00f5006e0438c3b078a015a006c011091a0d6400d844d160611cc21e866b0cc202ac05b80610a222044299805718e60f1414d800c80c316340608082806b113401a8060810f021c75c408d8142018a043ccfd01a23af2029c61b0cb6014c640808c810700fc04c843d1db60e9402b405f8106021c2ad805e81bf0e9401f4095862e0b1c428825f1c4501c604a80a1018201c206dcd2d1066327a06cc07f0a22026a06bc541001e163a069c34f10cd03360668ec8801f0de400740d186ee003a066c37b001d032e1c2800e81930df4007406980d2003a062c375001d030e218800e8183160400740bf8942133a05bc4a1077502ce2508f3a801312e400440af88ba0022056c4c1001102ae25e80088153115400440038c36000c59d40a58c9a389a051c0a3001d01b6785827a8007000c036409f8006058a01ec0030079026e0018a508133000c438409580060afa049c00304fd024600184ea811f000c4bc408d8006283a043c00313d9020e0018aac80f7000c4ca405f80062ae202bc0031459014e001895e808f000c51c403f8006295200ec15d000700fc02b801d0a22026c0018b2d002218cc029879b1dca1e7430b844f000e002402f8fcf0b6e1f44820800e803b015c043800900ae007431b8047091e03b2023c0530f3e185c45f8e6c803b000c02b801100ae020c00e808d008e023404a8056803b2754029879d0dfa015c2bf807b039205ac45f836300390236001801100ad000e02b848f0005015e02b80530f3a185c40a8a3680af014c3ce8057011a15fc30b85f1011e2cb423e85fe811f014c3ce8057011a2e0c0949034811b2cb430b80d280af037c02b80d080cb00ac392405f998e17fa02bcb2d00a61e7430b802f019900fe01f8057198e185c029879d0dfa17fc2fb865512f634143cc405780ae014c3ce8065005e15fc02f805700a61e74032803f005e15fc30b847d04a217c4044c8151589015e2bf8b2d117e35da023c5af015d00fe2bf861f0ca618ec2d290390afe00fc2d289010be2094201fc03f008e124c00780570afe02245d987a30d32043c40d8a02811315fc5068bb302661e9a023c03f12d2206201fc13f005e011c00480d9007d011e32c85b1008e1a5c25989011f662362023c4930976) (ReplayFast.packedGroup 6 0x24014800d00b60acc7b6800301ba1994033836b01020bfa004c00900221ce2004c0050052005c0028009001a016c2954009800a157c0088008802f004400b800d0142001400f80030012199c3348021054a120c641827900fa018c0008dea8043007c23b8008803f00a40024017883e0132007c0c3000d001601280110002003c6388027004a0044002807f194d0016012800d00220014050800f00e2005c02d84771e16007c67b828518e2120c64580d508f633fc0bb81150d723f0c41386db19f604fc00d829307ce21e462d814d194d007e0008329009e01ac3b34017800a004400f8025002d007e00f85290011003e0068005000201945a44005804a0044002800f0012005e0118ca6801f00140508011002e008400740178ade005a013c0070f02030c68184af0035005e0128c71004a172c6818001111e00440038b0b1612005c07d804504a2030c3fa40178b96340c25b80fb111d0016012847b0906004465f80a1002e1cf40068285004e0dbc18e8cf7191633fc638804300aa05dc06a81150d7200e40d581ad000a2df46704023801a03ac02e4017801a020c039400d802e004401a8023083e046c015848303ba003400b8011006a008c20f811b01d2028477c80790056077428f8c0c8047005c24180110142002400f80290a5214740f18ef901d2046c05a85d10045003e00f807b001d002e02c803b0cca017c000800a8033010400c4017802200bc03b8037002d00be0088035005e10f400d804903c60012017c04703c613340178005009600fc03a8e430fde303403685b11e7e14a47ca825f010e3a7c0688e9c8093014406181311551011e00080468047012c0114047806a011c0df4023800a228c024806e802b0a642ac400d801a0052001c0230005021e05d8002810b025c0014083801a3ce203fc00d013901f60068f4c80f700343e74079801a1dd203bc67d000501ce2a9800280e30034748406f801a1dc2036c00d1115019e00685cc80c7003480d4061801a2fe202fc467000501760068fd680b718bc00140598c5a000a02bc62b0005014e0068a04809b0034171404b801a0b82023c00d0341011600689a080831624001403f801a09aa01ec64d000500ee3278002806f191c0014033805e0a42018c00d057900b6001801b0c9a125c01b4025804a000a014c5850005009e1b780011135008635d80030c86043200dc011008d005e034801d1a01003e00180a30ade1934052883701a23892006c0030042193400b800d0d020b2403e800f000200d45198a23085e125c019400d800600340108001001e00d4519864d0036009c07b891b0022030c0608069006e00fc01e8fd8804f000c0008107092e009a012c49700d100360068003001e000401a8a33085e16ac1df8021020e0aec00d805900522d1c2218b5a801b16ac00d800d005a19540128db6805b003c000801b12e20524494400d877e00ec001803500020b1c010864d002e1a0458d80bf0b6600b4083800f003640dc4528ac1001a00c201dc00f000200d4519842f0b56006c32a80288067000c01a80210c9a10f401b40318006008432680170576191429b8575118204da007c01b001e03ec2fb85f51762006a007c01b01f6003a012c0030002008415d801b00b20484428400f8006008415d80330b5a169401289510006168c010864d002e006c34080ef001e25a40208030804b000c01080010c9a005c2d18c05003616942d5803b01de02b4083804105763d6c01681e1004a2ac201dc01b008a01045db875b0dd20a0c0e48003004219343b0803a808b000c01082bb13d500ce063801a805b000c01082bb000200cc0018021057600b2013c003004219340134021800601140108001020e125c02e40458006125c010800100d201143c085cb1a0501160ff80028043013400182c90d02162c050807d00d2012c00080450336006c67e8021146610bc6e8404d9862000a025c003092e000c022819b032e1a0421e844508220b24224807c808f01a467e4045802201a46534035892a000a012c575026d006e0018495092e001c0618003003a006c23c8495092e18b40348025006a309c694843d083e046c1a580e918fe185401ec003184e000434085110b62078c7778cdb0e3a075c02c40358006125400d8025092e01a423c862d00021a043268cfd087a107c01a811b069603a4638861503fe16c40f18eef0e3a013402c40358006006c326849700d233f40018497092a193456d803500f2048c5fb8c5f0eca04f201acd03096e117c4e340258006005c32680a08037000c00d8003006a125c3168069008a065c0238017184e07ec694803d09ea104c20b80250ace01bc1468982808f000c0c8862d0c9a33f401e8413082a10442458cfb0152116405987ec808b000c01a82c9092e12543408045008e000c022849700d212543168c2703f603c402581dd00a6042c17b8c5f1c5e0a3469789850cee108c69640538006125c24a80010d02056421e404b8002374a023c64d01420c6c169836111d101165a68002807b000c24b849516d100d60018495092e0004083803d0576011478987df003a000c182864d002e1a040348d2918fe033c39880b1006a116c1e880db00810116001803d0c9a00040838497018203c201fc0030c9a125c24a843d07c60f84018403d8002041c61a80030002)) (q (ReplayFast.packedGroup 3 0x14c30d826505de022438a4007932e001c004801d002201a465a4007932616ec01a80070b96007471e801100fe030c016400b802201a401a8007018613c2001c03d000500260148008800b014c0028cd08013000c01a803100c2144402b807d014e173c23b836b0aca3c7c00a400584ca014a001c03500120014006805b0052000c2418c02801300340078003009a0aba001c005001a076c0148009014200140098001001a000c332815b0a22021402f808100d6002a009c0190009003e002800d0026107c007801a8013005c05080050012007c0068021055214440af800c8043003402d82a3090615b200fc005002e) (q (ReplayFast.packedGroup 1 0x3ec029826500020014005800701f6014c00486530c3633442d28001006640d2002c0010016001c07d80090ca6186c26c800480130004003800b01f6) (ReplayFast.packedGroup 0 0xc000800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31456 : (runProg 6 (evenMask 217) (s31456,get4 s31456 0) p31456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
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
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h20 h28 h29 h30 h46 h56 h64 h68 h76 h84 h87 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s31456 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4254 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1030,(R (R Z5509 u29 29) u93 93),Z1030,Z1030⟩,⟨(R u7 Z1986 7),Z6516,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z7276,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z268,Z4494,Z268,Z268⟩,⟨(R Z1312 u28 28),(R Z5659 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6747 u68 68),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3303 126),(R Z7594 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z484,(R (R (R Z4975 u29 29) u93 93) u117 117),Z484,Z484⟩,⟨Z1642,(R Z5976 u68 68),Z1642,Z1642⟩,⟨Z2495,(R (R Z6846 u28 28) u68 68),Z2495,Z2495⟩,Z3568⟩,⟨⟨(R u71 Z740 71),(R Z5317 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,Z6240,Z1831,Z1831⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7071 u16 16),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4311 u90 90) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R (R (R Z5531 u29 29) u93 93) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6576,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R Z7421 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4570,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1375,(R Z5713 u117 117),Z1375,Z1375⟩,⟨Z2295,(R (R Z6779 u16 16) u68 68),Z2295,Z2295⟩,⟨Z3373,(R Z7691 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R Z5011 u127 127),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1666 1),(R Z6028 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2592 114),(R Z6868 u68 68),(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3632⟩,⟨⟨(R Z807 u76 76),(R (R Z5351 u90 90) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1873,(R Z6304 u16 16),Z1873,Z1873⟩,⟨Z2745,Z7100,Z2745,Z2745⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4379 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1128,Z1128⟩,⟨(R Z2079 u120 120),Z6668,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3102,(R Z7491 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5779 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2384 126),(R Z6798 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,(R Z7753 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z657,(R Z5197 u90 90),Z657,Z657⟩,⟨(R Z1735 u50 50),Z6100,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2630,Z6892,Z2630,Z2630⟩,Z3670⟩,⟨⟨(R u65 Z853 65),(R (R Z5381 u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z6376,Z1925,Z1925⟩,⟨Z2836,Z7153,Z2836,Z2836⟩,Z3883⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z4414 u29 29) u93 93),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u56 Z1197 56),Z5593,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6725 u68 68),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3198 126),Z7566,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4939 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5878,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u107 Z2428 107),(R (R Z6819 u28 28) u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3503⟩,⟨⟨Z699,(R (R (R Z5234 u29 29) u93 93) u127 127),Z699,Z699⟩,⟨Z1788,Z6172,Z1788,Z1788⟩,⟨Z2659,Z6964,Z2659,Z2659⟩,Z3737⟩,⟨⟨(R Z967 u84 84),Z5449,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1961,Z6452,Z1961,Z1961⟩,⟨(R u56 Z2897 56),Z7210,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4262 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1049 u29 29),(R (R Z5514 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1993 7),(R Z6533 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R Z7300 u16 16),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z288,Z4506,Z288,Z288⟩,⟨Z1353,Z5667,Z1353,Z1353⟩,⟨(R u107 Z2233 107),(R Z6753 u68 68),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3320,Z7612,Z3320,Z3320⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4983,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1649,(R (R Z5989 u28 28) u68 68),Z1649,Z1649⟩,⟨Z2500,(R Z6853 u68 68),Z2500,Z2500⟩,Z3575⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1844 u44 44),(R Z6255 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2700,(R Z7075 u16 16),Z2700,Z2700⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R (R Z5537 u29 29) u93 93),Z1112,Z1112⟩,⟨(R u56 Z2036 56),Z6596,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3033 57),(R (R Z7447 u16 16) u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4583,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1381,Z5733,Z1381,Z1381⟩,⟨(R Z2316 u46 46),(R (R Z6784 u16 16) u68 68),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3380,Z7732,Z3380,Z3380⟩⟩,⟨⟨Z621,(R Z5017 u117 117),Z621,Z621⟩,⟨(R u65 Z1689 65),(R Z6044 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2602 114),(R Z6876 u68 68),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3644⟩,⟨⟨Z811,(R Z5358 u90 90),Z811,Z811⟩,⟨Z1888,(R Z6320 u16 16),Z1888,Z1888⟩,⟨(R u62 Z2781 62),Z7105,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4383 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6688,Z2083,Z2083⟩,⟨Z3115,Z7501,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z363 71),Z4704,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1542 126),(R Z5828 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),(R Z6805 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3439,(R Z7761 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5207 u90 90) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u114 Z1746 114),(R Z6112 u16 16),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2642,Z6896,Z2642,Z2642⟩,Z3677⟩,⟨⟨Z864,(R (R (R Z5414 u90 90) u117 117) u127 127),Z864,Z864⟩,⟨Z1940,Z6400,Z1940,Z1940⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7164,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z3918 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R (R Z4419 u29 29) u93 93) u127 127),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5613 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u108 Z2166 108),(R (R Z6733 u16 16) u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3203 126),Z7577,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4947 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1606,Z5926,Z1606,Z1606⟩,⟨Z2454,(R (R Z6829 u28 28) u68 68),Z2454,Z2454⟩,Z3515⟩,⟨⟨Z703,(R Z5264 u117 117),Z703,Z703⟩,⟨(R u107 Z1799 107),Z6188,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2663,(R Z6995 u28 28),Z2663,Z2663⟩,Z3754⟩,⟨⟨(R u20 Z973 20),Z5457,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1966,Z6464,Z1966,Z1966⟩,⟨(R u57 Z2935 57),(R Z7238 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4274 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R (R Z5520 u29 29) u93 93) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z6551 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7360 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z292,Z4526,Z292,Z292⟩,⟨Z1360,(R Z5686 u127 127),Z1360,Z1360⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6759 u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3325,Z7625,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z496 12),Z4994,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1653,(R Z6000 u68 68),Z1653,Z1653⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6857 u68 68),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3611⟩,⟨⟨Z787,(R (R (R Z5333 u29 29) u90 90) u93 93),Z787,Z787⟩,⟨(R u108 Z1849 108),Z6268,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2729,Z7082,Z2729,Z2729⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4350,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R (R Z5543 u29 29) u93 93),Z1118,Z1118⟩,⟨(R u56 Z2047 56),Z6620,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7461 u16 16),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4642,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1389,(R Z5743 u117 117),Z1389,Z1389⟩,⟨Z2339,(R (R Z6788 u16 16) u68 68),Z2339,Z2339⟩,⟨Z3386,(R Z7736 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z632,(R Z5032 u117 117),Z632,Z632⟩,⟨(R u65 Z1698 65),Z6060,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6884,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3651⟩,⟨⟨(R u1 Z828 1),(R Z5365 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,(R Z6340 u16 16),Z1897,Z1897⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7131 u28 28),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3875⟩⟩,⟨⟨⟨Z88,(R (R Z4392 u29 29) u93 93),Z88,Z88⟩,⟨(R u7 Z1146 7),(R (R Z5579 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z6716 u16 16) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3124,Z7515,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z370 71),(R Z4715 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1562,(R Z5837 u127 127),Z1562,Z1562⟩,⟨Z2401,(R Z6810 u68 68),Z2401,Z2401⟩,⟨Z3447,Z7798,Z3447,Z3447⟩⟩,⟨⟨Z682,(R Z5218 u117 117),Z682,Z682⟩,⟨(R u114 Z1754 114),Z6128,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2647,Z6909,Z2647,Z2647⟩,Z3696⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5420 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1952,Z6416,Z1952,Z1952⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7191 u16 16),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4452,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z5627,Z1235,Z1235⟩,⟨(R u108 Z2177 108),(R (R Z6738 u28 28) u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R Z3210 u122 122) 126),Z7583,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z436,Z4958,Z436,Z436⟩,⟨Z1633,Z5950,Z1633,Z1633⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6837 u68 68),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3522⟩,⟨⟨(R u7 Z719 7),(R Z5273 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z6200,Z1818,Z1818⟩,⟨(R u56 Z2671 56),(R Z7038 u16 16),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3760⟩,⟨⟨(R u20 Z980 20),Z5465,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1972,Z6484,Z1972,Z1972⟩,⟨(R u57 Z2940 57),(R Z7250 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4299 u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R (R Z5525 u29 29) u93 93),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z6564 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7401 u16 16) u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z296,Z4546,Z296,Z296⟩,⟨Z1369,(R Z5698 u117 117),Z1369,Z1369⟩,⟨(R u108 Z2280 108),(R (R Z6769 u28 28) u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3335,Z7672,Z3335,Z3335⟩⟩,⟨⟨(R u107 Z538 107),(R Z5001 u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1657,(R Z6009 u68 68),Z1657,Z1657⟩,⟨(R u121 Z2548 121),(R Z6862 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3617⟩,⟨⟨Z799,(R Z5340 u90 90),Z799,Z799⟩,⟨(R u108 Z1858 108),Z6288,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2740,Z7090,Z2740,Z2740⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4367 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1124,(R (R Z5549 u29 29) u93 93),Z1124,Z1124⟩,⟨Z2058,Z6644,Z2058,Z2058⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7472 u16 16),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨Z1393,(R Z5752 u127 127),Z1393,Z1393⟩,⟨Z2346,(R Z6793 u68 68),Z2346,Z2346⟩,⟨Z3424,(R Z7743 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z649 u93 93),(R Z5052 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1706,Z6080,Z1706,Z1706⟩,⟨Z2619,Z6888,Z2619,Z2619⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R Z5375 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),Z6356,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2826 56),Z7145,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4404 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1183 20),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6720 u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7522 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4923 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1578,(R Z5864 u117 117),Z1578,Z1578⟩,⟨(R Z2423 u43 43),(R Z6815 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3455,Z7825,Z3455,Z3455⟩⟩,⟨⟨Z691,(R (R Z5227 u29 29) u93 93),Z691,Z691⟩,⟨(R u114 Z1758 114),Z6148,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2655,(R Z6941 u16 16),Z2655,Z2655⟩,Z3713⟩,⟨⟨Z943,(R (R Z5426 u29 29) u93 93),Z943,Z943⟩,⟨Z1956,Z6432,Z1956,Z1956⟩,⟨(R u56 Z2888 56),(R Z7197 u16 16),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4074⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4472,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5652 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6742 u68 68),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R Z3232 u64 64),(R Z7589 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4968 u29 29) u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1638,(R Z5960 u68 68),Z1638,Z1638⟩,⟨Z2489,(R (R Z6841 u28 28) u68 68),Z2489,Z2489⟩,Z3531⟩,⟨⟨(R u7 Z725 7),(R Z5308 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,Z6216,Z1824,Z1824⟩,⟨(R u20 Z2675 20),(R Z7058 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3786⟩,⟨⟨(R u20 Z989 20),Z5486,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1976,Z6500,Z1976,Z1976⟩,⟨(R u57 Z2945 57),Z7265,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4258 u29 29) u90 90) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1044 u29 29),(R (R Z5510 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1987 7),Z6524,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7278,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,Z4496,Z269,Z269⟩,⟨(R (R Z1314 u28 28) u30 30),Z5661,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z6749 u16 16) u68 68),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3306 126),(R Z7595 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4977 u29 29) u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1643,(R Z5980 u68 68),Z1643,Z1643⟩,⟨(R u108 Z2497 108),(R (R Z6847 u28 28) u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3569⟩,⟨⟨(R u71 Z742 71),(R Z5322 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,Z6244,Z1834,Z1834⟩,⟨(R u20 Z2686 20),(R (R Z7072 u16 16) u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4316 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R (R Z5532 u29 29) u93 93),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6580,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7442 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4575 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1376,Z5725,Z1376,Z1376⟩,⟨Z2308,(R (R Z6780 u16 16) u68 68),Z2308,Z2308⟩,⟨Z3375,(R Z7695 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z599,Z5013,Z599,Z599⟩,⟨(R u1 Z1672 1),Z6032,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2596 114),(R Z6869 u68 68),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3635⟩,⟨⟨Z808,(R Z5352 u90 90),Z808,Z808⟩,⟨Z1876,(R Z6308 u16 16),Z1876,Z1876⟩,⟨Z2772,Z7101,Z2772,Z2772⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4380 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),(R (R Z5564 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),Z6672,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u108 Z3105 108),Z7494,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4670 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5782 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2386 126),(R Z6799 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3433,(R Z7754 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5198 u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u114 Z1741 114),Z6104,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,Z3671⟩,⟨⟨(R u65 Z854 65),(R Z5390 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z6380,Z1928,Z1928⟩,⟨Z2837,Z7155,Z2837,Z2837⟩,Z3885⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z4415 u29 29) u93 93),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z1199 20),(R Z5594 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6726 u68 68),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3199 126),Z7567,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4940 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5898,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u107 Z2438 107),(R Z6821 u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3505⟩,⟨⟨Z700,(R Z5243 u117 117),Z700,Z700⟩,⟨(R Z1790 u43 43),(R Z6176 u16 16),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2660,Z6980,Z2660,Z2660⟩,Z3738⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5450 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1962,(R Z6455 u28 28),Z1962,Z1962⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7217 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4266 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5516 u29 29) u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z6536 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z7302 u16 16),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,Z4508,Z289,Z289⟩,⟨Z1355,(R Z5668 u117 117),Z1355,Z1355⟩,⟨(R u107 Z2241 107),(R (R Z6754 u28 28) u68 68),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,Z7613,Z3321,Z3321⟩⟩,⟨⟨(R Z491 u90 90),(R Z4987 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1650,(R (R Z5991 u28 28) u68 68),Z1650,Z1650⟩,⟨Z2504,(R Z6854 u68 68),Z2504,Z2504⟩,Z3608⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1845,(R Z6256 u28 28),Z1845,Z1845⟩,⟨(R u114 Z2706 114),(R Z7077 u16 16),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4330,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1113,Z1113⟩,⟨Z2041,Z6600,Z2041,Z2041⟩,⟨(R u121 Z3046 121),(R (R Z7448 u16 16) u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4586 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,(R Z5734 u117 117),Z1384,Z1384⟩,⟨(R Z2319 u46 46),(R (R Z6785 u16 16) u68 68),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3382,(R Z7733 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z623 u29 29),Z5019,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1692 65),Z6048,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2605 114),(R Z6877 u68 68),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R Z5361 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R Z6324 u16 16),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7123,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4384 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R (R Z5570 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z6708,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u108 Z3116 108),Z7510,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4706 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1546 126),(R Z5831 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),(R Z6806 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,(R Z7762 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z679,(R (R Z5208 u29 29) u93 93),Z679,Z679⟩,⟨Z1749,Z6116,Z1749,Z1749⟩,⟨Z2644,Z6898,Z2644,Z2644⟩,Z3689⟩,⟨⟨(R u20 Z875 20),(R (R Z5417 u90 90) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1945 u46 46),Z6404,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z7165,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z3931⟩⟩,⟨⟨⟨Z194,(R (R (R Z4420 u29 29) u93 93) u127 127),Z194,Z194⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5615,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2167,(R Z6734 u68 68),Z2167,Z2167⟩,⟨(R u126 Z3207 126),(R Z7578 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4950 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5930,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6831 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3517⟩,⟨⟨Z704,Z5266,Z704,Z704⟩,⟨(R u107 Z1805 107),Z6192,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2664,(R Z6996 u28 28),Z2664,Z2664⟩,Z3756⟩,⟨⟨(R u20 Z974 20),(R Z5460 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1968,Z6468,Z1968,Z1968⟩,⟨(R u57 Z2936 57),Z7243,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4276 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R (R Z5521 u29 29) u93 93),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z6552 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7370,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,Z4536,Z293,Z293⟩,⟨Z1361,Z5688,Z1361,Z1361⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6761 u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3327,Z7632,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z499 12),Z4997,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1654,(R Z6004 u68 68),Z1654,Z1654⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6858 u68 68),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3613⟩,⟨⟨Z788,(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),Z788,Z788⟩,⟨Z1850,Z6272,Z1850,Z1850⟩,⟨Z2732,Z7084,Z2732,Z2732⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4352,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R (R Z5544 u29 29) u93 93),Z1119,Z1119⟩,⟨Z2048,Z6628,Z2048,Z2048⟩,⟨(R u121 Z3059 121),(R Z7463 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4643,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,(R Z5746 u127 127),Z1390,Z1390⟩,⟨Z2342,(R (R Z6790 u16 16) u68 68),Z2342,Z2342⟩,⟨Z3388,(R Z7739 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z638,Z5034,Z638,Z638⟩,⟨(R u65 Z1700 65),(R Z6064 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6885,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3656⟩,⟨⟨(R u1 Z830 1),(R Z5371 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,(R Z6344 u16 16),Z1902,Z1902⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7132 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4396 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z6717 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7516,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4719 u117 117) u127 127),Z387,Z387⟩,⟨Z1563,(R Z5846 u127 127),Z1563,Z1563⟩,⟨Z2404,(R Z6811 u68 68),Z2404,Z2404⟩,⟨Z3449,Z7801,Z3449,Z3449⟩⟩,⟨⟨Z683,(R (R Z5222 u29 29) u93 93),Z683,Z683⟩,⟨(R u114 Z1755 114),(R Z6132 u28 28),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2649,Z6911,Z2649,Z2649⟩,Z3707⟩,⟨⟨(R u20 Z919 20),(R (R Z5421 u29 29) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1953,Z6420,Z1953,Z1953⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z7192 u16 16) u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4462,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5628 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u122 122),(R Z6739 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3229,Z7586,Z3229,Z3229⟩⟩,⟨⟨Z440,(R Z4962 u117 117),Z440,Z440⟩,⟨Z1634,(R Z5956 u68 68),Z1634,Z1634⟩,⟨Z2484,(R Z6838 u68 68),Z2484,Z2484⟩,Z3524⟩,⟨⟨(R u7 Z720 7),(R Z5288 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,Z6204,Z1819,Z1819⟩,⟨(R u56 Z2672 56),Z7039,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3762⟩,⟨⟨(R u20 Z982 20),(R Z5469 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1973,Z6488,Z1973,Z1973⟩,⟨(R u57 Z2941 57),(R Z7251 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4306 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R (R Z5527 u29 29) u93 93),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z6565 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7412 u16 16),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z297,(R Z4551 u127 127),Z297,Z297⟩,⟨Z1370,(R Z5701 u127 127),Z1370,Z1370⟩,⟨(R u108 Z2282 108),(R Z6772 u68 68),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3337,(R Z7688 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z540 u76 76),Z5002,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1658,(R Z6012 u68 68),Z1658,Z1658⟩,⟨(R u114 Z2587 114),(R Z6864 u68 68),(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3618⟩,⟨⟨Z800,(R Z5342 u90 90),Z800,Z800⟩,⟨(R u108 Z1861 108),Z6292,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2741,Z7093,Z2741,Z2741⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4371 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1125,(R (R (R Z5550 u29 29) u93 93) u127 127),Z1125,Z1125⟩,⟨Z2069,Z6652,Z2069,Z2069⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7481 u16 16),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4656,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1427,Z5763,Z1427,Z1427⟩,⟨(R u126 Z2377 126),(R Z6794 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z7746 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5053 u117 117) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1712,Z6081,Z1712,Z1712⟩,⟨Z2620,Z6889,Z2620,Z2620⟩,Z3665⟩,⟨⟨(R u65 Z847 65),(R Z5377 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),Z6360,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2827 56),Z7146,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1193 20),Z5587,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2126 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7524 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4927,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1579 u29 29),(R Z5868 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2425,(R Z6816 u68 68),Z2425,Z2425⟩,⟨Z3456,Z7835,Z3456,Z3456⟩⟩,⟨⟨Z692,(R (R Z5228 u29 29) u93 93),Z692,Z692⟩,⟨Z1760,Z6151,Z1760,Z1760⟩,⟨Z2656,Z6948,Z2656,Z2656⟩,Z3715⟩,⟨⟨Z958,(R (R (R Z5427 u29 29) u93 93) u117 117),Z958,Z958⟩,⟨Z1957,Z6440,Z1957,Z1957⟩,⟨(R u56 Z2890 56),(R Z7199 u16 16),(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z4076⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4474,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5653,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6743 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R Z3233 u64 64),(R Z7590 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4969 u29 29) u93 93),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1639,(R Z5964 u68 68),Z1639,Z1639⟩,⟨Z2490,(R (R Z6842 u28 28) u68 68),Z2490,Z2490⟩,Z3563⟩,⟨⟨(R u71 Z733 71),(R (R Z5309 u117 117) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,Z6224,Z1825,Z1825⟩,⟨(R u20 Z2676 20),(R Z7068 u16 16),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3787⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5487 u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1977,Z6504,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7266,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4259 u29 29) u90 90) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1046,(R (R Z5511 u29 29) u93 93),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z6528,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7285,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4498 u117 117),Z270,Z270⟩,⟨Z1341,(R Z5662 u127 127),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6750 u68 68),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7596 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4978 u29 29) u93 93) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1644,(R Z5984 u68 68),Z1644,Z1644⟩,⟨(R u108 Z2498 108),(R Z6849 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3570⟩,⟨⟨(R u71 Z745 71),(R (R Z5326 u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,Z6248,Z1837,Z1837⟩,⟨(R u114 Z2694 114),(R Z7073 u16 16),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1106,(R (R Z5534 u29 29) u93 93),Z1106,Z1106⟩,⟨Z2024,Z6584,Z2024,Z2024⟩,⟨(R u57 Z3029 57),(R (R Z7445 u16 16) u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4576 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1378,(R Z5728 u117 117),Z1378,Z1378⟩,⟨Z2310,(R (R Z6782 u16 16) u68 68),Z2310,Z2310⟩,⟨Z3376,(R Z7696 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z606,Z5014,Z606,Z606⟩,⟨(R u1 Z1674 1),Z6036,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2598 114),(R Z6872 u68 68),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3641⟩,⟨⟨(R Z809 u76 76),(R Z5353 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1879,(R (R Z6312 u16 16) u28 28),Z1879,Z1879⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7102,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4381 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),Z6680,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u108 Z3107 108),Z7499,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4696 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5785 u117 117) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R Z6801 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3434,(R Z7757 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5200 u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1743,Z6108,Z1743,Z1743⟩,⟨Z2635,Z6894,Z2635,Z2635⟩,Z3674⟩,⟨⟨(R u65 Z856 65),(R Z5395 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z6384,Z1931,Z1931⟩,⟨Z2839,Z7156,Z2839,Z2839⟩,Z3886⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4416 u29 29) u93 93),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5596,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6729 u68 68),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3201 126),(R Z7568 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4944 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5902,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u107 Z2440 107),(R Z6822 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3509⟩,⟨⟨Z701,Z5253,Z701,Z701⟩,⟨(R Z1791 u43 43),Z6180,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2661,Z6990,Z2661,Z2661⟩,Z3739⟩,⟨⟨(R Z969 u87 87),Z5452,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1963,(R Z6456 u28 28),Z1963,Z1963⟩,⟨(R (R u56 Z2900 56) u64 64),Z7222,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4268 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5517 u29 29) u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z6544 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),Z7309,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,(R Z4510 u127 127),Z290,Z290⟩,⟨Z1358,Z5682,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6756 u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3322,Z7617,Z3322,Z3322⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4989,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1651,(R (R Z5992 u28 28) u68 68),Z1651,Z1651⟩,⟨Z2507,(R Z6855 u68 68),Z2507,Z2507⟩,Z3609⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1846 108),Z6260,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7079 u16 16),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4338,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5540 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u56 Z2042 56),Z6604,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7452 u16 16) u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4632,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1386,Z5736,Z1386,Z1386⟩,⟨(R Z2320 u46 46),(R (R Z6786 u16 16) u68 68),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3384,(R Z7734 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z625 u29 29),(R Z5020 u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1694 65),Z6052,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6881 u68 68),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3647⟩,⟨⟨(R u1 Z817 1),(R (R Z5362 u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R Z6328 u16 16),Z1894,Z1894⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7128 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4390 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6713 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u108 Z3117 108),(R Z7512 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4707 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1553,(R Z5833 u117 117),Z1553,Z1553⟩,⟨(R u126 Z2394 126),(R Z6807 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,(R Z7768 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z680,Z5212,Z680,Z680⟩,⟨(R u114 Z1750 114),Z6120,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2645,Z6899,Z2645,Z2645⟩,Z3690⟩,⟨⟨(R u114 Z897 114),(R (R Z5418 u29 29) u93 93),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1948 u46 46),Z6408,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z7170,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4422,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5616 u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u108 Z2173 108),(R Z6735 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3208 126),Z7581,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4951 u90 90) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5934,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z6832 u68 68),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3519⟩,⟨⟨Z705,(R Z5267 u127 127),Z705,Z705⟩,⟨(R u107 Z1808 107),(R Z6195 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2665,(R Z6999 u28 28),Z2665,Z2665⟩,Z3757⟩,⟨⟨(R u20 Z976 20),Z5462,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1969,Z6472,Z1969,Z1969⟩,⟨(R u57 Z2938 57),(R Z7248 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4200 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4282 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R (R Z5522 u29 29) u93 93),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z6560 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7398 u16 16),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z294,(R Z4539 u117 117),Z294,Z294⟩,⟨(R Z1363 u28 28),(R Z5689 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6762 u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3328,Z7641,Z3328,Z3328⟩⟩,⟨⟨(R Z519 u43 43),(R Z4998 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1655,(R Z6005 u68 68),Z1655,Z1655⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6860 u68 68),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3615⟩,⟨⟨Z794,(R (R (R Z5338 u29 29) u90 90) u93 93),Z794,Z794⟩,⟨(R u108 Z1852 108),Z6276,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2735,Z7086,Z2735,Z2735⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4362,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,(R (R Z5546 u29 29) u93 93),Z1121,Z1121⟩,⟨(R u56 Z2049 56),Z6632,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7466 u16 16),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4646 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R Z5748 u117 117),Z1391,Z1391⟩,⟨Z2344,(R (R Z6791 u16 16) u68 68),Z2344,Z2344⟩,⟨Z3390,(R Z7741 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),Z5040,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1701 65),Z6068,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6886 u16 16),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3658⟩,⟨⟨(R u65 Z840 65),(R (R Z5372 u90 90) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z6348 u16 16),Z1919,Z1919⟩,⟨(R u126 Z2818 126),(R Z7135 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4402 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6718 u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7520,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4731 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1574 u29 29),(R (R Z5849 u117 117) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2411,(R Z6812 u68 68),Z2411,Z2411⟩,⟨Z3452,Z7810,Z3452,Z3452⟩⟩,⟨⟨Z689,(R (R Z5223 u29 29) u93 93),Z689,Z689⟩,⟨Z1756,Z6136,Z1756,Z1756⟩,⟨Z2651,Z6912,Z2651,Z2651⟩,Z3708⟩,⟨⟨(R u20 Z922 20),(R (R Z5423 u29 29) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1954,Z6424,Z1954,Z1954⟩,⟨(R u56 Z2884 56),(R Z7194 u16 16),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4067 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4466 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1245 57),Z5645,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6740 u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3230,Z7587,Z3230,Z3230⟩⟩,⟨⟨Z446,(R (R Z4966 u29 29) u93 93),Z446,Z446⟩,⟨Z1635,(R Z5957 u68 68),Z1635,Z1635⟩,⟨(R u108 Z2485 108),(R (R Z6839 u28 28) u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3527⟩,⟨⟨(R u7 Z722 7),Z5290,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,Z6208,Z1821,Z1821⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7043 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3763⟩,⟨⟨(R u20 Z983 20),(R Z5472 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1974,Z6492,Z1974,Z1974⟩,⟨(R u57 Z2943 57),(R Z7252 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4307 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5528 u29 29) u93 93) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2019 71),(R Z6568 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R (R Z7413 u16 16) u28 28),Z3018,Z3018⟩⟩,⟨⟨Z298,Z4558,Z298,Z298⟩,⟨Z1372,(R (R Z5704 u117 117) u127 127),Z1372,Z1372⟩,⟨(R u108 Z2285 108),(R Z6776 u68 68),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3341,(R Z7689 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z548 12),(R Z5008 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1659,(R Z6020 u68 68),Z1659,Z1659⟩,⟨(R u114 Z2589 114),(R Z6866 u68 68),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3619⟩,⟨⟨(R Z805 u76 76),(R Z5344 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1867 u68 68),(R Z6296 u16 16),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2743,Z7096,Z2743,Z2743⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4374 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1126,(R (R Z5559 u29 29) u93 93),Z1126,Z1126⟩,⟨(R Z2077 u120 120),Z6656,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7488 u16 16),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4658 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5764 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z6795 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7749 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z651 u93 93),(R Z5056 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1723,Z6084,Z1723,Z1723⟩,⟨Z2623,Z6890,Z2623,Z2623⟩,Z3666⟩,⟨⟨(R u65 Z849 65),(R (R Z5378 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),(R Z6364 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2828 56),Z7147,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1194 20),Z5590,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 Z2128 121),(R Z6723 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3195 126),(R Z7529 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4937 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1585,(R (R Z5871 u117 117) u127 127),Z1585,Z1585⟩,⟨(R Z2426 u43 43),(R Z6817 u68 68),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3458,Z7848,Z3458,Z3458⟩⟩,⟨⟨Z693,(R (R (R Z5231 u29 29) u93 93) u117 117),Z693,Z693⟩,⟨Z1765,Z6152,Z1765,Z1765⟩,⟨Z2657,Z6957,Z2657,Z2657⟩,Z3733⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5429 u29 29) u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1959,Z6445,Z1959,Z1959⟩,⟨(R u56 Z2891 56),(R Z7200 u16 16),(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z4082⟩⟩,⟨⟨⟨Z247,Z4482,Z247,Z247⟩,⟨(R (R Z1310 u28 28) u30 30),Z5655,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6745 u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R Z3234 u64 64),(R Z7591 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4971 u29 29) u93 93),Z459,Z459⟩,⟨Z1640,(R Z5968 u68 68),Z1640,Z1640⟩,⟨(R u108 Z2491 108),(R (R Z6843 u28 28) u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3564⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,Z6232,Z1828,Z1828⟩,⟨(R u56 Z2683 56),(R Z7069 u16 16),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3789⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5502 u127 127),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1981 7),Z6508,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7267,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4260 u29 29) u90 90) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1047 u29 29),(R (R Z5513 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1992 7),Z6532,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7290,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,(R Z4499 u117 117),Z287,Z287⟩,⟨Z1352,Z5664,Z1352,Z1352⟩,⟨(R u107 Z2226 107),(R Z6751 u68 68),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3319,Z7605,Z3319,Z3319⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4981,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1646,(R Z5988 u68 68),Z1646,Z1646⟩,⟨(R u108 Z2499 108),(R Z6851 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3572⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1839 u44 44),Z6252,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u114 Z2695 114),(R Z7074 u16 16),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4319,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z5535 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2030,Z6592,Z2030,Z2030⟩,⟨(R u57 Z3031 57),(R (R Z7446 u16 16) u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4582,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1379,Z5730,Z1379,Z1379⟩,⟨Z2313,(R (R (R Z6783 u16 16) u28 28) u68 68),Z2313,Z2313⟩,⟨Z3378,Z7705,Z3378,Z3378⟩⟩,⟨⟨(R Z620 u29 29),Z5016,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1675 1),Z6040,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u114 Z2599 114),(R Z6875 u68 68),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3642⟩,⟨⟨(R Z810 u76 76),(R Z5355 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1885,(R Z6316 u16 16),Z1885,Z1885⟩,⟨(R u62 Z2780 62),Z7104,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4382 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R (R Z5567 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u120 120),Z6685,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u108 Z3114 108),Z7500,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z362 71),Z4702,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1541 126),(R Z5819 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),(R Z6804 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3437,(R Z7760 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5206 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u114 Z1744 114),(R Z6111 u16 16),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2640,Z6895,Z2640,Z2640⟩,Z3675⟩,⟨⟨Z859,(R (R Z5411 u90 90) u127 127),Z859,Z859⟩,⟨Z1937,Z6392,Z1937,Z1937⟩,⟨Z2842,Z7158,Z2842,Z2842⟩,Z3907⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4418 u29 29) u93 93) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1222,(R Z5604 u117 117),Z1222,Z1222⟩,⟨(R u108 Z2164 108),(R Z6731 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3202 126),Z7571,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4945 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5910,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6827 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3512⟩,⟨⟨Z702,(R Z5254 u117 117),Z702,Z702⟩,⟨(R u107 Z1796 107),Z6184,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2662,(R Z6993 u28 28),Z2662,Z2662⟩,Z3752⟩,⟨⟨(R u20 Z971 20),Z5456,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1965,Z6460,Z1965,Z1965⟩,⟨(R (R u56 Z2904 56) u64 64),Z7224,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4270 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5519 u29 29) u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z6548 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z7322 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,Z4514,Z291,Z291⟩,⟨Z1359,(R Z5683 u117 117),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6757 u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3324,Z7622,Z3324,Z3324⟩⟩,⟨⟨Z493,Z4992,Z493,Z493⟩,⟨Z1652,(R Z5996 u68 68),Z1652,Z1652⟩,⟨(R u57 Z2518 57),(R Z6856 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨Z754,(R (R (R Z5332 u29 29) u90 90) u93 93),Z754,Z754⟩,⟨Z1847,Z6264,Z1847,Z1847⟩,⟨Z2723,(R Z7080 u16 16),Z2723,Z2723⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4342,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,(R (R (R Z5541 u29 29) u93 93) u127 127),Z1116,Z1116⟩,⟨(R u56 Z2044 56),Z6612,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3048 121),(R Z7459 u16 16),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4636 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1388,(R Z5737 u127 127),Z1388,Z1388⟩,⟨Z2336,(R (R Z6787 u16 16) u68 68),Z2336,Z2336⟩,⟨Z3385,(R Z7735 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z629,Z5031,Z629,Z629⟩,⟨(R u65 Z1695 65),Z6056,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6883 u68 68),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3649⟩,⟨⟨(R u1 Z823 1),(R Z5363 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R Z6332 u16 16),Z1895,Z1895⟩,⟨(R u62 Z2792 62),(R Z7130 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4391 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z6715 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3119 u122 122),Z7513,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4708 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1560,(R (R Z5834 u117 117) u127 127),Z1560,Z1560⟩,⟨Z2396,(R (R Z6808 u28 28) u68 68),Z2396,Z2396⟩,⟨Z3446,Z7769,Z3446,Z3446⟩⟩,⟨⟨Z681,Z5214,Z681,Z681⟩,⟨(R u114 Z1752 114),Z6124,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2646,Z6900,Z2646,Z2646⟩,Z3691⟩,⟨⟨(R u114 Z909 114),(R (R Z5419 u29 29) u93 93),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1951,(R Z6412 u28 28),Z1951,Z1951⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z7189 u16 16),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4450,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5625,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u108 Z2175 108),(R Z6737 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3209 126),Z7582,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4956,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5942,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6834 u68 68),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3521⟩,⟨⟨(R u7 Z716 7),Z5269,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,(R Z6196 u28 28),Z1814,Z1814⟩,⟨Z2666,Z7011,Z2666,Z2666⟩,Z3759⟩,⟨⟨(R u20 Z977 20),(R Z5463 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1971,Z6476,Z1971,Z1971⟩,⟨(R u57 Z2939 57),(R Z7249 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4294 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1080,(R (R Z5524 u29 29) u93 93),Z1080,Z1080⟩,⟨(R u71 Z2013 71),(R Z6563 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7400 u16 16),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z295,(R Z4540 u117 117),Z295,Z295⟩,⟨Z1368,Z5691,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z6764 u16 16) u68 68),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3333,(R Z7650 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u107 Z535 107),Z5000,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1656,(R Z6008 u68 68),Z1656,Z1656⟩,⟨(R u121 Z2547 121),(R Z6861 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨Z798,(R (R (R (R Z5339 u29 29) u90 90) u93 93) u127 127),Z798,Z798⟩,⟨(R u108 Z1855 108),Z6284,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2738,Z7088,Z2738,Z2738⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4366 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1123,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1123,Z1123⟩,⟨Z2052,Z6636,Z2052,Z2052⟩,⟨Z3071,(R Z7469 u16 16),Z3071,Z3071⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4648 u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1392,(R (R Z5749 u117 117) u127 127),Z1392,Z1392⟩,⟨Z2345,(R (R Z6792 u16 16) u68 68),Z2345,Z2345⟩,⟨Z3422,(R Z7742 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z647,(R Z5047 u117 117),Z647,Z647⟩,⟨(R u65 Z1704 65),Z6076,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6887,Z2613,Z2613⟩,Z3661⟩,⟨⟨(R u65 Z843 65),(R Z5374 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),Z6352,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,Z7142,Z2825,Z2825⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4403 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6719 u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7521,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4921 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1577 u29 29),(R Z5852 u127 127),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2415,(R Z6813 u68 68),Z2415,Z2415⟩,⟨Z3454,Z7822,Z3454,Z3454⟩⟩,⟨⟨Z690,(R (R Z5224 u29 29) u93 93),Z690,Z690⟩,⟨(R u114 Z1757 114),Z6144,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2652,(R Z6939 u16 16),Z2652,Z2652⟩,Z3710⟩,⟨⟨(R u20 Z926 20),(R (R Z5424 u29 29) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1955,Z6428,Z1955,Z1955⟩,⟨(R u56 Z2885 56),(R Z7195 u16 16),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4068 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4470,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5648 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6741 u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3231,(R Z7588 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4967 u29 29) u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1637,(R Z5959 u68 68),Z1637,Z1637⟩,⟨(R u108 Z2487 108),(R (R Z6840 u28 28) u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3528⟩,⟨⟨(R u7 Z723 7),Z5296,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z6212,Z1822,Z1822⟩,⟨Z2674,Z7050,Z2674,Z2674⟩,Z3784⟩,⟨⟨(R u20 Z986 20),(R Z5484 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1975,(R Z6496 u28 28),Z1975,Z1975⟩,⟨(R u57 Z2944 57),(R Z7255 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4310 u90 90) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1101 u30 30),(R (R Z5530 u29 29) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),Z6572,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),(R Z7418 u16 16),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4560,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1373,(R Z5707 u127 127),Z1373,Z1373⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6777 u68 68),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3372,(R Z7690 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),Z5010,(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1663 1),(R Z6024 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2590 114),(R Z6867 u68 68),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3620⟩,⟨⟨(R Z806 u76 76),(R Z5350 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1871,(R Z6300 u16 16),Z1871,Z1871⟩,⟨Z2744,(R Z7097 u28 28),Z2744,Z2744⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4376 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R (R Z5561 u29 29) u93 93),Z1127,Z1127⟩,⟨Z2078,Z6664,Z2078,Z2078⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7490,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4659 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5766,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2382 126),(R (R Z6796 u28 28) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,(R Z7752 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z652,(R Z5196 u90 90),Z652,Z652⟩,⟨Z1734,Z6092,Z1734,Z1734⟩,⟨Z2629,(R Z6891 u28 28),Z2629,Z2629⟩,Z3668⟩,⟨⟨(R u65 Z851 65),(R Z5380 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,⟨(R u56 Z2830 56),Z7150,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5591,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2136,(R Z6724 u68 68),Z2136,Z2136⟩,⟨(R u126 Z3197 126),(R Z7530 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4938 u29 29) u90 90) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5874 u68 68),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2427 u43 43),(R Z6818 u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3501⟩,⟨⟨Z696,(R (R Z5233 u29 29) u93 93),Z696,Z696⟩,⟨(R Z1787 u43 43),Z6168,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,(R Z6961 u28 28),Z2658,Z2658⟩,Z3735⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5430 u29 29) u93 93) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1960,Z6448,Z1960,Z1960⟩,⟨(R u56 Z2894 56),Z7204,(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z4084⟩⟩,⟨⟨⟨Z267,Z4486,Z267,Z267⟩,⟨(R (R Z1311 u28 28) u30 30),Z5658,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6746 u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3302 126),(R Z7592 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z473,(R (R Z4972 u29 29) u93 93),Z473,Z473⟩,⟨Z1641,(R (R Z5972 u16 16) u68 68),Z1641,Z1641⟩,⟨(R u108 Z2493 108),(R (R Z6845 u28 28) u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3566⟩,⟨⟨(R u71 Z739 71),(R Z5315 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1830,(R Z6236 u16 16),Z1830,Z1830⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7070 u16 16),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3801⟩,⟨⟨Z1023,(R (R Z5505 u117 117) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6512,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),Z7273,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4251 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31456 ok31456)
