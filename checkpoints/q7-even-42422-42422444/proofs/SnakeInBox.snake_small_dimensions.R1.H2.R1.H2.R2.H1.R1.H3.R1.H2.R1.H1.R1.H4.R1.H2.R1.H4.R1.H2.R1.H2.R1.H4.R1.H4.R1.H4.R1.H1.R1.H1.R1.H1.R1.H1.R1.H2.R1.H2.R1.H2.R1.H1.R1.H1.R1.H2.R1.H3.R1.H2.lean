import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32147 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100066027552796) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 136354877866086) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 999887084514967560) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 999913478834339920) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 1008900881645305900) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433767) (lf 1130512367516958732) (lf 1433767) (lf 1433767)) (node (lf 941365585509941392) (lf 7453151215494289850380) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227907)) (node (node (lf 3557007381) (lf 864791189785149494) (lf 3557007381) (lf 3557007381)) (node (lf 105015911211163) (lf 1130507970812559392) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269373646) (lf 7969885233938512265236) (lf 123160269373646) (lf 123160269373646)) (lf 3375425)) (node (node (lf 86322065875085) (lf 109964048269376) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571876035) (lf 1130525565414785092) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643271) (lf 999900283084193824) (lf 128108608643271) (lf 128108608643271)) (lf 3473791))) (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 8486529214475047567450) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082829) (lf 972870983906312200) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147447) (lf 7674737355146901635140) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 102261695397940) (lf 385035) (lf 385035)) (node (lf 12886311056) (lf 1130511268542185492) (lf 12886311056) (lf 12886311056)) (node (lf 103367511432038939215151126) (lf 909828289194442764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303)) (node (node (lf 2214780949) (lf 136351656640566) (lf 2214780949) (lf 2214780949)) (node (lf 106115691405471) (lf 1130514568150859812) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287299617) (lf 1044923084546768918) (lf 53332287299617) (lf 53332287299617)) (lf 3293515)) (node (node (lf 6375858207) (lf 9150566950839874437184) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1130534362850115672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 7969930278730879074340) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 864791188308672523))) (node (node (node (lf 4630683653) (lf 1008900880973856812) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 134701180551176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 891820483057057800) (lf 6376005711) (lf 6376005711)) (node (lf 141303956299961) (lf 8191327255104513048646) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695919) (lf 15033172020) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 138001058545686) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644776136) (lf 6125012668180596998164) (lf 16644776136) (lf 16644776136)) (lf 3227943)) (node (node (lf 50031738724379) (lf 8043645209526441345082) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575609) (lf 1130507971483648042) (lf 12953575609) (lf 12953575609)) (node (lf 7181475939) (lf 972878684648833046) (lf 7181475939) (lf 7181475939)) (lf 3359079)) (node (node (lf 87046201075363972919820304) (lf 119860458373196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933703852101) (lf 101165002031112) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 7969876236634862157862) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1035937874518523976))) (node (node (node (lf 73733) (lf 11543429164) (lf 73733) (lf 73733)) (node (lf 15906218155) (lf 138003205521416) (lf 15906218155) (lf 15906218155)) (node (lf 16040714439) (lf 1071971067906097160) (lf 16040714439) (lf 16040714439)) (lf 2056429)) (node (node (lf 1543675923) (lf 123152416636980) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 138001058578458) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794715) (lf 7969741118750436147220) (lf 794715) (lf 794715)) (lf 3391797)) (node (node (lf 8043618172539944263818) (lf 123157785346106) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6644359235) (lf 16443572408) (lf 6644359235) (lf 6644359235)) (node (lf 130307766132933) (lf 6125039693076896153626) (lf 130307766132933) (lf 130307766132933)) (lf 3359091)) (node (node (lf 6644097059) (lf 15435874390) (lf 6644097059) (lf 6644097059)) (node (lf 1044949476249747652) (lf 882787994900283400) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407076245678) (lf 891820490707484740) (lf 131407076245678) (lf 131407076245678)) (lf 1026943869403299936)))) (node (node (node (node (lf 286739) (lf 102265050841116) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 1035947767908483158) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 891802890870751240) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 127557845844056) (lf 2056403) (lf 2056403))) (node (node (lf 112710479126669) (lf 900819985864507444) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 1130534357749841932) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1044916486805815308) (lf 6107619411) (lf 6107619411)) (lf 3350935)) (node (node (lf 10000416900) (lf 864791191127326774) (lf 10000416900) (lf 10000416900)) (node (lf 1126004372998013082) (lf 1130517866417356832) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160269275294) (lf 1044949472692011028) (lf 123160269275294) (lf 123160269275294)) (lf 3522881)) (node (node (lf 86321998758028) (lf 119859653066816) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311429) (lf 1130522267014070342) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 1044943975939096608) (lf 131407277777063) (lf 131407277777063)) (lf 85770967089180))) (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1117012562409242714) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 108863999754248) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 7969903274725300846660) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 1008911876090232884) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 1103500665894404116) (lf 3959873587) (lf 3959873587)) (node (lf 6510288983) (lf 1044946173620207628) (lf 6510288983) (lf 6510288983)) (lf 3227927)) (node (node (lf 5972959255) (lf 1035927976699150390) (lf 5972959255) (lf 5972959255)) (node (lf 105015911309471) (lf 1130496976098770982) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490593) (lf 7969732112650693017622) (lf 141302345490593) (lf 141302345490593)) (lf 3342673)) (node (node (lf 14966595743) (lf 13422477384) (lf 14966595743) (lf 14966595743)) (node (lf 927851487757353094) (lf 138004683096174) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608659657) (lf 828755801064947750) (lf 128108608659657) (lf 128108608659657)) (lf 100064618528822))) (node (node (node (lf 11074183301) (lf 8412535047308448284716) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 134701583253512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 127556502716424) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185305) (lf 1044949476315889738) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214731789) (lf 16643981364) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 1130512368188047382) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087627) (lf 7305631310497920057364) (lf 6376087627) (lf 6376087627)) (lf 3408169)) (node (node (lf 85232590831888008332066826) (lf 7527172404258653405242) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248559295) (lf 1130517867088445482) (lf 17248559295) (lf 17248559295)) (node (lf 15369789635) (lf 7969849206241004863510) (lf 15369789635) (lf 15369789635)) (lf 3359083)) (node (node (lf 106113677893777) (lf 13691076684) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455614661) (lf 909808493555515400) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307430383788) (lf 1044957170481479718) (lf 130307430383788) (lf 130307430383788)) (lf 15033491552))) (node (node (node (lf 598025) (lf 126455380754476) (lf 598025) (lf 598025)) (node (lf 15906218149) (lf 138004682096648) (lf 15906218149) (lf 15906218149)) (node (lf 5436448841) (lf 127558247759880) (lf 5436448841) (lf 5436448841)) (lf 140754267570412)) (node (node (lf 5570224147) (lf 7379535399074901999670) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184567) (lf 1130514567479771162) (lf 136902151184567) (lf 136902151184567)) (node (lf 794653) (lf 855785094202769428) (lf 794653) (lf 794653)) (lf 3522869)) (node (node (lf 18143888236565) (lf 136351925076026) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1130511271360757822) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229092) (lf 1044942876024799258) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408249)) (node (node (lf 15235063971) (lf 125358956118106) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 972859988789870600) (lf 1663051) (lf 1663051)) (node (lf 24696963152) (lf 999906881764573252) (lf 24696963152) (lf 24696963152)) (lf 1117018060974129252)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (node (lf 3691307043) (lf 123152416637014) (lf 3691307043) (lf 3691307043)) (node (lf 5167996997) (lf 101166210138120) (lf 5167996997) (lf 5167996997)) (node (lf 1728691) (lf 130857454469230) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 1008906378532012084) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 1103469879568367636) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 6125012663782550487052) (lf 52232775721031) (lf 52232775721031)) (lf 3383707)) (node (node (lf 5838921751) (lf 918834385313693750) (lf 5838921751) (lf 5838921751)) (node (lf 4362592315) (lf 134705744969760) (lf 4362592315) (lf 4362592315)) (node (lf 6510338129) (lf 1071984264596013076) (lf 6510338129) (lf 6510338129)) (lf 3211591)) (node (node (lf 2214846487) (lf 12885770304) (lf 2214846487) (lf 2214846487)) (node (lf 1026930679425286276) (lf 1130525565817438282) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143526599) (lf 855785095276511268) (lf 131407143526599) (lf 131407143526599)) (lf 85770967367708))) (node (node (node (lf 1089541) (lf 8412697168098940895260) (lf 1089541) (lf 1089541)) (node (lf 19864518664) (lf 134700106678280) (lf 19864518664) (lf 19864518664)) (node (lf 1062963875027697860) (lf 122058139484168) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781943) (lf 8781587035567761784900) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 109956934729780) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 1130534358286712852) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 6124994653782087483412) (lf 66526963769417) (lf 66526963769417)) (lf 3490073)) (node (node (lf 5972860937) (lf 8412697182392592056374) (lf 5972860937) (lf 5972860937)) (node (lf 864796144299262110) (lf 1130511269750145062) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345375905) (lf 7969741119849947774998) (lf 141302345375905) (lf 141302345375905)) (lf 3178845)) (node (node (lf 12819095703) (lf 126457259802696) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 101164465094664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108541542600) (lf 909828290939273254) (lf 128108541542600) (lf 128108541542600)) (lf 12483387450))) (node (node (node (lf 1105927) (lf 105564659515436) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 134702925594632) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448523) (lf 999907975236206600) (lf 14027448523) (lf 14027448523)) (node (lf 9445854497302812360920) (lf 1044957173836922968) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5436088337) (lf 126450683002932) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 1130522263792844822) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 7305649324896429572116) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 102815008792731) (lf 8486403096093294919738) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197695649) (lf 138001461477438) (lf 141300197695649) (lf 141300197695649)) (node (lf 1035953273856082082) (lf 7969930271034297679894) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539307)) (node (node (lf 864779649745649808) (lf 8412697194487219961932) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128107132035271) (lf 127553281097736) (lf 128107132035271) (lf 128107132035271)) (node (lf 909415) (lf 127555698245674) (lf 909415) (lf 909415)) (lf 16644104312))) (node (node (node (lf 614411) (lf 1026915279752052780) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1130488178260787212) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 5903624713299868942348) (lf 114912858317001) (lf 114912858317001)) (lf 210014640521278)) (node (node (lf 14161191059) (lf 8043618185729653817398) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 138004279803930) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034775) (lf 972878684514615316) (lf 53332690034775) (lf 53332690034775)) (lf 3391803)) (node (node (lf 1946378261) (lf 8412697184591615311930) (lf 1946378261) (lf 1946378261)) (node (lf 14161633475) (lf 1130522266477199422) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1044925284241145888) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 12013887651) (lf 125359358771296) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 720660604922314760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 972886383511928902) (lf 811059) (lf 811059)) (lf 8412490002516081475612)))) (node (node (node (node (lf 1597573) (lf 112160655638556) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 136347495776342) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448781) (lf 999890383049900040) (lf 5436448781) (lf 5436448781)) (node (lf 2023543) (lf 1044942878440718398) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582794) (lf 918836583665713204) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12886327468) (lf 1130496974890811412) (lf 12886327468) (lf 12886327468)) (node (lf 47834326425623) (lf 828753600296828940) (lf 47834326425623) (lf 47834326425623)) (lf 3260685)) (node (node (lf 86871553228934) (lf 123157516910646) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228309023) (lf 138001058660388) (lf 4228309023) (lf 4228309023)) (node (lf 53332689952801) (lf 7010483406417541988374) (lf 53332689952801) (lf 53332689952801)) (lf 3342663)) (node (node (lf 4228112411) (lf 8265123235300205346880) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 1130525566220091472) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 127555698196516) (lf 135805189808295) (lf 135805189808295)) (lf 1105972))) (node (node (node (lf 1409392645) (lf 900814488306352172) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 134700509380616) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062963875027648652) (lf 891817184522125320) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 25233924214) (lf 1071984267817238596) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433735) (lf 13690830900) (lf 1433735) (lf 1433735)) (node (lf 169328347856916) (lf 1130493676490096662) (lf 169328347856916) (lf 169328347856916)) (node (lf 136904298930377) (lf 7305586274501646270484) (lf 136904298930377) (lf 136904298930377)) (lf 3293467)) (node (node (lf 1261056276323008520) (lf 1116992771199942710) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 21475369022) (lf 1130525563401519142) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564843680) (lf 855785094336987158) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391845)) (node (node (lf 1318945) (lf 981894677043822664) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 720657306387382280) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 127555698212902) (lf 61030076604459) (lf 61030076604459)) (lf 105562176667712))) (node (node (node (lf 581639) (lf 109962706092076) (lf 581639) (lf 581639)) (node (lf 164929764409356) (lf 138001997414408) (lf 164929764409356) (lf 164929764409356)) (node (lf 13893198023) (lf 127556905418760) (lf 13893198023) (lf 13893198023)) (lf 9445854496202495295672)) (node (node (lf 1319057) (lf 1035947767908483124) (lf 1319057) (lf 1319057)) (node (lf 105015642742935) (lf 1130491477735243802) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868874) (lf 1044925283435839508) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3440941)) (node (node (lf 120409073885339) (lf 8486421110491804434490) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 134704134553680) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 1044953870872805398) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441009)) (node (node (lf 2617548835) (lf 1117004865827848268) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906181) (lf 747680004065902600) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927759) (lf 891817192172601406) (lf 7449927759) (lf 7449927759)) (lf 125353386082390))) (node (node (node (lf 1663115) (lf 8265123224305089069100) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1130496974353940492) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 828743704692031500) (lf 114912724066449) (lf 114912724066449)) (lf 17248821441)) (node (node (lf 12013756563) (lf 9150422830154240180278) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 1130494776672829472) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376054863) (lf 7674728321559367811092) (lf 6376054863) (lf 6376054863)) (lf 3244351)) (node (node (lf 2214830093) (lf 1008908578226700346) (lf 2214830093) (lf 2214830093)) (node (lf 55530505183301) (lf 1103512763341062206) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219142) (lf 882806692772347936) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359103)) (node (node (lf 3557138469) (lf 126459138850916) (lf 3557138469) (lf 3557138469)) (node (lf 120410416455883) (lf 101165807435784) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 936859785516154954) (lf 2007267) (lf 2007267)) (lf 981870486713958428))))) (node (node (node (node (node (lf 548869) (lf 819740899860201500) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 16643981418) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300426) (lf 127554086502408) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023635) (lf 127557308973136) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 9150611975841031946284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564847) (lf 1130514566540247052) (lf 1564847) (lf 1564847)) (node (lf 1008921229322158224) (lf 7674512144379207122956) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3252619)) (node (node (lf 85771907383428) (lf 8043645207327418089526) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1130511269347491872) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708908190) (lf 8191246162823429537812) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408193)) (node (node (lf 88521223348365) (lf 112163071557696) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 1130534361507938372) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643239) (lf 1071957877122252832) (lf 128108608643239) (lf 128108608643239)) (lf 3539327))) (node (node (node (lf 1204363) (lf 125354795368476) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1026940568922259546) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 1071950177184858120) (lf 130305886871749) (lf 130305886871749)) (node (lf 974951) (lf 7969885260326791331908) (lf 974951) (lf 974951))) (node (node (lf 385031) (lf 1116994970222805044) (lf 385031) (lf 385031)) (node (lf 1466419) (lf 1130512368053829652) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 936849886958714892) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260687)) (node (node (lf 1543675913) (lf 981884780365398070) (lf 1543675913) (lf 1543675913)) (node (lf 106115691372719) (lf 1130525563267301412) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179345) (lf 6125057705276382412822) (lf 123710025179345) (lf 123710025179345)) (lf 3342667)) (node (node (lf 10805829787) (lf 1008911876761583680) (lf 10805829787) (lf 10805829787)) (node (lf 113812943986883) (lf 134705745477726) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266164902) (lf 1044949473765752868) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 900819990092513334))) (node (node (node (lf 10000375941) (lf 1116987273641361452) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 137999715434504) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 909834881834975240) (lf 7449747535) (lf 7449747535)) (node (lf 136905775456473) (lf 1044953874094030918) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7600842271574581133446) (lf 15301640244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 1130507970141470742) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354476007624) (lf 6051252713483388846100) (lf 136354476007624) (lf 136354476007624)) (lf 3260711)) (node (node (lf 50031738740763) (lf 8265006138411358617658) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 1130511270018580522) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806339) (lf 999900282413105174) (lf 6778806339) (lf 6778806339)) (lf 3408231)) (node (node (lf 106113677910173) (lf 123158993305676) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 855765297221763080) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 7969885243834116915238) (lf 15906676941) (lf 15906676941)) (lf 13691314252))) (node (node (node (lf 4899020805) (lf 119858310889516) (lf 4899020805) (lf 4899020805)) (node (lf 95119232770189) (lf 138003608223752) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 999917870841004040) (lf 16040845519) (lf 16040845519)) (lf 2105589)) (node (node (lf 1812111379) (lf 1117015860944044084) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 1130507970409906202) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 745549) (lf 8191102047635353419796) (lf 745549) (lf 745549)) (lf 3424565)) (node (node (lf 8043618171440365453450) (lf 125356808634426) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13356277955) (lf 16846225592) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 828753601236353050) (lf 128108474179749) (lf 128108474179749)) (lf 3424627)) (node (node (lf 11208532131) (lf 868438) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874296258756) (lf 891795194289242120) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131407076245678) (lf 909834889216999492) (lf 131407076245678) (lf 131407076245678)) (lf 1035951068658057312)))) (node (node (node (node (lf 548883) (lf 837755298369716252) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 119853881704534) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 936838887815544840) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 1071975470918910040) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 12214255668) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1103464382010146836) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8781316788803793485836) (lf 14698569923) (lf 14698569923)) (lf 3449251)) (node (node (lf 85771907383428) (lf 9150449851752004452406) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126002723126591642) (lf 1103500666699710496) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610177917086) (lf 8191327227616722354196) (lf 122610177917086) (lf 122610177917086)) (lf 3547567)) (node (node (lf 87971467526284) (lf 123158187999296) (lf 87971467526284) (lf 87971467526284)) (node (lf 1026932878649893058) (lf 1130525565549002822) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805324288199) (lf 8191327234213792120864) (lf 135805324288199) (lf 135805324288199)) (lf 819740903148535836))) (node (node (node (lf 1597587) (lf 981870486714236956) (lf 1597587) (lf 1597587)) (node (lf 2617548809) (lf 1117019159479009382) (lf 2617548809) (lf 2617548809)) (node (lf 114912724033677) (lf 111063023042568) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 1044946177378304068) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 105560230330420) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 1130525562193559572) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 5682272796012252938260) (lf 66526426882121) (lf 66526426882121)) (lf 3277079)) (node (node (lf 5972877321) (lf 100062672371766) (lf 5972877321) (lf 5972877321)) (node (lf 7084410014100092207262) (lf 134702523793446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 141302345441489) (lf 1044925283570057238) (lf 141302345441489) (lf 141302345441489)) (lf 3359063)) (node (node (lf 10671579287) (lf 119860189937736) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 666609712007053320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 855785095410728998) (lf 136904835915977) (lf 136904835915977)) (lf 1008906381149601846))) (node (node (node (lf 13221666949) (lf 819749697295401004) (lf 13221666949) (lf 13221666949)) (node (lf 783720904639398026) (lf 138000118136840) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 1071964470836232200) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185273) (lf 8191327260602071187536) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5435957261) (lf 119852807929908) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 1130514567211335702) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087579) (lf 7969714097152671875092) (lf 6376087579) (lf 6376087579)) (lf 3424553)) (node (node (lf 85232590957989897477251082) (lf 109963645616186) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744801) (lf 1130525563669954602) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 7674728322658879438870) (lf 15369789603) (lf 15369789603)) (lf 3391851)) (node (node (lf 123705863938193) (lf 136353133035596) (lf 123705863938193) (lf 123705863938193)) (node (lf 119310502125765) (lf 936830091722391560) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 1071984265803972646) (lf 1957999) (lf 1957999)) (lf 15301927012))) (node (node (node (lf 106507) (lf 11543593004) (lf 106507) (lf 106507)) (node (lf 15906218125) (lf 1103463281961631756) (lf 15906218125) (lf 15906218125)) (node (lf 6510223437) (lf 130857453862920) (lf 6510223437) (lf 6510223437)) (lf 7449862207)) (node (node (lf 10134659219) (lf 7527109351664846848054) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 1130517866014703642) (lf 12886417590) (lf 12886417590)) (node (lf 630813) (lf 882806691967041556) (lf 630813) (lf 630813)) (lf 3359031)) (node (node (lf 18143888236557) (lf 981886979388653626) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 1130512370872401982) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1044949473094664218) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424633)) (node (node (lf 11476983971) (lf 126458467762266) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 999881586956746760) (lf 50032947060803) (lf 50032947060803)) (node (lf 3014736) (lf 127556503666756) (lf 3014736) (lf 3014736)) (lf 136348770959466)))) (node (node (node (node (lf 1138821) (lf 9150449837458353291292) (lf 1138821) (lf 1138821)) (node (lf 6912532515) (lf 1035953265466703958) (lf 6912532515) (lf 6912532515)) (node (lf 42336231399437) (lf 882796790993436680) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 7305793463174249873470) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6346382602072256233604) (lf 1026920777309929524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953444525) (lf 1130491477332590612) (lf 12953444525) (lf 12953444525)) (node (lf 52232775720983) (lf 6051252709085342334988) (lf 52232775720983) (lf 52232775720983)) (lf 3178765)) (node (node (lf 84023517546408279781031942) (lf 8043699250522946633782) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592311) (lf 1130534359092019232) (lf 4362592311) (lf 4362592311)) (node (lf 6510338081) (lf 6051252714582900473878) (lf 6510338081) (lf 6510338081)) (lf 3227975)) (node (node (lf 4228128799) (lf 136352327729216) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878649892996) (lf 138004280197194) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 127008828350631) (lf 882806693040783396) (lf 127008828350631) (lf 127008828350631)) (lf 981870490002604060))) (node (node (node (lf 872488965) (lf 8486484144393913319452) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 137998641561608) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 15570763784) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136356019617974) (lf 1044953873959813188) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1433739) (lf 981894675969933364) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 1130488178931875862) (lf 12550824083) (lf 12550824083)) (node (lf 6510288969) (lf 6272568606372032331796) (lf 6510288969) (lf 6510288969)) (lf 3195163)) (node (node (lf 5972959241) (lf 8486484158687564480566) (lf 5972959241) (lf 5972959241)) (node (lf 864796144030826654) (lf 1130512369261789222) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564909264) (lf 8191102048734865047574) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3277151)) (node (node (lf 14966579351) (lf 13422641224) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 127552744161288) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 936849888703545382) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 981886982677020730))) (node (node (node (lf 73735) (lf 8265006130714777223212) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 138001460477960) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 127556636950536) (lf 14027448519) (lf 14027448519)) (node (lf 9445854497302812360888) (lf 1071984269562069086) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805715085) (lf 7114244148) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 1130525562327777302) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 7674584206371291693076) (lf 122610245066907) (lf 122610245066907)) (lf 3260715)) (node (node (lf 120407194837147) (lf 900822187169611834) (lf 120407194837147) (lf 120407194837147)) (node (lf 17248559265) (lf 134703329247300) (lf 17248559265) (lf 17248559265)) (node (lf 1876069) (lf 8191291199919214952470) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 1008894837821505680) (lf 981896876067078220) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107668906183) (lf 1071938082556772360) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960551) (lf 7674728333653995716650) (lf 7449960551) (lf 7449960551)) (lf 16644137080))) (node (node (node (lf 1155211) (lf 1035922479141011500) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 1130491476795719692) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 6051198665889813790732) (lf 123709085573325) (lf 123709085573325)) (lf 210014103650366)) (node (node (lf 10403111059) (lf 8264979114614571089974) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1130534358689366042) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 127555698065428) (lf 6510338139) (lf 6510338139)) (lf 3440955)) (node (node (lf 1946378253) (lf 8486484160886587736122) (lf 1946378253) (lf 1946378253)) (node (lf 15235375299) (lf 1130525565012131902) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 828753601639006240) (lf 56631493189671) (lf 56631493189671)) (lf 3187075)) (node (node (lf 15235113123) (lf 126458870415456) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 127553683800072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666396739890462770) (lf 999907981276201030) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9150359765465805717532)))) (node (node (node (node (lf 1138823) (lf 918820093004709916) (lf 1138823) (lf 1138823)) (node (lf 127005338427555) (lf 8412724223781565628506) (lf 127005338427555) (lf 127005338427555)) (node (lf 5167947789) (lf 127554489204744) (lf 5167947789) (lf 5167947789)) (node (lf 991351) (lf 7969885257028256448574) (lf 991351) (lf 991351))) (node (node (lf 7527046286980775231620) (lf 12482723892) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11678351504) (lf 134702523645972) (lf 11678351504) (lf 11678351504)) (node (lf 52232641372183) (lf 1044926382410612748) (lf 52232641372183) (lf 52232641372183)) (lf 3326221)) (node (node (lf 100065692762246) (lf 125356540198966) (lf 100065692762246) (lf 100065692762246)) (node (lf 96111964126363120197550110) (lf 1130507971080994852) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288977) (lf 7305631311597431685142) (lf 6510288977) (lf 6510288977)) (lf 3162443)) (node (node (lf 6375596059) (lf 8412697187890150195264) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 1130534362313244752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1071957877390688292) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1138740))) (node (node (node (lf 2483134469) (lf 11543150636) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 137999044263944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 972881979022753800) (lf 1695823) (lf 1695823)) (node (lf 206716307161176) (lf 7969930297422576746566) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 981896874993221684) (lf 1695879) (lf 1695879)) (node (lf 169328347742228) (lf 1130494776001740822) (lf 169328347742228) (lf 169328347742228)) (node (lf 136354476007624) (lf 7969669061156398088212) (lf 136354476007624) (lf 136354476007624)) (lf 3326235)) (node (node (lf 1269787) (lf 7379562422871689527354) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 134705745018918) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214162190496) (lf 882806692101259286) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3424613)) (node (node (lf 4362346525) (lf 1008916274808094792) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852103) (lf 738671705165299720) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 1071957877524906022) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 13422878792))) (node (node (node (lf 1237127) (lf 900814490588217388) (lf 1237127) (lf 1237127)) (node (lf 164929764360204) (lf 138002265882632) (lf 164929764360204) (lf 164929764360204)) (node (lf 14966972619) (lf 972891874627551240) (lf 14966972619) (lf 14966972619)) (lf 2056411)) (node (node (lf 14027071633) (lf 119853881704500) (lf 14027071633) (lf 14027071633)) (node (lf 135801968320663) (lf 1130493676758532122) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868826) (lf 828753600833699860) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3457325)) (node (node (lf 120409073868947) (lf 918836585679126586) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 138002669437008) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 1044957169407737878) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457393)) (node (node (lf 2885984291) (lf 14630469718) (lf 2885984291) (lf 2885984291)) (node (lf 128107668971721) (lf 765694402843820040) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040902862) (lf 972881985465417790) (lf 16040902862) (lf 16040902862)) (lf 126452897726550))) (node (node (node (lf 1155085) (lf 8412697176895033917484) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 134702523580428) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 7010429357724455305228) (lf 123709085556881) (lf 123709085556881)) (lf 141303889002688)) (node (node (lf 14161240211) (lf 7379562420672666271798) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 1130496975696117792) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 7969876226739257507860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277119)) (node (node (lf 1946329101) (lf 9150593969139103825978) (lf 1946329101) (lf 1946329101)) (node (lf 11953832472922519257092) (lf 1130534361105285182) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13208400242012121219110) (lf 891813892027105312) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3383707)) (node (node (lf 6778363941) (lf 15301689444) (lf 6778363941) (lf 6778363941)) (node (lf 120410282221763) (lf 855771894291628040) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 127556906319946) (lf 2007251) (lf 2007251)) (lf 1026906483658752028))))) (node (node (node (node (node (lf 155659) (lf 8043600157037493141532) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 1008926169741606998) (lf 94569074278532) (lf 94569074278532)) (node (lf 981896882577490058) (lf 747687700647411720) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 1071971072872398928) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017453136398098442) (lf 1035922479409578028) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1958063) (lf 1130517865075179532) (lf 1958063) (lf 1958063)) (node (lf 1008921229187940496) (lf 7969660049559096819724) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293443)) (node (node (lf 85771907383428) (lf 8265006136212335362102) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998078634) (lf 1130512368859136032) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160269373598) (lf 1044943975133790228) (lf 123160269373598) (lf 123160269373598)) (lf 3440961)) (node (node (lf 87971467575444) (lf 918839882871832640) (lf 87971467575444) (lf 87971467575444)) (node (lf 125907840344261) (lf 1130514570432561222) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726957799) (lf 7969849211738563002400) (lf 135805726957799) (lf 135805726957799)) (lf 112159246352395))) (node (node (node (lf 1335435) (lf 126454307012636) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 9150612001129799385178) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 104465953177608) (lf 112713566560397) (lf 112713566560397)) (node (lf 974935) (lf 1044943978355015748) (lf 974935) (lf 974935))) (node (node (lf 81605370723245044590002182) (lf 12885426228) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 1130514567077117972) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 127555697999884) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 5972877333) (lf 1008906378532274230) (lf 5972877333) (lf 5972877333)) (node (lf 106115691372703) (lf 134705745002532) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179297) (lf 828752501456273430) (lf 123710025179297) (lf 123710025179297)) (lf 3178833)) (node (node (lf 10805829783) (lf 112163608428616) (lf 10805829783) (lf 10805829783)) (node (lf 127007083520195) (lf 1130534363252768862) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 8191327236412815376420) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12214919222))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 134701314785288) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 936856480001851400) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456441) (lf 1044957172628963398) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187857) (lf 15435874356) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1103489670912180246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007624) (lf 6125039689778361270292) (lf 136354476007624) (lf 136354476007624)) (lf 3309863)) (node (node (lf 50031738707987) (lf 8486367067296275890234) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197744825) (lf 1130512369530224682) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181492323) (lf 127555698081814) (lf 7181492323) (lf 7181492323)) (lf 3424615)) (node (node (lf 123705863954589) (lf 125358016593996) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166948361) (lf 882786895388639240) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1044949473899970598) (lf 15906676909) (lf 15906676909)) (lf 1106006))) (node (node (node (lf 139273) (lf 123156845821996) (lf 139273) (lf 139273)) (node (lf 130303739125901) (lf 16443572232) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 127557845057544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2105581)) (node (node (lf 1812127763) (lf 1035953265466703924) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1130511268944838682) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 745501) (lf 1044926382947483668) (lf 745501) (lf 745501)) (lf 3473717)) (node (node (lf 8043618172539877081226) (lf 126456320278586) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624713411) (lf 134706147819630) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 936849887898239002) (lf 130307497435301) (lf 130307497435301)) (lf 3252619)) (node (node (lf 11476967587) (lf 16643981398) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874766045382) (lf 909809593067159560) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 24696963152) (lf 936856486981271620) (lf 24696963152) (lf 24696963152)) (lf 123154362876000)))) (node (node (node (node (lf 548899) (lf 8043618171436002656284) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 1117012562409111638) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436448843) (lf 972867685371379720) (lf 5436448843) (lf 5436448843)) (node (lf 1859795) (lf 127558248497246) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 100061329932340) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 1130485979774369812) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 828744804203675660) (lf 14698569875) (lf 14698569875)) (lf 3482023)) (node (node (lf 10470203524) (lf 109963377180726) (lf 10470203524) (lf 10470203524)) (node (lf 1564735) (lf 1130522264463933472) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1044953870738587668) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 1130534361642156102) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288167) (lf 1044957170078826528) (lf 135805324288167) (lf 135805324288167)) (lf 10470088732))) (node (node (node (lf 1597603) (lf 1026906483659030556) (lf 1597603) (lf 1597603)) (node (lf 19864535076) (lf 134699569741832) (lf 19864535076) (lf 19864535076)) (node (lf 130306155323533) (lf 114361557975048) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130791) (lf 7969930296323065118788) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 918844280247222324) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 134705744871444) (lf 12282388643) (lf 12282388643)) (node (lf 5973401673) (lf 5903633724897170210836) (lf 5973401673) (lf 5973401673)) (lf 3293463)) (node (node (lf 2214764553) (lf 1116992771199778870) (lf 2214764553) (lf 2214764553)) (node (lf 864796144299327662) (lf 138001058676774) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123709622460577) (lf 828753600967917590) (lf 123709622460577) (lf 123709622460577)) (lf 3408215)) (node (node (lf 12819095707) (lf 123158724870216) (lf 12819095707) (lf 12819095707)) (node (lf 1035937878814244998) (lf 693631310173929480) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899593) (lf 882806693175001126) (lf 136904835899593) (lf 136904835899593)) (lf 1035927978913873974))) (node (node (node (lf 13221798021) (lf 102266124582956) (lf 13221798021) (lf 13221798021)) (node (lf 837765199746654346) (lf 16443179016) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731143) (lf 936857579513495560) (lf 7449731143) (lf 7449731143)) (node (lf 141303956054201) (lf 1044953874765119568) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214731785) (lf 123151745466420) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 1130517865746268182) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107521051) (lf 1044923084412551188) (lf 6107521051) (lf 6107521051)) (lf 3457321)) (node (node (lf 85232590957989897410068490) (lf 8043681238323460374586) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526433) (lf 138004279935018) (lf 12953526433) (lf 12953526433)) (node (lf 15504007363) (lf 7969876227838769135638) (lf 15504007363) (lf 15504007363)) (lf 3441003)) (node (node (lf 123708011454621) (lf 1035940071327055948) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595147973) (lf 972858889278226440) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960551) (lf 882806693443436586) (lf 7449960551) (lf 7449960551)) (lf 15436144742))) (node (node (node (lf 221195) (lf 136350985551916) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 1130484879725854732) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 5534689831825006821388) (lf 6510223433) (lf 6510223433)) (lf 210014640652382)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 1130522264061280282) (lf 136352328261814) (lf 136352328261814)) (node (lf 1567305452923486236) (lf 891813891221798932) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3424567)) (node (node (lf 2214830107) (lf 1008908577555529786) (lf 2214830107) (lf 2214830107)) (node (lf 14161600707) (lf 1130514569895690302) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 828752502127362080) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3449251)) (node (node (lf 12013854883) (lf 14630600794) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 127553415331848) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 1071964475802632260) (lf 974947) (lf 974947)) (lf 774704901304713244)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (node (lf 3691372583) (lf 125351439925334) (lf 3691372583) (lf 3691372583)) (node (lf 5436448837) (lf 891803990382395400) (lf 5436448837) (lf 5436448837)) (node (lf 2040053) (lf 7674728344649111994430) (lf 2040053) (lf 2040053))) (node (node (lf 7526974222789667537028) (lf 100062672109620) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953428113) (lf 1103472078591655956) (lf 12953428113) (lf 12953428113)) (node (lf 48934106488855) (lf 6125039685380314759180) (lf 48934106488855) (lf 48934106488855)) (lf 3195149)) (node (node (lf 100615985488019) (lf 12214517814) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341815) (lf 1130496975964553252) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018385) (lf 6125039690877872898070) (lf 53332690018385) (lf 53332690018385)) (lf 3260743)) (node (node (lf 6375612447) (lf 981890277923536960) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1130534361910591562) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 891813892295540772) (lf 135805726941383) (lf 135805726941383)) (lf 1026906486007955484))) (node (node (node (lf 2483101701) (lf 981870487788011548) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 134700240912392) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 130854232637448) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2039929) (lf 8781623064364780814404) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 1008916274136809524) (lf 1695883) (lf 1695883)) (node (lf 837769598262853778) (lf 1130491477466808342) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120967257) (lf 828744804740546580) (lf 8120967257) (lf 8120967257)) (lf 3244315)) (node (node (lf 1261056275651919880) (lf 981884781439172662) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 860289795624386718) (lf 1130514568285077542) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1013431976446263456) (lf 7969759134248457289750) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3318163)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 675621309442588680) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 972878685722574886) (lf 136355080093896) (lf 136355080093896)) (lf 1035930177937129530))) (node (node (node (lf 188423) (lf 9150449846254446313516) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 138001863180296) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1071965570347876360) (lf 14966989007) (lf 14966989007)) (lf 9445854497302812229816)) (node (node (lf 1187981) (lf 1008926169741606964) (lf 1187981) (lf 1187981)) (node (lf 105015642841255) (lf 134705744887830) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 7969732111551181389844) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 102814874558611) (lf 112162668904506) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231119008) (lf 138001998348358) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 195719848542276) (lf 1044949472826228758) (lf 195719848542276) (lf 195719848542276)) (lf 3375473)) (node (node (lf 1008911880453079184) (lf 9150593979034708475980) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119311039013061) (lf 720658405899026440) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960527) (lf 7969876238833885413418) (lf 7449960527) (lf 7449960527)) (lf 123154362794070))) (node (node (node (lf 1269899) (lf 94565114232876) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 1130493675819008012) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 6124985642184786214924) (lf 123709085573321) (lf 123709085573321)) (lf 17249018081)) (node (node (lf 12013723795) (lf 8486340043499488362550) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1103472079396962336) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338135) (lf 7969849205141493235732) (lf 6510338135) (lf 6510338135)) (lf 3473723)) (node (node (lf 18143888187405) (lf 981886980462428218) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 134705745215550) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7969741125347505913888) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 8338730055520019054755) (lf 15033253984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 738678302235164680) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023669) (lf 127556637884486) (lf 2023669) (lf 2023669)) (lf 10469408796)))) (node (node (node (node (lf 1204359) (lf 10469687324) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 8486511200076538052698) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 101166478606344) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 1044943977952362558) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 102260353220660) (lf 253969) (lf 253969)) (node (lf 105564794618000) (lf 138001058529300) (lf 105564794618000) (lf 105564794618000)) (node (lf 65426780905495) (lf 882806691430170636) (lf 65426780905495) (lf 65426780905495)) (lf 3162383)) (node (node (lf 100066162565254) (lf 126456051843126) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691405495) (lf 1130511269615927332) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510288929) (lf 7969714098252183502870) (lf 6510288929) (lf 6510288929)) (lf 3195211)) (node (node (lf 4228112407) (lf 8486484164185122619456) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1130525566756962392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 7674737337554715590692) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9060401204))) (node (node (node (lf 4630618117) (lf 94563771777068) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 134700912082952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 999903577189629960) (lf 5436465227) (lf 5436465227)) (node (lf 25233924184) (lf 8191291226307494019142) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433759) (lf 704564) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 1130496975025029142) (lf 1499191) (lf 1499191)) (node (lf 15034163400) (lf 1044917586854330388) (lf 15034163400) (lf 15034163400)) (lf 3277089)) (node (node (lf 32437539397651) (lf 105565599039546) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926223028256) (lf 1130534359494672422) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 891813891356016662) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 6509830173) (lf 1035937872572366920) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453641) (lf 747678904554258440) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 7305793449980110340134) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 109960223178824))) (node (node (node (lf 1368199) (lf 112161729380396) (lf 1368199) (lf 1368199)) (node (lf 11611234469) (lf 138002668584968) (lf 11611234469) (lf 11611234469)) (node (lf 16040714443) (lf 999913472794427400) (lf 16040714443) (lf 16040714443)) (lf 2056379)) (node (node (lf 1712273) (lf 1117012562409111604) (lf 1712273) (lf 1712273)) (node (lf 7010591510958326464662) (lf 1130494776270176282) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331803290) (lf 7305658332095684329492) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522861)) (node (node (lf 6862900449933387776138) (lf 12482953274) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 134704671424600) (lf 5033746499) (lf 5033746499)) (node (lf 195719848296484) (lf 1071984264730230806) (lf 195719848296484) (lf 195719848296484)) (lf 3482023)) (node (node (lf 2886000675) (lf 15033172054) (lf 2886000675) (lf 2886000675)) (node (lf 8560262142083443769540) (lf 101165136265224) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040902830) (lf 127556101013566) (lf 16040902830) (lf 16040902830)) (lf 136348502523990))) (node (node (node (lf 42334217805837) (lf 981879283881033772) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1130507969470382092) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 7231790286609372577804) (lf 123709085524113) (lf 123709085524113)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 7527136373262611120182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 134702523744288) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195727) (lf 8191237155624174780436) (lf 123710025195727) (lf 123710025195727)) (lf 3309887)) (node (node (lf 88521223397525) (lf 1035930175990972474) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681079912863791333380) (lf 1130512371275055172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012120989734) (lf 936849888300892192) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408255)) (node (node (lf 6778429477) (lf 136354743648356) (lf 6778429477) (lf 6778429477)) (node (lf 120410416439491) (lf 891800691847462920) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007219) (lf 1071967774337515594) (lf 2007219) (lf 2007219)) (lf 1116978477548339228))))) (node (node (node (node (node (lf 286731) (lf 819740901202378780) (lf 286731) (lf 286731)) (node (lf 125355869642914) (lf 1026940568519524438) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982089117834) (lf 101166075904008) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056419) (lf 999917876880851032) (lf 2056419) (lf 2056419))) (node (node (lf 95118293082253) (lf 1116987273641803820) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 1130525561656688652) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 8191020978444014092300) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 10470203538) (lf 8486367065097252634678) (lf 10470203538) (lf 10470203538)) (node (lf 1126004372998078618) (lf 1130514567882424352) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926708908190) (lf 7674755343157132083220) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473729)) (node (node (lf 87971467575436) (lf 12885606464) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907571875973) (lf 1130517868967493702) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777095) (lf 1044942876427452448) (lf 131407277777095) (lf 131407277777095)) (lf 9060401163))) (node (node (node (lf 1597579) (lf 10469851164) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 1035947768177016922) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871693) (lf 107764488110088) (lf 130305886871693) (lf 130305886871693)) (node (lf 974903) (lf 7674755369545411149892) (lf 974903) (lf 974903))) (node (node (lf 1187979) (lf 981890277923356724) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1130517865612050452) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1071957875780075532) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 2214780937) (lf 1026920777310191670) (lf 2214780937) (lf 2214780937)) (node (lf 105015911309487) (lf 1130534359360454692) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025113761) (lf 7674584207470803320854) (lf 123710025113761) (lf 123710025113761)) (lf 3211601)) (node (node (lf 12819112095) (lf 918844282260521032) (lf 12819112095) (lf 12819112095)) (node (lf 127007486189767) (lf 134706148212846) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835916005) (lf 1071984265669754916) (lf 136904835916005) (lf 136904835916005)) (lf 12214951990))) (node (node (node (lf 13221601413) (lf 8264961094718503436332) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 137999849668616) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 972885277557686280) (lf 6375989323) (lf 6375989323)) (node (lf 136905775325369) (lf 1071984267951456326) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1140957193) (lf 868404) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 1130511268676403222) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 828750302298767380) (lf 1794139) (lf 1794139)) (lf 3375401)) (node (node (lf 85231410240267290920763402) (lf 9150449853951027707962) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575585) (lf 1130514568553513002) (lf 12953575585) (lf 12953575585)) (node (lf 15504023779) (lf 1071957876451164182) (lf 15504023779) (lf 15504023779)) (lf 3457383)) (node (node (lf 123708011454623) (lf 126457528238156) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933703852041) (lf 891794094777597960) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906480301) (lf 8191327237512327004198) (lf 15906480301) (lf 15906480301)) (lf 1138774))) (node (node (node (lf 4899086345) (lf 125355869110316) (lf 4899086345) (lf 4899086345)) (node (lf 11611185293) (lf 16846225416) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 1071975465952673800) (lf 1712209) (lf 1712209)) (lf 2007277)) (node (node (lf 3422740499) (lf 1117018059967332404) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 1130512368456482842) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794701) (lf 7969759133148945661972) (lf 794701) (lf 794701)) (lf 3506485)) (node (node (lf 1286173) (lf 12483117114) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 138004682702958) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 127555698114586) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375481)) (node (node (lf 12013838499) (lf 123159932829786) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874766045380) (lf 936831191234035720) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 3014766) (lf 972885284000301124) (lf 3014766) (lf 3014766)) (lf 1117015861950873696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150422815860589019164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1035951066443415638) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 127554354970632) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 1071978769453793374) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835717) (lf 981884780365135924) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 1130488178797658132) (lf 16040452263) (lf 16040452263)) (node (lf 119860928987282) (lf 6051225687487578062860) (lf 119860928987282) (lf 119860928987282)) (lf 3514795)) (node (node (lf 1237015) (lf 112162400469046) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 1130525562998865952) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338137) (lf 1044957169273520148) (lf 6510338137) (lf 6510338137)) (lf 3342661)) (node (node (lf 2214846491) (lf 126456722931776) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 1130517869235929162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 7010510435711887654948) (lf 128108608413863) (lf 128108608413863)) (lf 10470121500))) (node (node (node (lf 7158066364012550996100) (lf 1035913683047989276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 19864535048) (lf 137998104625160) (lf 19864535048) (lf 19864535048)) (node (lf 130305886822541) (lf 118759604551688) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 1044949475913236548) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 13422362676) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 138004279754772) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 6051207677487115059220) (lf 8120901719) (lf 8120901719)) (lf 3424537)) (node (node (lf 5972959253) (lf 8265123229802647207990) (lf 5972959253) (lf 5972959253)) (node (lf 864796144299327646) (lf 1130507971215212582) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 141302345441441) (lf 7674593214670058078230) (lf 141302345441441) (lf 141302345441441)) (lf 3424599)) (node (node (lf 14966579355) (lf 125357748158536) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278150) (lf 720652908340805640) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355080093924) (lf 891813892429758502) (lf 136355080093924) (lf 136355080093924)) (lf 918836587893719098))) (node (node (node (lf 882795696851353733) (lf 9150422824656682041388) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 837764100167843978) (lf 16845832200) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 972886377069330440) (lf 7449862223) (lf 7449862223)) (node (lf 136904835801273) (lf 1044957173300052048) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957257) (lf 125351037157428) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 1103500666028621846) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 828752501322055700) (lf 52232909840411) (lf 52232909840411)) (lf 3522857)) (node (node (lf 87421711769747) (lf 8265042167208377647162) (lf 87421711769747) (lf 87421711769747)) (node (lf 17248559289) (lf 1130534359763107882) (lf 17248559289) (lf 17248559289)) (node (lf 15504007331) (lf 1044942875756363798) (lf 15504007331) (lf 15504007331)) (lf 3457387)) (node (node (lf 123708011454609) (lf 112157300277324) (lf 123708011454609) (lf 123708011454609)) (node (lf 119311039013063) (lf 999880487445102600) (lf 119311039013063) (lf 119311039013063)) (node (lf 909419) (lf 891813892698193962) (lf 909419) (lf 909419)) (lf 868363))) (node (node (node (lf 352267) (lf 1008900880974135340) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 1130485979237498892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 5682263784414951669772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 210014640652350)) (node (node (lf 12013707411) (lf 837769592020877366) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 1130525562596212762) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 936849887495585812) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 15944730714125) (lf 8265123232001670463546) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1130517868430622782) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041038983332) (lf 7969732118148251156512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473785)) (node (node (lf 15235080355) (lf 136354072559706) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 1071939182068416520) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 936857586492899398) (lf 974899) (lf 974899)) (lf 94568469331996)))) (node (node (node (node (lf 1335429) (lf 8043681221830785957916) (lf 1335429) (lf 1335429)) (node (lf 6912663591) (lf 126450951569494) (lf 6912663591) (lf 6912663591)) (node (lf 44535388872717) (lf 972868784883023880) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 7969876249829001691198) (lf 2007269) (lf 2007269))) (node (node (lf 7527046280383705464964) (lf 900822184887795764) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564794618000) (lf 1103473178103300116) (lf 105564794618000) (lf 105564794618000)) (node (lf 52232641470535) (lf 1044925282898968588) (lf 52232641470535) (lf 52232641470535)) (lf 3244301)) (node (node (lf 819742003734659206) (lf 119858981978166) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341807) (lf 134702523777060) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018337) (lf 828750302432985110) (lf 53332690018337) (lf 53332690018337)) (lf 3293511)) (node (node (lf 2080595991) (lf 1008911876090413120) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 1130522267685158992) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 999900283352629284) (lf 131407143297191) (lf 131407143297191)) (lf 1116978478555529244))) (node (node (node (lf 4630585349) (lf 819749693805723692) (lf 4630585349) (lf 4630585349)) (node (lf 32438747488291) (lf 137998775795720) (lf 32438747488291) (lf 32438747488291)) (node (lf 1062962225558880396) (lf 882809985133166600) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206716307161176) (lf 1044957172494745668) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302663) (lf 1026930672914726964) (lf 1302663) (lf 1302663)) (node (lf 169328347856932) (lf 1103472078725873686) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120901705) (lf 7010438369321756573716) (lf 8120901705) (lf 8120901705)) (lf 3277083)) (node (node (lf 1261056276323024904) (lf 1026920777712959542) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1581121) (lf 1130517866820010022) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 8781415873493153955862) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375461)) (node (node (lf 8191210140627843104918) (lf 1008916274136924232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964805) (lf 693635708220506120) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080077512) (lf 999900283486847014) (lf 136355080077512) (lf 136355080077512)) (lf 102263910383674))) (node (node (node (lf 319495) (lf 7527172396562072010796) (lf 319495) (lf 319495)) (node (lf 164929764409380) (lf 134703462531080) (lf 164929764409380) (lf 164929764409380)) (node (lf 16040730831) (lf 972888576092618760) (lf 16040730831) (lf 16040730831)) (lf 9187586568371679461560)) (node (node (lf 14026940557) (lf 1026940568519524404) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 1130534358420930582) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 8191093040436098662420) (lf 120410684874907) (lf 120410684874907)) (lf 3391789)) (node (node (lf 120407060603027) (lf 8043699252721969889338) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 138002266783818) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 8191327228716233981974) (lf 195719848542244) (lf 195719848542244)) (lf 3408241)) (node (node (lf 1335331) (lf 1035940071595622476) (lf 1335331) (lf 1335331)) (node (lf 128107132035269) (lf 738672804676943880) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960495) (lf 882809992917844030) (lf 7449960495) (lf 7449960495)) (lf 123151745466379))) (node (node (node (lf 1400971) (lf 1116987273641639980) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1130494775330652172) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 6272559594774731063308) (lf 123709085556937) (lf 123709085556937)) (lf 17249018049)) (node (node (lf 14161207443) (lf 837769593363054646) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 1130493677161185312) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6376087639) (lf 7305793440084505690132) (lf 6376087639) (lf 6376087639)) (lf 3522875)) (node (node (lf 2214830101) (lf 9150566947541339553850) (lf 2214830101) (lf 2214830101)) (node (lf 55530236715075) (lf 138004280098878) (lf 55530236715075) (lf 55530236715075)) (node (lf 65427854647335) (lf 8781415878990712094752) (lf 65427854647335) (lf 65427854647335)) (lf 3416479)) (node (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 747685501624123400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 1071965575314260038) (lf 2056437) (lf 2056437)) (lf 85767678754844)))) (node (node (node (node (lf 1335431) (lf 119857237147676) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 1008926170412744794) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323595) (lf 882798990016725000) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147479) (lf 1044949475510583358) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 981886979388424244) (lf 385041) (lf 385041)) (node (lf 12886327440) (lf 1130507970007253012) (lf 12886327440) (lf 12886327440)) (node (lf 103367511432038939215151174) (lf 891813890684928012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211535)) (node (node (lf 819742003734659206) (lf 12214681654) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405487) (lf 1130512369127571492) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510223393) (lf 8191075027137100775446) (lf 6510223393) (lf 6510223393)) (lf 3244363)) (node (node (lf 6375596055) (lf 981890278997311552) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 134705745428568) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 7969885242734605287460) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 123154362794036))) (node (node (node (lf 2483200005) (lf 981879282806980652) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 137999446966280) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 127556100014088) (lf 5436465223) (lf 5436465223)) (node (lf 141303956300009) (lf 1044949476047454278) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1695903) (lf 14630469684) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 134702523662358) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644833497) (lf 6051225691885624573972) (lf 16644833497) (lf 16644833497)) (lf 3211559)) (node (node (lf 50029725442067) (lf 864793388808405050) (lf 50029725442067) (lf 50029725442067)) (node (lf 21475368992) (lf 138001058709546) (lf 21475368992) (lf 21475368992)) (node (lf 6913040483) (lf 936849887629803542) (lf 6913040483) (lf 6913040483)) (lf 3539301)) (node (node (lf 6510092321) (lf 13690912844) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964745) (lf 765693303332175880) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545428901930) (lf 7674728331454972461094) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1008916276754251848))) (node (node (node (lf 1630343) (lf 9150503889449974857772) (lf 1630343) (lf 1630343)) (node (lf 11611234445) (lf 134704670638088) (lf 11611234445) (lf 11611234445)) (node (lf 14966972615) (lf 127557308121096) (lf 14966972615) (lf 14966972615)) (lf 2105595)) (node (node (lf 1204243) (lf 1026943867054456884) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1130496975293464602) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 7674593213570546450452) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375413)) (node (node (lf 8043492070650799079562) (lf 119859250413626) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 138003608961118) (lf 5570617411) (lf 5570617411)) (node (lf 128108474425541) (lf 6051252716781923729434) (lf 128108474425541) (lf 128108474425541)) (lf 3539313)) (node (node (lf 3422871587) (lf 15301640278) (lf 3422871587) (lf 3422871587)) (node (lf 972891882211819716) (lf 855766396733407240) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040706222) (lf 1071961177267748926) (lf 16040706222) (lf 16040706222)) (lf 119856096428122))) (node (node (node (lf 80999653353768227677749252) (lf 9150566939844758159404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433771) (lf 1130511268005314572) (lf 1433771) (lf 1433771)) (node (lf 1008921229322191048) (lf 7305577262904345001996) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3195139)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 138001058627616) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195679) (lf 7674737328758622568468) (lf 123710025195679) (lf 123710025195679)) (lf 3350935)) (node (node (lf 88521223397517) (lf 1116994970223198266) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342723) (lf 1130522266879852612) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777123) (lf 972878685319921696) (lf 131407277777123) (lf 131407277777123)) (lf 3441023)) (node (node (lf 55528894341157) (lf 15435907174) (lf 55528894341157) (lf 55528894341157)) (node (lf 8043708269824413548682) (lf 972865486348091400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056439) (lf 972891881070067792) (lf 2056439) (lf 2056439)) (lf 7084369465202851627036))))))
set_option maxRecDepth 524288 in
private def p32147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x285475988aa942b28545a88ef5035a2b8250ac3411f3e0d3450a8b0091a701d432d865d02ca234c0b04a15824e294a469c029002a03b4102826703151bce31382a91f56234c17c86ef0de61bdc3bd876d0e161b7c3768783056e0b140fe8217142a28643384a158dd617dc3038661142a3ea432d8a2709ee285a50ac65b144613dc50a4fa98b4e15a2469c8d30dd63ea43be48d38cb6236c27b88d29f57189c31c87691f531ddc3788f849f4b0f442404eb79f4a0aa475b4a198cb628a427b8a189f4f196c49a84f712553e9644a82a71d6d3e8e095812514651dae3b6876a9f431a940524f9f95c63b7c5614f9d95823e6e76f8ae09f3304845708f7315393e5e15382b89f2b101c5b64f9195ba2b8c30585ff0cba2acc17382c11f2223da7c9c34115c13e4618a831112113ade17c83391d6e1bba7c7c62509ea19c27c6c2a7056d3e2e5b6844916f53e1e03a865d1f0d3e260d683349f0f093c1268029017a3b1a76fc1ab1dbd060603a865b0cba03b40c081629f0b0aa418a82f89e17034c7854f83824e048c5498f0314d93e061488f7f88ae177a3bcc77b0ef23b027becadf0b722ba2739ce7314753dee23185de9ef3115c0614f6f9ede0cd27bbc65d03620b3c19a4f758522177a7b9c0ed1ddd3b6e05580b11db53dc67b88f7314da05a45384f7382ea05ac5474f7195262b640b78a729dcf016c0d88ee69edf02fc2ef4f6d854e3aca7a6cf4d1566063c55a46c3831a2bec0c7819115be3b7c55e45d980ae1a8c36180a50bb2086277ec23d014a3bf43684f6b836a142a7b4c65b168e3a745a24f678cb6100c7a98409006602027b2c1dd0aea08627b1c7650d813d8655e8a990246292a7afc1b1059e3d7602d811c9eb7196c52d8e9d14b13d662dc8b349e2b01540528f1502253ace15b8eb305f13d5e06d852d03a93d5605f83349ea7196c03c8e9d08062a042108b869ea30adc7a7cebf0c713d360c8819715b13c6e32d8ae11e362d7a7a5c49314153c6e78d8ef88dc31b8415b4f498cba182c2ff81a71de20b8c19a4f47966a15d45c24f458eea1a527a1c65b15ba2ba42ba8e9d15cd3d0672e87369e7f2e1c79b8b989ddb17cc77687369e7b01140494f3b8d7e3ce63ba86d09e6f117c7904f35831e05ac05280811e671a743b986929e6319742e7897c9d0f11447434f2f889211345c246898e32029434486a69e5b1a840524f2b8eca1c4a794c05700b22cca793c1d704a13a1e039865b1d0d3c961ae8f2389360e82790c65b0a153c7e2ba839c9e3b00a41284f1b839a141a78cc5b906ba133c1fb4edf80ea3b7a78bce9d17151aa63b286a89e2b1aa43b286a09e27065c0cd8ad29e2316e45654f0f80da01bc56f4f0d808a0812785c07303063b6a35bc7530d6d2c7658e8a4307722c7a784c57107413c1e32e83411e0b0b341964f0382fe3be2775cefb16263bac0d88ad7024e29a2775c2830cba3bac1984f018eea1aca341c45b0a1519f621f80590336029434e86a10cfa1a0c392871308de13c41cd4eff8d663bf63ba869e9df7069c32e8283068e0cc277cc65d0cb63bde03a81609dbb3b740b5807315113bd632e8ef385060cd276ac60b0bfe016c02e82e31da93bc632e81a706860cc2777c1ad1d8d1aae35587530d853bb63bd87609dd70d045b3420d80ee0832743c42108051b1603c8e868d0f1a1c3624ee98efa1d2e3bb874a9dcf0b3c08b4ee585063b8e06a829a9dc31b1405286870d493b7e32e865b1dbd0836144824c840f081c00b820c9dbf03cc0b24edd82ce05a40b58ab115123b6e02180929db3196c22584471daf2e3474e8b949dab197405b80b906693b4e02e828d1da3078c1104ecf8f021d6e2f3868d8d1a1d6a766c4ef0a713b2e02f836307593b2600c802d04093b1e32e865b1d8b01d40b24e5f88be142a197c61b1cbd0cb619780bd06593b0e05f83309d673acc37741ef83da07bc30946918d221de2760c61b0ce13afe3b48ebd8eee1b82348c6910ece18ea75dc62f0c2a19dc17486549d733a340174eb78d221c02375c6270ce11b8e3bd86ea8d171b8c19d868b0e093ad63bc8eb38ef61b7a3b1c111058d1ac63b185f28d1f1a3c3584eb180d212b45f44eaf839a14ea395c77b0e553ab632e830706120ac41254eab8eda1b8a754c02900561542753c0890396061a752c1c90112061a124c28904913a8e143824a890b19b42f287790ef61d5223fc47f015e1212750c01500560e3274fc307061601dc0f28289049539d61b58e749d3b01e422c836b080d3a6e081802904110c2e32e830a9d330eec6294e9780be0ea238ac7151d2b1d4c3554e9380be11641d58e918b02162c3094e8f816a02ec0174e8d83ce07a43094e8b80be11641d44e8980f2298c743c45b080d3a1632784c49d0703c42474e818c5a195a085c02b021539fe07581048cb3185432c4e7d8a4e11542414e7b81b239e61a6829e9cef0a142f04e7580f211641ff45318a6219a2739ca5b099e298a737c07906ca39ba282c45300be0f241b183aa8a03141405f85009ce306a429384550a0d39be20e845107fd39b631084b50c7539ae2e386090bf619a2734c28b0499399e31c85571ccb1da439cc7770e71398e2e386689cc311d423e80c29cbf18e433787671cbb1dec3bc4e5b81f6057a72cc6210c75395e31d85ef056d39560f582870451) (ReplayFast.packedGroup 6 0xcdc7e3501b83ba0bd480cc2530475405e57781a915b1405629683cf090523be32e84f711dd402e18988eea0070c4c8015009817a02fc804900aa01b196c32e8903062a2502804c12715f206a459c80bd021e3d247e1c66b165d3e4e1b1838c9e130bd418d4a93817e02f42ef47d780661f5a49bc5710bc51f5e0b5807e842b2d3c7e98b268303068c10a8937201a24dc0d181af017e02f47ea90150fae40240c047d78cbe01bc035807115f629e45a38f691d0e126c29c8b490a321f5a0c0cfd5126e068c0c0812715f5060649b81a3035a3b7c0c680b100a6196c32e8f091f26049c5808181152609d401980ed014a058c34e81670ee61a4c03f825304aa3f0c57b4f09818e3c220c0ca7303022a4a784c13b142a068c05f80bd019a033c5848a731d0e3c245834fc383c63f0c1025015926e068c0d79013824e2c3a808c0bf017a11142248b8b174a165e2cb85e2a01f16e45c8500d824e2be2805c5df1679402622785df1db13ea613e8b4e9e1316e47d44b1d817e02c4029865b16423a742038b1f06ae0d9424d8b1d073508a605f80bd016e02c432d8b6d1d3a101c5b5802d06ae126c7848228a00f0ee41ce4ffb8ae2088a49bcedf035e2b4c0d68ac3017e02f449b4f23866e0a7a78dc0bf017a16242f14215834606bc0d68edf031a02fc05e8053042a3c8c55a8ac315a6033413c8ff91ff6029435087650d8208ac55c8fd3157a077410c85710bc63c6a802c44f1db1400e32d865d062223c27fbcb071d3a2c12791cf231fed3eee3358b4e9f0f2bec7e98af69da302ac05e80cd018e2bdc7688a729e47068c0d780bf017a049c7dd4215827628540d181af035a063405f80bd0162014c32d8f8705822c045b9822b042a085c0668b1b1fa62d0403785df16f6113c2dc80a516da1a8474e84070eca2dac1ab87131e453ff605e829e9f0f3b7c0d78ad31ff206b4561827903462ad4066813b142a063405f80bd0162014c32d865d1ff6029434e87730d263ff453780331f262a34076816302ce020403f840904a6100c7c38acb157a16e44845001866e3ffe12982969ffb3b7c0d18ab5030204b45464ffb80de01ac55e8fe314dd3fe632d844708962b2c74e8ac89fef06b40d18735824e2c0237ec0c5019a031c56c8a71069a099c15046d58e6a1b5208dc60b0bfe04b40938a9d158203ac02d8119023606c416f46a583ba1a9418d82f50cd63f7c57946a58df21bf43b287350d821a9410c80a50ae2113c73b8ed89fdf3fbc5794fd383ca3f4a7fac27f0bbd3fce02d811a9fe3016c0d981189fdf0bd45a74fed8202226a35cc19900da1ae27f4c05b01d63fa2386c7650e193b9e0758ee69fd7016c7f4c1a502313f9e37f87189fcb0d0414f4fe380e6197412f824c9fc303ac0844fdf850a177a73fc1831cfd1ae618d81470dfa1cd435c4ebf91563afc7c64fdd9e6602927edc04504c607941024fd98d3e029277fc2f5014a3bfc0a34fd7869a0bc2782c65d1e093f5603b8faa9fa7197403b825d049d3e4e0918f9295a30d041734a1195a228427e8c2f5028d3f3e17a823a9f9303647e44fcd80ba22527e5c28306613f2676f860b0bfe3bec7d782e69f8f02f45474fc180de08ea50ac5f70a2e285476f860b0bfe3bec7e082e08dc31ddc3704fc59d8e03b40c54fc380ea196c32e8015009201140b181650346062a7e0c2e701b20d347d74fbf86220ce27dec27f04a13eae32e8faa9f071c2431e870b0ee1285628b8f83035a06bc05f80bd142a2c047ddcb0f0cd63ea62ef8b12942b06b405e8127142a3e7a7c1c1610a2d1bc63bb86f082c301d432d865d02c23b1c076818b00f63b7c7c18a8d1f2704b455a4a8f81560a7a28bca3b0a2e3e4c28b85f70c1617fc5478ab305c20d340938ad89f230a9c15c86e90e161dc44554a8f9f522a3c02d80eb1f2202f408c4f918a2e3ea454780eb0bee182c2ff8fbb05be2b741a6822b15b60124081818712f3035476845178bee145c4bc8f911f76182c2ff82df15e2193c1784fbb8bee0b445704f9192f22acc7c8812705022b647dcc0d9053d3ede3948aed8dfe1a6a4bcc65d1df60a0c56c83310362049c55945178a2e25e21d4c05f08a60d8c1d4451795da197c32e8efb05062b6419881b1036a2acc57785370a2d25e67d48a8f15c625e47d78add1f2208ac0758adb1f6b0124084497995da197c32e80dd01b22bac56c853b0a4225e418889a29f67035413382969f6303647d7c281053d3cf603980d504ce3cf27d6c76b0e093ea65708a3b1f520bc40988af10c9e2bb27d4cfa914753eae0f5828704a13ea6570812d069a2b627d3c8c70de7040441345f78de617dc18a891e9f3b143428046858daa003c39a8684942b3b7c50a4f9995a63c6e3358ad69da3099c14d4eb785020882586c6e50d9b1d743664ad195a22ad40998a3695a304ac0948a3e94232b44586812714c1145e249851714213ace02d80eb023528661428f7e942b02fc0d78ad3126f19ac484c5df15ad22561408ed08bef17dc379c65d12cd1bbe32e8341065917de2fb8eb70de61bbc1a089088ddf17dc75b86f3121219747ce8ae11f3206b47d38aff066a030478d45f796a21bcc44a8f9f0de617dc3038661054e0be4377877b0dbe1d9c15b82b903ee07f449b8569115624e4327812516e122ae30d86388de73adc15486f303ee)) (q (ReplayFast.packedGroup 6 0x29435187530df602ac05e80b703ae3f545a1831b84420af4791831aa07302ac81bc0bd053540d60c080011faa3c3c803818d00a62a4c5a180a50d461d4c37d86a10eca1c4c05580bd016e0e742b89033844e0a5c15e83370635400602980a50d461d4c37d86a10eca1c4c34f87750da20ee41ac839d0ae2088c11381d7057a08ec800831aa063005c111502f95a62aac54380e502de051a816c0011faa0604815ca1520533df457950278b720fda80bc0011faa405a810c0011faa407657d866b1696405e0d99009824e2af27d4c1a9170319ac5a54b4384ea3ea2559d007152606040008fd51e1e063405f80bd016e02c4029865b07d2100c203841d1d0e10245598b4f168609f457080a495670064015802d200e2a4c0c080011faa3c3c0c680bd016e014c13a80a515662b843358b8295c31a843b2871306ae00b402983b91ff60e72559c18100023f547879007031a014c13a80a50d421d9438980bd016e2acc0d48ffb15c12ace0c080011faa3c3c803818d00a609d4052869d0ee61a4c0c38ab3160629cc01b8081020a3dc2559c275200e06040008fd51e1e014c55981b315de2e048048a86956709d4803818100023f547878053024e2b1c5378ab3201300dc79a5007952611342258ba5035206cc7fccb13024e2b5a7fbc0530cb60e741ae850115c13f0e2038b469f2b407c5b981a7161d3d267838ac09e5f16e479743ef84ea0bd4005800d029a0fbc12046a588921a92570c0bf0162014c32d8b911d3a101c5c5835706ca2b82352c65b0d4a113c7a44f6781ca13940a34f49889a06a47684f439d3a2e42797c4cd12e91bf627583f48453063437e80a50d421d94389865b16da08a474e82bd16d6126c78a4f1f80023f545a081811e1e02fc05880530cb600d40ed800f047a0d5c2dc8f949e2f3cbc5c6844517293b665b981b315852cc634e80a492133a1c5b64001817e02f42ef80008f430bd44b746fd8cb6111c2258b6d0bb33a745b540018bb206c4000806380c609ec13e8b2e80c72cf413c8b7a80031e842ec81a503621bf405e80b10cba018c59e8b1316f62e940008b4f04a207941158b2680030604579806d031a014c76c80a50d3e1dd436886b3017e02ac058865b05ea077411d82531dba051c0a5800b0002133c5ca8e9d0806101c5c6840906ca3cd45c18a8907723a1c33e8b9a80c71e842ec81b10dfa060432d806316722dcc577890916960bd45988449089a3b4678b8b90966324245a581dd03022bbc036818d017e02c4029865b014a1a7c35087750eca1b4438982410b722e4474e840717160d5c1b2857515c3401c5c04909817a02c432e825111df07941158b2280c7113c3d08181031a02fc05880530cb6018c50a8add11de3c3c56f8f7d014a16e474e84070d423d0c573835706ca1d945728713200d23be0c087d79fa608ac56d40638bb2069403187d715f208ac7c347d78f42018c2ec81b11f86113c0c6805300da029434e87730d2602f4058865d02da09347f18fd304a608ac3eb8a7482db19ac5a04063889e1e840c6805300da029435087650e261a7c3ba871d0d661a743b986930bb206940d880bf0162196c0b68e9d0806101c204835711de0d942338e8712122b840318a8102d63d9a570c06d166229dc01b816b0101018e03680530aea0e7403183b91e6a29fa484c05315f22c145818575200d23be05880bf0cb617640d881a5089e0634029806d014a1a7c3ba86b30e3a05b420383571d3a1a843b2871311de2be45848b05077a3c7a477c5d9034a02c432d80bf0362113c0c6805300da029434f87750d661c740b6840308123a7434e87730e4a19ac5b78b6b0a320ef4237416d80da113c0c686f90cd62db426785b902d91be632d865d0df22c023ffc5b912e91e862ec81a503621bf40c080bd0cb6197406680c7019e2b645808b0f162629cc5848fe31d0e2bec37ccb0705ea16e426789748bb3176405e80b10cba2aec37c8abd04a207941158ab88df3176405f80bd1212176455d82730dfa2b4c7fc8181156601b40c680bd00a61be456584cf0b7219ac5618f49156a0334052869f0eea1acc38e816d87ee002c0b681488df31be40c08ab300da063405f80b100a6196c74e8407159200ac00c835706ca15d4563803707720e7438887130eea1d9433f86a1001e029407180cd018e2a3455a8a6f0306041237ec5d90302182c2ff865d036a06cc1738ac315662aec1158ab91fa62af417a8a9315ae1bf410b85d311ed1bf62ec81b315762a4c0c08ab3036a2b0c1158ab91fa62af417a86f900da09e40d48ab5019a063402986fd15ae196c30385ff0cba09044be86d10b4a1dd474e869f1596112405246fd8366176454985cf15ad1be605e80b10cba075c0ee82511579176630585ff021e049c804901d20420c3417385d88d4b196c224844d1fed176616082790302063405f80530456176456c901715c22b6c1a68fd30dfa1e843528ade8bb308ac1608279031a02fc05e805300da1ffc7688f8703ba0bd418d86f90df61d943a986c10bb2086449b8b128fff08ac16081a90ffe3f1c1a68b5e8fff23bc17a8b19069a40340a084f30ffe07144824b19967e3f4c58c48ef8cb6197447788f0a043049c8108b0116a240961a68fc6a04716e45a05021817a043c0938f49015602f47f28afea03f06a40da8b00a03b) (ReplayFast.packedGroup 6 0x2e5c74e85971e3e049c3524f1f95ae11245654b9783662e5a788cf1104ea09dc5b5859716f53c467ea8b41168a165c5a14ae189ca2a340d981b5027a06040008fd51e1e063405f80bd00a6196c052869f0eea1acc3688f1f1d3a165c7918ae1028e002407282411e222b5a570ca8d1e4606d427782f515c22c02791c0011faa405c57d4f1f95922d145b580e51fa11a963528b129e331d943404ed996863b6276dc167160a05a40b58aa315023cf476d9019163d2a365468f1920262b4a78cca8d0cb6133c5cb8e9d1daf2c1c0938aca972f04f4550cb05024e2b22546c001027a2b1c7ea81b703023c3c0c680530cb606c418d82f504ea0294550869f0eea1acc3688a93028e00241208a8d17162e9474e900e951b04f45464ac7817e02f432d85df200a2e2c8088f429543059c0008fd5027a06dc0d8831b04ea0bd40c08f0f031a014c32d80a50d3e1dd43688a9315422e2c5d28b0f1d3a05a40b58b9115562a1c2dc8edb04a608fa550c31b151b133c33588958cb63b5a18dc65b16d62dcc74e84cf16d906de7b484cf169504f60c080011faa3c3c0c680531526401c09e8af315be2a8413b80a4827b0c6c54980011faa196c32e8a8d027a2b1c4ba81b7036a2d045bd8895158316e45b641b78cb62a3409e865d158e25d45608a93030206dc2e78eea958f2b0418d8ac7036a407c0938ac2958f2a345609007152606040008fd51e1e06340298ac7172e029258ec0e515792b1e5638a8d95820c6c54980011faa196c0dc81a71f2a2d045bd88951586126c5b685b9099e282a09ec13d15820c6c8038a93030200047ea8f0f031a014c58e8f1f014a3c6432d81b7151a3baa78fcac1063606040008fd51e1e063434f87750d6605240728f4915852c76560831b200e2a4c0c080011faa3c3c0c68053163a02945cb8f19836a3b665a0827716f52e5e0008fd5030206dc7758277164f402457d4b1d86362b1c27781b5203e2b860938ed8958f2b040008181036e3c1c57f81271582401c00080bf017a02dc058865b15a6133c565840715c20d945634ac18636401c549818100023f54787818d00a6043c0d88ed916822dec13b80a50d3e1dd438e88951e322db244ac18100023f547879007031a014c18d8a9316f62d0413b80a5017e02f405b80b10cb608a62038ae106ca2da209ec31b152606040008fd51e1e014c32d8141027a22540dc81a5034e3e545618b4116f6126c13b8a0b0b7208a2546c277157a2d2c24d85d71415225644a81b100023c1c53fcaff024e2b0244ac1670636401c549818100023f54787818d00a62d045bd8b0104ee05a40b580a5153e29f434f8f3d1db61dd458d82530cfe1b4478f431ba00e2a4c0c080011faa3c3c0c680bd016e014c1868b43014a1a7c3ba86b30da22a8418d81a503522acc53f8b1d028e2b9400480e301ca08ec5468253112a3c2c55c825514dd2c760008fd503023fbc17a8fa895673c3c559814d01ca3e62559cfef05ea2e0253fc167030200047ea8f0f200e06340298a9316860294550831b0352069455986a10eca1c4c34f87750da21acc0a08ae514fe2c9c7918b971ee2094c11d8b1d03b62ae27b8c0bf015602c432d86610126026400c8047080e10c2791cf3d172f40bc3358a88964f01ec0b7902f0cd62ac253fc0b7017a02ac0c6800103023f54787900715262d0c02980a515420c6c0d281a915ca400455986a10eca1c4c34f87750da20c3405f80b10cb6198444a8b97204240fc81d8b1d04a63b6c53f8f2308692c760c080011faa3c3c11d823f03b62c9c59185b916392e5e05b80bd00022a4c18681811faa3c3c803818d00a62d0c0528aa10636069444a80ab0cc201ec1378b97038e0a5a5cbc0b7017a0004549830d03023f547879007031a014c5a180a515420c6c0d288950cc201ec1378ab31ee20ecc1df83bd097a2e5a7b8c18100023f547879007031a014c5498b43014a1a8c3a986fb0d421d9438980ab017a02dc8198571073e13dc7fb4ae597022d3a44ac60b0bfe225473d82e09543401c5498001030202fc05e80b70162196c816840715c20d94572431b80023f54549831b203a2d3a18dc31b030200047ea8f0f200e06340298a931686029434f87750da21acc05580bd05ea051c004823b04a60a6a18dc18100023f547879007031a014c5498b43014a1a7c3ba86d10d6602ac05e80b70162059c272831b1ee240d417a9001029a0024071823b1542094c0238092a06b2bec0b48a98863713940b38ab3030200047ea8f0f200e06340298a931686029435187530df61a7c3ba86d10d6602ac058904305ea0c6c0a6903d00160024810823b04a6024c81a83bd1509410e0b38ab3030200047ea8f0f200e06340298a931686029434e87730e4a02ac0588b4915f60ef40b58a790086025420481bd08dd4106204846ea07f2af45378ab91db640660ed9018a07b05ac57d8af703b6095411d503b817e02ac058865b0806025454184cf150d40860008fd515262d0c80381811e1e063405580bd016e012c0218a79200229fa791c365080d0c6e0008fd51686063405580bd016e078c18d4ab380023f545498ab3169e3ea48104ab395262acc816818100023f547879007031a014c5a180a50d3e1dd436882f51e4608ec12990389e472a4c559902d05ea06040008fd51e1e401c0c680531686))) (q (q (ReplayFast.packedGroup 6 0x1c4c34f87750da21acc34e87730e4a016c00080b5015e11845c283bd0e6a08ec18d814701be046239ac05303ae00340ee839d1ff62cd218dc1670cc2094c18d80930132011c218431b971e1104541807d09e611ba0dbc4cf027a2b845608f68827b19745a380771f5604f20a2c145036e1cd4148831b16e51cd6569831b16e6049c5878ef116bd06de14281b68dfb008406141b795ee06dc26781451e922db41488127160e3bc45ab41b7899e196c32e82f5036e007c00d8021017202ec1288fc2828b051418d8b73052219f67bb8b5e8637197417a8b4b00ee3eac145823784a223bc59c414580b606dc0a2831b05222c720a2c05b036e133c0a28141028601b4029865b08961bf433e846708ae3e0439a8b6d018e00cc03c8403080e10241ab80810d2e1a543b287750d021a7c0078237014919f6267805b036e196c33086f900f21174201840708120d5c1b2843900f62c7413882910cfa1cd258ec4cf0df22bde22e85de8df32db414886f88dfb1bf422b8ac71eea2d0237ec05b0002196c33086fd00f211742018ae1080e2d041b282910d4b1a9421c46fd968e2db414486f99eee2d5a0dbc4cf0cba0bd437c81b700ee3eac145825103ca1bf4570c65d00ee0a2c128802d0cb6117420346fd813e2cd237cc2f5099e05040a1806d0002014c32d844b15c21bf423380db08ae2b1c5a386f900f2100c06380330186102404082711fb91bf626780010cb619840c0807908ba100c203840906ae0d9421c86fd01a619f4061828b16912b8622584cf00da014c32d8ac108ce115c5638b4715f61be403c8403019a00cc2048f3504e2177a563c4571fe92b0626780010cb6198432e818100f211742018407081200b41ab8365087201ec37e867d0df20a2c128467d80da033c1de867c8dfb09c4352c0d50185060632e8b4700ee3eac145813d84a22cd40f2809f84562c82000c0bd017e060409e80c7019e00045388aeb1d0e177c8164001827a033c06380bf017a196c32e86a5034e06a404f8f530dfa177c0008ac116e62e445d282f50ffd2b0600086fd027a031c06780bf013e3d4c35281a70cb61974563897515c219ac5604ae18dfa197432d8ac7017a02fc09e80cf0bbe1a940d28ad7173625ac24984f5174214b44b74ac7800202f405f813d019e027c2ef86fd018e3d4c35281a7034a196c17a8ac316f62db42dc8ac71e962dc2563c6a5034e02fc09e80cf013e000417a8b6f158e2daa000c0bd017e00042ef86a50352069c7ea8f668dfb04f406380cf017e027c7a986a50352069c05e831b0bbe2b84342809f0d4a06a409e80c7019e069437e84cf17162bdc0958b9c95ef04f406781a9173202fc563c0ab2029027e35281a9034e069409e80cf018e00047ea865b0cba2a4c04f8f6715ee0bd44ba896b160616e4563890896072e9424d8ad695ef196c5b98ac316f62dbc53e849b1d0e2b04505409f95261a940d481a7027a033c0638735158e027c4844ac794de19ac55aca871d0e2e62537ca891d0e2e6a484cb950d0b19ac5c8409f80023f5409e80c7019e1a940d486f9034e1cd417a81a50dfa0394549809f03023c3c05e835d099e2e9454385b90d0a2c8c79e81c31f651cd65b98b6f14fa133c48446fd9e9229bc7438acc8df32d2c53c8b49099e3a1c5a346a5827a033400086a51e0e2bfa352c13d019a031c53980cf16123a1c58380011faa2bec5498b130b72196c32e8b010d4a0bd41ad897516060fac215895a8d4b04f406680c714e6033c5848e87160e00047ea8afb15262c4c2dc809f03023c3c58086f905ea2c3c0d98ab501ca1a1457b81e304ce3c32342c053006a076c3428240827b00040c080bf017a196c09e86a515ce3a742cb902c8d4b04f40c080011faa3c3c0c680bf017a014c3528735034a069c0d48f11158e029434f87750d661b4438e8f1f0b2e1bf40a48fa916391bf632d8f1f1d3a3d9c5cb8fd101ca053417a8b6d0b721bf25cbcad7172e2dea78fcac9168a2dac5cbc0e505ea053239ac6a5027a06040008fd51e1e063405f80bd00a6196c32e8f95036a06cc7888a930e6a2e5c74e8f231f521acc3ba869f1e3e02927d4c1490296039417a8ac28e6b2a4c7ca81b3036a1a9409e80bf0cb619747d487351db63a7478fcf1f1f160bd44ba85d5024e2c4a76dcb8d160a3c5c221816b1ea51cd67d48a93017a02fc000813d1f2a06d478881b30d4a06047ea8f0f031a02ac029865b014a1a7c3ba86b30da21c7476e8edb1d3a3f44072814d05ea1cd27e8cac315960fbc8134edb96d60bd476d4fa99e463e560008fd51f2a2a4c05e80bf027a3c4477582771f333c1c59f4f959526000409e8ac70d4a06047ea8f0f031a014c0528f951e0e06c453f4f958d3e1dd438e86d10d663c3c0c6865b1f2a052c0a4800b1ece0bd45b58b7b1d3a409c5b64f95831a02ac058865b02ce3d9c76e8f9516d62c0474e816902d62db454f8a7d0b72010c1fa840901293e5632d865d05ea3b6c4ba8e9d1ee319ac8074edd96262dec76e82f504a60534004823a9ecf2b945a046a78d4e0292352c13d030200047ea8f0f031a02fc05e80530cb61a940d281a703520c6c78881b7158e0bd4052869f0eea1acc5498a8d1d3a3d9c7a4cad3099e2b2a570cba5099e2252546cb8d0cd62e2a352c13d000202fc05e865b151a06d40d98f1115c2) (ReplayFast.packedGroup 6 0x256606a8faa8d87196c7388efb16dd1a5632d868380f2101a0a0ced5018504fe00080c10cba08fc09e845f16aa0004060865d047e04f422a813f16de0cc41a08b5a827f04fc09e845b018208fc000865d099a2db419a8efb05b23b5a09fc23f027a04fc22d80c1000219740a0868316da0cc41a08b568d0704f423185ff08be181c2d2823f12da0304000865d0b7225f42ba8ac0828308fc09e846312da04fc13b845b08760304036800100a619740a180a50d421d9438986c116be07742ba81b704322c8c5b6413f847e04fc7ea8f99168104fe11f813d08c625b422d845f08aa10ec03680530c0e17fc2d281411ef61a0c09f8f0d16822ca477d827b1ea61b0c344413f847e29f409f8efb031e29ca341c66100f6103c21a865d12b6174c4ac4141847e04f421d80c100da000432e814302821a54341813f1e1a2d041988341167d04fe11f813d08c625b422d843b14f204fc53b4695847e04f4231896d08b610ec5a38b35027f09ec09f46838066103c04086950eea1c9c5ce423f827a000432d823f019a033c3418a6f1ce23cdc5824ab5858216e447b4a6f89de3cfa4a8c45508be2e1a341c13d047e033406380cf1f5201cc7ce82f5018a000432d86070bfe19741ca8b7f0a0e3eac7ef8ab514de1694743840316122cdc21285250aea1a0c1ef89509f57017414080c296ff04f422d8b7e9f53196c5428e7114e52ad61ca865b0c0e17fc32e8fdf0b4a2ad47388b0716262be42dc8f12956b2e3c5cd85b915693e7632d8f1f1ce22bec7868a729e3f2a147868b4896ff08fc067813d08aa13345c74ab5872a181c2ff865d1e3e2cda341c3bf07722dfa11fc65b027a0004341823e8d4b0f0c237459780f2196c20383650042100c330828115c21a9211fc13d0002196c11f843b0a150fae1478596847f04f4000865b047e0faa53ac19900da2ad239ac45f08c62e3211fc13d0002196c2858a7504ea01b40cc8053014a1a7c3ba86d1099a08fc02e86a10eca1c4c17a813d018211545c783bd0e6a08ec1298f95815e030414d423f847e172c1ca8a7505ea181c2ff85a5099a3dee7a38f309ed3118c7a4c28f0bbd08fe09e8f69050208fc7bd8b94847f017453a827500da066402980a50d421d94389869f0eea1b4434e87730e4a0bd409e80010cb619747a481b7173a15c420483ed081e40c43db823f0a16094c0578463012e2a227b4c13d1ed22e547bbc4631fbd3da653a827500da066402980a50d3e1dd4368869d0ee61c9417a813d1e92000432d8b9d07da090428581dd08c62cf27a4c0010cb6142c791c45508c62e6a5cec65b077a3e742374a75827a29d432d80010d0529d609e8001173a3c8c7a4827d033204f4036800100a6196c05286a10eca1c4c53a8fd5168e3da4590cb211e4300047904b219faa11545a485d1036d29d67a4827d033204f409f8f7487d7133472f8b84827f01dc0368053014a04f4000865d04fe3f4c786824d04a2094c0eb813f1e6e2e1434f87750cfe1a743b9869300da014c58f8a81006a0faa09fc06d00a6029434f87750cfe1a743b9869314ea00d41158b3514ee0d7409f4a758d3e1dd433f869d0ee61a4c0368053164229d41ae8033027f04fc03f4f7584fa01b40cc8053014a1a843b287130002196c5a38b291ea63da672f8b449ea7000432d8575036e2d247a5c4550a153d2609e8b9d04293c8e79b8f16842b2d3c03b8fab167a08ac10a4ac79e462e145a2843d158e2e1a791c445087e2d1c5638b8e973b196c00084630a152ad607284cb85823c5209ec13d09962e7479187b50df22dca3dacab500da066417a87b4956b031c0678ab48f6b196c74e8ba51716113413b8053014a1a843b287130d821ed402e869f0eea1b44000828115c22e647a482370ae2088c0eb85d304813d2613b800d0b9e09023dacba504ee2e2c00080530c0e17fc32e8b390b4a07742ba82190f6a0af4160811d15a53c8e2658b9d169601e413f81449e3f1694789c57512f93c3613f8fe2973b132c2668b908df3000432e82830df20cc21f5c8ef00fe0fac09fc13f001d2e5e2e68b7b877a01e4029865b046e0e7c1ab84f116e341042024b5596d60cc41a08b5496bf000432e8ac1965e2b041984b23857a0cd2570c0790cb62b8258ec36501aa10e2570c45101ba1bf637e840695830d04596496d9dd62dea477c033010519f63358b94863702bc14f413d827a0a1457b413d850a3dfc142813d0bbd06de21e805306ba06da11bc053036f0ef41ce413d827a2e445cc80b508c22e2c11b8b73028a2d2c0db867d1e2506de32e8001066a0ef409e8b9106ba10f4029831b036d1be61a08b5e86372e4421e80cf00da014c38987650d4202941398b391df60b6458781271e9108de09e846117160ef41ae80b5087a033c0368053033205145a58275014a1a843b28713036f0e740a3c5710bb9051632e8fab046d04f61428f7f0bbe051409e84cf0cbe1974230845d170a2db437c8f49093613cc4b68efb0a7104f67bf8af7027a09d447784cf0336051403680531e922e3c07280cf0882029434e869f0d421dcc3ba87650e4a1acc3688713028e177c5c78441019e02d405d80af08c22e141de8735063608ea09ec4cf0cb604f40db807908ba008420348ef9efe016c0a281b704ea2bdc2ef806d099e2e3c067819b00a6110405286a10eca)) (q (ReplayFast.packedGroup 6 0x1c6434f87750da21acc0cc813d00da2e6c10a80dd05ea07740a5814d04763b740718253156205cc7858a88828b027c0a280630cfa2a34229894d973219ac5cd467d8c0e17fc1ca85a5150206640368053014a1a843b286c1018202d409e865b0cba19f42ba897305ea0c543358b4b1e4e086233ec19900da014c052869f0eea1c7436886b3027a2e945cd821508a219f417a890987de1a160a584eb07e1051606080bb0332027c09e806d0002014c30585ff08ba115c2308b8f17322cdc5c38279014a1a7c35087750eca1acc38981471e4a2b345378e7b05be047204fc145013e10ec790409f813e2cbc0a280010cb6142c09e806d08be118c22d8b6b12da2db42ba835d036e0e3c1abc711047f1dd438e409f813e10ec21f8443087a3f7c44a409f828a000432d809f0a1506f603b827f0185060603c8402813f06640a2813d00da014c22f846308b6018c052869d0d3e1dcc3ba87250e3a027c5998b35167a0d7453b8b9c813f01b40cc8053014a1a7c3ba871d0da21acc2ff84630c0e117c2d2845b017604f404f8b85121208fc1f8409f80da066402980a50d3e1dd4359813d0002196c32e809f05ea05344b980df01ca15d408c8ad6813f01b40cc8053014a1a843b28713042a3dd42ba8fd3036e027a0a2c467027a01b4029865b0302051434281bd16e62cbc5b5819b1d3a2db47ef806312da029434f87750d661c741ab838e8d0b196c220843d1da106f60a281811fbe018c5468a8100da066402980a50cb63a7434f87750e3a1acc0cc813d00da06f44a682f50296059c34280010f4229f45b3494d8cb63a7434f87750e3a04f4036894d042906f634f87750d66066409e806d0002002c0a6814904560bd40b38b19042a06f453ec0d9143905160c0813d00da014c32d80b5018210ec0a28b7316d6066c74e846116da018c4b680a50d3a1a7c3b987750d261c741c7800314fa2d04543c5b9081a0fd253ec65d1e1a093453e8253081e020a1c7d02707e22d042078f0d14f90d5e32d8e9d16da04f4036866106ae002c1ad814916d208ac0b38b7716360f342b1804d1e7a10d41c74685a04e1a124a6c66b17222d2c1f88f0d081e2a1a0a2c18100a604f44a6843b00da066403180a5151a05145404ab38d3e1dd436886b3033201b444a821507de2aca540cb390cd62cf20a2c65b1d3a1a7c3ba871d15022acc335843b018202d409e806d02892ace34f87750e3a1acc0cc843b015e02d409e806d112a08541f882f50812102c207814b17062a240b38047012905160a28b91204e2d2a540c69f0eea1acc0cc80af027a01b4000800b029a052411582f502ce2c6410a81bd143b0d340e841bd88ce196c32f85391f0e06f42e78a1e929b066421d80c1016a01b432e845d08c22e145998279014a1a7434f87730eea1a4c35986d10e3a24241f8800307de2d14786824d1502094c041490984f202bc05a806d0812102c2078b7d15023c340238b452036025a11fc19900da0fbc5a2822b1fa62c7a0c0c13d0cb6181c2ff839503023f7c2d2823f165e1c644b6423f83023f7c03183bd087e04f4036813b0002014c32d8199014a1a7c35087750eca1acc389823f143a03644848079080e008401580c304fe046455949098d421d94389869f0eea1c741ca843f027a01b44848237129a3d1c2ba83f114ef409c2078b291e1a29da4a6c43f027a242434f87750e3a0ef4036865b0cba2e945ca821509220fc417a8ba108162ea44a683d9170524261ae8908943b014c21f83bd072a3f7c35087650e2608fc34f87750e3a1acc0cc85ff0c0e169432d87a1143a01e420383570ba208da50ec4670cbe14e421f8395027a01b450e82371e8e17341fb47a188ce197c29c813d0cb619745d28b13042a14643d04a1d827a01b432d800b06ba0e640a48b07037a287211fc39507360e7c1ab835d0d2a3d1c5ca4181872a04f432d86070bfe06045b98b2f033608fc53cc96d14e7169438cc5750b9e289a11fc0c1087e04f4036805308ba2db41ae823f028e06da11fc7110e261dd43b2871d0d420fc4052840f04e629f47868b4083030ef421f839508ce01b40008053033206040318465014a1a7434f87730eea1c943598a7314f208fc05d80b50cb6046438c802b0a1a2dc211fc0bb027a000411f4a7980da066402980a50d3e1dd435980c1016a04f409d8ab3028a3f4c24d8ab904562aea539c6a10eca1c4c34f87750d661a743b98725033202bc05a83bd087e04f4036800100a6196c1cd839f06ae002c202814d0292102417a816708de085428681bd0aea074c57c41818332030405d80b5087e01b400080530cba060453980a504ea09e459c8b290936094455d802902311c6605780bb0c1617fc08e81d5069a0b7a0c0c45d0332030405a83bd087e01b4029865d14f2029413a827903022ca41ae8f0d049a0e6c53b82530e32103c57688ee94f3014c34f86a10eea1d943598713027e0e6a539c45d018210fc34f86a10eea1d943598713027e051c11b4a6f817608fe08c81418332030405a806d0cba00a406f80eb04a205340a482f5206904fe0cc813d00da002c1ae814d05ea060209ec0010cba04f411f813f018a033406380cf14de3ea41418efb066201cc584834108aa050209fc13d0cb6000409f850a94df196c5b78e711601256e09d865d031e3d3458082d90669) (q (ReplayFast.packedGroup 6 0x196c04c805d1faa0a0404f843b020a05b42ef817312da11240a280dd018617543ef4173a00a04f400083171e6e05ca0b6c10508760a041ca8445028a2b847ef8f16828b165c5c74105887610fc221843d112a0fac2cb8b84813f02641408001013e04140cc895b1df61b0c08d4105813e02641408fd500ba04f409d80010cb6197408281451df60cd416c82150bbe3bac593816d01ba2b8406180730fbe061c2dc8793160e05ac541421582da114c550416d9612049c5664145820a027c04c82811faa017409e8001028a177c1f7838f042a05b21f7cb6f12da037457083ef0185085632d865d042905b60b68b4e828b25440a2823b07ea19ac18b43f596de114c5b5423b828a2e6c2298b8c84732d242298b44828b115c2308b86820b0264140813d0002196c32e8105066a0af40a28fdf1dd60fd411c850b0df10516082809900020a0432e833505b20af477d809f1faa04f40368053028a3bac1fa82390df2115422d8b49171e09dc11d43f5820a026400082810cba0cd416c809f1faa04f40368053159a2af45708277159608ee052814b047e1a7a11cc06d0cb6039424d8a0b0bae3c520a2c06d0cb6197c2318457045214e45a48acd027e039424d8a0b04723c52082c09f01320a047ea813d00da000402981050bbe3b64052869f0eea1c7411d85d901320a0404f81050bbe017409e80010cb619740a2821585ea1ecc33580c301ba2e6a082c09f01323f540368053020a08a476c80a5042a2dbc22a8b72842b1a7c3ba871d013e08a404c8fd5027a01b410a83f508aa116c791814b171d08a623184571731041604f809905023f5409e806d0002014c1148ed9014a1a7c3ba871d020a08ee5a08b6f12da2b840a58b6c845301b422e8457171e2dbc5a4835d04ea0bd4052869f0eea1acc38e8684813f026414080010cb6027c114819912b63bec285811a845308a404c823780020a0432e823a8453027c04c8001045208dc7a4838f16e63cdc5b543ef8cfa2db21c7cfd5027a000432d850b062f196c32e8b8b16962e9474e82f50ffe2e4211bc06d00a6027c04c828104523c44052869f0eea1c747ea813d0cb60e3c1f782368453027c04c8fd5027a01b4000805304520c5c76c80a50d3e1dd438e85d9168225b40a5859716d9176634f87750e3a02647ea80010cb6142c1fac13d00da2e945a587b502962e42114c09f01320a047ea805d027a01b4029865b071e3b64052869f0eea1c741f78b4112da052c5b6807904510fbe04f809905023f5402e813d0276000432d865d07de036406187b30cd63fba1f7c4ef0cd61e821c7c09f062f3d2404c409f81320a04000865d013e08ee77d83351e0e0b6453f414b86ba409a09fc65b0cba25bc27a896a813f04fc04f81990236117c5b5409f827e02647ea809f1db204f403680530cb6029434f87750e3a052c11bcb4116d625b474e8a8716d9052e04c8fd5013e3b640368053014a04fc09e865b0cba2acc335814b05ea173c4ba414b9696117c5a2413f813200040a58199032e04fc561414b81323f5404f8ed9027a01b402980a502961a7c3ba871d046e2dcc4b6845b16da0d741c7423781323f5404f8ed900da014c05286a30ea61bec35087650e261a7c3ba86d10d66052c057828100ba04f410a82f5029a002c0048237047615c41299032842b3f545a5845b0d421d943898fd5042a2c845a3414b877a027c04c813d00da000402980a50d421d94389810512da052c09fc13f16a1052e32d8ac30936282c2e9839e820b01b402980a50d3e1dd435980af01320a0402e813d028a0bd4800814b029a19ac5c1816701be038c558804b020905163358214827f01741688eb70052047a04fc0991faa04f4036805308c61174230811b013e2dac5a28b8505ea09d4052869f0eea1acc368871d1211046e0cc819b16e5027e0368053013e029408d813f04ea2d4209fc0991faa046c59f409f88ba027a08dc45d08c602bc04c82811faa01b4029811b013e029473c8b0104ea2bea08dc46701323f5409e806d00a6197c0dc8539013e029408d851916e609d45a5411b8cb619744b78a1f04720c5c5a0409f81320a040a386a10eca1c4c34f87750d6606dc11b813f16d9026600080990506197419883411df6046c57f4099827a196c04c809f08763f7c7c583ef0bb1027e04f809916de000432d81451e962dca0a2c09f01322dbc06e813d00da0004029865b033605147ef806312da029434f87750d661c741f78b6b00be3a745b6867d018609fc5a085b9204e0fd400584eb029119f632d807720461f7a1f7c96d165e196c30385ff072a29ca0a2c09f01322dbc597813d0cb6181c2ff845308ae29e45b540998002196c04c843b0a1605120b9c65b08760004283813d02763c5c5c3807908063a1c7378e710a4611dc0c38b7d1db62e241e28816828b196c0a29005174a11342248f431519051621d8fde8133026404f8f21027a196c30385ff08aa117c2318f2312a229cc59b4099828a3f7c540819900da014c04f81451fbe018c052813d0cb619740b983951d3a02641f782f51ee225d21f7c05f000219ac5cc8b4b01ba06f204cc19900da014c052869f0eea1c7436886b3027a196c32e8b9b042a225406e82f503ba0fbc1f887b3029608ec204807d02ce094c04c8a8882e7018c04f813d0cb6181c2ff85a5151a) (ReplayFast.packedGroup 6 0x294c2ff80990c0e169404f811d0c160214173865d05ea08dc59a8acb172a3d1c16088f4846f027c04c811d0c1617fc042822985ce04fe17a80010cba291c51b8ab514d1027e04c811d0c1617fc04282e70cb62d045a38b29157a2d3c160809f1cbe2e0204fc65b0c0e17fc5a285a50e3213344994099800228ec04281411eee182c2ff82e70002196c32e8a47146e294c739809e810b05040428099023b40a428b40998002196c30385ff0cba291c5298a5b14d20bd42dc89751ce63cdc2d28f1314b1021604280d9050a016c30585ff023a39e416f40859432026409f8aeb15b203440428fde827f3f7c50c81410132118c0428237047204fc58780d1045108e65c780d1160d04fe17a865f0a72133c09f423796de03445804161800228fc0688a5c8283000452541178186008c08c4099813209d41398b2e81331a145a0408588c23ca4231843b1e1e029434f86a10d461dd43b287530d661b0437d8085013202bc082c285053d0266231800101320af451d800114a6016c00081171ce6050204cc33708c23ca40828f0901322b72082c4611e522cbc04cc28503ba051c10c40858d3e1dd43598b41168e2b7c5a584cf14dd00060428237010a0264000860b0bfe19741418331066a0d047cd82e2810b0264000865b0cba02145718f9f00ea19f2042c38f0002196c3308085020a3f5414082390bb2058423380790806101c58e8faa820b021404c80010cb6197411d810500f23a742038ae700560592082c38f010a0004082823904fe196c32e8075000205940768edf07de132c32d865d00ea00040b280ed1dbe026450a85b90b2d0fbe32d865d00ea00040b280ed1dbe175211dc0850002196c285838f010a0264000865b047601e4203802b1d8e1b4211dc38f072a018c0428099142a000478b86f9047209fc572806f1ee2196c32e80750002059406f8edf01320fac56b8b03167a0b0478a80cd018e1c4a11cc65b0cba175a0b0c099205502161c78099142a000432d80c1010a0fbc1f581611faa2d0c1fa823b047216e42788b8508a62e3a1fac0c101760e3c7ea85d91dbe196c32e80b50002059401480df07de10ec30585ff1d6e0af4170868915c20fd45cc8acd1692126c34ec06f1e291a260608099142a39ec5938ff90b723b5a2ecc099142a00045758af315c23df20b0c08507de0582278ce9d15c22e1a1f7c0c1016a026450a80010cb6197422a8f2308b62bac5c781650b7200a41288b4882c30e3c04280c100020584570894c82c30e3c06080b50002196c32e81051dbe059401480ed04a20582082c099142a2bcc56e87d71ef9021606080bb016a0e3c04c80010cb6197404283ef07d617647ea8b43020a3b7c0b2802901da088c2788fd50132119c50a84650b1e2d345d485b91725176604c808507de0fac1c780630bb10fbe06080b50132285400087351e6e116c1f785b91709176606080b50002196c32e81051dbe059401480ed04a20584278ce9d0bb22b220b0c099142a3d842ea85b909950416067843b018202d404c8a1500a6196c32e8ae715e63a747be8ae91fa63c34126807115b629c412980a5006a103c7998082810b182c2ff838f0d863b7c04280bb0cb6197405a800102ca00a40608eb705c239ec0b040858cba030405a865b00020594014825101da3b7c04c8a15010a116c082819d15ae2b2c2dc8abc820b2d0c04c8a1509e21c6408285750bab2b5c0918ab089e3033c21d83170997175456540859dbe17fc1ca86070b4a197406080b50cb600040b2802904a22d0c07680df00563be40b383bd019e119c21d8099142a014c1f58465080a102427884cb1ece01bc052869d0ee61a4c392846f0a1a146409f8235010a1a242e6871396263c0c54446898cb613d450444f195a6048c55544cb96860ef40678099142a014c344871900de029434e86a10ee61d94392871308de2e5c2788ad709962cf238ccb4f0aea2ca2344cb43019e014c7dd806f0d111b0e04c8a1515e61c647ea86c28e3302645798a1515ba1c64361cf7d08b61b0a38cc0990fad1be604c86d195e61b0e3358aee8d13029434e86a10ee61d94392871316f5165e2cb8abc8d0b09e4594438f871e02647cf8ae30cb6197403a80010cfb05940768123153d175e03a8ef902ca007407685d701850e3e1428a1907ea0e3c2ef43f58132000406680c7019e2c245428f0315d50e3e04c846307d6118422e843b016a0fd413a8a19050a000432d865d0cfa0e3c5758edf02ca2b340768123154d19f604c80010cb619745738edf02ca2b2407685d982462a8a1c7c0990002196c32e838f15d23b7c0b28acb01da17560918aa487eb28641fa8fd50ba9175e06a80d90315175604c8adf1dbe2af432d865d00ea00040b280ed0b2f048c54c43f59fbe175c1428099016a117423184610b2e0fbc1fa83eb04f217522ebc0c7019e3c7a2eac07108760a1404c8053014a1a843b28713071e2bac11481471dbe3c9456643ef8132000432d865d15ce0fbc5a245978132000432d865d15ba0fbc59443f58132000432d865d15d22d1c1f7cf1d02c90fae0ce81a115a63b7c577438f828e0c5e02980710d1206da10acb2f12da196c30385ff0b4a2dac2ba8a2682e71d7c0b6c70b0e120cfa0a2cf010e2102660328098827b400c80641059eb22cf204fc2f5058223c204cc13d0002))))) (q (q (q (ReplayFast.packedGroup 6 0x25be014810892db105c040496b805a08224adc4531d2d254615b8ebd0e060ce24a6c5630c9e16da136c26d0cd124261b18e9691fb193c26048f78936044a478c2910bc123be291848291d70d8c1d848d385e60caa450c5f30dbd225629881d4902f114c1d848078ac60e42402c6d504791ffe384833a86d30da41b386128fbf0114136842f012d1f5e14883328f6b0b1437186de8ef703ac08c477787a60eba172c64f0b690b7616e860505c9042e00c810a813f01ac04f477581923cd218bc445062d1dce1b58e928edb01bc7e746a5819e1a920a5c07102951d9613c8a748ec301647b24447888e3c923aec0491d351d4e32e8e9e87d7017c1f5474f80d623ba3a4c3c71d311d1e32d8e88810701ac041423d80de08f20a4c06d02910536036814c873b01641ce407f80d601fa1f9c07107e50e6e02c839a874301641d0439f80b20e7a10cc0570431044e02a811287e301c41f8408180d60202120c06f04810fde03883f68d631db435847458eda1d12397c76d0e5d1bb63b686ec8d971db436546af8eda1aba39dc76d0e751b5e3bb86d6801f1d94007471b8ee62cc2385c7730e351c2638587088def1c2c37b46e98e161ba236ec70b0db91b3e38586ce8e831d743a7473d8eba1d1a399c75d0e7917ce3bd85f28e631dec3a447298ef61d0237fc6ff0e511c3e37f870e8d7b1d4c39946818ea61af233fc7750cfd17ce3b085f289db1cc4276400f8d02003a33fc67f001d1ece02e8eb68f4301dc751424980ee09223c9c6151d011cd606d8e7c87ff01e41ff409b80e6026a04bc073012d15a630b856884430174110440180f21002202c0790809089602e822484470174111422780ba089a128c07704a1092e03b824a849b01dc126424f80ee093a183c65d060d194630a865089b7196c26d44dd8cb6137226fc65b09bd136632d84d88757017c1d5411f80b6047a04ac0730129024e03980928233016c08c45678c2e159a2b7c6170add15ae30b856a8adb185c2b646538c2a194a32bc6150cad195630a86548613197418443058cba0c12391c0751cb5057e03a815e82bb01d40ae416380ea058a1d6c05f07590ebe02f83ae8e3b0fa405244f180ee13c238cc0011eb51c4e1b58e8a8df7017472a46f98002298a36dc00114c11b460008a5c8d87000452c46c180022952359c001148d1a8e0008a428d43000451f469f800228da34bc001145d1a262e186688d0b10ac240467d8cf619a22fbc6e50bc71d7436d45d98de622822ebc1a51eb9175633c8e628b2f171c21843ef8306010c08643b180be0ec210ac52502cb06a4284414781b6120208ec6ff0e4502961fa80630cba0a0c1a08a8f0661018e08e805d00c63b7c03a865b0c1617fc32e80a5034605940148eb705c20d347e440a581320474140805d00c6000452d814714d2029410a816180ea06bc11d40a580023f54525844904ea3b7c51b8055147e064c0388161014a1a7c3ba867f00023b7c51b805500e201d432d865d0cd6298c0d78f3702ca234c52c80df01da290c1ae8a3303b600fc007414787de100a08ec06300ea196c32e811d03460594014814709e319747de414780c6047476f860b0bfe0b9c0008a5303463c0c09d85f71dbe051c1fac001149d051e1a6813d000219845238a5b146e292c16083ed0b72051c5348a190869047604c80631dbe182c2ff82e70239051e1fa88fc827f07f4733411d827617dc76f8075000219745238a5b147e28dc13c81930582047453485b9149609fc12880291d8e06bc10a411d80e2015c000865d050a286452e8161087a029435087650d82047410c81d703ba0944525411d850a051a031c0631faa04fc08e828f0bba1624578413f827e018c06c8281053e00041a68a4e87df0a042c485dc846f02ac057850a827f026409f823700c63f54000865b0cba29a41f78a4a846f08dc7b480628807000453342378002294c11b80631faa28640008a4b05ea100a266c0771cd1132e14585e287eb0c441fa440788be169209fc00114b5021635180a480c7000451d800114a6000452d840700c6021430585ff09960b9c26681a9027e3f4c786818700da000432d8a47146e29a451f8a43145e015c1608449007605ac06488071e6a0fb4402413f8c1617fc26582e7080e04fa266c407046d132e2038085036608da203ca930109100e32f85390002196c32e8e7314c6297451f851912dd0fd632d865d11ee23c41f688ea87df0bd4797413f800204fc525438f800229a2042c0850237000451d4085810a02660008a52810b01b404c865d010a01dc13f8251003e09341298f0d1fa606641c783eb0002046c52d43eb81ba114c061411b800229a42248a4700ae046a1c7c65d010a01dc13f8251003e3f4c786824d04a6026403681991e2e3ca40008a5b023608dc11dc0dd047311540614237800229a410ac66b14c502660008a3b010a3fd4230800114a601b404c8a19010a01dc13f865d049a094c7868fd304663ca456382148453003c78c8696842b000452d811b8002291c52e8a43145e09e401d840f0196027e7ee8082810b181c2ff865d010a026408e819902362db45978b4112da3cdc2dc85a516d608542ba814312f9026604c8ae31eee0faa04ccf770235021600080850132047404f823714a6196c1148b950cd6397c5c842298c1617fc11442378002) (ReplayFast.packedGroup 6 0x16c02f80bb0152120c7258d531c7a0efc24a87bc9db7016c02f805d1c0e38046f98d431b6e125476d862d0c5e3c3e3ed82170f513b6e05c86550cee2972729c0bb016e1422722c0bb016e016c7228e53025614246a14e53817602dc2848e069c8b02ec05b850918613726617812917b91eb605d80b70a121eb26adccc71ab62f0402d8d8d82422f726adc05b17f2331e6638127025a32d2663ccc70246345a62ec2190d56044a61ec01d002204223e0c1231a7d1eb63d680b7015236343278647187a07541748ed90f8130f63d68d8d0c9e30f476c8c5c987b356c61e4d8d8f5a3b6a6c0c1271b01356e0938d8c987b016c6ad4b8f80b62fac1608c3c8f5b02dc05d85091e32016c6e48e451e1e3c4c3d68b8f0fb5391605b80bb0a123c6402d8d5b016e02ec2848f191c8a394c17487a502221f12729c0b701761424054801d00220754600812102122f3a722c123003a00440848d0e9b9302ec05c805f00ba15c42f08dc91c8a15d47294f198c9e0f6c7004f179be615d47074f13817602e402f805d0c5a3c462ef85a29e1f02e405b805d00b60b7431782e3172e0aac1984f0d8ba219b2784c3130dd63c1e19c8f038e121e0a6e2c1590309368e08887bc8f83004400f8da304123bac62f805d00d21e8c3e082171b893bfe05c80a9053d368e02e8c5f1b8a08ac6d14ef98f46085c3e04eeb80be017476fc5470b413b76008801f04113b6e7008ed9817602a42414ed7802e088276ac2ab060d3b460d581188e1b1c3438f4eb788c20eaa751c42506ca0ffa74fc4d31d893a6e0f782209d33133c0a64e93832e03940894e8b86e6184a744c27304313a060c580ed1d8939f609d83e909b939e655085389ce71cc436f4e7182320b9a737c8c30202208a3c6c78d1cd304043cc4e6599a2335424a8cae822f016c08b4e5f80ba088c01280c29cb7197433448178cf219a21f1c3e3102e0f9a72bc5410aa939560d38b129bab3bac14885dc99671d5c2f54cab830e06140218096972b151c5ca4bef8b9e0e4e2a083930b752f962e685450b752ea61c08387005d2e96189833a974337b461a83b91bed2e766d48db10b7236ea5cdc73b0eb12e663168b978cee194a5cac5a90acd2e4e23485e4972301e403a84dc971f04446a14b8d804a08825c5c4770a752e2672e866e8dd31ba43b8863a970f185c2e28668970b18847334b838aae2e0639986e485730a9408082b896ff0a9415c4b7d80e601d40c447c780e601d43e34b7b83f22dde1528f5096e7330c0b58c7296e30c541974b6d8a82155a3e3c1cd030d0b1e16387a780e6008c00980750f3704240c442c78f1e0b1c3d3478f8f1e04043cd42c78046004c0818b6d00ee01d43d8879b05520ae436f86e30f8e18ac08882c719660bd46554b6f8c561d8a5b6c0b10046047a5b5c57f0c252da6541826e8deb1d0437a4b678166029c14f4b5f802600941044b57890610d25aac6b10efd2d4605980a705352d3e14381eb04452d2e1408b4a969b011c04b41f183e207cc3094b4b83c6088a1fbc44506ba0e841ab83f694b70d8c52d4b498aea0e7a5a3c6230cdd2d1606c81a701852d0e211866896830d3414c4b3f81b22cf60d480c2967314b425e4b3788c20eba59ac27f05352cce2298480966309fc6ea4b2f86761c0c3828ebd0ed6395a3bcc7790ecd2ca673286388ab715042ad4b279626030c03a830a9647103c2058c7c9643179c58fc68d0edd2c76642812b18d92c6e1758654963300cc2078080962701dc14480c281f303e47624b0f97de16e45f24b09809a00ba583c54d160b18c43094b038ada170c2e2809a960306ac079811e95b7116456d4aff835a0c04144832a95f716f457cc30d04660c12579c33105fe2962578c26b0543035404b4299854202b414c4aef9d561c12576c31d05560c12575c09103152ba62e885e695cf287c29d4ae58a7e155a571c57b0e531ca439b4ae18cee19a2083c10d002a041a56fc5cf0cdd2b7614483328ea31d4436e825895b70dac1d543938aaa1cec3a6438b871600641c94ad98ea21b7412b4ad781ae025a569c047084a0d941c64acd81222b2e0ac8188959319e42994ac789de19b2561c2a506260b1a560c60d0ad2159c026836707192af62e785be957707341aa4ab9861a0c1a55ac15909b52ace2a5802e9563186c31d4aab85120cc2553c6170d112a962a58549005d2a8e7d6833a9543072c0e280c2953f15042e04a9985120c047c44a8f80e6034c0614a8d802a0812544c36307963a5a543c1810d060d9421c4a859e8a1c4211cc1a901b608e238ac0550936111c38a81129507185c1044a818b8e10da53fc0af015a177a53ec2830535020e065803d082e020a53cc29b0182120253bc043021129d60d2834703a929ce297866894e30f6c1724a6f81ba0a6a2cac4c70a0516462c885950c250dbe7fe81d085970b2c169836d86de0db43094a6980de09d477f4a6785060d0452e4a6386d20e32530c3530cd10a5e14180d9068e0a5a52ec0dd053d28fe06c8a3e94b70f341d54a59866228ec1994a55850a0a6a529c0bd03a1293e06e848094970d1c523c2831f71290e0d381d0947f0d1c14f4a3b85560c2a51bc34114670a0c14f4a2f8642030a50fc283036a08ea50ac3590735282e08c802b1d2d23c623188f09413117c1d8497d88be0eba4b9c45f1d2d)) (q (ReplayFast.packedGroup 6 0x306c5fe478d839a1e3267fce25078638fa60dc34d1dfd29ce5398d1e97fb28740738bfd01fe306a5feca1d025a039a50ec05f01ce016c6148be3143a2ff267cc06f03ba19fa50eca1d14af0d3468f4a1d80be33e4627852d14ae28740e682f0943b02dc0548a1c99f3017c02d812517c5295e02f852f14ae1b0c1d9864f19f633e267ec64f18a533ee1af866897fb04845fe4cf980be314c671cc49076a317a073c06900be039c61e8bc681cf039c034805b187a2ed466fc49b0f8914ae02d8be1076a2f9a161c3b300b61a7c51a8be1076a2f9c5f6852b0c9e19a405d80a9058533762968ed899af151c2b34cd38c9e362c668ceff069f0d3c3344cc98c9e32e61d984c0979714ac3344bc9979230a41e28de097930efc1db8c26976f02ec05c80210d2a3bc403148ef8bd62c7c45547e9902e120a3eec3bd1bfd1f561e38dee8f5b0efc3d647b989361f523d6c3bd1c991e7e5c0855c893302ec05484988f0f1de4455457782522fe22b9cf4f16fd156601080110c2e0e4224cc42909010e8605d80210d2a02921b0c1591da9039e61e80e686bf008400883910b860e32161c4810b8616da15fc1fd0f3d077e71f83c71c85039e073805f178e077c67f8d050f72017466e83b3100e08ac66841e187660084008838c83bf017c0738bc71a06016c65c81df0a4604ac68041df87663b62073c3b3017602a407383bd077e077c6868d0911de343a0efc0e70766077c76c83b9077a33e40f08cc919a5078602e822b19bd077e1d980e707720efc1de805d03be078466f8d1b19f107862918cfb00ba201c72841df80ba338c67e88070456335a073cbcf0766039c0df87ad09862f32073c05d177a016c5da8bc1017601447068bb9032204a45e6852317961ee45e8843f076a034432780e7072e126424e81e1057e077c035807100da2eac5e48bb709aa3a8a15fc05d177a02e405482791fca2f0a0efc1911f421a1c0ef41e1979a2f04327805d177a07640f080e917761cdc3b385630ab218dc3f441df82220862074c1e103be17ca073c05d177a016c5da80510f0e1f7415f832f04f20b047968f151e56002c07380e9074215dc2b98e40857f15d413d8f2d1e560e84005836106be3c5416182bf1c8318dc2f987669c1b14942938bcd07762f2a6d2c5470ad1368e2db85b50a8e15b26c5c0b9015216dc2e2829a8eeb01b43ba4d5b847e1afa2d1cebd0575167e2d186010b3d347e05b80a903a9346e403822b19a533de69d81271af133961dc8de4900f008400888069993158c76e4c1b80be016c68d81231991301630d866c97e3171c0488438978b1b843b44bad975a2ee45d58baf82d62eda5d6cbad175e05bc5f84bad82ea05a45d64b97816e02a40ea87988f0b01ac03887851762109461547cd8f7a30a23d5c46d0f5506fe0df87cd0c9e191c05b80a9003a00440ea81090f311f365cb87cd0246049c05b86470152075400e8011021233325cbc7cd016e191c05481d500b6348402d801d002204b40848cbc8f9b016c5f680b70c8e02a40ea8c03003a0044090810917a11f2e02d8bec8f73017c3dc83bd078633da3dcc05f178e0ed45e2479980b6356a323c7b900b606fc323864f0c86017417182a3097a16b42d587990f9636943e647b98c8e1ee40df84bd0b561ea23dec3bd078637823dcc1bf0c8e193c3dc805d00b600740088d2d0246042466d47b980ba3042323c7a3037e1ee43238b9700b61ef45f64b97803a0044084805b0f7a32f41a6812d1a411ef600e801102121ef402e8ce50246306a3dec01d0022042400f87bd1dd608245cb8bd102420d346014b97824608ac66c47bd9e1e04443d247b99ca638323d1c62f05d22e5a0dfc1bf08ce017c02d87b91c823bfc75d8c0507ca1e8c72987bd0222355a602ceff1d7639043dc81bf00ba016c68f87a3180a362c6d18d309a3f16b4602ceff1c961ee4008801f1c8a082468f834d1809347e115834d1a3d3946670822b19a9392e3dc8e5318c539063dc81bf1ca6017c63183bd1c811f6602e805b025604cc68a47b99dfe06fc233805f0f721eb41f286451c891ee675d86770ca21eb43dc87d892a30a944a84e3d9d7a371e381833e9b17169c6c5846d0fb536960fe8d529b17169c2d68ef89aa72b94699cb81056d348e18682e69a3f016c60ccd29181a049c6b74c0580ba016c60b8c019a62049c6ba4b8f80ba016c5c78bd9026232c25c7c05d025604945de47d98f5a16b43ec8011003e082402e805b09521eac3cf87e1022207f469147d98022007c104805d00b61e743ec81fd180a04ac69147b98b562e3c78747ad8f5a1f5425987bc8f5b12a425687be8f531f3410b87a4837f394c3d6805d0022007c0df87a90f72371c1158e511b4a08242d68e3c8f73016c3dc8d53180202e452e4c0180ba016c3dc8d330f5a06fc3d48e4b0cee0ba45c7862d0ca216ac71e4b8f89521f6e3d582170fc51ee63d681bf02561ea602f805b18c62fac24a8c50837f1eb472587d518321f6c63187a90f7202dc05481bf03aa30023d4c05b17d60ba43d48129171e0d0c60047db8f5a392c60c805f017602e402e8d1f05d21ea403482170f7a1f6c31685ab1e21347e3ea87b91b1602dc054805b037e075468f4d8b8f5a1ee43ea80b7015207540df812b1b15306602d805d1b8e30640958d329c971eb47298eda9c7b) (ReplayFast.packedGroup 6 0x12340ad84da9e5f07f45724f2988a21002793c65d05562c1a792c36b08b21002791c0c106653b0676087ff8ffe1e0a790c313122d3c7e31685a49e3b168c31d4f198d06114421c4f13817e0cca788c74d0e76395a551c3131545368e6d1856e9e1f09fc1284eb1817a02fc7584f0d805600640844edb89c2262a23cc479018500860108eda9df3185433a86689def129c4ef4b1785e22c5a398c7310ea93bc631383130cdd3bae07f813b03113b760a881869db702ec3414ed988ba0a2c7584ed186e60d942b341f383e607942b44eb184a200b43414d039a061dfa751c38517293a7e0d580f302bd3a6606d84828d171a2c5bf4e4b8b4e151c7254cd78b4e335a744c74b1d0b1d5c2f24e538c463c32728c5410ff5392e316859a9c8b17444ff4e4382223ac2720c4f309ea276a706cf83067d168e2d187689b1713dc7844d559cba3e3a6a8c0190411353600f80b904a12b8630a8ae08ef31de431d4d4b8b9e0d7a697c1e50ad9349e2d2859d0b563a5a68fc477097214ca68dc3850ad9343e02684389a131a447c747418e821e043374aa395463962682c389040615b2681c76b115534062e88b4699ff068c0614cfb871210e267cc27f053d338e01c87ba99bf11b42f54cdd83d60a1c1284cd387a233462d285ae94d306645344b698cce2da238ac19f0e290c5e06783168f1b119c3c64a7581b229d2664c05719f132e60cd8e98969311345a4496d819625b2599c0dd16652d161418b448edb09d43b6414b888a052a3b0c2770ec1111e02c84468f5b07b43d6452b887a14aa262c281098912660d78498884706bc2114c1b850a39ea5f3c0f31da12ede18986ea8faf06d43eb474f818e1d3a3a3c0010e8d058e32d865d02c600ac77b80bf0d0606b403145db835e176a5cbc42704ca2a2654480971687005c00c8b1f849603042004ae382b21372562c15909b618441854a89815a02bc125802d080129ce231828b0185295e22f8a88946b18141824a1d839a14e24dec1e30441201e15582de8ff707f42ab47f18c4a19b23efc7df0e961fb63ab87e98b9e179a3efc07100de2af23e5c1fb15c91f2614082268f8300a400a82088f5b0b2411247ab8bd62c7c31e44cb88ba132a3d0c1dd1d111e766fd8e110b7237423c8ccc7185d15de6638bdd198e15da3c6c3bd19fd1e162e885cf13791d2631885470b351a16185825d0ea5077e0ef8c5f0e9231920efc7ad03bd191e2ae85dd9736179a2edc0fb1d3d027e0658443013d165630983690ab3153c017435f8c360d7a295c35b08160fc219ac30b0669141e0f587a0898b1624113449988b6135428342db85b61fb40fe87f085b707e40fd87fa85af01e402d82db05ae07bc3098373005d0b162ed80c10bb90b0e2e8866f0efe1bb43a282c50be215ea0f0c53f15ca174457140e7895212bc4fb40e183a6205c0e840418f92129c3e2403980b600e40208a1d01c20efc1d9869f077a35441dc87e91a99038602d869f07662fa41dd83b717ce1fa45f04039808200e450e83b301c2039c74287ca81cf0ecc05d80a909060ecc1dc8499077a016c34f8cd31aa90386020803901ce078407082c28933016c2ac8ac481c314b402d83b3025a038469042c380b6010434f81e1146a287401c8bcb0766126416141e180b6010426283b300721a7c50e81e10ab2334c3e544c58766287402081e100b601741de8d551a5e201c1158d2683c3016c29583b9077a352a020c0e70246078402080e7007228740908cb90766193c2ca8ce283c3010401c8cc903c20ecc02080e7098a048c62f859599ba300a262c12101cd0d7e348866c83c3039c0908a1d077a0ecc020803903c2295c7428c0283c30d7c50e83bd076615640208039098a2edc29781e10b2a2ecc60d842f039a29ca2cac5590c9e16542b085b68b2b2edc33444c5877a0ecc47e8c0286bf28740208039076623f41d98559077a0d7c01080bb00f6165434a8011071a1314601852f168513161d984c50c9a19a22cac46707660084008838d06be10d2261c5230b29108e26a815e845308142b640e1874202ec05c80a90c9e29746c584830b6e185c40b4051891e184a020c0e70246039c0928a1d01ce0ecc05b80a902422ffc0208c47076a316c02881d50a4e337c63140518f1a3b62020c3b306be297c36d8cd10073039c01c80410246049461740418072287402d8bdd077e350201cc0e701fe1e6450e83b300b600e45ee83bd19ba1f0201cc0e701fe1e6450e83b3016e02a409180410072126c618852503aa191c261404181ce03fc3cc8a1d0766309c1da8cdd185900e60738123149a03fc3cc83f5076600e45cb852f19f500e602e80e7024630441d980ff0f3233746168685180e076401c802100220144020838c80a3039c07f8799039a1e44080879c8083039c09184090f0a038407f8799143a02dc054805103a6059c020842f08462ec461580cb01020d74114468581ce048c1d988071865010602e80e70246304452680ff0f320fd402d87ab0cd100e602e80e70246304452680ff0f320fd41d980b70152016c01c8041007e2ec46138c070d0a1f7c3348c2d0a5e07543d5c34b05ba309416087aa8d0b02ec05486848fd312642ac80bb017202a43f48a5c97fb10742404a1d943a039c02d805f17fa048c69e4c1b816e02a400881d103a60254217881697fb))) (q (q (ReplayFast.packedGroup 6 0x405e0ac86110566137c22d84010032404608480d2980b30140104cfb82b233ea807c0d31ffb011c0c44f219312173c7904fd59752159a756c5cf1de139b62838e55859a0c12697c8b109bd2b761858add060d07ce00b802903e5340e1c3856a99f718442468fa9002e07ca678c5451ef61ac41f4848709bd2df65be81d4980b0a6433b90010c652bee3ab87550e96397433686730bda2bea55ec7570eaa1d2c72e8abd15f23fda5bec0af0a1118ee27388b88043008431d8ad396fa27da3b5c5cf0c4e19b231dcad30c762c142778021180a05647a484e71392243c806877f0ed639b2602cad313ea2c1427785cf16af340c602463b8c762d5c0108b7d89ce272a5abc63b13ed2ae622d84008c772b4c0108b0509de2ae427389c90c36173c602877f0f021dac346863b0a3617a255cc15913ea262c2e78c051e121e0c48c870905562ae419c4b0582b23f5426e4ad3804218ca51ac5470ad5034e0c2818901a6025a4d6c5cf0bc91e4600b802d071918ce7fe84e709c227022cac6170a8e2c122c5c9a509ce26b2232c5c3011a33ea1a5c6270cdd0d162e18019011a0e2478c42c38c4e0b0a0f9c109202100860108159068a0d442e18509016a02ec1fc845f08c60d2c26f8383070a0e24301860d0c221234017830b0a0e07cc2d285b486a302c4756434b88aa0fe421843458b863954571422980e601e405380b516ad008611483450041006e03a801b20350d161c4834506963ea40aa810886970acc0844345871225ba010ccf104520e241c283832002170c5be84650b160d141a8834b146a00821a2c5c304520e0c1c48b7d08ca162c80f8cf120021e441a283050c1e0ac410285688b1707cc697402196fa170c800900f202e34bc05480bb0042120c21a879902fe0d2c184446596fa407c678850104520e241c283832002157c2b1902706a20d140c2818b205e05440448ad30856165430286330b0a162c1828465205634ba2cac55f0b2a16d2813c2290abe2df480f8cf1070a0e241c1900109561e441a585b50b2a18141838155204d16568079017003a123c2ca500f8052123c807502f80ba141c816d01306091e461c284ab097606145808790a057007c0fa82470185165630b900f0b2a3a3c02e805f0172177c2d244ab895612d4814c0e713c9409e11483850976407c7f98576a04713844f7501f8b8633c4114838507120e0c1558f4915da232c0a881550a0e39c43188d2f0b6a07ca697d01f202d12ae4ee89f7095626b2678c67b2001232e03a80251f5115de6a08c2f024633c2114d0010b8615dc751867b04523c644658073011a34bc57686332046403c00e810905de08142b6860f1f5205fc3cc50238b863c644658073011a403c80b45778b8608a42bb502182320b722bbd0010cf612ec2e18f1900e602340448d2f15da408c80b9013005240841828ff302120d141a58576a04702ec01084830861408633d8aed00520ac47f98109060a0d141a587909a5f34bc05c8247202d232e3068611091e15b40aa8752845300b400c8549045122c622d8508895312a445844f389ea13cc465501f8172092a80ecfa9030a062400b81c9012d40468088307034e0612771c30504fe3b8a80dc307061201dc809501980ea01dc1845017a02600bc80ac1551f51404e15882b3005d40460c2818901a6075278ccf19086d403e30b865d0562152c309500d8b9e30125a3c5450ba62bec5a346578b4e195a804cf070cdd39c618e82ab1ce1401e0fc82b68fe313dc3f850058b421674801c4611d2d3ab605e81b51d593c8648b8f211e653a8e2e18ea2a003185c2e18e5a9ffb279c27189c29ff7173c7fccb2111553f4e31782ab1fa51c162e786250cdd096636c870506720cfc18681b9060a062c119807b04b13fde2e785bb0bda19ba7f7c70706713f9607f81b903093f8e0fc8b429fbf27d427488269fab2b1454485c31ca93f4e183830502a205542838e709fa327d47e7c4e113d9165632e802f056216527a8caed063a3d427e4c1ff0dc3186c3704fc386ca10127dec1ff12a11b864558e670ed217c43704fbb8bde34ca7d9c10103761a2a7d6c6310a9e184a7cfc60d0c063e7a7d4c30b060e0a241254f9f843a169272ccb8305752a8e15583270609144e1898e5915461d9c2898e5d0dd53e762e98be51dd22d1a697cd2f04953e6e48b84e112313e6643184e110c93e2e244886090433e2c27084e510413e2e4f384e9103d3e260ff8f8786262542594cb291cad3e0e24489e49ef72f947748f7a9efb181411085a49a5f152c6974f7b8ba6188c3364f7783f6399a7bac0d301253dc62fa85f90b3539ce73982b69ecf08cc5764f6585562bb418e862f05d2141c16f4d5586522c4a559c3070c760c346aa87668adf15bc2b4838915653d865a1891e9eb72e0415d4f339e0e3bc272acf3307f2056456284db0c1a18443a983070ada0a2421283890496061c3cd801f1ca93d66155863105c504e638286af02712f160ff82a5178a18ea3cdc0890f353d4e57782ba9ea3141c4034f4f83720cfa7a6caf90cdd3a2e0ff8b43854a0ada58fc3711d152a2658f8b43151205643cd4f4985560c741834b1f805200ac58f4f479e8e206427388209e8f13a427589c29e8720a427589ca9e7f260c27588108d170c4c3454f3781ae02522a8c3730aa13cd623385329e67) (ReplayFast.packedGroup 6 0x1e1e31686b88ab305642ac8307064e0ca42bd47798042073481d46b98cea12e4348c5ab0ca1191e33a84b917150c860ac8307063e0c842bdc8cb004205647d48ea7003e030c1fc84fd15c5156646a802102b22b740e2903a89e727bc27189ca894f04240c5447b8a821f4a0f9c0210cba172477c413f88f611cc0614021827e00844f8813f004207cc323904a83e707cc09f80211dee412c4ef81590c362aca09fc55913ea129c0f98559027e0aac42088910c4213ca2acc1f3096a04fc15581f30af6186c2ac891f178a21aa33ec0e30d7115ee2ac84a7894e07ca2accb050c8e04fa289cfbb0aad0d7e2a68558867b173c2ad866c827f0cf41af813f110207fc37081f2827f15040f9833d0c3604fa287c72b1cba122427b84a10ce2043c691433d86be23841af8841067a186c279433d86be0cf4471435f89c20d7a279c5411eed101e30d877886bf101c0f9850f06be3f3c253c61b0af50d7e25388d509e6236c2898aed1e92141c0a88e710c6223642e9835e8a27236c253861b111e1a443b5450f83e60564183830b0a1e0c3430d857b13c613d43c3450f82b23d24119888b117a231c27a8878880f07cc30d84070a1e218c0ff88a11f9d129e25389da8a1f07cc0ac8307061a143c289861b1a122182289c4a710c1143e0ac861b03fe144c253851d0a1e3b044c345138a2626442bdc541027d144e5978fe51e39101e2898b0502b2413418386030c1a0c9c19481590616141c1198fa9003e005c183830d11aa18ec46388bd0f3613d4593857b07f2172c2e984dd080e2312289c1f30cfa144c25388468cfb0cf432e8159209a0c1c1858add0bf60d440d384dd1512061c213867c9143150473348798a8221e23e9c1ff054a2282289c4e11f36144c4c441f3867a00840f989fc8c8f184482641f3867a27dc0f988c90fa624843238f488fa7280c811854102b21f4c18383090c2208cc55a84ef10f11f4e0ac87d10fa60c34190831f09ce272c75280c307f2137c4f2848720d61dfc7c748798b9e1dac77485bc83e70cf44fb9023067a23244c98a030a8221b40ac886f12420aac0f9486f83fe3a2c15286271d6a1b7c2f984ef090e2ad2429cfb708dd211e27089da8c8f0564811433d8c8e0cf401089f08fe32e243aa47058626173c79946bd80d208c2323c33d0c8e27d227dc0850d7a13ea358c5dd16d9191e35886471eca150419e89e70e0a1fc44204705867a191c7b285410e0a249446682a503fe2e0a382c33d0d62279c31284f720da0cf435886471eca279c0fd87048fe321bc67d88468e0b233482b88788c8f1ac4319833d0d6215043238fd3061a214c3f88705125e21bc31284f70ce222a43be492f83fe173c2ad86730cde13242f78e731fed1c16783870491ab00a480a48a98e721fea429c8531332265c45481ff0c4a21e627b905c8e0b1c1446647f191aa21e450281ff0b9e156a323c5411c82191c420887910de211c2e784891de241ac3bf4647925e173c67881ff0ab63bc43f889248ab715043be87810e721b5c3a5868d0ab6096c2dd86470bd133c64488d8b119924be46a892f19e23ef2720c999132e22a44828cfb8c4a122427b9060940b1c145024cf1862624ba450c62b11422d0a37ec0790df91ac60ac8615004233ec33b8e5b209a17243088ea511960c1c1858fa9061a0c8418f8233003e419c061433d80421ac482586b1067a3d9433b8615004205648268e5b0c1a18442e488cb060e1d4c1858fa91d4a0c34190850720560fe457184ef08c6117c78f90590ce2230c4fd891b13f21dfc1528cf08d631ac47e7833d20d21ac47b28f9b1f323904313906d83fe4172358d069067a3d9433b8615004205648268e5b090e183430888cb060e1d4c1858fa9061a0c8428385c920da3a944f1891f205618947c782a507f21dfc3588ae30a7e118c22f8f1f13fd41b60ac830b0a0e08cc1838321061a3ea43a988cb0c2a19dc72d85c91d4a40ac833c3f915c613bc833506b854a18ac3585069960a0cf40108159209a1844183830b1f52007c1198321061a185433b8e5b02b217247528b1307f22b8c27788c720cf173c2bd506582760612830c2a520c1417e42281fd20bd418e0fd905ca0c32d543b5505f8c4e41762e7866d20b73d045b6457ba0a63ba4339433d99f615ec2708e411f9e0cf431289da8c8f01ec1ba83e90c8d0cf62e7866d0f021e0c34687090bd2147c19e830d06263f4c7cd50598c4a189c4934eb5976e3ad45a150578c4a189c44650558b9e1d063a090538a8216f2828c5cf0b79413e0fe8b808dbb1b745b64cfb99f64132544c15915121372826c159156a137c1a888b08dbb1b7439f504b89c227a2824c1b902e52e065a18b8116d9411e152904583fe34ce6998b6c82e705cc2f550438bd6410681a83388c8f119c219457b89c226222a2c5450c52173410b857a83e707cc7d44479931e21442e681fb0c8d11c6238847897072e0c15b4f6190d607fc7b0503f83fa0a946a94135822204d281ec65d1f520c2c014802d091e07c2808c0170052404281dc18514ef29dc0c350358d1a1c1a819c0f71fe540c62e88ff8a02f179c3ab90170ea940be22d8180a04f11440c0501f87d210c280ec3e906ea10c280bc74b1cba2d1a602c8c1160b138445f402180420a6433b9001180a056458290171f5240744b7c01712dd)) (q (ReplayFast.packedGroup 6 0x167a3f2cff90b9e1f92753c6310b49078631181e09d1702445404a1d8cf22872682c5c71a092cce1e88b329a4717146914abd8cba2af271ece3d1f2d3a1614a8293018539ce0258a629ce33a842bd4e6780960e32720c2430611381e1428b3e896326cc25889f49b9f09745764dcd80e601e421b4a5980ea01e426f40b38c06181407e401b80ea01dc05880b314b2006a65dccbb1311363677d80629b1707340c545a18c621682517ca2f1241355620280629a47152c10085689a3b03c40c44d0983463b1267dc18b030e03b47da4cf5855e3b12678cdab04563092665c02f02aa406a56ec1a715b9270e25a89c285a70b4c3094cc7846a095a12acd99194a09546e84cbb89c6260a60eccc717f236345e049e383f2278a5ffc66b1b212f1603a807706152e2e18889e29713375c6f4866b1bd92bee03c8afa970b06d4183435182ae0d425c1c6691f8a061a5c0c50909b92cbe026856692db00f44b64b2783ca093a58dc1ad1d892a360148a8c960b0e840c3818b00ea2af40768f730096018c57dc365005d2bbe202854906ca15b2571cae319962f340938cba95c72b645f4812d1a392b66090812317fd0a261448250958716e411e4abd805a00a432d8ec51dde02fc559c69500c52a266e68c1d0772373a517c9190962243233ec2750cf9283614682228cfb0bd433e414f829e06140d280fc940b189c56149e786220cea4f1c33915de3e324dccddb1c0e19ac7054999891a055c4cc8ab909bd266626c84db0802055c747499782a6136a3a8c75119e92546301900491c318c447186128ab3156447048e9862223a2497c1f9045924b60fc8f8c924b264c188896892170b8c47cc0f70c25238e15682af005d23864a3831512150cf619e899291b7024421a48d58622402a3a8cd49024630ea35cc2b506d115ee02581088abb24f418a88fe8ab30c4c18888f88a7b1bb43bf44798c5e11e2077c0ef01e2184a264c2eb0ca5127e30d849e894302bc05f81d488f30abc16f4427810e061a1a8c48d09b50c86187895085ff0c7c5174259956a2b8c245840083e7173c242407b83e601ec01084a50cf2073429b855d0a7611cc28581590642061c2fe842d1cb501ee0f9807b10d609642448a0280f73fec03d424788be0f9203dc1f305fe01ec252824705561324431407b85fe096403d4247855600840ac82471d4e0c2c7d4830708e6007c6aa407b855601ea19ec4af130d01ee19e807b09410cf646489e503fe189427b833c848f05641858fa906a2091c2bd425983e60bfc155855904b22334264875084b30bfc15580210cba156430a862f207a19d47e98329061a235423b86471a3e1ae40dc817d02fe142c22d843306ea0dfc24786130a7a155439f873b0e12096419d899084b3096423c42ff85fe07cc21384af10c1109e2138541091312bc4f14427895e22f448a81ff17090bfe21382fe86a300841a881c50a69109e21388db10d5109e0f980210cea129424488e10546411421348e1891215642648f2091b720ec8278844919b278c25689b29197279425689b491531e7c15b48a1934e138c4dc45c184661702448c15909bd17061f485c090df02b40558332908f16dc2cd46fd8a8216ea287c45d0df9129e312850e86ef0aac46a8021039a2bb418e827f04963b8c00b84a68643056419083768fd30a0c19941f383e60a744638fc910d51de6318859c8ab71a343f4447b86260ce214ec5cf16422ac20f9c29d03e611ec01081cd13ca280c3bc89ef1f0613dc2ad47798566056481d447b85560bfe464886d140624844c982ff0a8221ba17fc9e510da280c490847b13dd07ce17f81f2884f2294423888a85ff008433a82ab0566109c44881cd0ef20bfc5808355040e278c43588c7123e07fc0888d290c9e34aa448c427055612264c8886b118e3e2448f442785560acc15184270ef20564244904510c6218427b905e891322f4445883b117e13dc3159062884f150415582a3084e3c8444884891f162144430884520d6173c3bf8ef089131504790889103fe15045c08b6d122a1cdc31284890be5224645e88a51116415c2e7848916aa3bc223dc48908f5109e01086750cba3be415586050c22056455a84df084e061c2928b1a91031ce474248798b9a179a423c3131e12410c2778f349083173c3e9c1fd0d611e6e2e786b08ea3218c397c5cf0e5b07ec3584377a0223ea214ec29d03e613cc50189e50c4a0564183830b061a08cc82a429d853a0dda2aec15106a1156e31285411192173c336877d0efe1d2c83590531ece24821bbc3771405128643f8a0d0c4a173c46e81ff0ab619bc186830504662b64829449f8c4a189c496437793ca21b4312807b13de13dc0fd833c80f700840ac8307061608cc144857b09fe0714571818707d201ec3a88a9e853b0a747b2832106ee27b44f1891f0c4a13dc244811109421cb475e8f61118d0dde2648863122e411c45f429d804215641bb84c9132221ac4f184f709120a740fd89e30c4a1e6c48f8fd3061a19c43be877f0f021ce4397868d0aba127c1da85ea8f373ad4463429d853a26ca264c5cf0bce173c57d84c915790dde2ac89ed004215641bb44f99e0619ba276c23f0e4d0dde204850d02ce13b44ed870b0b9e0a744d585e70eae2bec55e873909f2395c1bb83f0853b19d468f86470352072c28580c10539) (q (ReplayFast.packedGroup 6 0x31c4068805717560ef421f8f2d1e5602fc05e81ec8a330ed450a439fa11e320c3b28c6d034a31c40d98c870a32321429a83bb092226da0f6c39f169215c40f64765a0f2423c641843f1e3631d40d181a9034e2eac6378c8718f6033c24d8764a11f2eac6448a6d14d61ddc8128c8b07b63c1c05f80ab090629542e38bcaa11b049c636508b83e20942840d06718f541ae2c782229e372eac3bb8c8b1e3632223bbc777204b321458e8133034a31c23bbc777204a31c23bbc0bd024e31b463c8777210231d23bbc0bf211632240938c6d18f2193c8468c7f019a063402981b118f609f40d58c6f00da3cb4795877709820ecc1ec906b073942361e984c08eef15c42ba877718fd40968128c78a117113c8458c8703662c72840c2d12101422e2268443089231fc6418c81079e1c4a844c49b073d421e12e829aa10b0af41105083877a033c21f805905022f9c637806d18ba15c42c4839d19163cac84082d918f609f40cc8f2ca10308840148ff298bb0a045a5822707ee31ca004c43d06b60fca003c19d00aa0b040028f2d1e2a3d8c0048218800b00140038c5ca0ff09c4140828318ea31ec0ee82c11d2708643558e92a0fb162464448f981ea23e283dc0d920f331c483bc127175541ce6408e8918fd2c260939070947f320c1e88c88898b01bc13a8f2c87ef08ac63c82d118e9086e1b48b0883db178464541d797ce31ba08fc21b03da07ac1828a3f03d6078c13785c703da0c2c63b821b043a15c40168029004a01740c5815f098e075c64180dd04763ca45c68c871902115c08f8c8b18da16e424d83f683af07ac0148c7104a631dc10e82f303ae10fc06884c5191609dc83944c5843a13146445075868231e2839c05900de3f0479c8fd9032241c608f8c6ca0df3ee4836c34d18f141ae1ac8c7ca0d30b4463c5067859a31e2831c71319012dae0c68f5c8b0b16145b54d7f810e062a68bcd17188e0ef47164d17876a0ee462d4cad896a27c2483c98d0622258a47ac90706260c4447a49439afe2fe40958d16920b241418a894297b704ac098813319592efe5df812517b541863f78101107533de67b8c269a0f418468384131905418620b840b1901417e205837ca0b712fc5ae4b178c2a2c5a82cc727047e0fca82bc2bd0ec1415623083b0a09b2d3c5a5826ea08f18541788a4ca07b0d941c8400b80160e6a6cccd991b7208ac619502d861606b418248f386220c4c47948e9862623a27f0c3bd076a3122105c391005a082a6afc017005a0e425dbc04b1fc1239e4738bb6970302d4058807900ea2e02674c07300ee19941374cbf804e0ec2649c12319d12dce5b98cbe82df324c6af816f198540ae30b90158b8a205a114c5c304520e146e64a3b80ee01d451d4c9582de32525d7cbaf17712c3e5878bda888f02d40588508828b111c0a28cb88adf170c2b745a383fa168c4555011805a00ac15a500b8b86159a6a6c26f1a9a06f27fbc80909d22582791c67b0a1218bc7914fe5931613a44084fd389d2208a7e7c95f09ca20225f7c439086a0dd41f48bee9f8b3f14122902c9f8b00bc0ad901a9f7b0fe427e84d89f77197432d89749f6f09bc4f3c0d5012913e618884f913cd3e2630b8f889f173eac2ce4b778c422dda4b5c04d12d60e427c4c267040d3e0e2f882b69ee707e430b8f729eef185c30a85b69ee707f44334f6782b23d227b2c1cd0a6d3bb677685549ec318c417342fb854e08d417d4f35a0b62b7a768ced108013cce6dc8d4505823772497cb0d125d1b7636e8cc69e0707ec5b644d186e213443414e0785be0b8c0d8890b02313676122830a9817302c1df8d9c8dc307f43704dc98b8a15a25f1c4631c0d2e160d78b848e1b014c02a805917c50df61ad83f30e1a0df26a0cab306ca018a648c31505520bda4a2c17502d23242483c945062a241a660c19301a21a9a5ebc28b04a12e9622983ae91cf3c0c5d248938a66036c29b416b98ea33040b58cc4909307e40fd88e6906f20dc44981f9109120de0fe81fb106d2e365c680c28fc7372409981271a811a065eb81330fc5070634081c097af30340948bd68237058c08d4f2187920ea278ec35d088a0e72783c0ab017e120277bc1bd15da0bba778c1b31eb91ae6016802b0d711c3e387869a9dd317142b34ee38cea14ea760c5470b4e15a275ac1eb050e0882744c45906d60ec220cc41904b5377e7838d008ad70dcc26f84db0ad60d9455c4d8189b6137c22d836505fe406a289c5ed0a25082e026820a9abb087410243738c1a136c26f837315712d565aa86709aaf173c4408b6c9a8717442ee8ae4973711a41bc85e517361552694ce890b75342e33a84b90ca123de2e382988fcf1b54390442381e6108a3f2c19f11ed1f8e0938d288fc30af417747d182b2184418347bf9a86360461841e19bbe15d46ec41bf82b20c1a020c1bf008202ec05b850903c206fc31a805b003a004408484bf1aae318c0918d0a85f30a9c17c41e18f8a13d40f041bf8fa207843df81be8fb70ee471747bf89ea1f12090c1230242300a3dcc05d00b617ce307860105c50afe15385f283c3078405d80b90bbd078677f87e50fce06fc01c87bf1d6a1f8c2e8805f00b607843f085ad1aba1ee472341e180721efc75a87e30ba23b3c680830d1d821f6c15f81e09d83017402d82e905b93ad602f805d0b56) (ReplayFast.packedGroup 6 0xa04051802901660a348338220816700d409d80b3005208ec0d88c830f660a0452e82af05c22eac1a680cd18e108ee2b88c890b1201940c68c7f1916113401a813b016631b40cb806d00aa003c06f801d004600a406886a71e2a3f9c24d8495190e3214140823b0f66320c15782e11756193c0db84c119020f6416b451588a6320a0c6c03518da063428a8c7518f20b0463d82bd01a20a0c199c3410665145628a858f1911164e01a8c6d003a008c0688a1f01ba31ec7d582c118e9145601a802b0a2a0eb20c6c03518da003c06f802b0b2610ec22f845908a6321c6408c83033e01c40d88f15092632142cc818d075916662c9845f190e00d4636843b033e114c64181b101be003c22c8c8100e23c542498c85074e31e447e8c888b2700ac74b80350a2b2eac0c68b1c859f1aac3d0418fa0f6030a032c2810052421201ac03500ca0a146454065831e00d40798c6f00da03dc07a800f14da29ac14082cf00ca2eac64485151d2231fa28acc7500ae11347ec81b1019a320c3bb8c7080cb0b3c01a828118ea015c0798c6f031e01b400785991fb201945d542cf81e631bc01a828318f609fc63b82f5050231d40ee818f0182003c06f802b1e723c04120814d0b72131c3418c80831f00d406080f318de0074011818f033231c45a28c7a806b008c00e80d10a2a030c01a8c7b18f20b3c1a0886e8b23299c63c4515815e00d463d9075053d00d60798c6f01ea037c014830d0b2600d435b859108c611746438c8119720bd428a45918b2603dc07a8a6d14d616442c28c888bc3131c28545918bc2164a01ac5930d0a03cc6378199006a31d402b806d01ee03d40078a6d14d6021435a843f087a31fc64085911d111ad601580f501ee164c0798c6f033201b4007803518ea015c34280850046007406886b5190e08ec64146b594da29ac220844b18fe164451f8eb68d0b007401180d1018a06c406184571905164e00e802301a2322c2c980c50362030c64184550d09145628a8c768b33113422490728b27322c0798c6f03320c3401a8c7500ae01b407a800f01be00ac014851518ee077417a8593048216e46408599010a1adc0a684c70d8a1a163358c868b3300ac00e802301a210ec221844d0802320c63f847112b5164e036800f01be1b4c79c86b71fb205342268449098e31fc74e8c808a2b0c1c1284035a0d200d2124c5930b32184a051c029044500d60148220801f003c13880290442003c01a8c8b04fa4202050c3bd175500d60078271005241f4111400f8056005400e802318ea09e41398c7b18ee2eac007901306021a141158c72801f31d4068802304e2003c13c8c7b003a030c1398c770052092414a8aaa801f31d41398c7704e200a4128827b19161174640846118fe0d742318c87003a09cc63b827918f6028c05080df0056005401182f320260c046378cb90d6a1a1463981d9001e00d45d544fb83422dac1678c7a88df014c02f8515094a11040d880d114da29ac38d87250d4a11bc58e840900f20dac22c8e75098e0ec427d8f5d0b02005424688e089f7014c28a81b101a213ec249811918d9285622184671902341c23785b906b641624dbc02d07623a2482a83ad0876117c6408c8b190e26dc63a81eb18ee16e464483d3079a32145d58c7d164614541ad90590d4926de22f8c87087632241e983cd190a2eac63e8b230a2a0d6c3528727045608fc63983f303ca16e463b494d8b5e3222478c2ad1f3e3eb22bfc27b093615d474941d798f60674636819903ad13460688118899704cc63842d780f2116c2658c8b0afe31c463f8c7d0766119c0688a6d14d62eac1f088f10ae215d463a8b4b05023eac02787c9044600a483d84d105ae31b2478c359087e01641ce81271fce31e463690831de22f9c63a82cf18de09ec63d806d198115fe23380d101b20f7c292906d03a9132e63f8c7d08ce0a141f084cb20de31c2265cbab14da29ac265812718da016c7f88ef1002a00ac07b857f11c1132e01b8359087e01640d884cb11e231dc63d806f032609d47ec812718da31747f88c7501be3322169c2af01ee0b4a237c1b108ce3204683843d08dd22561428f788eef2eac06e80d114da29ac63a822b18f231cc5a0834d0ecb09a444a400b80160fde0d0819518f631c483a8a4680170ef40d8844d00b209dc03780850d4e3a547f383f70eca15d463a87c9057a3174636849b00161f923b2c06f04ee11341fb805903623e8434386a71fce0ef4068908918da317463a90571eb90fde02c81b10d4e3f9c1de80d114da15c48448c6d02323d7415780f707ee16543e08c72873f09dc56142e58ae20b9463a82810f920a7c14d904d0b8a16bc1748c7885cb15c42ba8c8b08c639da0f6c6870f4103465d58c8901a231fc3bb8c8b0b0e31e481283d305c906c60678baa831b0f4c64440d1a11e320c78d8c7500ae063405f80bd087e1d9463681b1035606cc0d28c7b18de321c638827900da03447968f2b17560ef40f6839f092232144a68c8b126e0e741ac8c8907b231f24a6c77717550e7e78d8c750eca31b40d88c7b04f206340d58c6f00da423c64181a518e2034402b8bab077a10fc7968f2b073e25342ba89b7191525361ce822b06b231cc63c8c89129a31f24dbc0bf017a24da0f6cf1b18ea1d9463681b118f609e40c681ab18de01b48478c83034a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76c1158c7518f239ec1a08c71031631ec0668193013a09d47d087c90f661b5408f876d0145044e060829f01d329b4535834f18f1013e0748c7a8017002c63a85711912013c0828c8b0aea31fc0898adb028a320c599850515020a620a2c04f19f2322402781051916002c63a857518fe15c40898adb19022eac63b81451d9631f20a2c5b908ce112401b83c31a0e0df42a985b082270ecc0058c751912013c0828c8b04f60f441e983cd190631f408980d100be06f463b8c850ae23a2464180d1142a143429081d518e1044e22f8459190e3204038818c809f002c63a85711912013c52a829b191603042ba8c7f14b631f408985b115b605146418b330b8610da0a2cbab07861e12089cc8917560f4c007cc850266003a027c00b18ea15c464480d1052605146418113029a31fc02f804f18ee01bc139818d190e117c65f80c2831b0f3463e83d3190a0ecc5d583f708dd013e64483cd00be0014068825d037a013c1d189b71d1d05360058c750ae20532089c00b18ea0a4c2b8811318fe05362ba82c51915044e2b880d10226117c0a684611915053664390750cd631ea089c05f0226030a0a2c5711912034401a8c8b0aea31fc22983eb07a2044e01383aa801715c4644828116962d3c3e4800b1906297414d826f0b8a16c44a683db1d75002e2b88c89169e31dc06882c519160a0472f811318fe2eac00582e5190d044e14080a10a2903f60f7822281d30d1c63840df98e6031613f908681670a6c129839e8147057463740a1991226dc835409d98f20b44846406d98ee064c2624065851e162472f40359912115c5368a6b01ba0a1401a848100c331e406e8a5d069e171c14d403597560f6c6428c791836132a007d06d18e1003600284d0800f037444a400581a2008c00e802b031a31fc0368c6f000a10ec226844b088a10fc6458c871902320c26a83ff09320a1409f4005800e322c0028c87003a008c0748be318e1001e01a8c6d20f2001c0028c87001a00d463680b318ea0194007818d18fe15d40a64007801a02cc63a818d18fe00d4636800f013a01846458575000e0a0c63d409d818200340598c75000a321c0c68c7f006a31b406f809d0362320c2c9828504fe044c6458c770d5a15d40f64061801a02cc63a803518da003c06f8291051631ec63b819d05821a72006c0b318ea0014643818d18fe00d463680d1092a321400681b100ca320c06085230b260a1413f8503191631dc2ba87a11ab60312006c18d18fe00d46368495190a0014643801d004600340c8819d18e231ec2928061167e0d1c250406181820852006c06118f60a0c0c7803518da02cc63a800d18f20af40308c7b00da31bc02a800f01a23f6479c821106822bfc1958c7705e63f041298298801b00146438145001a322c0518463126e0282030c18d18fe00d463680b318ea015400782c1028a003464580a31fb202841cc80b318ea00d4636805501be084c33f80611755028601a8c6d001e01547968f631e5602cc63a818d01fa31fa006c145016631d40028c8700da31bc0c68c7f006a31b402a800f003a15d40c78f2d1e563d8c10c800d02c20e740508c82831f0014643806d18de007401180d100e2320422d84d5046e030a0a2c0b318ea063463f803518da0154007828504fe322c63b857500de3b843d040b3850202ca062c06d18de063463f84c709aa052c64040b380da31bc07d802b002a0074011802914da29ac110822311c2160c6444065803a008c06880c50362030c22a8c82800b00a40028c7500ca0a34842800518ea0194146803518da067c0c68c7f093601b4637800f01be02cc78a806f18ee0c0466e40b3805202ca032c00518ea00a40328145050202ce05985710445051663d818d18fe037c01a8c6d00ca1f94354800518ea067c24d8055001e3c542628c77050e028c3358c8a80cb00140328c74800b00d463680050582065c63d4005831a31fc0a28c8b0aea063c01a8c6d033e126c00780df0166001478a4197831a31fc0a28c8b0aea063c06882bd066631e20c7c18d18fe00d463680df04fe0a0c63b8c7b05820b3c3f2414d800e31ec63c83411f71051601a8c6d033e063463f849b00da31bc00780df01a20a1434280a31e2a03a415e82c118e231ec1a380d9065605540e840a380da31bc015802900de01c463b80a3190103a601a907718d9028e22e825102b61a0a036c0a3191600d4636801d004603441428685031e028c645803518da065c036818d18fe0154007843b08ba118c22b86a71902321c6418fe706ba126c050839a814703a4060818d18fe028c63a8575006a31b40cb80df01a209fc1418c7718f6077483f82f5058215fc24a87610476321c64286bf03623c0464184c3029903a60c68c7f014631d42ba803518da037c00e802301a203a416b80c5036202cc0618c83058211542288c7b18f2321c640834111a6051216bc03518da028c63a823b18f20b0463d80e901a20cca11dc18d18fe113401a8c6d032e003c03680550d4e3f9c7d08687014631d42ba80fd843200341ce8069175503a60c68c7f089a028c63a8575006a04ec636819700da015400780df057a0abc07e848701663e843538f150d0e3f9c24e8219001a0764074839d0d8e1af2059c18d18fe00d463680df003a008c06880c50362030c641845508a2321c38a8c808147) (ReplayFast.packedGroup 6 0x9e03989588037009c00d46a98cea347a353ccd30b6d1a76157890a8d3318b46934687802a2662342c48b12a119fe0928ad88037004c00d467387d6232a2eec2ad1f590ea638983a9086917560248eb8823b047468b83bf07760edc622411d823a17541e283c11899175671083c71881047608e8e228b7b1f346f745998b8611dc1c28430844f0a341134593893a00822c8c62d1c963b7c6d2828f137916262f1825a8aff0f9c47583e48afb16ac5cc4577969e0c12290c5471dbe3da42cd41f5843a07d228ac11117d9141617481428a0717447678e5289f70aa45b744d18cf22b9c0a144cb964218e2261c0ff20c912d6107822e893b171c72d44998cb619a208ec11d1c7511be2d387a288c3224c24085328897173c2e88a2a888b360c6a3812718690fee2e183fb070610da210c45709050ffe2e788811cad0fde3f885e487d712dc25789a880df01bc77e43d181b207521d5d01106d90e8e7ad8ae4873b1d6c372439b866e0a621ccc1fd1cb10df617082e3051a03f21bdcd731a5a049c608435b89d21fba1acc03d06f61c3c040435783fe0cce39c8ebd1f06155a032c0650b390cae7678672862f0a9c45442f380963c341c842e586da3a5a16bc0ad14a50b3e412810111890a2e3b58f411cad0a1e33c8e5a84a3173c8294241830e010c0c2423b809201140c442378b7a1bd417b422380863cda110c0430129086e1b683ac84332354480421388d205ca108c4ff132d07be016824e83db17442ee87ca83b7372c6d3822b18d5075e2a385a91a0506de0dd81011c7906c682085e68343141c7b0419fa06a179a0cbc81f020222fa073c0e7205212d44ee419180f2116c59e418f88ee10e20c6cd3f19de048c616414d835e3b120a5c2ab19e905262bb8149196a04c45ee4149825604945e04145872e15f20a1c6791575047e6318c670cd630ea08ecd170786313a089c62f17ce0b82074c5c70901002e02e800a81bf1f8c4a140d18b8a15b2066c37507d23a2a062c235192102ce55a8891170a22c2050c82909d227da04ec5c7004101c681189f680db171c46d40658c1e180416f40618882068438d404f820e307201ac4251f85000e22080cb081e133c0a486bb0d6e047434c83f100060202007c42115ae0064794400d81aa097c59a4005801a31b483d80048017078c10d40059912003c01a8c83000a31d4140858f0141001601a8c83001e017c0688065000a110c21e8c8b19020a1403c80c2800b01b4032804f18ee09cc0378bab18f200d464181b1001e017c005805301a23cb47b187a1057a00146458285020a030c163834120310016005804f18ee09cc01a8c8303622eac029806d00de3cb47b187a1057a0194007805f000a03440308c8100f2030c141814d18f50186005804f18ee09cc01a8c8303622eac029806d00de3cb47b187a11f421b540ee80610b720a0c120831518f501b663c8a3703ad01960278c7703ba09cc5d58c79006a320c0d8800f00a6030421d845f08b211846438c811916018427d819f18d901860378fa10daa02ca027cbab0456037a01ac0d11912003c229806118ea013c02f81bd18ee07741e88483006a322c599800b053223dc12980650d7e3ce41cf906280cb29b43d082bd18f23be417640618502163c72f404f9912003c22983d114d629b403680351916034402f81bd18ee09dc59984090016077414d828301d231ec20f8429190231f422485b906b60fcc38f87211ec61b543d083150481003e0058c8914da29ac63f809d009e00d46458065001e12040388061081211345d5827f18ee03a420f8429190231f42dc83b907e60d5c1ce407186ba0d6464080c518f9003e5d583db001d01b624085d5090501960c78c89009e027463f8bab00ca32040628c7d077231fc644809d009e019464080c518fa0d6401a8c8b089a002c5d58053073a3cac2c88071053e31ec638827f019a01b2062c3d717f901c60278bab01a229b4535822b05321d94639406598fe013c01a8c8b089a02740058bab06ba01940668c7100e20e743888f39053e0a6413f825318ee07741cf407197560ecc1df84830a5a3212032c071009e00d4645827b18fe11345d580530b220a7c14c827f04a6075c63b8fa10b720774402404f813a31fc00580d119060314640806518ee01dc0de8fab18ea051402d8c6d1756013c18b82790225013e0c8819d009d019663f800b1756320c0628c81036e1c5c343818d00ca31d413987a1023e0c5c15e8b6b18d901960c6823318fe002c5d58c83018a32040db8711047e027464480d100ba0a045c680651f562bb4645807504ee16e40a58c6f062e050c3db418d818a320463f8c83031a063e7d78c74831b002c5d581b70e223ce40ee8273062e041464581d7073e0a0c7ff40c598fe320c21f8bab03620274029800501a201e47d58c75018a051463b829f020a0a0c6458c7b03ae13147b18761057a05361609070828b034477f81bc818b027406880791f5631d463f800b018a322c14280c300b631b408f8ff518ed047e21f8bab0362014c63c834118f6075c16084c51ec61e82062c43f175606c4029800501a208ac6398c79069a0d046388c7b0326031463b84c51ec61d8415e8b08822741d463d40a39d6a3f34137409d98fe030414d843b01822eac029800501a2094c089829f04c209a463b8c7300de)) (q (ReplayFast.packedGroup 6 0x209c27589c8948f291c40c49458b7201ba0b5c16b128a32546b04a67938a138c4f449f793ee27c2460ca67104518ee31d88c092332464273890e95cf2464274880095b700640494ad9921e13ac4004ac59fa627c2337c61b0cdd2b0e1898ade885710ac35a8816957707340104ab5932e14d2555c0ed030d2a961c1900a85c303dc1704049808a01240c545bf8fea13a446042fb846a0bec73e85be9543220426c49c7938e27ca1eec38508ee166474e83dc952f196c5c34a8f946a2a3c1ea8a7281e303c42bd4a739b4a199451a853b14e614e2547cda50cca28d429d85370792148238fc5c50e3d2a161408a6e94e7295c2904a6d843e177a210ca7f084129ae3b887091f7d12be25789de938f139c4e34a6789d6271252dc015012d0ca60e1835483430aac18e8f4915da3a7c0d04327864e0ca40614a539a7e049c6164a4789c6207a51fc4af117928de22982e480cb18c4141828500c928ae27e84d91f7a28741fe8f28943f2f9c1734a15843a16824fbc4e7138926960368bf1009a40f23e5c7cb134926de455876f0ab626ca4a7c9bb09ce269a49dc091030d23ee4a784e7129105c60b88f9089a307343e384d10d5923a647488fb11d20c5449d424f9a9230ec0938d8483e307c412749999d3e0b9a4cbc0af017e07424acc04715e11a0634089511ade04ac68948b783f207ec45b49518d022fd2209ca7d06a9103e2098951081e102c64e49519bc6105c6504413994637e42098de4812b02540c4494d9d8a061a398c7310bcd22d645a84e71159250e80882e48967183430884b2835b02c405e80bf035a069c1718943085a061a3f8c0930865001600287f082eb00140ba4893800a224a440c0051101175600285d48e3f001438f46c5800a1b12268c00509a1064600281909287001473c435f800a0d7a003c005000d24de0028fc491c30014470490b800a2a92480c0051ded23f60028e8491f300146c048e3800a2f8a465c00515f50bfe00282fe827f001409f47e1800a238a238c00508e11f4600290128f8b001480d456f800a15ba3ddc005175106f600281bc8f73001458947a9800a2d123ccc005151d1e5e0028aa08473001411c4161800a0582061c00501851e560028e60805f001401747438e961d0a3c5c1ff1ea60cfa3c4c1bb067d1de624e807a874307dc5b64347800a001c50e42e3800a02fc7838e7884e71304356419f8b8e2b820aec5c7012209ba081ce371c56133c6b440bb8fa2224205cc19f067d02de1228091016e0d9c1b88a80816f0014665802f06023472054c005158a2ad41228880812b34240c5405f834605f40e8405d81b233e202dc21d0ef1010606e8faa807323e408c400580be016c02e80391dfe001417480410f5216ac3dd405f80b63bfc002805d05d2010433b86510c5a1ea202ec05b11fa010202dc0051196338a00fcdf11b6a15d4705401d8816105c6544005800a338a008c2170585001602087c5003e3bfc02f83a100ba016c3f08eff000a007400885c504d602540848d8a812b1e5c3ca86e10f11017e00f8eff0cf20e8404a87c50cd2171402f409580ba016c2fe85f505c5017e3dc80bb0172017c02e82690bbe366475385ae803f09cc002878b1dfe07341778798800b0d1c17787c5068e3bfc00f8011003a059c081805b1cd200146578bbb069a049c661400580223bfc00e816702060e84054805d000a02542e38817146208ac54b40059dfe00740b380b7120200140ae87a584c22bb2002c0111dfe00740b38103000a01743d249019dfe0e8402e805b0fc3205c2fe85f515a11e961a6816b04562eba00fc7c5003e00445418eff07424054104434782ce09cc3d2805d1dfe016c00e801105ba0d1c0818c1c8f8b02e4054829a84e71f8413947c397d20b0461d427391fa02e4054805d00b61f140888d2d17ba351411583db07b2349469f8d3b0536099c1398c8d082e1f0a47eceff0022016c0a4801d11fa037a3ecc4b91d751ea63d487c50f4a3bfc02e805b003a00440888d31171e23f402e805b02221f645ec48fd839a040a475c7391cad187620683928b9b18d417844cb8c3a173426548db8b8a3be23cccc3d0f31234e3168654919712e402044278392109a3edc04b1ff91e363c68c5f0fb638fa3c6c78d1fc2314a458c385201522a607d80d28f9b1f342f248958a96078c2b4474f881e1d3a0b7c16f16e505d603a8cfe82df05bc0ba8169191d13561c8838d0b8636920a5c4d502960c1476240098b720022248c4911a79224e32d861311031234245802e84e7171c0c741a98a7606a4299423d83ba09cc11e4805825635d23ffcc931849146628c8a8501051fc603b8a728fcb02ac05f84828f9b102c2dd47cb89d620523dbc915095e24822d9c5b31c111dde58682308edb1ffc680476583fa0c5a259c2e50b4912a646084b309511d862d48da48eb72f0c0958cb68e4304a45da47178a6e069438b471f9a463f5238bc89303a214da38ac82902022322387cfe506223fda37acccd024234821bec60f06f90cae2e7832a8dab0a9c0fe8d328da70a9c69946c7837638f2362c60f055e3f5235fc3111bbd1aee1b9856c84eb09e413a8da88d6f183c302860b0c2207c466e8bd70b391a1e01486868d0b183434246b58cba2c1203dc55300f5002620580088d5b19e47b24519887e1462355c1a51ead) (ReplayFast.packedGroup 6 0xd6620a80cf06b10fae4fb86e10c750cd61158a64843b0fac5bd854716de03442e28761043a0cd430b87910c622c8402384cd071a3edc1b18087053e041410f85a487d72dec2a38b6f01a217143b083350c62087430b865d0556298c739804704de017432e86310556298c1f580470316209a5b7c21d05312a864658aa0943f0aac50f8306951f2e4429d429d81823b0a10ec335053a31d45bd8547146a16a40eb87610c6237245478021043a08340fa87a70702185c3f088a90f75087633083810c62151c30b87a711c21f8407888a9201e2dbc3dd8c73043a0b9a547c6310b5207345474b7b891231f21bec60d0c0e0df2244cffb09110a7631a86730539296e52d8620963b018c35ac34107e90a7631a8827163a17146d18ea1053a171430b81cd102e31ec35a803500c63bbc81d4b1d853a18d44138a790cf20734260853a95df0734655429d853a2722413c29d104d25360d282dc899b18c43c8838d06ce0d8c7938cdd17ae16920fac2ad03e912ce3188507049a13340f880c1096523e6577806290bb0c741444621839a291c4a645739d4215ec0c543d787b20f5a19ac3351ff6247a19ac61716f6171419a833d15de15cc40b86328ae7018c37783f4866b2bec42e8b7b152e322419e8635066a0d4c31086390ed21bc42b980ff030a04ec7c286390ede1a344e485cf163a179219ac5c5052a2a5c6748159066a368c3c887db110223e2644c65b0b8a185c40b833c96f72bec3108b7b19073fec43543358d0e2e040ac837301a20e1c1c087bb015224dc3e88245036a0c7c19a4afb9ff6231a42ecad9067a2bec31082a50c721da475e8f470cf2320c2758825200e196c5c3885c99070cf47a386790c4218e43b48ebd0c2e320c2e28499104928d62d48a348b13162437246e98c421ba47f14c878a221792474c21911d20e5c47a4c8584f6027a641c7f50fde3f8c4004c8188ce3b324ccc999060d31fe35683db143931f631e876f18b31a3462c4b4f969e395263dc679093131e66788d9098ef13ac4044c759ff6209a2bfc5c30afd31ce01c8be71fe202fc20084dc89af297426b806c98e311c421c4c6f9216224a11ecf3b0479318e25f83e481a708ec06942a190ca139c42e4045808a0a823a1cbe50e861512626c7950a7526166b88d2b024e303a2bfc0510ad9091e123857e844726144da42218442088c0578c4c80a30da40284c5991aa179a5fdc5e50dfb119c37e49058fde139443148f391e62412125c0bd049640b237ac6f5026604a45ef46f597f604ac68c42118422030a090c6f502422f421ebc3d70a7530ee6318c59187531b6465843498c7384c61b83bf1c2d31661e283b718712dbe5b7809497f32fe462c8d7896df025c0558ec48e53030478945d3938e174c4e445798a7e15e43948556927f280c5b7896891ab173c722421984320c5446a893e930b26144fe482993de1394414455d8aba0c4418988ec930b0de44e5491192220c4c4c24c5d8cea195262cc3b91af530ee61d83b91c3531361d883de988b112c6ea4c439a5e136a60cc353030d1ffe3ff8d388303196c33080631a8206025d6c5b70805115629d853701ba11542404b059a1a2c14632416b82d62eb2600cc1904563002620c4cf18b11bd637a812d024e32f20b7c16f18820f141e08c5e988331241e38e2e987b00ac1c84c159b0e31240938d4e835b06d40d6416f9c6639341e18c64824304845f6416b82de08ac0b547dd88d21eaa3eac7d50fb930360cf85b691a719dc4694bc99b6a04ac6964b4b97922d2a5fecc15076e304a3eecdf10fba30ba5facc0d1b420ef46cf4be9871616f2105c56304152f8e5f18c16830310e40c04be39b820ee46e14bb5a06e074a5d7c36d1d1e0b925d5c2911edd2ea66108c670b72315a5cccc1f189616e46214b9188aa14da53cc0dd14f11ef636886c1076a1b0a1fbc5cf07ed16f62de87bd19ca30b23eac7d5185a0eec61447d5877e1f525c7c47f02392e3624d8df696972d2c6f34b738b4e2e625b7c23510d91ef63de83b5184d2dae0608f54969730bc1dc8df096931fd427288be8dfb1ce43a58e57203a1bf2583c9e909ca208a1afcb0706be23825a2c15d04fe422a2e0c541165217045b64b439306139c4c54adb89ce25523dbcadb086511ee2a08eec867b11ec31a833d0f6d2cfe3108b7a867b11ec31086390ece397419e447b853a247c59f86210c6e1dc4384847a967f0a744c84b3d83fa2d0a59ac56317e12cce5758b2380ba0572590cf0f04dd2c764aa846b12c12c4e5f888cb00d927264e484e713e91e6616b87988b8307dc1ba85c085c702f4171414f9fe63d7407a814e82ef05dc19f406585020192054cb9101511ade2fe86b68adf29642b74aa58cf23aba02dc54f00b51a1e015868694b3152455244f18cc213c4137411385d2044a47cca5911f1132633a84c88b23169c2c840038336000a586c1b51e4524de80c89368b8305742e08e8a96130064047804b1e312b0e70e8c3f0772386219ec61b0c6a1edc2448ac306792c160918d58903b207427289da95ff3e647e882351557257c270896093e3412c4f8481b955620d4271881a955713944e9c4eb13a5291e0e68aab1b1522a6330861301de22a244ec315113927ce0de83048543099c1504825948e13ac27289c089d327cc274882495f71fd427588b8904f))) (q (q (ReplayFast.packedGroup 6 0x1b0c06180410236050414186b30b4a02642ba82f51e6102a604a8f3c807b025479e80bd0ac6025420485c5150210e450c83e9071e1a5c38c86c10236050402c844d007a09dc3ba86a11cf60fd204ac6170122029c04a8aeb127603b4054849d1cc62a5c6718b1b017a02fc52e818081530254575893b01da02a47da815c815302a432f809515d624ec07680750122185c0f58d1f07060fec7458b1f06063ac407c41eb812a2bac49d80ed00ea029c0f58345121603441c1802f048a195a0f5c27f012a24ec054865f014e185c0ac84d7211502a632f809515d624ec0768075014e185c30186011a0a02a4232856f01a218fc1c28383005e09140f585b511c22a6419e855905da31e20b0c06d02c2136232bcfc71d891196054809515d624ec07680750122347c1c183fb1d1611947588ec488cb0254575893b01da01d468f8a590c7e02441fd80a9014e054432b867a815318046828605012a2bac49d80ed00ea029c048815d0402347c7e38b1307f6297464e8ec4812b02442e286170d0602a4016802b00320fec58985310cba0252054c6830b8a185c05484730a623bec55940a98122171421a868308ca2e1405480a7063502a60e581c50b8a185c54384990a520d440548d1f1a991a0e05384a11912024430b86830cf6164c7318a970d2a0d14015809582120252341c0a70942322459a8a590d05322603680db1a5d1a0e1148ca1014e12846448682966b029c2d68e99166a2c8a650c0a71a3e2c8a644c0a7094205941a840a7814e34c464485631d162fc42288ca1038623f2650cca11913024469a8aeb127603b404885c5194632242a581591a0134d62e2861714c218242ff86070c1613c455e8a7f005215ec0c44d319a62029e03c80a7016a1f1c6974d3194b233fc6988aeb01da24ea698c6170b8a100c5304d2f80da3a2c1c2848299cb0c4417cc0911f7e1c0c75e86f11f2e3bac17c447188e201b22c4cfe303f216225c6c41d07152a4e7078b8d1a8d29fe30b856d0cc2184a52dc7c10092296c672820894b7296c1034a719cde2e4c38a45b39d463b42123c4b90d5211dc12344ab895612ec2d94883800e118c29c4849840e1c745924843809208123decf0d03151c7638e884903fa210a38ec8491105143e1fa865b0cba143c5498a7f0032196c30385ff005600b4052871d1d3a232c38c85a50f7a1b041db840314e21b6a549c02d0f6529fe01687b30cb61974697850f97562a4c53f8063050a143a697c6070bfe0e3c3c285a506d602923dcc1b50f71195e1218245068a04fc58945778cae15da68bc62d1a2d0a3e2a385a70c5a40144de80c1051e3a5c725492f842e24bc7f14d2b8c2e396a693c2ab169e287a690c2bb198f08c4096833e981707f45c54c098b96179a2f4c6310c2e19741558a6289ab18c42a38a5920160e248028d5d09a910362f4840d0b7517de0fc8cc70bee24b2519c86f14652fd65fa8c0b078e0eec6044d1f840608040174d1b85d618bc1784ce78b4e372264fc86703f2230a5edc02104992e16039807908692cde71b8e190cd638e2593c021164d2b8e5c2850a9287170c68d452b8cf22a9a276c9431d2d10f621e84ed0a551c8612e82068deb161c59b443d887a102c352467f95c62f6c37a867f025e2f5237acbdb0e422ee2127c6f5049d2f7e6738c21024634d25d2c29914ba037464f42d785ae39ea18dc0c106352ad658f8f288eb725f41d78ba515691d463a8875b026204945ef4d1d87a202f47dc4c9f818203a256ecadd060d30f600a8c3c993b0a0c182424b89423a620afc24b02be3ea262ec62f18b92ec664f8bb107723272227c44f089a37ca266c4cd1b2532f63018cbc9a33174416747eb80ee1e743f545af8b5e100a68bc5a70ca5344e5f38fe9030d343e25284d101cd343612281f49a130c340314d07858a0e3a681c5c701222e0a680c5c5164133fe691802f040615ba67cc5cf134d152e2e2854b040215b267ac65b033d1216277848485c30b843094cf18c5e19d43294ce99d122e94765843085f72ac43b4874b0de2352c2e784ef05f5339655e903a99c7170c5c1494d8cee25341aa4cd387060e243f04ccd83fa07ec41c45018c6630147e885c7012207f42808bee999715042e78b9a819b0ffc0668d2886b70d6c4324cbf83f607f441d483f83fa07ec41f45f38b0617ca4a6c94d197d33263bd818a998300e4754811882270aac18e81131e91101658f8404997f11e48104329864a0ca265ec60d0c22381a1d4c713075210da65cc5cf118d32de03a8073030d2fee2e78bfa996b3af437884c2995302346874ca381222bac645cc8b030d32860488cfa992b05541854c939db62622648c5a507a6167237ec5cf15be0fdc37e877c88573bcc1aa4429885210aa647ce9712b6117c50e4c8d8316322e076857a99133c342bd8f1898fb2a4c0038af700d931d61ec83db17e131ce075903a95df00b46a844c39f2e130c17c4a5b84da33ea171c1af05c51b165778a5b1d89023e04783908a03119c6ab41f58a9e07d223ac65f0cb6140429d8477204e018c23a8f6a835b19940d640b780ee02da1a3c7c7068d0ab615686c497af1884135881694572bec370821d16dd08463e38a2b04212e465c88b938dc22bea5c8c21d118114265c285088f9b173c3e64b6f9ff627ea413c5d11725133660383b91b29) (ReplayFast.packedGroup 6 0x56c4fe891b0c3632b431b87690ece1bc472e819b12c6056449d80a102ba056405981c9030213bc375830d061202ec1218190830302cc32d80b702ba171c0c0419b8cb6171c18a840709de3e1409d893b0303136c2fd8a6082bb056c43688ab0ece39743b7868d10ca21ac2e78c872019056e0ad80b7016619dc30a80a11f32196c34488670b262134435883b054e32fc699415b814202dc0598cf5014e14044f840b781660a840ad89190c66196c05b8677170e27dc0c089c882b718cc32d80b70cee2e1c4fb89c90226097436a863a816f2b4c0f387691d7a02dc0ae825c816f18cc0508f67172624644fb821d03ee2ddc31d40b3814202dc0598ad30c66056c0f387671cba066c1b0830d1392186c56f419b8166097405b80b303ce066c3b441e795a618e431e861f1386139c4ee419b9d7a2b4c0aec63b1f1a07dc10e83ea82b702cc05b833d15a502ce05b815b014202cc038899303362484464815d12d205641228acc833702dc059815b132607ac46481e712d20a9c0f581fd1a66280a059c0b3016e056c0f582290dc22292059c0b702b607ac0598b930142264c490819b1242264c03880a102b22b344648245927603fc0dc868a816702dc0ad81eb0166264c122897b03ce2322122c9930142339446440b3816e056c05982451ff6268a059c0a1055619ec73580b304b33fec7e84245816e056c0f582450dc2226a122ca6b115508a6114851f0a363832114c7ab0a3a05ca0f5c0a1012a07a65b789fc83cf2b4c03880a102b22b341b0893b01fe0c340dc833b0e063af40fe82ba833725a4464815d861e0be20adc0b710da0284010884d10a20c4419785cf10d5036e3be81b9196902de05b8851107602841508021109a036c0fb8cbf10ce170c76086bf10d1036e05080211716213205bc15b0cb61854050815d012a2e0406d8159159a07ac49d862f05562c8c1858aef0f8208ec05b85d481b7056c050815d1702171c04a822915de1f040cd802f047632a4024815301b607520cdc0a102ba02545c0822915de07dc0cd865b0c2a07a40f181e706363f1c7e580ed0d322354122862f19820b9a122c91b0d62247a114c0910b8e08a20cdc0a102ba2e0404885c7057a07ac0cd8229966625bc590419b81422e0415e81eb033607dc11488f30b8e0254122898d1346189c37e42458642231c3cd88de8453226c7c3893c83d702540ac893b16462b74577823b0fa1066e31381eb057a15742e3819b0dfa26420cdc2bd033507ae0508095131a258c67288c28337157419c87070d1a17ac2888f088303413c31d415d814205744fb85c5033624640f58cd7138e085c161830d030202ec4e483e90e8507ae0cd891902ba27dc137865b01422e1c5c0861503d608a43dd824500320d9c1b48365154218fc3168641161a137c58082251e6508a611480a083d7066c48c80a103d608a61a884ef045107ae0cd815d13ee09bc0508b810f7607ac122c38d1cce022c565824483d71814308865b0c2a0d9444886b8833705744fb826f01422e0430a862f033609740f5860f055e091417682590c750bb632d8b870b8a335c2b385d3058a16b432586490b1611fc7028ded0782382a12ccb8104de00bc32d8b8715421eec1b184ef0b1611fc12c81f70ac63e3436f8e5d1ca614844e342598b8a15a432586490fa9091604582031a0107ae30a862f033609bc122815704b207ac637426f8a96348c2d6879084b308041018c6e848b18bc30a8245040208ec1b98892848b1854317819b0b8a196c12286bb14c616b469188810ad5091600b81eb811634020cdc15905560c2c3438373048a31bc10187db01a105760cd826f09de18ec12c81eb02ba24f20f5c1fd1f1a1b944c5868d03d50576050835102b2057481d4259814207f412c8c0b04ba0d841868f35139109be31d81fd04b241744e4425d95b6258212cc1fd0a25066e48c819b0c7508a67848b4283d714442f5419b83fa3e1c5a14181862a0c4c49e415d894209620adc0a10c663e64649809513e2056c0ae830d06263e6c15583051fa208cc128874d0e763944602415d9fa2156c7f7415b99263e64050863315560c4404a89f10122171c7e885cf02b608cc13781f70d61056e2a087410bde08da076c28518f902360468389086d02860c080a1158a056c7ef40a181da3d1c2e1815d0142208432d8ae08303173c7ef40ed81da060419e80a083033f940768ae70b7e0c4c7a385c31f0e377c0fb8ec109d103b607680a102bb3fec7ef40ed81da2b147ef85cf02b71ac40fe85be81db208432d8f470b862b847f2822902ba29640c084e91bbe0c3438785bf05560c1c076815b19fe0d6a0c0c5c30c5e185432d8cd71d46151c1c48cd30c26224c44a868482bb1854410865b1e8e170c3348ae11fca18bc2d386490c9613a46ef830d0e1e0aac2bb880682370aec38486cf198d03e60fc80f881db07e407680f98eae1d643af8ebd0d961c2469040ed90f23f7a05ec62d098102a63168650807b205408088ae8077171401a86170cd100d6201803504ba197401a8cdd012a196c30586070bfe1824204825314fe0e0c08d86a30d66015c12f8697014a00ec20e8ed90e8e1b441c7819b190900d63038d050cb602542e2803d04de2c0c01a80a4807b196c30385ff012a17142b18dcd007a02a4540843914323a7422880dd071e)) (q (ReplayFast.packedGroup 6 0x36bc21f8059172e36a45348a4b1b55010e0218e7e800b000c0768d73000a012e1f78cda800b30440028dad01da35cc09181311a5a36d40d2804b07a636e2025cbe71ac60f0c3898a0b135236c422f8db7099e13d421e4005800603b46b98b2b165a0fbc66d8123026234b46da81a5019a0f2c7ae8cbd1d963a446dc4003993203b46b980030346358c0598d2d1822048c66d80e5034e36ac05880f500aa032c0838167038629a402e8da8800702cc0018bc91821000e0308dad016634b402a8c99019603b46b980b716562cb4608812319b6012c5258dab000a07441e8805f02ce14942978d630cd236dc0728441000629a46d88da906ca09fc13087c5049900160768d7300c236b40598d2d1822048c66d8a4b009600140a1810c800b03b46b98353016634b459580b700c236b4608812319b6292c6d5819d00aa32640658b2d03a6059c0be86691ac603940028db7088229a46d4827f04c22f6a002c0cb00d602dc52b8daf087e29a46d4827f000a06446dd8db104fa3f7458c40b380c236b40768d7316562cb47f48cdb182204c40598db51b7213040d28119005600547ae86430d3a157c1c840b381da35cc7f48cdb00c236b40988db507b236e2041cdb5179204c47f48cda80c3326420b837508ce03b46b980611496046a030c0ed1ae603d46088053082e292c030825301061a6c37f86a50a1a34740768d7306a6094c04186931b5603d45958b2d016609d41308668816736ac065806b0e3606740cc80b280c303b46b98a4b1b5603d46088053019601ac05b815702ce25b4349870b053640e4138827f050a1c6c0308da91b7606740cc8db7001234b46b18db101e6052c580415781da35cc5258dab01ea30440298417019601ac05b81570e4e1c9411f829b04e209fc142871b00c236a46dd819d033236dc0048d2d1ac6108c6d841578d4a14345da411b9b5601d403b80792032358c6d4843305ea1eba07ac443088236ec4718db681db30440dc812d19b60dec076810701d606e453b40ed83722f9c1bd40cd81ea3faa062c41710a625b205bc0b701b235ca05bcc11037202ac05b40bb8ac625aa05bc37b025a1dec66d40b39ac62f9c69640a1955e2ab4334408d8a8202445f78467019901b607c85e6809302840248253004201b4046893d016e173c2f380f91135023605d80b301da023205dc04901760c444f188c68177012411a85cf062202ec2f79008816701b44c8409d83f22e2a046c06d114901c60fc87690ee23af408d406d80e20124036863504a6028401081e704ba1da475e892d0c7501c6038806d01420124129802111561da475e80b315f501c603688ab0ede1a340ab8071013a0314050865b1d4602341fc804904a6151c30b86310e26302447885a5040a210c10f823b039205d2046c04904a6028476485471d46170c30b86311702196c04687e1040a23840f18685041610c42108a3711e1055e05080710cb602742a38ea30b86185c06286311702012412980210ada0e246698141912612cc0fa40c580da2e4c0ab8141018a246a0a0c06d013a0284038804904a6008431a8ea302b60504476888b145e0bea0a0c04900da2cfc0a0415b82ae01b405b8b71123d055e0368b93013a01240ab8ea30b9e231c48f84b10dd1055e2e789fa8283028402482530042226c18a82a9118e08d405d40c581420124129802112c60c54036866f0efa27ec37880c481670124370892d12c5027646a8ff900db0274464809d0c7601c432d8ae10b8602cc04e8049118e01b446140b3813a028402482530042226a04ec0710cb602840248253013a185c05981410cee1a24010825c8283012412980a1004225a2059c09d0166280c076c5f7009102ce038865b0c2e012433b86890bee272204ec09d016502ee2e782f7046e1bdc2f6819a816702844fd804904a600842fb8962813b01240ff82530142027401089690da6280a04ec0a10092094c010809d016602ec02481ff209e1b7447640bb923e02dc02481ff0142059c4fa8fe30b121b9418b87330d9a1a342ab82310bd6150c2368358816701240ff82e906ae1d5c05986e50e662db44ff89f50afa337c4d940b781420124129802112cd02ce050804904a600847c687ed12cd027602481ff1a8501c604e8c050092094c05081f9016e02cc03840b78092094c05b80a115c200845938aff028102de602804903f20284129825900e22b840108aff162a07bc106824d01822aca059cebf00422aaa04ec633009202842e1809d1fa227c4555806d83f61b72024c15b009201c405980a1016e057405380ba8093028403680b31ece02dc0ae8b81009217ec33180ed0122171c14a8293069a24ec67d815302c20fe46a640ed86520a4c47e83f902c2310a024cb81014201b40598f670cb602dc0ae80910b8e029c24c80ed0c1a183c3008b451d1a0a4c60c8a6102c2055c024835f0aa103b605080b302ba02dc2e3809100da196c1a78b8101da029c0ad8181018202fc1fc847109560ea4318884683030284059815d016e2e042e381811276054c47e41818cb62982036c06d0166028405b815d014e056c03880bb972627c2036c15b01762e4c4908627140606044b4831500da04ec7c286f703371e0c56f418181420564036cb81014202dc0ae80b31276109c0c08293032208e403640bb8166028405b815d014e) (q (ReplayFast.packedGroup 6 0x5ac40587f7100620bc416821703fa0c546c74093825e19dc75d85ad0ca218040e98dc901250976083867e83a73aec05b81d3151a3fcc019825c83a719dc09785ad05421942049c1d30569011e019804701260ad60198289816e09760838221869a19fa049c0b71d763d7c7f98f5d002a00ac05580bf01262acc0cf404780663aec12e80330442011c4f34221816e04bc019834d044219fa12ecff3002a279a110c10b0441096618a8010819b0334400424d97ea00f20bfccc319aa04a4657412f935227840198ebb00d205fc0f182171d761f2460b812f024a2fdc2eb8bd883c72234080880282ff278405b8ebb02fe223410b89a900d2078c0f88bbd17861bec3d68305113907c6019810682ff26a403489e1006602dc75d8107122a18a410b81e302fe2ef437d87ad060a0c544ae414f839a191a019c25d0cee00cc0a7824d11a1053e019825d03e209642d685ab142607f40a789cd011a285a0a7cebb1252189c0a7425983e2097433b86150ca217fc30c862d1cc6273412c8a1303fa053e50b85cf1aae053c2358a0e84b3236c02441f184ba19dc75d81f10ca218b449488731fc61b9434685eb08ce2a9402441f18066097475d85ad0b56284c4948873054a411450b41df854a0662019c25d0cee3aec4d480330ca218b4468892905ea0a94034819910e500ce01980488103077c04088ce83bf07f412c4033816e19dc75d81cd151e00cc77c850f06822aca019c1df039a185455284290cee2a3c3568ebb016e038432289a90cc2171c2e18033085a107c10385b1035e362c523850b09a6056408484ed03e2005c3d982b5051216141a08c3b00d2254441b82c10f862c3c46641df8cee077c02442f58cee185432885ff1cc605bc23f81df839a11520b7c1df1d9605ba176c1f90eee0aea163c1cd00910b0e7868c8b07c509be80c82c684bb1744311814f009102de12e80b704dd0aa63e08fb484eb07e4176425d816e0aa413a85d104ba0b0c176c39d05750b0e75d80b7106e19dc32a85ff1d76067c02484d115b10aa633b86550bfe3aec02484d10a562b62150c5ff170d02de05b827485132f8c5fe83c5077e36f213ac27504ba234c75d891d16fe3164372427591a6231212ec27511a6097416740b79d76234c3e480b684eb234c75d87c9016e09741378ebb02022002137cebb11150976268804884b307e4438417d82fa041a053c0a71a2905fe15287b516fd05760ae817f132d09363168690848f12e433a85ad0ca2346c32c42458b8e2b8467a860708061a8c2d88aef047609140318ab31d3a030422e89bd1e3d09165d58b6b1da61a6211dc2e907e908a6059822884730c541a542378b5a08da0aec1a302b908de3c382468197032c58c42058c02081211ac54f142908a62a38ce6844f0dac22c86950ee5083630b857e8417373463842058bf20df20ffc2c9169d07be32d850f1aa902ce2d3828f14b202cc76441eb9df201220f3c4fb1351078e1a1822717ee305c0978129177a3b9c5ec41d3a0723d720bcc381172905de0bb81ff04b605e40bd82ba82f33af43818179067d05de0ff86d90bc63aac3838177057507467368a1e838f296467f419d864e27ca06ec31b1f8e037452e81bd1545066e18d8a4e833307e43bb9006832301a40c0c1fd04620ccc364417586f207f43cf8b3c818b032c0624161934e252442b85f7115905760bf879882b736246c383b91805055e2048b90829f2a9435684670909052e27785028153169c054411b89720122086c787009103d656882ee81e72cbc2b440ed992e326c1158bb281d30aac4cc40e58a9215b2071cbff1b2d02362e785c7011903867599033029d0336080888a8067061c12080d70065031e121831f061102de10b80028167171466b8ec10b2201347c940b18622173c3129008814f20145fb4083879a3b2a040c1fb107901ae6928c07024e35b2030c1990989017e4708e9a80ab1994209404b815a0a147c5404386020a22019c42d01d22b5a002c4531f49000e0768d731822020c0018db3008603b46b980b7000636cc29680050fca074a002c0ed1ae6000c6d9852d000a32646088033018e02dc59681670096092c241847f018210ec229845108ae10246d78db101020d74349870b07e636e45ce8bdb014e3032025c0031b66010e1ed8db8800b30440018db3008610b40768d73000a060c66d8b2b165a048c0988d2d1b6a298435540438086000c6d9847f01da35cc002818319b630440988db5000636cc1ed80451b31010e0768d73000a060c66d80031b6614b46da8131182100160018db301da35cc05b8c11000a074c2968db5179204c40218cda800b30440768d73034a012c6964003816e00140768d7300aa000c0e8405581da01546b9400380be001400180ed1ae6071c60880611e163dd466d8015024604646964061965a2cac05b80ed1ae6000c002805f038e09ac070405f81da35cc05b800503a601560d28d2d00063044025c1230095001600180ed1ae602dc0c18cdb1822048c0988d2d1b6a069400281d514ea3d744a684be800b000c0768d730306336c60881311b6a2cac596852f0cd200146d68047085e2bc2002c00301da35cc0bf8d630306336c60881311b6a14946db852f0a1a00146d884cf0879001659680ed1ae6000c59586691822033c0c18cdb02fe358c0718167000a) (ReplayFast.packedGroup 6 0x3f3c45587691d7a3e34318874b056e0aec2f882a30f62224c0fa85d90466414204dcafb11561da475e8f8d056e0a8c04d8fcf0f62170c2a3856d071200dc30b86310cb6050204dcafb11561da475e8f8d006e0aec15b85f109aa170c3b7868d0e96158c2ec89ad0b9e119c80f85ba806f032c04d8547030200dc2d48ea315f618c4069865d055616540bc8ec9151a123c3a981591e7d05e6155831d03a1034e45587691d7a07dc0698f8d1279034e45587691d7a2a347da81f71f1a0aec7f6804910120734069816b97ce0482065cafb11561da475e8547030207dc7c680cb14761ec2065c4890b521714201854702f206041008075006e185c470871f11023a0c16984030c6a0bc4582902b097d026e01b83370b9902161558a3b126e00b4449407d8d1a32e42f340758406341410e406583ee094c75f8061039a3fec42181e515da259a030cffb1035016e2fb880e80b305ac042405182d63f6201bc5a91d46151c30b8631006e016c11a85a100a2093c51a876103ae37241c0850716a21eec3f088a90136095443640518b52016c02c805108ae151c14440518a8e16a402d85a11bea08d402c83e500a20f8202dc5a900b20e9c03285de80b300dc2d485470c6216743a4805b043e01641e48ee9150901662d48e03074a151c2ce8ea31e4a01841e5805880c316a46fd8ea30a8e3ba42b38deb0a0e1994205879d1a2e276202cc5470b5216745b186170f260f9c1c387eb00be1eec07b80ef029101462d48c3307aa159470180511bf611742d94051819e10fc2d48059076615c478e835d0e223cac11f8f4500a20aac15686b705aa01d46e88ddd00c2359a028c5a916c6151c30b86310b2a0b0c3dd805100e6131c65283f10e9e01f406542c396c603dc0778d45024633ca01bc0370b963fe201bc5470b523a8c1d985530c6238442ce8749074e0e941618c331c06110c2448e0907963ba46f58507080200dc3ce905f1bf50b0e1e784891c110ad63188f5105310a862e78886851318c42d08a6d0b3509be2e2803511f1097645783791171093e68b86651d81093632785bc848b33f462742378c721da475e8f8d12bd088631c87691d7a3e3440684eb12ad07c62e28d2a83c71b8451141df823600ca0e9d03b020d073e5498ded194e381428c8df68303250c10e416d93d205b44af82a7039d05b64f4816d0dc227ba0b6c9e903fa074c0b68917054a01243c38d5313d505b60fe811313120604024878713d62b941d1812d02da1cfa0e9c9e9032226aa0e7c1fd1a6627b20d4c1cd0cf2061c171862082ff02446c540db95be036c27c4175885e32340c3416b8fbe1f3a0a7c65d0c260c1c58f80fb091d04be3178d26825312f4019410b8c4e0fda05bc02f0fa23672053ca9b153a19a2019c0490066029c33b81cd02161152053c03302163aec1448f5d0bae3bc405580bf090214d2049c2ff060d00ce33b8ebb012604bc0b580330f8205d2019c16b0cee04bc29b853b151e3aec05b80930f0e05fc0d4834104de053c01988fd035e061c0834033816e0d0481c8f4b020e061c0ac80330d0202dc75d88370252093c10b831512c900ce0198ebb0d0220dc053811104562f520d4cebb0f9105fe05b816b0cee04bc29b8475021618541a7826b0b9105d67da867e82d7042c33b812f0a7611f429b8475205616b40b5878707c62d3475d80930cfe0b0c083416b825e3c340a7c6771d76024c33f412f869a02da085c10b016e3aec33b804901260882085c1071d7619dc0198049012604bc0ef810b029e073450886810a5620dc72188b7107104be0248cf50b8e00cc33b8ebb1df2024c097410b806619dc75d80490126042c67a819f025f04bc23b817f02d6143c4b9412f816e19dc564853b0352142c1a1845b00c5042e75d86770066012404981df03a604bc08587870d52191c23b81cf03c605d47448a0900320dfc3f84175820e05d4732410b809219dc05b810b069a14da085c049021604bc75d867701261cd412e410b821604bc0e9804903be3aec33b80330126041c0f1824d1cc9078e0fe8c9e821704bc02486770e26042c564853b08be25cc0e789090f6d042e05b812f00923aec33b809312b6042c110412f8cee3aec01980490126077c0e9814f039a04bc34041d39d7619dc02481d30127175c04941d38092170c33b8237006602a40e941df806619dc75d8207151a02a411b85c31fe6074e674852b02ff1b6c34f84950d8505d673780cd209e3e9a0b5c6f90db6124c34f41339f6a2a343e080351cc504be0fc88371c862162049cef10a6d011e08888368067011c33b862d0ca216ac4d48069117a024c0f880470cee18b432885a700663aec097820703fa2eec06681df20c104be45e809303fa011c33b862d0ca2169c2d5812f1d7600cc02386770c5a194445e80930b5626a40998541209e078c1cc4133925605d44e7412f8cee185424e82448127011c33b862d0ca2169c4ef40479d7602dc0198093008e1f047f9875d044104a60978c1702522f62023c033020e011a097c12f069a3002097c12b02660d3468a4047816e0d3475d80b70066011c049812f02d620bc4688a13020207f40bf416b917a3aec05b8033008e024c097816b03c6040481f882c82d705fc0fe87c9124e085c6628ce1025232c2097cf5f16023acc7f985d70052005401582250f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x82c331866714ca2c44096812701422edc56a424f8c2a0bc45b0424d8b9e25fa11fc61716be23f4103423d8c2e04b40938a8b05522ada0f7c1ef157d08e60938a64846b28c40938a90807b185c33186150cce041c01e42158bea17f430a828304fe0a1416f83050ab2112c5bc42018c2e185442441f38c2a0b142258ba683df29340938afc83cf185c390413b8e3a2a5201eca71014d003e0f78049001e18540f389a9007a205c11d80e10d3e0444486403d827626c40f381ef115e07cc01e8f9713520a9c36f86e3041a24342378201135d083631283150ec5080645781f3007a3e5c37287331ca226ca0f3c1e703e7012400781ef0282252a0f3c1e7130222bc5c5800f03de07dc0fe8ec1135d079e09d89b082c30b146e541418cba3be209dc5d10ae2003c0f786150276341c334413b828207ba007c8af027626bc00786650cc22e1c14c40e38222038a09dc8411365038e756853d1409003e4d985cf01c6003c4868239062a1dfc37681e681c7003c071890d135e170c2e7813b112e179c3aa8e5d0ed613bc3e585c30cca19845c38abb004229e429c413b81c626bc3328661170e003c48687ed1d7a3f8c42c40e38b9e003c07187d31111038e07185cf0b8e333435840e381c60a9445740e38c4e413c456813b01c613bc0f9840b051504ee2e7825d0725038e45683e907da22cc26c848704ba11ea007c00f0b8a26bc0f785c702260ba433287cb0652038c0e681430f8e0e2c13588fd061a061c6648883027633dc222825d0b9e07f47b6895281c7253c47d86d51169003e0f781130f460ba433280e31a2e170c2b08785058a05846f6841b082210546538dfd001e3812071c1ef05d200cc33289af040e33344d4820106aa3e5406c821514aa038c6cd4201861a19943128f35118e216c1ab87570efa17ac3388f8f052e119c2778539137507be4db89b483db1d343bf8f4d04a107ae0698679152e2e1c022826e83af116c0b241d1999e193c66c41c9849a1e32044c1c91d4a022474041cf88ae051a0dfccb711f906061fa86ef03dd05e65e98bc30cd62f3a0a2c23d0f41002e129800a80eb2ca42a087cc806b00d406589930532094c03a898f028a002c4c64145914a032c3708992819701d44c7810d0196012207dc64b0c9a3192065c0cb131a19d407d89810c2a0a6424e89911996260a07dc8a5127a0a9c02480cb131a07f4699899081970a6403a898f0b4e100c46d40758ba201d44c680fb1326032c2b882c500920e3c46d40cb90a2051449e85e701961d5a0a2c991006a0aac80b40fb9ff6264203ac5d10bce1d5c39c8f2f114900d607d898102f2263c03a89930c2a00d44c6853f009219d40c085d11736260c24e81ed10a100d60bc898f11fe085c01a898302f2263c07d8981104e1d643a288ff0c5217440a28986806b05e44c7803510a223fc49788a4806b170c03a8993006a07aa0c0c179131e23fc12c893c80eb05e403a898e82f305e419e899282f3012433a8179131a18544c888ff0c4e03ec4c085410b9e2e6c4c181810e5a21420c0c5c7093a157437e41798092053e2d3862d0991050633a804881f70cf44c980fb0b5a23fc4c3862b028201243c38d0b131e1814300801111620c342ae814f0f0219b427b8989037e3cfa0a7c73d0a8a26420a0c5cf132103ee4c680fb1726264a07dc0fb021a263a07dc98d11fe40fc45240cb9d7a24b4452407589962642038cebd1f9e24144968b48806f187c25140018c6200040388253006e0a62038c00b0c62000401b863505e20ad201bc1791ea1002e318854700ea000451d8617055601c444985c5091200dc04a8141019628ec32e82ab0c26053c183830501d203ec7ed800b086d050604a82ab0cba185c309820d01f63b54065c30d103a101c19784f70137173c4f640718402343201bc6310a8e00041558a3b00ea185c01b8afb043a07dc100889300e208cc04d88ab0ed21d2c75e82b70be24144450409b8c62151c03a80010c2e0aac10e82010cba00dc53185c50c2618d404d8f4901f62ebc1438140813718c42a380750002185c155865d006e298c2e28613158218d4065858f02820bc404d414189762e3a065c21d1fb618c42a38075000228ec30b82ab0402224c4128a1f0c620aac449865d0c260c040c48f0d1d0501c6318854700020aac51d86170cba01d410e82011126101401b8a630c262bb4185902d01f61c8c5d7831b00e1026e2de8bcb169501c655182ab060a2bb451d86310bbe2b8c19385a5010e297416682d90b7a073c2078cf88003122457d88ab0ed23af40008f8d03f222ac3b48afb0136032c00085c30a8e3af47c681f70ada012403880950ee21c247df885080e33af47cb80ff0de214ac6c581cd084a342426140018196026c04a884d000207e457d400195f6026c065809511562134024876f0d9a01c4118893d000214aa065c0cb15f622ac3b48ebd043a07dc7c6895481972bec45587691d7a08740fb8f8d006e1f744a5409b95f622ac3b48ebd013608740fb8f8d18ee255204dcafb0196026a069c0352055032e2e1861711561dc4384804901a6032c0fc87ef006a205c7df881081a73fec4b340cb91561da475e81011f2d026e57d88ab0ed23af47c686310a8e026c03a82b70546185c06582010f62224c7e740cb8136151c03a8afb11561da475e8f8d0c2e) (ReplayFast.packedGroup 6 0x236c1fa80770137193c201407780ca236c33a80a9058a026c1c74075809201d443d8a6700e2019433a8ce5027625c203ac25307350196032807700e222ac3b4876f0ee23af4366870901ce01d404a821d03ee055c4cf8d21118d01d603b80c500ee186c0af88ab0ede1a343b4874b02c605a403a88ba82d3057c463416380ee186c0af80e711561da43a5873900e21704463415f80ee078c0abcffb00ed04564cd899f1282173c15581ec81cf039c03b88ab0ed23af40af8f8d1ff601dc032833d11561dc438487690dae267c43e89750672095c1558af881cf057c03b8ffb03f221f2032c0771726039c032807711561da475e81571ff621f449688c680cb057c073807711561da475e8157009204547fd85c310fa08747f180651269055e03b8071012a08740fb815f1d7e055a0afcafb00ed055e03b85c50092045600988171ff63eea028cf4500a1039e03b80c59ff6288a03bc4f3002601c403b8a25012a170c062865d0042205c4d08a290b9e21fc2f380f911b9031643f8a2912ee17dc46e4077818a01c4073807712ee21fc46e82a7208a28a203bc75700e201dc048807a80ef045403b866517de28a208ac467135a28a2074c1c31db9039e0468a28818b041446e4077802601c43bc9001144901ce234800e80e301dc062807100e6003c4f48ea3206227aa062cb49103e01c408085a2814f16b43178d0a80e327bc40f8071009201cc00787870972029c45388d90376188c2e8876d09f20c34189889f111e18bc62e81ff01d1029e038804900e6003c0538247160d029e2a9816c80e7207c0388073096e2ac43b887090f1200d2039c829014e0314419807100e60ecc024882b095a1d6c1cb8df100d20912062c0a700e622fc02486750152064441840a7917e0404024867500e200d40dd81b7067e257c38182131d7a270415d813b03f2218a039c069117e03140838bc10c9e2f42038c049014e01c45a48073120a17dc7e740a7822a01c433c8073014e039c41488ab0ece39743b4874b0cba0aac57681a1154e08cc1288b47144104565a48073014e039c41488ab0ed23af430d8b9103ee0adc11082a315da0794546815e80e301c44e9883480e3004c08a85c3050e01cc0738829115601c43b44115969201cc073882910fa3f245114073809219e403981150277004c24e4115814e01cc07388291b9e2e42039c04900e6034c08a87f909d622ea08ac0e7105201240698b9103ee186c11b407393d2004c02480e7105222ac3b7868d0ed21ce403985c717f6205c463883512ea058c0b88516820b07f419940e781ce012207acde918620ee46f940e7814e1f6400782e9020e01a40cb8bc0818b040440f40a7969220740b6801300922d2440f8917054a0ae436f86e309d608344e0895f0b860a1a050c1fb046101de4e084eb103d01ce5c883a11035012e046807a807f0f04007403d8b9e280a012c5270091004e01280130c2a19cc2608b9e804b3ddc009c03d002601dc012807316d22d4201ec03f0096027c1a6803c813f03641b7404b807e012c04f816701b218547e382f1208e07540828b65014229ec7c48b1704563ec400140a18c2a0bc405380a116b9029e28683b307a60f6c1ec8525089e2d640628b528143198c333812b02622afc7f480a6813f18541a680a0807f00fc073809f01ea290457a820104a903d6025803f01ea185408a811783fa232208ac6170c2a27f207ac0e71456045451f80f5197e185c46141158c2e07f42578f7301eb31d45758b0b14be074c0938ace81cf3e2467d409f8356045201fc0e7022e041c30b85f50bfa185407a8a4d057a0bc419b834105ce2f9c518871511561dbc3468a3d14a2291451c819304f2015c0b4867d1492079c0ab8a4105b600fc129825f145a3fe404f85ea822f041c30a81170e2a28c208bc20f11561dbc366822e81eb1854177803c81cf039c08386630c2a199c07a8a91014e049c17782d1151503d630b861514e1039e083861501ea045c25f80e7161604b455440f58bea17f430a8c1d01ea0bc208bc04b0cc6041c0f7853b07a614e41eb86170c2a199c0d98ff1022a00a400a8a8305e207cc1428463022e23f406a818f14561c5409d41f38c2e17e42fa861519a107be02586170bf217d4331861507b614dc33f81b3000e1a9a0e9cbe718e506ae5268afd0cc6199c0f7812d0356029c07581d2822b2bf43318667149a07bc096877b014d012e30a804b1fae2d82050c1cd1a1e416a025cb6100962c440f9861505de185c168811916761f0419a8b248097012c33186671f8e082c5b0834111562dd43b786cd0d1a045408380a1042a06cc5d1866b0bcd085630a82ef0bea17f456a82e7024612d208acb11022a40ec0d581f2822b18541778b11022a07ce11c8ad48097012c7e381f304170d340e1803c84032bd430a82ef025a08f454a81ab022a074a0f9c04b0c2a198c3338b1116c208e41778ad50356045481d81070e2a0282025c6150416185c100871d0096030c14f823503e6198c30a83a71ee2115c4418c628403082c100804b053e085411ac34d16c108561008235009717e42fa861501820a04149804b05e2085211ac6150c2e2c944bc87c11f6a33ec08c8ad50e2a08d2105c6150c2e02b405580af01b203541278295047e082c38e8af51482095611e812d0ef62a52105c6671456)) (q (ReplayFast.packedGroup 6 0x44514153800223220a6c001124104fe000886c822f000442a41118002213a07ac00112d103ce000881281db000443b40eb80021ff2072c001140501ee000807b200227f2069ce410185032600085cf1271023e00082a080ff170c1c180e480c3136c032404586a20192005c65d05560452000c049001622ac3b48ebd15f600047fd81f90de60aea000c001190500de0fc82bb02f6096a000c07f0002034c2e281ed00160182000c07f067a00045bd400b8016119c477400b80fe00dc003833d0016023c03f8037000e0cf40058489058a13bc022807f006e18d400382f1058a032410e820307ea2e1c29780ed021203ac46a844481db06145f38c1c811f23545ab40458c6a14d41788a4b137100de03f80c9043a07dc01b8045067a0004455876f0d1a17ac8188ffb0ed21b5c20c89d6808b0114523808e806f03b4064807f043a07dc7fd80f311561d9c395876f0d1a1b347fc822d206217ac2e5820f110a119c2d48a1d0912000443a859f09de212c0888395006d03ce19e903100022212076c0c900fe08740fb800f11561dbc36686bc819322ac3b48ebd00fe02540648ffb118e3f8c496891f12ce0ddc14c40c980fe0254641408f9f6a362a03fcffb172627ea03ac5c7086a023c21840138c62004a038c60903e501ae26c806480b300cc0078661039a1f1c03a8143035a03cc028c283027d00c60248007800e40ac2e28095006206843e38679152e06a435a81ea806319e40038a97012a40ac2e2801700621d8410e8c4504dd00c60e6826719f5001e003801700e20a4c01885ff0c0e16bc0288059143a31fc1e78f7f0b35016632d902f163901460e684750d5900c60038295052607340b4826b030e00c46c58a4704d2005c0388d1300b2014411b814d18fe045c4c24059839a045c0354051800e005c17740318f8e054c108879509a6287200bc4b90065001e0388007002e00c4174826b03022b82018c00704d62eb40b4401787ea09ac0b440078f8e01c433c81cd030e0b8c6c58a47001e14340b38337071604247868017044600cc0798523191e046438680310f66141442e82e9037e001c5448bb117f203d45d0843b04ee03240ca81c100b100c60388d8b1e1a088c0198c8f0f8e19e40e6818705c6291c08c870d001e0e2c0798f290a4608340c78253006213345d888fd068e2fe407a8ba100060984064843b032a08ac13d81d915122514615403180e2362c78682230066323c3e38679039a061c1718a4702321c34007838b01e60424018820d04a6059c327815b01da06fc0038341019210ec0ed8ac300fe09f40c98050844701c40e68679041a28ac1c587c7030e0b8c52385b70446046460a411783ee28ac08b89fc846f19e43d28170846b3714032422f8b9e0ce480487030e0e17b43a5868d0819089e2e381688443160c2c681148393066c01985b681e719d429c83b301e607243c689731e1a0482079c3b31fe200ac07941c98c9e0ecc0e4897304373c3460e411d823a0f7c007404d8716013461e85c718d903ce4b981c8810b17142a385a719ae03cc2f48f930b21004e00980848267004c099421580260eaa109c013044d017e009805e841b004c52d420b802628da104c0131a05080600984ec83f7004c17041f3802632f20f7c013156903f600980fc83db004c63d41e780262c7a0f2c0130435078e0098e908073004c01c41d380261de20e1c0130b2506ce00982ca8357004c17241a180260a1a0cfc0130491065e0098e628323004c34e418f80262e0a077c01301dd05fe00985dc82e3004c72d416d80262f2a0b4c013102d058e0098e9a82bf004c1b64157802609b209ec0130a61049e0098668822b004c30940e39fda2022062c2ef085502266118d77024e34da03ac013102e07340ba40718026073433c85c7027605fc7318091127631ec5848abd04122c82032c06500e901a6007806905d62f72032c0c500ca01c4044803301c2003c48b89db00d204445ee864f17d9032e2de800e811301c40328075047619dc044811305d20ca40248677154e188446d80e2811301c403280c500ea08ec089800f0196235c4b882a70112073450d806909ce06644e8819f10f50226038806500ea08ec17486770652044c1aa8115033e022453e411594ce032e009807100ca01d411d82e90cee0ca408980cb17ae0122073c069001d032e10380ca81c7035436240cb818a20fc032807505d2003c0348c0680eb019403a80ca818b01940ef804900ea019406285ad09720f7465d40c580ca012425c803300ea229c3c3899d018a038c62e903f1205038e0328049097200cc03a8995018a019425c803300ea229c3c3899d0a7e18940fe82eb0ba2140c3fd85790e6e1cec24b82bf0229031603a806503be266a03ac075117d02a62338099820a32ca03ac04900ea0e6a03bc191001d01d603b800f032201d203bc06500ee026425c8c5d0f0e01d4054830d062204bc42089748153019403a87871bbe210451340998132019419b807101c212e43c382eb0152119c3f181728153019433a85331dc613bc0dc88e70a0624ca04cc01300ca19d40388337015203147318779027a0cb404c40c58152003c06283131226332c49a40c5801e03144898935124611a431283f6818b276c07189ec8153288c49880e3140d01de2a98075866e0a64032804900ea) (ReplayFast.packedGroup 6 0x8dc614405180a233aa04dc15900c1025e6b58e4f099e392203ccd3f1bfe04ac6164055843a30a2022cde5185a08f46f74021808a0a640228001004201ec04b81cd06ee0154000807b00f1025e05581c502a232aa03dc665008a01ea03fcec900fd021e02280870531024e117830d09c6056418340878092011433c807b0302138c04b4001808a04fc32e804902d200d40a980f90002179a03cc09b02b10116022815909c6039404981e90096063a022c0790cba024c0f480450b8e024449d813d031210e421a83750af60fa40fb823301ca3c4454f40458136024c0f48153008a02d403083e90c220c2c07282330a822a7c3a6873b0ff5011603c8007003601140c38087039602ca043c309060e090c308879703420182022c079000e006c0458087008a068405b819d01a502de03c80070036022c0228087016501160228061032602da059c079000e02cc0d087b9018502ce059807981aa056403c80910386306433d4079812607a4072854101aa05640748f49093e042c1868079016a076c27784870c222d5418582330e82054c15280c880f3042c18680d502b203a406384271e9203941f480791e4a2bdc7ce82ff03da076422d80c5008a180c30680b71dae1692085c0e901ca03540ac83070c22076c03080c507d213bc7bd81ec81d303540ac867b02e203a4184830704ca18440c381db03ae0182074c0d502b2197418680c304ca0bf40c38add034e03a45be80b481d303941f48f9d03da18c40f384a10801030e18680e502b20c2c30886050c1e0aac0ed806107d23c9406187d71f3a0a342d281ec81ab024c0f4817b01a3023407240c5818e3d240ed80611e4a2bdc55c845b005a15347be85088127024c04a809a81870c2c18481b515e5024e049801b0cba05640628b870cf606740d08529030e021c061824305060c22049c65d01aa05640628b870126116c0ed861106920c1a049c0c5000e05640638427088e030c04982ff02ca03a4308860f05660ac4184824104c6076c46580d081ab001c06a40d7848e37e206ac09502f503160ac80b5008a018403c860d06e2171405b8d1f0fb615b205ac15900c902ce09d865d0122171c0ac8189127614a409e806101e22fc204dc4e3031d025e04d9039012d026e7a481590025025e00981cd02b2015602a8186811330d46f6823d1bed01465e0823d19d90036044800d00a2025c04d9061038200cc29681b9094a03fc059852b1f4e173c2f387590d5e1b2c05a81f91172039c09b8073021e063460d8c60816b039c11840b3801a014404d90611cde1cbc7d3409b801a0704113902b1cde3e9c04d83ff00e622e43b280e30226413c066409b84ba080c0808818812f00347d3800d013641840e080970226033402885cf0bce1d5c3ac87390e8a3c0c2a28e6f059e169c059852b0c5a29e4539409b801a070404b8113019a00cc33c809b059e346410b8011061a0d543e4864f02c1026e0288227001a070404b8113019a19e41148e6f1f4e173c2a0809b0e6e1ce472e87570ed632042f2409b8ff609742aa4097801a07040288097019a026c11380e304b20c5416782291cde3e9c08586d500e622e204dc00d012e070401990391eba070407f804f0c9e048204bc00d038219e41748355001a0704174878f064a025c47e800d0cf202d47d385cf01ce30d204bc323001a0c3433c8a6f0a7213bc1958fa680a300340284089802e00340e04051838200cc04d83f4801b03fc33c8d8b039a1f1c0038185001a14e406b903901123a1c7638063002a014404b408981fe00340038679039a362c29c8169085a022400b8a788113073400680ff030a09cc63f816a80ab073433c82ef02863bd402a400d81fe362c06a80ff001a07346c5867906820fd402a400d81fe09340e6818502862f9c006864f01fe0734090400d800e073433c829b01fe06140d78f95050a0a046c5800d049a050c5f38901098206fc0628631011103160c281af018906fe07f8185035e003406282e70c1e3244044c1bf03d60222126c1cd030a2f9c33f4055824e03541358054849331a46208bf2848f38042678d64848b08ec70140bd898202f4329417b89c2138c0bd400f876a003a11fc3bb001d08f61dc800e84770ef40074239877e003a11bc3c3001d019e033800e845b0f140074223876e003a10ec3c7001d0846256800e841f0e5c007420d898e123a0fdc4c71d89019626e806483b7137c03241d987fa01920d0c4fd00c9067627f806482b305640324193891601920b3c48d00c903f632d806481e70aac07940b5817e02d202fc05f01f903ce5e2819c816b02d444140eb855e07ea02dc5470c62002a009c0e50092083c0f481d9041a151c00081db0cb6016c1138d0503261c140d8814d061a004c0d6405b8002016c09f85e70eae1b5c75e803702a5016e024820f03d2076400085c302ce179c075805b01f20684079420f81ca1e6c0fe8152841b07b4024820d0b320fa407281bf0e622f92106c5b5037e0b1408381c11a21080e1bc800e82df05bc00741f78566325201ecbe9001d0006000803c83e70004126405b8002016a0f6c001140107ae000893e83b7000441441d980023d0a0e0c0010e2906fe000844a835b000449241a9800227920cac001128d064e0008992831f00044e541818002217a0bdc00113a9059e00087f282b7))) (q (q (ReplayFast.packedGroup 6 0x5960b28048833b042c024408f8592088203dc2c9033d018e179855f011d001e003807a8043001c0104001800e018c0004085810a0002034c00700d1066e00388e88283050400040fb81f600020a7c001000e053a097c12f00010666003829c832b001c521418f800e2d9a0aec00702b9037600380dc831b001c0cd418b800e1fa20c3c0071a350606003824a82fb001c68e417b800e2e920bbc007063505d6003891082db001c7e3416b800e2cca0b4ccf10001059662e800082c7345c0004161800e2c8a0adc0070e51054e003821882a3001c4cb405d800e01720a6c8db0001050e0038fca827f001c38b413d800e23d209cc0070992000209bc007120d04d677180008263342c000412d800e23da00dc007003504ae003886e8253001c250412788f20002091c0070ab9046e78f8000822f3be40004115800e3ee2089c00714b9044625c8000821f1944000410d8c960002085c6750001040e321800081fb18bc00040f98c5a000207ac007066103be003832c81db001c0ea40e98b4e0002072c5ab00010386003829881af16b400040d58c9e0002068c655000102ce3268000814f001c51940a1821a000204fc1970316049c0458af080c3001c04f40358092001c000803500c20004008864f09720342043c00705d501fe006882280fb00344004079800e261a036c04900da011403c88c30002001c36888db053101e600080e70cea17ac3ac875f0d961c240508fbf1076226c09d88c704ba0ffa036c001008a12e4030d0491dc500de0008037002101160038034806f317c3278c5a806700343fa40318af600dc179401196b60044019818d00f200c438980450af60bcc05980378002190c2af80ee806300c46be8033031a01e401b852502fa035c0324037802200cc25e8078806700c46be81a5185a2f9c7f481190bae33bc07b81311bfe00043178b5b055e04540188d7d002212f4678852500c2035c38980450abe30f2018c011185a04b45298cef176e032c3bd80bf1e1a3a5a008c007185a00446be812d14a633bc7e3877a802300040038011185a3fa467781311bfe12e468e4011800230b469f812b023637fa006c049001a001c008400d801a001c7d98034801b0004003800d006a00c448d814f123a377c2e8855d006601b44224033800219d40f840318002001c00680350cea05dc605884511da04ec56c400d800e0034008c0350376001c01a833f00fa1c1a006c007002200d40dd8031001a2302018c001000e00d40dd80490cea06dc19f87030dae3af4082803710ce04ec4b14011800201240538007002200d40dd81010422039c09c833e802f0004073809d1782193c5e640118002001c01a8049002e004405388bd020e039c0dd810117820b5c5dc40118002001c01a8915062600440a789e0802f13ac02489bf13be001c0008675006a22f40dd81010d8e257409d878b10c100360828dc6800f01240008017001a00cc018864f00fe001c083809c80ff000400b800d00620ba403f80e7010e0bb442240878002003400b80e7006601fc25282a516fe066437388610d1e04d2018c087000200c408381df0101031e296804880630b1c01840598c4618944f040318062000406a8059018e0e2c33b8a791f2a0d5477280cb0f7a3a5a063c0010cee0d5402c80d51dca15cc0008b731f2a016406a8a79018d016600081df00020164094407f8002077c03f40db84ba230a04ec0e717a101fe00080e700660274327807f020e12f40068bd0813b000403f8107006612f4006808181ce2f0203fc001006612f403f8677000e0734040814307ea3be453c8539036a036c0658e710139036e22f89731416086a040c001006612f417480e10c9e0734003807f02423c347338c8f14f2003a03fc001006619dc03f803101aa12f40e680590c9e0ba420180e1154e081c4c28081106e039c28a405980020fd402c8ef881ab077c000407f8002077c00080db01aa039446185c308de3b0403f828e81cb036c06a88c3000211bc11440db81aa22f446188c50b86083c024800d020e33a40738bc681ab00040ef8001006612f400681070aa61fd427280fd044e081c65f81d081a72f0411d8cec81a3039c62f40c99d9602ca007c00f01a238ba007c0c91892003c62940d19c7e08f462f40978492040c11b8096819308dc11d8e24818f0ebc06540b3816637d204ec18b02ea2562047c0ef0af5007e001801f1e2e124c248408d892a278203dcba502d900b66128ddb047208b46ec8ecb1bad008663c858f05021ecc52e8d5f0195004e0008c790f661f24140802d0c5a08340b1400182a6004c010803100010086010808d01ca0274047807b03e5027604e85f7027d027613a8110811b0004043c00d0091000600980e50b9e00d4000808702a603d40d681a90c4a036a000c0350002031c0a9808d013a03d2046c2ab01ca024c0c7400181ca000404a808d03d10006072800100f6045c05880ec80f703942fb8152800300040ca815b00f604440f9806c80f7025406881e8800301ec00040c781ca00d4382814c805f064c01740c5839635fa061c541018617946948757082223aa061c4150c3902de6038d250246333a031c64f0db6181c2d385ab0c5a1b0c11f86d1171a018c7828f810b4901d61c587131e420d8c03a40b3848a30ca055c0ab184e08ec6f040ab801e) (ReplayFast.packedGroup 6 0x39c01b40058026039400a803f0069000600980e5000a1824305800104260292002c00500c1003603f803303fa0032002c0110006004c07280e9003a30f406a80f900c63fac002401d8006004c06a80e5002a047438984330306021c001801301aa005408e801d0366001200ec003002a004c072810d01aa25cc74b853302510056001801301d2039400a80d503910056001801301ca06042398015003a2d02000c00301ca035436d80010d82088c361401d8006004c074810d032e05846c68aef0d290056001801301ca06040438735021a035409f81070009004e00980c7002900661f0800a802b012400a801301f204e4098852500321c4c07080750b2e00b40d1815d0046000c389802d01f2011401a802500d618340c9900520060b34010831112aa007459b402583f600ac01840238006004c07c81310a4a0064389801501c201d40168597080604e425281b90556057c0d5815102aa0564106807b143e0c34022833b09c61c0425389be8033000c07c801302620054059800b00c2006407040219c32387c11b8c3e8033357c1c581970122013427840158026000c05980e108062e1a006c00d006601145c58808802703e4007400581c2000c0868013000a0182009c1970db63e8c34f40058006012412980e501d215c407e838b0026007c002865d05560504047817f03c60b9c005846703de006400a804304ca062200ac2bd01ce005200cc21113be026445e400580920394074838b003e031412980fd00ba0064002860f0b020b9c0058199028d007e0728587039e002a00cc21f0229001608d8f25000a0394074838b01ce03942b882bd002a2efc01a803f033e0514609401597be2ea40a28c168027000c0248019031200540ac8609022e0394074838b038a04340bd8012802b000c07e8609009200640c4861101ca03a408685db0a6611840e7820b03321d441c580e7002a047c010866b0446312a00cc0030092182408b861101d204340e2818f01ca055c0ae808b04ca0c2c0fa801902ce00ba00cc38b0372004c23381cf028e00940cc801509ee05cc03c401581ce05e408f812517d5004e299800b08be1782008c0870005003e0ce810e8017000c08e80d5001d000e0088013009205a400f8111009e16c4005801502ee000a00ac5f30025002e0b68118800705b4005801f009204440098169009e16c40018f59003e0444085818f01c2010409d803c8007002c00f80490222004c0b4804f0b62000c07f8015043e045460e40158026046c16e829101e9002e00f80490222004c0b4804f0b620fd407e858f0b02011c005816d028600e2008c00301fe004c0248169003e0444085802b07ea00540b183ad00460814013801917ce004468c8b390309008e014801301fa064450680ea803300ac00f80490222042c001801502c60eb400981690abe0b1404440158026007c08883f5055e05a42d88c3d002a011c09381e30506044c06540158026007c0888c3d02d216c400a83f50056008c07f80fd043e160c2c7805f019603dc59c8c1c8007012400f804f031e000c78681110062007c024804f031e000c08883f505e6001c0654003803e044400981690b6200640098ccf02d2007c0888bc1045605dc0b680030b1e01040698010809f0384024810b07ea2e1a01cc03905b9011e0388012805b025c03240278b62157c0554013804e004a010cc55187219ac628401b934a081a009c0130091006657780bb00a22f04675895b046e0042009c013020e006400f81110101006600980190026041c02787ff0256065200cc0cd06260112009c01f022200840a08013003205ec05140198282007c0888561025a0e2a009c0210036050400f8111021600b400880cb00aa1c4c0238525016a004c18680691d2e0ebc00c80bd0dea04b4578840f02ea023411b8b88811b13dc618406981820452009c01f0222004c0ad8c25046e375a009c01f07ea044474b83af0056053c57787a90025011e0858539046a061422f81af0bc100b60108141003e04440bd4021803e044401085230a5a00b4023815301ce30743df8bdd1e1a126c4ad8c28808f03bc1fa801f022230946eb823d1bb237744ad8103042900b600f852d07ea00b460e402181de007c088801100aa023405180bb014e053c010838b02a605ac0348047016d029e077801f02223b2c0538c2903363092053c01f0222039a051c01f0222042c05e80c8811b004400f8111021602ac05180bd075e25f404640a3803e044400880ab07ea042c0818215040225cc046c0c1022a14e202ac01f07ea0444786802d015600c60bb8e96805b007c4b78111021639c417980310266058c1128d98803f03840b2801f004f05b47ae401f814e007c0d282c4803f069400f8027076200ac00c81090291009e00f80af017e009c07680de804f117c22981a0803f009c0d2802d003e40640b6817700aa05b405680d90092042c6264055837a0c14302816e803f000c02a8153027a052c00f40559a7207846ec808d1bb500b60d2805500220124085816d031a062c09d8123005901562338054804f028c0b68177004d028e0b287c901f2034433280a2834b03e40b7c19d01a1015602a816e8107042c29b4055834e069404180551be1069e0d3803f043a309a0d3cde7046e30ba0d2c23f047630ba0d0c10b0a65067e01f821d1731)) (q (ReplayFast.packedGroup 5 0xc00480e9000a003c0738cb900250026024800d001623940008003000a04d40018005001e1b6c00480e1032e0722009c2c518cd00360018005001a0112008c5b1000500360068048801f003c02284a5000603a406b84a9001a2312007c00b1185003631185d115d202e43aa81b901063974563400b997200cc02281b10622226c463804b018622e2003c0d70007038400180070202004407e80490262002c00687a701fe031408580e700ee100c0bb816d013e1ea45c380f3026e30fa006c81900e6063401a400b802203f4024810b021e04c400180ff0276002c01d800c80170254575816b0a5a006a003c04900220114201810b01fa043c0988007061a0c4400580010a5a01b4039801d1132065c070400b800e0c44186800301fe04845f381851daa038a003c8bd118e189456f855b0f01000e00180070cba007c00880150556004c024813100b2287c0f288c719720b141868e4707ee08ec6354003803e038400380a101f2003c073800b0042000c06d8c488007039c2e3800302e1002e0088a3b0002171404285470ace016c0e380f701e20482003c015004a002c073800702fa300a003c0150216043c00780e1002e3c340bb816d02862acc74b802705e6001c00c400f894a003a005c0150092042c08784a50372038400b80231e1a05dc013838b031a3a5c005401f803e0112013c4030299007e07080290092007c01380fd026200ac2e2807712c6277c05889fa8057012420181168053012400f802701fa0aac0708141021604ec09885c500ee01fc073809d00520aa4607402983fa271404989fa804f24543128027123e00a403e8141021600ac2e1890f09c6024c0ac86110c0a0acc04d810f0a4a40ea015c07d1236074c2e440298cba042c09d814d121e246c48f85cf0185009e09188ed1f2e1b7c72e8adf123d00960988048804702740b680e10412041a010c2f317a1007e15e8010800703ec001401d825e000a00ac1870005004e0ff800280130434001400581aa000a000c0030002005400980e501d203542b8838b003e04742c78005003a00840708e7b031e05dc3d4827f02da094c1388f25001230dc60f8b99028a0af41608f5d17c1002602b821d1c6238546e98e2703ba16e4224814500ce0022010cdbf043a304a00ec0030026039400080e90716007c00280d51c6a005408e858f1b8209ec7168c47019e014c221857101c239ec0c781770f522cc41298e1703ba3c9471485b9028a002618c806e800b000c00980d501ca00540748001071604742c7801f000a007411b8c1718ce038473d827f04a6308479281dd18ae00243f3839e803b001400980e5002a) (q (ReplayFast.packedGroup 2 0x3402480010006044402289f90012026408284670e063d3c09a4003800e00060708001000603a400540018092003c001800500220004022808309de3c2448d8003000a04d423380452086037409b400f800600140048011000201240548134801701240a688d51a0d0026005800d0012001c05088e48013) (ReplayFast.packedGroup 0 0x10142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32147 : (runProg 6 (evenMask 217) (s32147,get4 s32147 0) p32147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h24 h28 h30 h42 h46 h52 h56 h63 h64 h68 h76 h84 h88 h90 h94 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s32147 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4956 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R (R Z5781 u42 42) u106 106),Z897,Z897⟩,⟨(R Z1920 u117 117),(R Z6790 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),(R Z7760 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,(R Z5294 u117 117),Z269,Z269⟩,⟨(R u88 (R u71 Z1161 71) 88),Z6076,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R Z2079 u120 120),Z6895,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3321⟩,⟨⟨(R u12 Z452 12),(R Z5434 u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1487,Z6316,Z1487,Z1487⟩,⟨(R (R Z2448 u107 107) u127 127),Z7154,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3614⟩,⟨⟨Z683,(R (R Z5588 u42 42) u106 106),Z683,Z683⟩,⟨Z1741,Z6620,Z1741,Z1741⟩,⟨Z2642,(R Z7450 u28 28),Z2642,Z2642⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5014 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z5823,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1954,(R Z6825 u68 68),Z1954,Z1954⟩,⟨(R u57 Z3022 57),Z7798,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5336 u90 90) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),Z6140,(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2212,(R Z6995 u28 28),Z2212,Z2212⟩,Z3385⟩,⟨⟨(R u12 Z547 12),(R (R Z5471 u42 42) u106 106),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1582,Z6380,Z1582,Z1582⟩,⟨Z2472,(R Z7200 u52 52),Z2472,Z2472⟩,Z3668⟩,⟨⟨(R u7 Z725 7),Z5630,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,Z6700,Z1791,Z1791⟩,⟨Z2663,Z7557,Z2663,Z2663⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5201 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R Z5974 u68 68),Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R Z6856 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3104,Z7827,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z6196 u28 28),Z1358,Z1358⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7055,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3501⟩,⟨⟨Z609,Z5513,Z609,Z609⟩,⟨(R u88 Z1637 88),Z6460,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u57 Z2512 57),(R Z7253 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3784⟩,⟨⟨Z782,(R (R Z5709 u42 42) u106 106),Z782,Z782⟩,⟨Z1829,(R (R Z6738 u28 28) u68 68),Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),Z7608,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4494⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R (R Z5268 u42 42) u106 106) u107 107),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u88 Z1106 88),(R Z6016 u68 68),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u71 Z2022 71),(R Z6877 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5399 u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z6256 u28 28),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7103,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3564⟩,⟨⟨Z649,(R (R Z5544 u42 42) u106 106),Z649,Z649⟩,⟨(R u1 Z1675 1),(R (R Z6562 u28 28) u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2598,Z7294,Z2598,Z2598⟩,Z3833⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5756 u42 42) u106 106) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1867 u68 68),(R Z6756 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7741 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4969 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5791 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R Z6799 u68 68),Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R (R Z7764 u28 28) u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z288,(R Z5315 u90 90),Z288,Z288⟩,⟨(R u71 Z1169 71),Z6100,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z6899 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5439 u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1497 u94 94),Z6332,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7165 u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3619⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5609 u42 42) u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1757,Z6640,Z1757,Z1757⟩,⟨Z2646,(R Z7472 u52 52),Z2646,Z2646⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5019 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5833 u117 117),Z969,Z969⟩,⟨Z1962,(R (R Z6841 u28 28) u68 68),Z1962,Z1962⟩,⟨(R u57 Z3033 57),Z7804,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5345 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z6154,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2249 12),(R Z7025 u52 52),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3425⟩,⟨⟨(R u12 Z553 12),(R Z5476 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1591,Z6404,Z1591,Z1591⟩,⟨Z2490,Z7211,Z2490,Z2490⟩,Z3696⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5663 u42 42) u106 106) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1813 u107 107),(R Z6712 u52 52),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2695,(R Z7568 u28 28),Z2695,Z2695⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R Z5982 u68 68),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R (R Z6861 u52 52) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3114,(R Z7835 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5380 u42 42) u90 90) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,Z6208,Z1369,Z1369⟩,⟨(R u46 Z2297 46),Z7075,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3509⟩,⟨⟨Z621,Z5521,Z621,Z621⟩,⟨(R u88 Z1641 88),Z6476,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u121 Z2541 121),Z7261,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩,⟨⟨Z798,(R (R (R Z5713 u42 42) u106 106) u117 117),Z798,Z798⟩,⟨Z1845,(R Z6742 u68 68),Z1845,Z1845⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7630 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4562 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5272 u42 42) u106 106),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u88 Z1115 88),(R Z6028 u68 68),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u56 Z2042 56),(R (R Z6881 u52 52) u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u1 Z402 1),Z5419,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1427,Z6272,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7128 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3570⟩,⟨⟨Z653,(R (R Z5549 u42 42) u106 106),Z653,Z653⟩,⟨(R u65 Z1695 65),Z6572,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2608,(R Z7375 u52 52),Z2608,Z2608⟩,Z3859⟩,⟨⟨(R u65 Z847 65),(R (R Z5762 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z6760 u68 68),Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z7745 u28 28),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4981 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z919 20),(R (R Z5798 u107 107) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u46 Z1929 46),(R (R Z6808 u28 28) u68 68),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2963 121),(R (R Z7768 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,(R Z5320 u90 90),Z293,Z293⟩,⟨(R u71 Z1175 71),Z6110,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z6919,Z2194,Z2194⟩,Z3341⟩,⟨⟨(R u12 Z503 12),(R Z5455 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u63 Z1557 63),(R Z6342 u52 52),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u46 Z2456 46),(R Z7172 u52 52),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3644⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1762 u106 106),Z6664,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2651,(R Z7522 u28 28),Z2651,Z2651⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨Z35,Z5030,Z35,Z35⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z5958 u68 68),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R Z1971 u110 110),(R (R Z6845 u28 28) u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3059 121),Z7811,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5354 u90 90) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),Z6168,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z7040,Z2259,Z2259⟩,Z3437⟩,⟨⟨(R u12 Z561 12),Z5482,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1603 u127 127),Z6420,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2500,Z7223,Z2500,Z2500⟩,Z3742⟩,⟨⟨(R u71 Z748 71),(R (R Z5667 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),(R (R Z6721 u28 28) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7591 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z4384 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5237 u42 42) u106 106),Z88,Z88⟩,⟨(R Z1075 u117 117),(R Z5994 u68 68),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2007 71),(R Z6866 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3118,(R Z7849 u52 52),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5385 u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,Z6220,Z1375,Z1375⟩,⟨Z2332,Z7088,Z2332,Z2332⟩,Z3519⟩,⟨⟨Z628,Z5527,Z628,Z628⟩,⟨Z1651,(R Z6536 u28 28),Z1651,Z1651⟩,⟨(R Z2556 u117 117),Z7283,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3809⟩,⟨⟨(R Z805 u76 76),Z5726,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1850,(R (R Z6746 u52 52) u68 68),Z1850,Z1850⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7650 u28 28) u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R (R Z4582 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5279 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z6040,Z1129,Z1129⟩,⟨Z2057,Z6886,Z2057,Z2057⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z422 65),Z5423,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6288 u52 52),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2402,(R Z7133 u28 28),Z2402,Z2402⟩,Z3591⟩,⟨⟨(R u46 Z659 46),Z5560,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1703 65),Z6588,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z7409 u52 52),Z2613,Z2613⟩,Z3864⟩,⟨⟨(R u65 Z854 65),(R (R Z5768 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z6764 u68 68),Z1893,Z1893⟩,⟨(R u57 Z2946 57),(R Z7750 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5002 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R (R Z5812 u107 107) u117 117),Z943,Z943⟩,⟨(R u46 Z1939 46),(R Z6815 u68 68),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3018,(R Z7774 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z297,(R Z5329 u90 90),Z297,Z297⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),Z6124,(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2204,(R Z6961 u28 28),Z2204,Z2204⟩,Z3376⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5466 u42 42) u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1572 63),(R Z6364 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2463,Z7193,Z2463,Z2463⟩,Z3651⟩,⟨⟨(R u7 Z719 7),Z5625,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,Z6680,Z1779,Z1779⟩,⟨Z2659,(R (R Z7529 u28 28) u52 52),Z2659,Z2659⟩,(R (R (R Z4274 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5196 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5966 u68 68),Z1038,Z1038⟩,⟨(R Z1976 u110 110),(R Z6849 u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7817 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5363 u42 42) u90 90) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6180,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2285,Z7046,Z2285,Z2285⟩,Z3447⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5504 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6440,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),(R Z7248 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3776⟩,⟨⟨Z758,(R Z5683 u117 117),Z758,Z758⟩,⟨Z1822,(R Z6733 u68 68),Z1822,Z1822⟩,⟨Z2735,(R (R Z7595 u28 28) u52 52),Z2735,Z2735⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5248 u42 42) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z6004 u68 68),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R (R Z6872 u52 52) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3123⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z5392 u90 90),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1384,Z6236,Z1384,Z1384⟩,⟨(R Z2342 u110 110),(R Z7093 u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3530⟩,⟨⟨Z635,Z5537,Z635,Z635⟩,⟨(R u1 Z1663 1),(R Z6550 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7288 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3828⟩,⟨⟨(R u1 Z814 1),(R Z5748 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1858,(R Z6751 u68 68),Z1858,Z1858⟩,⟨(R u63 Z2842 63),(R Z7734 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5285,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z6056,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,(R Z6891 u28 28),Z2069,Z2069⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z430 65),Z5429,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6300,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2418 63),Z7147,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3609⟩,⟨⟨(R u46 Z667 46),(R Z5568 u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1724,Z6598,Z1724,Z1724⟩,⟨(R Z2634 u52 52),(R Z7445 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3880⟩,⟨⟨(R u20 Z875 20),(R (R Z5774 u42 42) u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1899,(R (R Z6783 u28 28) u68 68),Z1899,Z1899⟩,⟨(R u121 Z2951 121),(R Z7754 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4944 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4957 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R (R (R Z5784 u42 42) u106 106) u117 117),Z909,Z909⟩,⟨(R Z1921 u117 117),(R (R Z6791 u52 52) u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2956 121),(R (R Z7761 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,Z5301,Z270,Z270⟩,⟨(R u88 (R u71 Z1163 71) 88),Z6080,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2081 u120 120),Z6896,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3322⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5435,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,Z6320,Z1490,Z1490⟩,⟨(R Z2449 u107 107),Z7155,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3615⟩,⟨⟨Z689,(R (R Z5598 u42 42) u106 106),Z689,Z689⟩,⟨Z1744,Z6628,Z1744,Z1744⟩,⟨Z2643,(R Z7452 u28 28),Z2643,Z2643⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5015 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5824 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1956,(R Z6828 u68 68),Z1956,Z1956⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7799,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z312 7),(R Z5338 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1235,Z6144,Z1235,Z1235⟩,⟨Z2214,(R Z6996 u28 28),Z2214,Z2214⟩,Z3386⟩,⟨⟨(R u12 Z548 12),(R Z5473 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1584,Z6392,Z1584,Z1584⟩,⟨Z2485,Z7202,Z2485,Z2485⟩,Z3670⟩,⟨⟨(R u71 Z733 71),(R Z5634 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1792,(R Z6702 u52 52),Z1792,Z1792⟩,⟨Z2664,(R Z7559 u52 52),Z2664,Z2664⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5206 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,(R Z5976 u68 68),Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R Z6857 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3105,(R Z7828 u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1361,Z6200,Z1361,Z1361⟩,⟨(R (R Z2293 u76 76) u107 107),Z7068,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3503⟩,⟨⟨Z615,Z5514,Z615,Z615⟩,⟨Z1638,Z6464,Z1638,Z1638⟩,⟨(R u57 Z2515 57),(R Z7254 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3786⟩,⟨⟨Z787,(R (R Z5710 u42 42) u106 106),Z787,Z787⟩,⟨Z1831,(R Z6739 u68 68),Z1831,Z1831⟩,⟨(R u126 Z2815 126),Z7614,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4514 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z5269 u42 42) u106 106),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1108,(R Z6020 u68 68),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z6878 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z392 1),(R Z5401 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z6260,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7104,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3566⟩,⟨⟨Z650,(R (R Z5545 u42 42) u106 106),Z650,Z650⟩,⟨(R u65 Z1689 65),(R (R Z6564 u28 28) u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z7322 u28 28),Z2602,Z2602⟩,Z3837⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5757 u42 42) u106 106) u107 107) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u68 68),(R Z6757 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7742 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4970 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R Z5792 u107 107) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,(R Z6801 u68 68),Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R Z7765 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,(R (R (R Z5317 u42 42) u90 90) u106 106),Z290,Z290⟩,⟨(R u71 Z1171 71),Z6102,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6900,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3333⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z5441,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1498 u94 94),Z6334,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7167,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3620⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5610 u42 42) u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1759 u106 106),Z6644,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2647,Z7483,Z2647,Z2647⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5021 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R Z5864 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1963,(R (R Z6842 u28 28) u68 68),Z1963,Z1963⟩,⟨(R u57 Z3034 57),(R Z7806 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5348 u90 90) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),Z6160,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z7037,Z2250,Z2250⟩,Z3427⟩,⟨⟨(R u12 Z555 12),(R (R Z5477 u107 107) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1600,(R Z6410 u28 28),Z1600,Z1600⟩,⟨Z2497,(R Z7213 u52 52),Z2497,Z2497⟩,Z3716⟩,⟨⟨(R u71 Z742 71),(R (R Z5664 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R Z6713 u68 68),Z1814,Z1814⟩,⟨Z2700,(R Z7588 u28 28),Z2700,Z2700⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5218 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),(R Z5984 u68 68),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z6862 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3115,Z7843,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5382 u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,Z6212,Z1370,Z1370⟩,⟨(R u46 Z2299 46),Z7078,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3510⟩,⟨⟨Z623,(R (R Z5522 u42 42) u106 106),Z623,Z623⟩,⟨Z1642,Z6484,Z1642,Z1642⟩,⟨(R u121 Z2542 121),Z7267,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩,⟨⟨Z799,(R (R Z5715 u42 42) u106 106),Z799,Z799⟩,⟨Z1846,(R Z6743 u68 68),Z1846,Z1846⟩,⟨Z2825,(R Z7632 u52 52),Z2825,Z2825⟩,(R (R Z4566 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5273 u42 42) u106 106) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1118 88),Z6030,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u56 Z2044 56),(R (R Z6883 u52 52) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z415 65),Z5420,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6276,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7129 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3572⟩,⟨⟨Z654,(R Z5551 u107 107),Z654,Z654⟩,⟨(R u65 Z1698 65),Z6576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R Z7390 u52 52),Z2610,Z2610⟩,Z3860⟩,⟨⟨(R u65 Z849 65),(R (R Z5763 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,(R Z6761 u68 68),Z1876,Z1876⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R Z7746 u28 28) u52 52),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4989,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z921 20),(R Z5802 u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1931,(R Z6810 u68 68),Z1931,Z1931⟩,⟨(R u121 Z2964 121),Z7769,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z294,(R Z5321 u90 90),Z294,Z294⟩,⟨(R u88 Z1210 88),Z6112,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2196,Z6932,Z2196,Z2196⟩,Z3372⟩,⟨⟨Z519,Z5456,Z519,Z519⟩,⟨(R u63 Z1560 63),Z6348,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u46 Z2458 46),Z7188,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3645⟩,⟨⟨(R u7 Z713 7),(R (R Z5615 u42 42) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u106 106),(R Z6668 u52 52),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2655,(R Z7523 u28 28),Z2655,Z2655⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5031,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5960 u68 68),Z1023,Z1023⟩,⟨(R Z1972 u110 110),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7813 u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5355 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z6172,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2260 12),Z7041,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3443⟩,⟨⟨(R u12 Z564 12),Z5483,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1604 u127 127),Z6424,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2501 u110 110),Z7224,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3754⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5668 u42 42) u106 106) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R (R Z6729 u52 52) u68 68),Z1818,Z1818⟩,⟨(R Z2716 u84 84),(R Z7592 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5240,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5996 u68 68),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R (R Z6867 u52 52) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3119,(R Z7852 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1377,Z6224,Z1377,Z1377⟩,⟨Z2334,Z7090,Z2334,Z2334⟩,Z3522⟩,⟨⟨Z629,(R Z5528 u117 117),Z629,Z629⟩,⟨(R u88 Z1652 88),(R Z6538 u28 28),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2560,Z7284,Z2560,Z2560⟩,Z3823⟩,⟨⟨(R Z806 u76 76),(R Z5728 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1852,(R Z6747 u68 68),Z1852,Z1852⟩,⟨(R u63 Z2836 63),Z7662,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4584 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5280 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z6044,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6887,Z2058,Z2058⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z424 65),Z5424,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z6292,Z1447,Z1447⟩,⟨(R u63 Z2404 63),(R (R Z7135 u28 28) u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3593⟩,⟨⟨(R u46 Z661 46),Z5561,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1704 65),Z6592,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,(R Z7413 u28 28),Z2629,Z2629⟩,Z3866⟩,⟨⟨(R u65 Z856 65),(R (R Z5769 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R (R Z6777 u52 52) u68 68),Z1894,Z1894⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7751 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5008 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z956,Z5817,Z956,Z956⟩,⟨(R u46 Z1942 46),(R (R Z6816 u52 52) u68 68),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7778,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z298,(R (R (R Z5330 u42 42) u90 90) u106 106),Z298,Z298⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z6130 u28 28),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2207,(R Z6969 u52 52),Z2207,Z2207⟩,Z3380⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5467 u42 42) u106 106),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1574,Z6368,Z1574,Z1574⟩,⟨(R u46 Z2465 46),Z7195,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3661⟩,⟨⟨(R u7 Z720 7),Z5626,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,Z6688,Z1787,Z1787⟩,⟨Z2660,(R Z7530 u28 28),Z2660,Z2660⟩,(R (R (R Z4276 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5198 u42 42) u90 90) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5968 u68 68),Z1044,Z1044⟩,⟨Z1977,(R Z6852 u68 68),Z1977,Z1977⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7823,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5365 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6184,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7049,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3449⟩,⟨⟨Z599,Z5509,Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6442 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u110 110),(R Z7249 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3778⟩,⟨⟨(R u12 Z770 12),(R Z5689 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1823,(R Z6734 u68 68),Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7596 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5254 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z6008 u68 68),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z6874 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z5393 u90 90) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1387,Z6240,Z1387,Z1387⟩,⟨(R Z2344 u110 110),(R Z7097 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3531⟩,⟨⟨Z644,(R Z5538 u117 117),Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z6552 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7290 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5753 u42 42) u106 106) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1861,(R Z6752 u68 68),Z1861,Z1861⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7737 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨Z247,Z5286,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z6062 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z6892,Z2071,Z2071⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u65 Z431 65),Z5431,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6304,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,Z7148,Z2423,Z2423⟩,Z3610⟩,⟨⟨(R u46 Z670 46),Z5570,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1734 u42 42),Z6600,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2635 u52 52),(R Z7446 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3881⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1902,(R Z6784 u68 68),Z1902,Z1902⟩,⟨(R u121 Z2952 121),(R (R Z7757 u28 28) u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4946 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4958,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5789 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z6793 u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7762 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z271,(R Z5303 u117 117),Z271,Z271⟩,⟨(R u88 (R u71 Z1165 71) 88),Z6084,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R Z2082 u120 120),Z6897,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3325⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5436,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1495 u94 94),Z6324,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7156 u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3616⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5599 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1750,Z6632,Z1750,Z1750⟩,⟨Z2644,Z7457,Z2644,Z2644⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5016 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z5826,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,(R (R Z6839 u28 28) u68 68),Z1957,Z1957⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7801 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5342 u42 42) u90 90) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),Z6148,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R (R Z6999 u28 28) u52 52),Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u12 Z550 12),(R Z5474 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1585,(R Z6394 u52 52),Z1585,Z1585⟩,⟨Z2487,(R Z7205 u28 28),Z2487,Z2487⟩,Z3689⟩,⟨⟨(R u71 Z736 71),(R (R Z5653 u42 42) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1794,Z6708,Z1794,Z1794⟩,⟨Z2665,Z7561,Z2665,Z2665⟩,(R (R Z4330 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5212 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R Z5978 u68 68),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R Z6858 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3106,(R Z7830 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z334,(R (R (R Z5377 u42 42) u90 90) u106 106),Z334,Z334⟩,⟨(R Z1363 u28 28),Z6202,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z7069,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3505⟩,⟨⟨Z618,Z5516,Z618,Z618⟩,⟨Z1639,Z6468,Z1639,Z1639⟩,⟨(R u57 Z2518 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3787⟩,⟨⟨Z788,(R (R Z5711 u42 42) u106 106),Z788,Z788⟩,⟨Z1833,(R Z6740 u68 68),Z1833,Z1833⟩,⟨(R u126 Z2816 126),(R Z7625 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4554 u42 42) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5270 u42 42) u106 106),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1112,(R (R Z6022 u52 52) u68 68),Z1112,Z1112⟩,⟨Z2024,(R (R Z6879 u52 52) u68 68),Z2024,Z2024⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z398 1),(R Z5403 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,Z6264,Z1392,Z1392⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7105 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3568⟩,⟨⟨Z651,(R (R Z5546 u42 42) u106 106),Z651,Z651⟩,⟨(R u65 Z1692 65),(R Z6566 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z7357 u28 28),Z2605,Z2605⟩,Z3854⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5759 u42 42) u106 106) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u68 68),(R Z6758 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7743 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4971,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5794 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u46 Z1926 46),(R Z6802 u68 68),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2961 121),(R (R Z7766 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,(R (R Z5318 u90 90) u107 107),Z291,Z291⟩,⟨(R u71 Z1172 71),Z6104,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z6907 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3335⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z5444 u42 42) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1553,Z6336,Z1553,Z1553⟩,⟨Z2454,(R Z7168 u52 52),Z2454,Z2454⟩,Z3635⟩,⟨⟨Z705,(R (R Z5611 u42 42) u106 106),Z705,Z705⟩,⟨(R Z1760 u106 106),Z6652,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2648,(R Z7486 u52 52),Z2648,Z2648⟩,(R (R Z4082 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5023 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5954 u68 68),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z1966,(R (R Z6843 u28 28) u68 68),Z1966,Z1966⟩,⟨(R u121 Z3046 121),Z7808,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5352 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z6162 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2251 12),Z7038,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3428⟩,⟨⟨(R u12 Z557 12),(R Z5479 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1601 u127 127),(R Z6412 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2498,(R Z7217 u28 28),Z2498,Z2498⟩,Z3718⟩,⟨⟨(R u71 Z745 71),(R (R Z5665 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1815 u107 107),(R Z6715 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2706,(R Z7589 u28 28),Z2706,Z2706⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5225 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1073 u117 117),(R (R Z5990 u28 28) u68 68),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1996 7),(R Z6864 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3116,(R Z7844 u52 52),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5383 u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,Z6216,Z1372,Z1372⟩,⟨(R u46 Z2304 46),(R Z7080 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3512⟩,⟨⟨Z625,Z5524,Z625,Z625⟩,⟨(R u88 Z1649 88),(R Z6488 u52 52),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u121 Z2547 121),Z7268,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805⟩,⟨⟨Z800,(R Z5720 u107 107),Z800,Z800⟩,⟨Z1847,(R Z6744 u68 68),Z1847,Z1847⟩,⟨(R u56 Z2826 56),(R Z7644 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z4570 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5275 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z6032,Z1121,Z1121⟩,⟨(R u56 Z2047 56),Z6884,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5421 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6280,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z7130 u28 28),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3575⟩,⟨⟨(R u46 Z656 46),(R Z5552 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1700 65),Z6580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z7401 u28 28),Z2611,Z2611⟩,Z3861⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5764 u42 42) u106 106) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R (R Z6762 u52 52) u68 68),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z7747 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4921 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4992 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z922 20),(R (R Z5803 u107 107) u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u46 Z1935 46),(R Z6811 u68 68),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7771,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z295,(R (R Z5323 u90 90) u117 117),Z295,Z295⟩,⟨(R u88 Z1222 88),Z6114,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2198,Z6933,Z2198,Z2198⟩,Z3373⟩,⟨⟨Z531,(R (R (R Z5464 u42 42) u106 106) u107 107),Z531,Z531⟩,⟨(R u63 Z1566 63),Z6356,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2459,Z7189,Z2459,Z2459⟩,Z3647⟩,⟨⟨(R u7 Z714 7),(R Z5617 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z6672,Z1765,Z1765⟩,⟨Z2656,(R Z7524 u28 28),Z2656,Z2656⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5032 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z5962 u68 68),Z1032,Z1032⟩,⟨(R Z1974 u110 110),(R (R Z6847 u28 28) u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3071,Z7814,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z5356 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1282 u90 90),Z6176,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u12 Z2261 12),(R Z7043 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3445⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5484 u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1605 u127 127),Z6428,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2502 u110 110),Z7234,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3756⟩,⟨⟨(R u71 Z751 71),(R (R Z5670 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R Z6731 u68 68),Z1819,Z1819⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7593 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4402⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5245,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z6000 u68 68),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z6868 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3120⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5390 u90 90),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1378,(R Z6226 u52 52),Z1378,Z1378⟩,⟨Z2336,Z7091,Z2336,Z2336⟩,Z3524⟩,⟨⟨Z631,(R (R Z5532 u42 42) u106 106),Z631,Z631⟩,⟨(R Z1655 u94 94),(R Z6544 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7285 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3826⟩,⟨⟨(R Z809 u76 76),Z5736,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1855,(R Z6749 u68 68),Z1855,Z1855⟩,⟨(R u63 Z2839 63),Z7663,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5281 u107 107) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z6048,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,Z6888,Z2061,Z2061⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z427 65),Z5426,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,Z6294,Z1461,Z1461⟩,⟨(R u63 Z2407 63),Z7141,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3594⟩,⟨⟨Z663,(R Z5562 u117 117),Z663,Z663⟩,⟨Z1712,(R Z6594 u52 52),Z1712,Z1712⟩,⟨Z2632,Z7419,Z2632,Z2632⟩,Z3868⟩,⟨⟨Z859,(R (R (R Z5770 u42 42) u106 106) u117 117),Z859,Z859⟩,⟨Z1895,(R Z6779 u68 68),Z1895,Z1895⟩,⟨(R u121 Z2949 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4942 u42 42) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5012 u42 42) u106 106) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z5818,Z958,Z958⟩,⟨Z1951,(R (R Z6819 u28 28) u68 68),Z1951,Z1951⟩,⟨(R u57 Z3020 57),(R Z7780 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5331 u90 90) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u88 Z1232 88) u120 120),(R Z6132 u28 28),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨Z2209,(R Z6993 u28 28),Z2209,Z2209⟩,Z3382⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5468 u42 42) u106 106),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1580,Z6372,Z1580,Z1580⟩,⟨(R u46 Z2467 46),Z7198,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3663⟩,⟨⟨(R u7 Z722 7),Z5627,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z6692,Z1788,Z1788⟩,⟨Z2661,Z7547,Z2661,Z2661⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5199 u90 90) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5970 u68 68),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z6853 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7824,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z6188,Z1341,Z1341⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z7051 u52 52),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3472⟩,⟨⟨Z605,(R (R Z5511 u42 42) u106 106),Z605,Z605⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z6448,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2507,(R Z7250 u28 28),Z2507,Z2507⟩,Z3780⟩,⟨⟨(R u12 Z771 12),(R Z5698 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1825,(R Z6735 u68 68),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),Z7605,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5258 u42 42) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1103 88),(R Z6012 u68 68),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u71 Z2019 71),(R Z6875 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z5395 u90 90),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1388,Z6244,Z1388,Z1388⟩,⟨(R Z2345 u110 110),Z7100,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3534⟩,⟨⟨Z646,(R (R (R Z5542 u42 42) u106 106) u107 107),Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z6554 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7292 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5754 u42 42) u106 106) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1865,(R (R Z6754 u28 28) u68 68),Z1865,Z1865⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7739 u28 28) u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z267,(R Z5288 u117 117),Z267,Z267⟩,⟨(R u7 Z1149 7),Z6068,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,Z6893,Z2074,Z2074⟩,Z3318⟩,⟨⟨Z436,Z5432,Z436,Z436⟩,⟨Z1484,(R Z6310 u28 28),Z1484,Z1484⟩,⟨Z2429,Z7149,Z2429,Z2429⟩,Z3611⟩,⟨⟨Z679,(R Z5577 u117 117),Z679,Z679⟩,⟨Z1735,Z6604,Z1735,Z1735⟩,⟨(R Z2638 u52 52),(R Z7448 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3882⟩,⟨⟨(R u20 Z879 20),(R (R Z5777 u42 42) u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1908,(R Z6786 u68 68),Z1908,Z1908⟩,⟨(R u121 Z2953 121),(R Z7758 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4950 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4962 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5790 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R (R Z6796 u28 28) u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2958 121),(R Z7763 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z287,(R Z5308 u117 117),Z287,Z287⟩,⟨(R u71 Z1167 71),Z6092,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,Z3326⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z5438,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1496 u94 94),Z6328,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2451 u127 127),Z7158,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3617⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5608 u42 42) u106 106) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1754,Z6636,Z1754,Z1754⟩,⟨Z2645,(R Z7466 u52 52),Z2645,Z2645⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5017 u42 42) u106 106) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R Z5828 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1960,(R (R Z6840 u28 28) u68 68),Z1960,Z1960⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7803,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5344 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),Z6152,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z7000 u28 28),Z2248,Z2248⟩,Z3390⟩,⟨⟨(R u12 Z551 12),(R Z5475 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1590,Z6400,Z1590,Z1590⟩,⟨Z2489,Z7210,Z2489,Z2489⟩,Z3690⟩,⟨⟨(R u71 Z739 71),(R Z5659 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1797,(R Z6710 u52 52),Z1797,Z1797⟩,⟨Z2694,(R Z7566 u52 52),Z2694,Z2694⟩,(R (R Z4332 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5215,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,(R Z5980 u68 68),Z1060,Z1060⟩,⟨(R u7 Z1992 7),(R Z6859 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3107,(R Z7832 u52 52),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5378 u42 42) u90 90) u106 106) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z6204,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R Z7072 u28 28),Z2295,Z2295⟩,Z3508⟩,⟨⟨Z620,Z5519,Z620,Z620⟩,⟨(R u88 Z1640 88),Z6472,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u121 Z2535 121),(R Z7256 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3789⟩,⟨⟨Z794,(R (R Z5712 u42 42) u106 106),Z794,Z794⟩,⟨Z1836,(R Z6741 u68 68),Z1836,Z1836⟩,⟨(R u126 Z2818 126),Z7627,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4556 u42 42) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5271 u42 42) u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1114 88),(R (R Z6024 u52 52) u68 68),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2030,(R Z6880 u68 68),Z2030,Z2030⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z401 1),(R Z5406 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1393,Z6268,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7114,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3569⟩,⟨⟨Z652,(R (R (R Z5547 u42 42) u106 106) u117 117),Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z6568 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R (R Z7360 u28 28) u52 52),Z2607,Z2607⟩,Z3858⟩,⟨⟨(R u65 Z845 65),(R (R Z5761 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u68 68),(R Z6759 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z7744 u28 28),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4977,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5797 u107 107),Z917,Z917⟩,⟨Z1928,(R (R Z6804 u52 52) u68 68),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z7767 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z292,(R Z5319 u90 90),Z292,Z292⟩,⟨(R u71 Z1174 71),Z6108,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6918,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3337⟩,⟨⟨Z493,(R (R Z5454 u42 42) u106 106),Z493,Z493⟩,⟨Z1554,Z6340,Z1554,Z1554⟩,⟨(R u46 Z2455 46),(R Z7170 u52 52),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3641⟩,⟨⟨(R u7 Z707 7),(R (R Z5612 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,Z6656,Z1761,Z1761⟩,⟨Z2649,Z7492,Z2649,Z2649⟩,(R (R Z4084 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5024 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R Z5956 u68 68),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z1969,(R (R Z6844 u28 28) u68 68),Z1969,Z1969⟩,⟨(R u121 Z3048 121),(R Z7810 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z6164 u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2252 12),Z7039,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3434⟩,⟨⟨(R u12 Z559 12),Z5481,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1602 u127 127),Z6416,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2499,Z7222,Z2499,Z2499⟩,Z3719⟩,⟨⟨(R u71 Z746 71),(R (R Z5666 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1816 u107 107),(R Z6716 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7590 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4380⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5233,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1074 u117 117),(R (R Z5992 u28 28) u68 68),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),(R Z6865 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3117,(R Z7846 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5384 u90 90) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,Z6218,Z1373,Z1373⟩,⟨Z2310,(R Z7085 u28 28),Z2310,Z2310⟩,Z3515⟩,⟨⟨Z626,Z5525,Z626,Z626⟩,⟨(R u88 Z1650 88),Z6492,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u121 Z2548 121),(R Z7270 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806⟩,⟨⟨Z804,(R (R Z5721 u107 107) u117 117),Z804,Z804⟩,⟨Z1849,(R Z6745 u68 68),Z1849,Z1849⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7645 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R (R (R Z4575 u42 42) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5278 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),Z6036,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,Z6885,Z2052,Z2052⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z5422 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6284,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z7132 u28 28),Z2401,Z2401⟩,Z3589⟩,⟨⟨Z657,Z5559,Z657,Z657⟩,⟨(R u65 Z1701 65),Z6584,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2612,Z7407,Z2612,Z2612⟩,Z3862⟩,⟨⟨(R u65 Z853 65),(R (R Z5766 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z6763 u68 68),Z1888,Z1888⟩,⟨(R u57 Z2941 57),(R Z7749 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4927 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4994,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R (R Z5807 u107 107) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1937,(R Z6814 u68 68),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7772,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z296,(R Z5328 u90 90),Z296,Z296⟩,⟨(R u88 (R Z1229 u84 84) 88),Z6118,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2200,(R Z6957 u52 52),Z2200,Z2200⟩,Z3375⟩,⟨⟨(R Z540 u76 76),(R (R Z5465 u42 42) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1568 63),(R Z6362 u28 28),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2461,(R Z7192 u28 28),Z2461,Z2461⟩,Z3649⟩,⟨⟨(R u7 Z716 7),(R Z5618 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z6676,Z1773,Z1773⟩,⟨Z2658,(R Z7528 u28 28),Z2658,Z2658⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5193 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,(R Z5964 u68 68),Z1034,Z1034⟩,⟨(R Z1975 u110 110),(R Z6848 u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7815 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5357 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6178,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2262 12),Z7044,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3446⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5495 u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1606,Z6432,Z1606,Z1606⟩,⟨(R Z2503 u110 110),Z7237,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3775⟩,⟨⟨Z754,(R Z5673 u107 107),Z754,Z754⟩,⟨Z1820,(R Z6732 u68 68),Z1820,Z1820⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7594 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5247,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z6002 u68 68),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z6870 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3121⟩,⟨⟨(R u71 Z364 71),(R Z5391 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,Z6232,Z1381,Z1381⟩,⟨Z2339,Z7092,Z2339,Z2339⟩,Z3528⟩,⟨⟨Z632,Z5534,Z632,Z632⟩,⟨Z1659,(R Z6548 u28 28),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7287,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3827⟩,⟨⟨Z811,(R Z5743 u117 117),Z811,Z811⟩,⟨Z1856,(R Z6750 u68 68),Z1856,Z1856⟩,⟨(R u63 Z2840 63),(R Z7733 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5283 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z6052,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,Z6889,Z2067,Z2067⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z428 65),(R Z5427 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6296,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2413 63),Z7145,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3596⟩,⟨⟨(R u46 Z665 46),Z5564,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1715,(R Z6596 u52 52),Z1715,Z1715⟩,⟨Z2633,Z7433,Z2633,Z2633⟩,Z3875⟩,⟨⟨Z864,(R (R Z5772 u42 42) u106 106),Z864,Z864⟩,⟨Z1897,(R Z6780 u68 68),Z1897,Z1897⟩,⟨(R u121 Z2950 121),(R Z7753 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4943 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5013 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R Z5819 u117 117),Z961,Z961⟩,⟨Z1953,(R Z6821 u68 68),Z1953,Z1953⟩,⟨(R u57 Z3021 57),(R Z7789 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5332 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z6136,(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2210,(R Z6994 u28 28),Z2210,Z2210⟩,Z3384⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5469 u42 42) u106 106) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1581,Z6376,Z1581,Z1581⟩,⟨(R u46 Z2469 46),Z7199,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3665⟩,⟨⟨(R u7 Z723 7),(R Z5628 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z6694 u52 52),Z1790,Z1790⟩,⟨Z2662,Z7548,Z2662,Z2662⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5200 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,(R Z5972 u68 68),Z1047,Z1047⟩,⟨(R u7 Z1984 7),(R (R Z6854 u52 52) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3102,(R Z7825 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,(R Z6194 u28 28),Z1355,Z1355⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z7054,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3500⟩,⟨⟨Z606,(R Z5512 u107 107),Z606,Z606⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z6456 u28 28),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z7252 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5708 u42 42) u106 106) u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1827,(R Z6736 u68 68),Z1827,Z1827⟩,⟨(R (R Z2743 u54 54) u61 61),Z7607,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5266,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z1105 88),(R Z6014 u68 68),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u71 Z2021 71),(R (R Z6876 u52 52) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3195 126)⟩,⟨⟨Z387,(R Z5397 u90 90),Z387,Z387⟩,⟨Z1389,Z6248,Z1389,Z1389⟩,⟨(R Z2346 u110 110),Z7102,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3563⟩,⟨⟨Z647,(R (R Z5543 u42 42) u106 106),Z647,Z647⟩,⟨(R u1 Z1674 1),(R Z6560 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2589,Z7293,Z2589,Z2589⟩,Z3832⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5755 u42 42) u106 106) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1866 u68 68),(R Z6755 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7740 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨Z268,Z5290,Z268,Z268⟩,⟨(R u88 (R u71 Z1158 71) 88),Z6072,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2077 u120 120),Z6894,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3319⟩,⟨⟨Z440,(R (R Z5433 u42 42) u106 106),Z440,Z440⟩,⟨Z1485,(R Z6312 u28 28),Z1485,Z1485⟩,⟨Z2431,Z7153,Z2431,Z2431⟩,Z3613⟩,⟨⟨Z680,(R Z5582 u117 117),Z680,Z680⟩,⟨Z1739,Z6616,Z1739,Z1739⟩,⟨Z2640,(R Z7449 u28 28),Z2640,Z2640⟩,Z3883⟩,⟨⟨Z882,(R (R (R Z5779 u42 42) u106 106) u117 117),Z882,Z882⟩,⟨Z1919,(R Z6789 u68 68),Z1919,Z1919⟩,⟨(R u121 Z2954 121),(R Z7759 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32147 ok32147)
